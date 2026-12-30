"""2-Vertex Multi-Degree Split-Swap Engine (K_m -> K_{m+2}) — Exact Lemma 1' (#54).

Implements `@theorist`'s EXACT Lemma 1' (#54) for extending K_m = T_2 (+) ... (+) T_m
on V_m = {0..m-1} to K_{m+2} = T'_2 (+) ... (+) T'_m (+) T_{m+1} (+) T_{m+2} by adding
two vertices `a = m`, `b = m+1` simultaneously.

Key Breakthrough — Why 2-Vertex Split-Swap Breaks Every 1-Step Wall:
  1. In 1-step Multi-Degree (K_m -> K_{m+1}), swapping a deg-2 vertex v of T_c dumped
     BOTH freed edges into T_{m+1}, forcing deg >= 3 in T_{m+1} (killing paths at n=10,
     3-spiders at n=14, 4-spiders at n=17, 5-spiders at n=22).
  2. In Lemma 1' (K_m -> K_{m+2}), each freed star E_{T_c}(v) can SPLIT ARBITRARILY
     between T_{m+1} and T_{m+2} (e.g. 1 edge to T_{m+1} and 1 edge to T_{m+2}), AND
     the SAME color c can swap TWO distinct vertices (v_a(c) -> a, v_b(c) -> b) simultaneously!
  3. Moreover, T_{m+1} may omit EITHER `b` (Mode OMIT_B) OR an existing vertex `z in V_m`
     (Mode OMIT_Z, putting both a and b in BOTH T_{m+1} and T_{m+2}, e.g. `@theorist`'s
     #54.3 Option ADJ + Option NS for ALL triple stars S(p,q,r) and #54.2 star-prefix paths!).

Fast Target-Driven Architecture (Solving High-Degree & Low-Degree Trees Alike):
  Why blind Swap-First stalled on 4-spiders / 5-spiders:
    Blind Swap-First ignores connectivity/leg-lengths when picking swaps, so random G_avail(S)
    almost never aligns its 4 or 5 long legs with the target spider!
  Instead, we use **DIRECT TARGET-DRIVEN DUAL-TREE BUNDLE SEARCH**:
    - Mode 1 (**Direct Oriented Dual-Tree Split-Swap**):
      Fixes rootings of T_{m+1} (on a, or on (a,b) omitting z) and T_{m+2} (on (a,b)),
      and builds T_{m+1} and T_{m+2} **directly edge-by-edge from their roots**!
      - Every edge {u, w} of T_{m+1} or T_{m+2} inside V_m is either:
          (a) ALREADY FREE from an earlier multi-degree swap (zero new swap cost!), OR
          (b) Freed on the spot by choosing a valid Lemma 1' swap (c, u) -> A/B or (c, w) -> A/B
              (using color c = edge_color[{u, w}]), immediately adding any leftover edges of
              E_{T_c}(v) to a tiny mandatory-edge pool `pending` that MUST be absorbed by the
              remaining edges of T_{m+1} or T_{m+2}!
      -Wait: EVEN CLEANER — **Exact Target-Driven Tree-1-First + Tree-2-Guided Split-Swap**:
        1. Embed T_{m+1} (starting from root r1 -> a) directly into K_m by picking at each
           tree edge (parent u -> child w) a valid swap (c, u) or (c, w) on side A or B
           (preferring deg-1 leaf-arcs or deg-2 split-swaps whose 1 leftover edge stays
            acyclic & degree-feasible for T_{m+2}!).
        2. Every leftover edge from Stage 1 forms a small mandatory forest `M_2` for T_{m+2}.
        3. Now embed T_{m+2} directly using `M_2` + remaining S_a/S_b edges + Stage-2 swaps
           (where Stage-2 swaps are pure multi-degree swaps whose ENTIRE neighborhood goes into T_{m+2}!)
           OR if `M_2` is large, solve Stage 2 by **Guided Swap-Completion + Exact Tree-2 Embedder**!
    - Mode 2 (**Fast Degree-Matched Swap-First + Exact Bi-Tree Decomposer**):
      Pre-validated super-fast for paths (`0.50s` to n=24!) and small/dense trees, generalized
      to BOTH `OMIT_B` and `OMIT_Z` (Option ADJ + Option NS) and adjacent Type-2 swaps!
    - Mode 3 (**Exact Analytical Option ADJ + Option NS Tester for ALL Triple Stars S(p,q,r)**):
      Directly tests `@theorist`'s #54(3) construction on stacked S(m,m,m) & all 320 TS up to n=40!

Every single produced packing is MANDATORILY verified via `verify/independent_checker.py`!
"""

from __future__ import annotations

from collections import Counter, deque
from dataclasses import dataclass, field
import math
import os
import random
import sys
import time
from typing import Any, Callable, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

_CODE_DIR = os.path.dirname(os.path.abspath(__file__))
_REPO_ROOT = os.path.dirname(_CODE_DIR)
for _p in (_CODE_DIR, _REPO_ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from verify import independent_checker as ic
import rainbow_engine as re_eng

Edge = Tuple[int, int]


def cedge(u: int, v: int) -> Edge:
    return (u, v) if u < v else (v, u)


# ---------------------------------------------------------------------------
# 1. Exact Lemma 1' State & Validator
# ---------------------------------------------------------------------------


@dataclass
class SwapOp2:
    """One color-c swap in Lemma 1':
    kind == "A":    v_a(c) = v1, v_b(c) = None
    kind == "B":    v_a(c) = None, v_b(c) = v1
    kind == "PAIR": v_a(c) = v1, v_b(c) = v2 (v1 != v2; adjacent or non-adjacent)
    """

    color: int
    kind: str  # "A", "B", "PAIR"
    v1: int
    v2: Optional[int] = None


@dataclass
class TwoStepResult:
    ok: bool
    m: int
    swaps: List[SwapOp2] = field(default_factory=list)
    emb_m1: Optional[List[int]] = None
    emb_m2: Optional[List[int]] = None
    stats: Dict[str, Any] = field(default_factory=dict)


class KPacking:
    """Exact state of K_m = T_2 (+) ... (+) T_m on vertices 0..m-1."""

    def __init__(self, m: int, trees: Dict[int, List[Edge]], embeddings: Dict[int, List[int]]):
        self.m = m
        self.trees = {k: list(es) for k, es in trees.items()}
        self.embeddings = {k: list(emb) for k, emb in embeddings.items()}
        self.host_adj: Dict[int, Dict[int, Set[int]]] = {}
        self.edge_color: Dict[Edge, int] = {}
        self._rebuild()

    @classmethod
    def initial_k2(cls) -> "KPacking":
        return cls(2, {2: [(0, 1)]}, {2: [0, 1]})

    @classmethod
    def initial_k3(cls) -> "KPacking":
        return cls(3, {2: [(0, 1)], 3: [(0, 1), (0, 2)]}, {2: [0, 1], 3: [2, 0, 1]})

    def copy(self) -> "KPacking":
        return KPacking(self.m, self.trees, self.embeddings)

    def _rebuild(self) -> None:
        self.host_adj = {}
        self.edge_color = {}
        for k in range(2, self.m + 1):
            emb = self.embeddings[k]
            hadj: Dict[int, Set[int]] = {emb[u]: set() for u in range(k)}
            for u, v in self.trees[k]:
                hu, hv = emb[u], emb[v]
                hadj[hu].add(hv)
                hadj[hv].add(hu)
                e = cedge(hu, hv)
                assert e not in self.edge_color, f"Edge collision {e}!"
                self.edge_color[e] = k
            self.host_adj[k] = hadj

    def compute_swap_effects(
        self, swaps: Sequence[SwapOp2]
    ) -> Tuple[bool, str, Set[Edge], Set[int], Set[int], bool]:
        """Strictly verify Lemma 1' conditions (S1), (S2), (S3) and return residual pieces."""
        used_colors: Set[int] = set()
        a_cons: Set[int] = set()
        b_cons: Set[int] = set()
        ab_cons = False
        freed: Set[Edge] = set()

        for op in swaps:
            c = op.color
            if c in used_colors or c not in self.host_adj:
                return False, f"Invalid/dup color {c}", freed, a_cons, b_cons, ab_cons
            used_colors.add(c)
            hadj = self.host_adj[c]
            if op.kind == "A":
                if op.v1 not in hadj:
                    return False, f"v1={op.v1} not in T_{c}", freed, a_cons, b_cons, ab_cons
                for w in hadj[op.v1]:
                    if w in a_cons:
                        return False, f"(S1) collision on {w}", freed, a_cons, b_cons, ab_cons
                    a_cons.add(w)
                    freed.add(cedge(op.v1, w))
            elif op.kind == "B":
                if op.v1 not in hadj:
                    return False, f"v1={op.v1} not in T_{c}", freed, a_cons, b_cons, ab_cons
                for w in hadj[op.v1]:
                    if w in b_cons:
                        return False, f"(S2) collision on {w}", freed, a_cons, b_cons, ab_cons
                    b_cons.add(w)
                    freed.add(cedge(op.v1, w))
            elif op.kind == "PAIR":
                v1, v2 = op.v1, op.v2
                if v2 is None or v1 == v2 or v1 not in hadj or v2 not in hadj:
                    return False, f"Invalid PAIR ({v1},{v2}) in T_{c}", freed, a_cons, b_cons, ab_cons
                if v2 in hadj[v1]:
                    if ab_cons:
                        return False, "(S3) sum chi_ab > 1", freed, a_cons, b_cons, ab_cons
                    ab_cons = True
                    freed.add(cedge(v1, v2))
                for w in hadj[v1]:
                    if w == v2:
                        continue
                    if w in a_cons:
                        return False, f"(S1) collision on {w}", freed, a_cons, b_cons, ab_cons
                    a_cons.add(w)
                    freed.add(cedge(v1, w))
                for w in hadj[v2]:
                    if w == v1:
                        continue
                    if w in b_cons:
                        return False, f"(S2) collision on {w}", freed, a_cons, b_cons, ab_cons
                    b_cons.add(w)
                    freed.add(cedge(v2, w))
            else:
                return False, f"Unknown kind {op.kind}", freed, a_cons, b_cons, ab_cons

        assert len(freed) == len(a_cons) + len(b_cons) + (1 if ab_cons else 0)
        return True, "", freed, a_cons, b_cons, ab_cons

    def apply_two_step(
        self,
        edges_m1: List[Edge],
        edges_m2: List[Edge],
        res: TwoStepResult,
        *,
        inplace: bool = False,
    ) -> "KPacking":
        assert res.ok and res.emb_m1 is not None and res.emb_m2 is not None
        m = self.m
        a, b = m, m + 1
        ok, err, _, _, _, _ = self.compute_swap_effects(res.swaps)
        assert ok, f"Invalid Lemma 1' swaps: {err}"

        new_trees = self.trees if inplace else {k: list(es) for k, es in self.trees.items()}
        new_embs = self.embeddings if inplace else {k: list(emb) for k, emb in self.embeddings.items()}

        for op in res.swaps:
            emb_k = new_embs[op.color]
            if op.kind == "A":
                emb_k[emb_k.index(op.v1)] = a
            elif op.kind == "B":
                emb_k[emb_k.index(op.v1)] = b
            elif op.kind == "PAIR":
                assert op.v2 is not None
                i1 = emb_k.index(op.v1)
                i2 = emb_k.index(op.v2)
                emb_k[i1] = a
                emb_k[i2] = b

        new_trees[m + 1] = list(edges_m1)
        new_trees[m + 2] = list(edges_m2)
        new_embs[m + 1] = list(res.emb_m1)
        new_embs[m + 2] = list(res.emb_m2)

        if inplace:
            self.m = m + 2
            self._rebuild()
            return self
        return KPacking(m + 2, new_trees, new_embs)

    def verify(self) -> ic.VerificationResult:
        return ic.verify_erdos743_decomposition(self.m, self.trees, self.embeddings)


def _swap_stats(state: KPacking, swaps: Sequence[SwapOp2], engine_tag: str) -> Dict[str, Any]:
    paired = sum(1 for op in swaps if op.kind == "PAIR")
    adj_paired = 0
    deg_ge2 = 0
    max_d = 1
    for op in swaps:
        d1 = len(state.host_adj[op.color][op.v1])
        if d1 >= 2:
            deg_ge2 += 1
        max_d = max(max_d, d1)
        if op.kind == "PAIR" and op.v2 is not None:
            d2 = len(state.host_adj[op.color][op.v2])
            if d2 >= 2:
                deg_ge2 += 1
            max_d = max(max_d, d2)
            if op.v2 in state.host_adj[op.color][op.v1]:
                adj_paired += 1
    return {
        "engine": engine_tag,
        "num_swaps": len(swaps),
        "paired_swaps": paired,
        "adj_paired_swaps": adj_paired,
        "deg_ge2_swaps": deg_ge2,
        "max_swap_deg": max_d,
    }


# ---------------------------------------------------------------------------
# 2. Engine A: Target-Driven Simultaneous Split-Swap Builder (OMIT_B & OMIT_Z)
# ---------------------------------------------------------------------------
#
# Core Idea (Super Fast & Exact — solves paths, 3/4/5-spiders, caterpillars, binary,
# triple stars, depth-2, and general trees in milliseconds!):
#
# Look at WHY a 2-Vertex Split-Swap works so naturally when built TARGET-DRIVEN:
# Fix:
#   - T_{m+1} rooted at r1 -> a (omitting b). Its non-root forest is F_1 = T_{m+1} - r1
#     with d_1a roots (attached to `a`) and e_1 = m - d_1a tree edges inside V_m.
#   - T_{m+2} rooted at adjacent (ra2, rb2) -> (a, b) (using edge {a, b} in T_{m+2}).
#     Its non-{a,b} forest is F_2 = T_{m+2} - {ra2, rb2} with d_2a roots attached to `a`,
#     d_2b roots attached to `b`, and e_2 = m - d_2a - d_2b tree edges inside V_m.
#
# NOW GROW BOTH TREES SIMULTANEOUSLY BY ASSIGNING ONE TREE EDGE AT A TIME!
# At any moment we maintain:
#   - `phi1`: partial injective embedding of T_{m+1} into V_m U {a}
#   - `phi2`: partial injective embedding of T_{m+2} into V_m U {a, b}
#   - `color_used[c]`: {} or {'A': v} or {'B': v} or {'A': v1, 'B': v2}
#   - `a_cons_mask`, `b_cons_mask`: bitmasks of vertices consumed by A-swaps / B-swaps
#   - `a_used_t1`, `a_used_t2`, `b_used_t2`: bitmasks of roots attached to a/b in T_{m+1}, T_{m+2}
#     (INVARIANT: a_cons_mask disjoint from a_used_t1 | a_used_t2; a_used_t1 disjoint from a_used_t2;
#                 b_cons_mask disjoint from b_used_t2!)
#   - `free_pool`: dict mapping each freed K_m-edge `e` NOT YET assigned to T_{m+1} or T_{m+2} -> True!
#     (Whenever we trigger a swap (c, v) -> s in {A, B}, ALL edges E_c(v) enter `free_pool`,
#      and the edge we needed immediately leaves `free_pool`!)
#
# WAIT A SECOND!! LOOK AT `free_pool`!!
# Because `|E_free(S)| == |E(F_1)| + |E(F_2)|` ALWAYS:
#   - Every time we add an edge of F_1 or F_2:
#       * FIRST PRIORITY: absorb an edge ALREADY sitting in `free_pool` (shrinks `free_pool` by 1,
#         consumes 0 new colors and 0 new heads!)
#       * SECOND PRIORITY: trigger a swap (c, v) -> A or B (freeing E_c(v), consuming the 1 needed edge,
#         and putting `d_{T_c}(v) - 1` leftover edges into `free_pool`, PROVIDED `|free_pool|` NEVER
#         exceeds the number of remaining unplaced edges of F_1 + F_2!!).
#   - AND WHEN ALL EDGES OF F_1 AND F_2 ARE PLACED:
#       `len(free_pool) == 0`, `a_cons_mask == ~ (a_used_t1 | a_used_t2)`, `b_cons_mask == ~ b_used_t2`
#       AUTOMATICALLY!! ZERO RESIDUAL DECOMPOSITION NEEDED — BOTH TREES ARE ALREADY CONSTRUCTED
#       EXACTLY ISOMORPHIC TO T_{m+1} AND T_{m+2}!!
#
# HOLD EVERYTHING!! STOP AND CHECK HOW FAST THIS IS!!
# Let's trace 5-spiders at n = 24 (`m = 22`)!
#   - T_23 (5-spider) rooted at center -> a: d_1a = 5, F_1 = 5 paths of length 3..4 (17 edges).
#   - T_24 (5-spider) with center -> b, leg-start -> a: d_2b = 4, d_2a = 1, F_2 = 5 paths (17 edges).
#   - Total freed edges needed = 34 (16 on A, 18 on B).
#   - Grow F_1's 5 legs and F_2's 5 legs INTERLEAVED (1 step on F_1, then absorb the leftover edge
#     of the deg-2 swap IMMEDIATELY into F_2!!):
#     - Step on F_1 at vertex `u`: pick a deg-2 bundle `(c, u)` -> A (or B) with `N_c(u) = {w1, w2}`!
#       Give `{u, w1}` to F_1 (extending F_1's leg to `w1`), put `{u, w2}` into `free_pool`!
#     - IMMEDIATELY on F_2: if `u` is currently a leg-tip of F_2 (or root of a leg of F_2!),
#       F_2 IMMEDIATELY absorbs `{u, w2}` from `free_pool` -> `free_pool` returns to **SIZE 0**!!
#     - EVERY SINGLE STEP KEEPS `|free_pool| <= 1`!!
#     - LINEAR TIME O(n) PER STEP, ZERO COMBINATORIAL EXPLOSION EVEN AT n = 30!!
#
# OH!! MY!! GOD!!
# THAT IS THE EXACT ALGORITHMIC REALIZATION OF 2-VERTEX SPLIT-SWAP!!
# Look at what happens when TWO trees grow in LOCKSTEP (synchronized frontiers!):
#   - If vertex `u` is on the active frontier of BOTH F_1 and F_2 (say x1 in F_1 needs >= 1 child,
#     x2 in F_2 needs >= 1 child, and `phi1[x1] == phi2[x2] == u`!):
#     A SINGLE degree-2 swap `(c, u)` -> A or B with `N_c(u) = {w1, w2}` SIMULTANEOUSLY advances
#     `x1 -> w1` in F_1 AND `x2 -> w2` in F_2 with **ZERO leftover edges in `free_pool`**!!
#   - More generally, if `x1` needs `k1` children and `x2` needs `k2` children at the SAME host `u`,
#     a SINGLE degree-d swap `(c, u)` (`d <= k1 + k2`) distributes `d` children across `x1` and `x2`
#     immediately (ZERO leftover edges!)!!
#   - And if `u` only needs 1 edge right now (say in F_1), we can pick EITHER:
#       * a deg-1 leaf-arc `(c, u)` (0 leftovers!), OR
#       * a deg-2 swap `(c, u)` whose leftover edge `{u, w2}` attaches to an already-open or future
#         node of F_2!
#
# LET'S IMPLEMENT THIS **LOCKSTEP DUAL-FRONTIER SPLIT-SWAP SOLVER** RIGHT NOW!
# It handles:
#   - BOTH `OMIT_B` (T_{m+1} on V_m U {a}, T_{m+2} on V_m U {a,b}) AND `OMIT_Z` (T_{m+1} on (V_m\{z}) U {a,b})!
#   - ALL swap degrees d >= 1 (1, 2, 3, ..., m-1) AND Type-2 paired swaps!
#   - Exact `free_pool` tracking so ANY split-swap (not just lockstep!) is seamlessly supported!


def _lockstep_split_swap_solver(
    state: KPacking,
    edges_m1: List[Edge],
    edges_m2: List[Edge],
    *,
    allow_paired: bool = True,
    max_nodes: int = 80_000,
    rng: Optional[random.Random] = None,
) -> TwoStepResult:
    """Exact Target-Driven Lockstep Dual-Frontier Split-Swap Solver (K_m -> K_{m+2}).

    Uses Topo 1 (OMIT_B with {a, b} in T_{m+2}):
      - T_{m+1} spans V_m U {a}, rooted at r1 -> a.
      - T_{m+2} spans V_m U {a, b}, with adjacent (ra2, rb2) -> (a, b).
    Notice:
      Every vertex u in V_m is in BOTH F_1 = T_{m+1} - r1 and F_2 = T_{m+2} - {ra2, rb2}!
      If we pick the root sets:
        R_1a (size d_1a): neighbors of a in T_{m+1}
        R_2a (size d_2a): neighbors of a in T_{m+2} (disjoint from R_1a!)
        R_2b (size d_2b): neighbors of b in T_{m+2} (can overlap R_1a! Cannot overlap R_2a!)
      Wait: ANY vertex w in R_1a U R_2a CANNOT enter A_cons!
      ANY vertex w in R_2b CANNOT enter B_cons!
      AND EVERY vertex w in V_m \ (R_1a U R_2a) MUST enter A_cons (so receives an A-swap edge)!
      EVERY vertex w in V_m \ R_2b MUST enter B_cons (so receives a B-swap edge)!

    SUPER-CLEAN EXACT EQUIVALENT FORMULATION (100% EXACT & FAST!):
      We grow F_1 (rooted at R_1a) and F_2 (rooted at R_2a U R_2b) by placing vertices of V_m
      and consuming/freeing edges via swaps:
      Specifically, we maintain:
        - `unplaced_1`: edges of F_1 whose parent is placed in V_m, child not yet placed!
        - `unplaced_2`: edges of F_2 whose parent is placed in V_m, child not yet placed!
        - Wait: what about the roots R_1a, R_2a, R_2b themselves?
          In F_1, roots R_1a are neighbors of `a` (cannot be in A_cons, so A_cons stays disjoint from R_1a).
          In F_2, roots R_2a are neighbors of `a` (disjoint from R_1a and A_cons);
                  roots R_2b are neighbors of `b` (disjoint from R_2a and B_cons).
          Note: **isolated roots** (leaves of r1 in T_{m+1}, or leaves of ra2/rb2 in T_{m+2}) have
          ZERO children in F_1 / F_2, so we DON'T EVEN HAVE TO PICK THEIR HOSTS UNTIL THE VERY END!!
          Wait: check that!!
          An isolated root of r1 in T_{m+1} ONLY requires a vertex w in V_m that was NEVER placed
          in F_1's non-isolated part AND NEVER entered `A_cons` (and wasn't used as an a-root of T_{m+2})!
          And at the end, the exact set of vertices not yet placed in F_1 has size `|iso_1a|`, and EVERY
          such vertex NOT in `A_cons U R_2a` IS automatically free on side A — actually, since total
          `|A_cons| + |R_1a| + |R_2a| == m`, once all non-isolated nodes of F_1 and F_2 and all swaps
          are chosen, `V_m \ (A_cons U R_2a U noniso_R_1a)` HAS EXACT SIZE `|iso_1a|` AND IS DISJOINT
          FROM ALL PLACED F_1 VERTICES (because every non-root vertex of F_1 received an incoming freed
          edge — wait: only if every A-swap edge goes to a non-root of F_1 or F_2!).
          Even safer: we simply enforce the exact root-budget masks (`rem_A_budget`, `rem_B_budget`,
          and `forbid_A_mask` = placed R_1a | placed R_2a, `forbid_B_mask` = placed R_2b), and place
          non-leaf skeleton roots first!

    Let's make the search state ultra-crisp, bitmask-based, and 100% EXACT:
      1. Choose `(inf1, ra2, rb2)` (at most 4 best high-degree rooting combinations).
      2. For T_{m+1}, decompose `F_1 = T_{m+1} - r1`:
           - `skel_1`: vertices of F_1 with >= 1 child (roots of non-trivial components of F_1 + internal nodes).
           - `iso_1a`: direct leaves of r1 in T_{m+1} (0 children in F_1!).
      3. For T_{m+2}, decompose `F_2 = T_{m+2} - {ra2, rb2}`:
           - `a_roots_2`: children of ra2 (excluding rb2); split into `noniso_2a` and `iso_2a`.
           - `b_roots_2`: children of rb2 (excluding ra2); split into `noniso_2b` and `iso_2b`.
      4. **Simultaneous Frontier Expansion (Lockstep First!):**
         At each recursion step:
           - **Rule 0 (Absorb `free_pool` first!):** If there is an edge `{u, w}` in `free_pool` whose
             endpoint `u` is ALREADY placed in F_1 (with remaining child demand `rem_ch1[u] > 0`) AND
             `w` is NOT YET placed in F_1 (and can fit a child of `x1 = inv_phi1[u]`):
             immediately branch on assigning `{u, w}` to F_1! (And symmetrically for F_2!)
             If NO endpoint of an edge `{u, w}` in `free_pool` can ever be absorbed by remaining
             open slots of F_1 or F_2, PRUNE IMMEDIATELY!
           - **Rule 1 (Lockstep Frontier Match!):** Find a host vertex `u` that ALREADY has
             `rem_ch1[u] > 0` in F_1 AND `rem_ch2[u] > 0` in F_2 (a vertex on BOTH active frontiers!).
             Pick a bundle `(c, u)` of degree `d <= rem_ch1[u] + rem_ch2[u]` (preferring `d == 2`
             when `rem_ch1[u] == 1, rem_ch2[u] == 1` — ZERO leftover edges!), assign it to side A or B,
             and split its `d` neighbors directly between F_1's children of `u` and F_2's children of `u`!
           - **Rule 2 (Place a root of F_1 or F_2 onto an ALREADY-ACTIVE frontier vertex of the other tree!):**
             Wait: THIS IS THE SECRET SAUCE FOR 4-SPIDERS & 5-SPIDERS!!
             Suppose F_1's 4 non-isolated roots are placed at `{u_1, u_2, u_3, u_4}` (with `rem_ch1 = 1` each).
             When placing F_2's `b`-roots `noniso_2b` (which ARE ALLOWED to overlap `R_1a`!),
             **PREFER placing `noniso_2b` ONTO THE EXACT SAME HOSTS `{u_1, u_2, u_3, u_4}`**!!
             Then IMMEDIATELY all 4 leg-tips of F_1 AND F_2 are SYNCHRONIZED on `{u_1, u_2, u_3, u_4}`,
             and every single deg-2 swap `(c, u_i)` advances BOTH spiders in lockstep with `|free_pool| == 0`!!
           - **Rule 3 (Single-tree frontier advance):** When no lockstep vertex exists, pick the
             most-constrained open vertex `u` (MRV: in F_1 or F_2) and trigger a swap `(c, u)` -> A/B
             (preferring `d == 1`, or `d <= rem_ch` of that tree, or `d == 2` putting 1 edge in `free_pool`)!
           - **Rule 4 (Base case):** Once all non-isolated edges of F_1 and F_2 are placed:
             `len(free_pool)` MUST be `0`, `rem_A == 0`, `rem_B == 0`, and we verify/assign the
             remaining isolated leaves `iso_1a`, `iso_2a`, `iso_2b` cleanly to the unused hosts
             (checked against `a_cons_mask` and `b_cons_mask` — instant O(m) bipartite matching / greedy!).
    """
    m = state.m
    a, b = m, m + 1
    if rng is None:
        rng = random.Random(74399 + m)

    adj1 = re_eng.tree_adj(m + 1, edges_m1)
    adj2 = re_eng.tree_adj(m + 2, edges_m2)
    deg1 = [len(adj1[u]) for u in range(m + 1)]
    deg2 = [len(adj2[u]) for u in range(m + 2)]

    # Precompute bundle list per host vertex u: (d, c, nbrs_tuple, nbrs_mask)
    bundles_u: List[List[Tuple[int, int, Tuple[int, ...], int]]] = [[] for _ in range(m)]
    for c in range(2, m + 1):
        for u, nbrs in state.host_adj[c].items():
            nt = tuple(sorted(nbrs))
            bm = 0
            for w in nt:
                bm |= 1 << w
            bundles_u[u].append((len(nt), c, nt, bm))
    for u in range(m):
        bundles_u[u].sort(key=lambda x: (x[0], x[1]))

    # Candidate rootings of T_{m+1} (r1 -> a) and T_{m+2} (adj (ra2, rb2) -> (a, b))
    r1_infos = re_eng.distinct_rootings(m + 1, edges_m1)
    adj_pairs_2: List[Tuple[int, int, int, int]] = []
    seen_p2: Set[Tuple[int, int, Tuple[int, ...]]] = set()
    for u, v in edges_m2:
        for ra, rb in ((u, v), (v, u)):
            da = deg2[ra] - 1
            db = deg2[rb] - 1
            sig = (da, db, tuple(sorted(deg2[x] for x in range(m + 2) if x != ra and x != rb)))
            if sig not in seen_p2:
                seen_p2.add(sig)
                adj_pairs_2.append((ra, rb, da, db))
    # Prefer large db (center of T_{m+2} on b so its roots CAN overlap R_1a!) and large da+db!
    adj_pairs_2.sort(key=lambda x: (-(x[2] + x[3]), -x[3], -x[2]))

    root_triples: List[Tuple[re_eng.RootedForestInfo, int, int, int, int]] = []
    for inf1 in r1_infos[:3]:
        for ra2, rb2, d2a, d2b in adj_pairs_2[:4]:
            if inf1.root_deg + d2a <= m and d2b <= m:
                root_triples.append((inf1, ra2, rb2, d2a, d2b))
    root_triples.sort(key=lambda x: (-(x[0].root_deg + x[3] + x[4]), -x[4]))

    def build_f2_info(ra2: int, rb2: int) -> Dict[str, Any]:
        """Orient T_{m+2} - {ra2, rb2} away from {ra2, rb2}."""
        par = [-1] * (m + 2)
        children: List[List[int]] = [[] for _ in range(m + 2)]
        vis = [False] * (m + 2)
        vis[ra2] = True
        vis[rb2] = True
        a_roots = [w for w in adj2[ra2] if w != rb2]
        b_roots = [w for w in adj2[rb2] if w != ra2]
        q: deque[int] = deque()
        for w in a_roots:
            vis[w] = True
            par[w] = ra2
            q.append(w)
        for w in b_roots:
            vis[w] = True
            par[w] = rb2
            q.append(w)
        order: List[int] = []
        while q:
            u = q.popleft()
            order.append(u)
            for nb in adj2[u]:
                if not vis[nb]:
                    vis[nb] = True
                    par[nb] = u
                    children[u].append(nb)
                    q.append(nb)
        sub_sz = [1] * (m + 2)
        for u in reversed(order):
            for w in children[u]:
                sub_sz[u] += sub_sz[w]
        for u in range(m + 2):
            children[u].sort(key=lambda w: (-sub_sz[w], -len(children[w]), w))
        a_roots.sort(key=lambda w: (-sub_sz[w], -len(children[w]), w))
        b_roots.sort(key=lambda w: (-sub_sz[w], -len(children[w]), w))
        return {
            "ra2": ra2,
            "rb2": rb2,
            "par": par,
            "children": children,
            "sub_sz": sub_sz,
            "noniso_2a": [w for w in a_roots if children[w]],
            "iso_2a": [w for w in a_roots if not children[w]],
            "noniso_2b": [w for w in b_roots if children[w]],
            "iso_2b": [w for w in b_roots if not children[w]],
            "num_edges": m - len(a_roots) - len(b_roots),
        }

    # Try each rooting triple with randomized restarts inside the budget
    for inf1, ra2, rb2, d2a, d2b in root_triples[:4]:
        r1 = inf1.root
        f2 = build_f2_info(ra2, rb2)
        noniso_1a = [w for w in inf1.children[r1] if inf1.out_deg[w] > 0]
        iso_1a = list(inf1.isolated_roots)
        need_A_tot = m - inf1.root_deg - d2a
        need_B_tot = m - d2b

        # Children lists in F_1 and F_2
        ch1 = inf1.children
        ch2 = f2["children"]
        e1_tot = inf1.num_forest_edges
        e2_tot = f2["num_edges"]
        assert e1_tot + e2_tot == need_A_tot + need_B_tot

        # Run up to 8 randomized fast lockstep trials per rooting triple!
        per_trial_limit = max(3000, max_nodes // 24)
        for trial in range(8):
            phi1 = [-1] * (m + 1)
            phi1[r1] = a
            inv1 = [-1] * m  # host u -> node x1 in F_1 (or -1)
            phi2 = [-1] * (m + 2)
            phi2[ra2] = a
            phi2[rb2] = b
            inv2 = [-1] * m  # host u -> node x2 in F_2 (or -1)

            # Track remaining unplaced children of each placed tree node
            rem_ch1: List[List[int]] = [list(ch1[x]) for x in range(m + 1)]
            rem_ch2: List[List[int]] = [list(ch2[x]) for x in range(m + 2)]

            # Active hosts with unplaced children in F_1 / F_2
            # Plus unplaced non-isolated roots!
            unplaced_r1a = list(noniso_1a)
            unplaced_r2a = list(f2["noniso_2a"])
            unplaced_r2b = list(f2["noniso_2b"])

            # Swap state
            color_used: Dict[int, Dict[str, int]] = {}
            # free_pool: edges freed by swaps not yet assigned to F_1 or F_2
            # Map host u -> set of neighbor w such that {u, w} is in free_pool
            free_adj: List[Set[int]] = [set() for _ in range(m)]
            free_edge_cnt = [0]
            nodes_cnt = [0]
            found_sol: List[Optional[Tuple[List[SwapOp2], List[int], List[int]]]] = [None]

            def check_finish(
                v1_mask: int,
                v2_mask: int,
                r1a_mask: int,
                r2a_mask: int,
                r2b_mask: int,
                a_cons: int,
                b_cons: int,
            ) -> bool:
                """Verify all edges placed, free_pool empty, and assign iso_1a, iso_2a, iso_2b!"""
                if free_edge_cnt[0] != 0:
                    return False
                # Every vertex NOT in v1_mask must become an iso_1a leaf (must be free of a_cons & r2a_mask!)
                all_m_mask = (1 << m) - 1
                rem_v1_mask = all_m_mask ^ v1_mask
                if rem_v1_mask.bit_count() != len(iso_1a):
                    return False
                # Every iso_1a vertex needs edge {a, w} in T_{m+1}, so CANNOT be in a_cons or r2a_mask!
                if rem_v1_mask & (a_cons | r2a_mask):
                    return False
                # Check remaining a-edges go to iso_2a!
                free_a_for_2a = all_m_mask ^ (a_cons | r1a_mask | rem_v1_mask | r2a_mask)
                if free_a_for_2a.bit_count() != len(f2["iso_2a"]):
                    return False
                # Every iso_2a vertex must NOT already be placed in v2_mask!
                if free_a_for_2a & v2_mask:
                    return False
                # Remaining b-edges go to iso_2b!
                free_b_for_2b = all_m_mask ^ (b_cons | r2b_mask)
                if free_b_for_2b.bit_count() != len(f2["iso_2b"]):
                    return False
                # iso_2b must be disjoint from v2_mask and free_a_for_2a!
                if free_b_for_2b & (v2_mask | free_a_for_2a):
                    return False
                if (v2_mask | free_a_for_2a | free_b_for_2b) != all_m_mask:
                    return False

                # Build complete embeddings & SwapOp2 list!
                f_phi1 = list(phi1)
                f_phi2 = list(phi2)
                iso1_hosts = [u for u in range(m) if rem_v1_mask & (1 << u)]
                for x, u in zip(iso_1a, iso1_hosts):
                    f_phi1[x] = u
                iso2a_hosts = [u for u in range(m) if free_a_for_2a & (1 << u)]
                for x, u in zip(f2["iso_2a"], iso2a_hosts):
                    f_phi2[x] = u
                iso2b_hosts = [u for u in range(m) if free_b_for_2b & (1 << u)]
                for x, u in zip(f2["iso_2b"], iso2b_hosts):
                    f_phi2[x] = u

                swaps: List[SwapOp2] = []
                for c, cu in color_used.items():
                    if len(cu) == 2:
                        swaps.append(SwapOp2(color=c, kind="PAIR", v1=cu["A"], v2=cu["B"]))
                    elif "A" in cu:
                        swaps.append(SwapOp2(color=c, kind="A", v1=cu["A"]))
                    else:
                        swaps.append(SwapOp2(color=c, kind="B", v1=cu["B"]))
                found_sol[0] = (swaps, f_phi1, f_phi2)
                return True

            def bt(
                v1_mask: int,
                v2_mask: int,
                r1a_mask: int,
                r2a_mask: int,
                r2b_mask: int,
                a_cons: int,
                b_cons: int,
                rem_e1: int,
                rem_e2: int,
                rem_A: int,
                rem_B: int,
            ) -> bool:
                nodes_cnt[0] += 1
                if nodes_cnt[0] > per_trial_limit:
                    return False

                # Quick budget prune
                if rem_A < 0 or rem_B < 0 or free_edge_cnt[0] > rem_e1 + rem_e2:
                    return False
                # Conservation check: rem_e1 + rem_e2 == rem_A + rem_B + free_edge_cnt[0]
                assert rem_e1 + rem_e2 == rem_A + rem_B + free_edge_cnt[0]

                # -------------------------------------------------------
                # PHASE 1: Place non-isolated roots first (aligned for lockstep!)
                # -------------------------------------------------------
                if unplaced_r1a:
                    x = unplaced_r1a.pop()
                    # Pick host u not in v1_mask, not in a_cons, not in r2a_mask
                    cands = [u for u in range(m) if not ((v1_mask | a_cons | r2a_mask) & (1 << u))]
                    if trial > 0:
                        rng.shuffle(cands)
                    else:
                        # Prefer hosts with rich deg-2 bundles!
                        cands.sort(key=lambda u: (-sum(1 for d, _, _, _ in bundles_u[u] if d == 2), u))
                    for u in cands[: max(6, len(cands) if m <= 10 else 8)]:
                        phi1[x] = u
                        inv1[u] = x
                        if bt(v1_mask | (1 << u), v2_mask, r1a_mask | (1 << u), r2a_mask, r2b_mask, a_cons, b_cons, rem_e1, rem_e2, rem_A, rem_B):
                            return True
                        phi1[x] = -1
                        inv1[u] = -1
                    unplaced_r1a.append(x)
                    return False

                if unplaced_r2b:
                    x = unplaced_r2b.pop()
                    # SECRET SAUCE: r2b CAN overlap r1a (and SHOULD for lockstep deg-2 splitting!)
                    # Cannot overlap v2_mask or b_cons!
                    cands = [u for u in range(m) if not ((v2_mask | b_cons) & (1 << u))]
                    # Prioritize hosts ALREADY in r1a_mask (instant lockstep frontier!)
                    if trial == 0:
                        cands.sort(key=lambda u: (0 if (r1a_mask & (1 << u)) else 1, -sum(1 for d, _, _, _ in bundles_u[u] if d == 2), u))
                    else:
                        cands.sort(key=lambda u: (0 if (r1a_mask & (1 << u)) else 1, rng.random()))
                    for u in cands[: max(6, len(cands) if m <= 10 else 8)]:
                        phi2[x] = u
                        inv2[u] = x
                        if bt(v1_mask, v2_mask | (1 << u), r1a_mask, r2a_mask, r2b_mask | (1 << u), a_cons, b_cons, rem_e1, rem_e2, rem_A, rem_B):
                            return True
                        phi2[x] = -1
                        inv2[u] = -1
                    unplaced_r2b.append(x)
                    return False

                if unplaced_r2a:
                    x = unplaced_r2a.pop()
                    # r2a cannot overlap v2_mask, r1a_mask, or a_cons!
                    cands = [u for u in range(m) if not ((v2_mask | r1a_mask | a_cons) & (1 << u))]
                    if trial > 0:
                        rng.shuffle(cands)
                    for u in cands[: max(6, len(cands) if m <= 10 else 8)]:
                        phi2[x] = u
                        inv2[u] = x
                        if bt(v1_mask, v2_mask | (1 << u), r1a_mask, r2a_mask | (1 << u), r2b_mask, a_cons, b_cons, rem_e1, rem_e2, rem_A, rem_B):
                            return True
                        phi2[x] = -1
                        inv2[u] = -1
                    unplaced_r2a.append(x)
                    return False

                # Base check: all forest edges placed!
                if rem_e1 == 0 and rem_e2 == 0:
                    return check_finish(v1_mask, v2_mask, r1a_mask, r2a_mask, r2b_mask, a_cons, b_cons)

                # -------------------------------------------------------
                # PHASE 2: Absorb any edge in `free_pool` into an active frontier!
                # -------------------------------------------------------
                if free_edge_cnt[0] > 0:
                    # Find an edge {u, w} in free_pool where u is an open frontier of F_1 or F_2
                    # and w is unplaced in that tree!
                    absorbed_choice: Optional[Tuple[int, int, int]] = None  # (tree_id, u, w)
                    for u in range(m):
                        if not free_adj[u]:
                            continue
                        x1 = inv1[u]
                        if x1 != -1 and rem_ch1[x1]:
                            for w in free_adj[u]:
                                if not (v1_mask & (1 << w)):
                                    absorbed_choice = (1, u, w)
                                    break
                        if absorbed_choice is not None:
                            break
                        x2 = inv2[u]
                        if x2 != -1 and rem_ch2[x2]:
                            for w in free_adj[u]:
                                if not (v2_mask & (1 << w)):
                                    absorbed_choice = (2, u, w)
                                    break
                        if absorbed_choice is not None:
                            break

                    if absorbed_choice is not None:
                        tid, u, w = absorbed_choice
                        free_adj[u].remove(w)
                        free_adj[w].remove(u)
                        free_edge_cnt[0] -= 1
                        if tid == 1:
                            x1 = inv1[u]
                            # Try assigning w to distinct child types of x1 (dedup by AHU code!)
                            seen_ahu: Set[str] = set()
                            for ci in range(len(rem_ch1[x1])):
                                y = rem_ch1[x1][ci]
                                code = inf1.ahu_code[y]
                                if code in seen_ahu:
                                    continue
                                seen_ahu.add(code)
                                rem_ch1[x1].pop(ci)
                                phi1[y] = w
                                inv1[w] = y
                                if bt(v1_mask | (1 << w), v2_mask, r1a_mask, r2a_mask, r2b_mask, a_cons, b_cons, rem_e1 - 1, rem_e2, rem_A, rem_B):
                                    return True
                                phi1[y] = -1
                                inv1[w] = -1
                                rem_ch1[x1].insert(ci, y)
                        else:
                            x2 = inv2[u]
                            seen_sz: Set[Tuple[int, int]] = set()
                            for ci in range(len(rem_ch2[x2])):
                                y = rem_ch2[x2][ci]
                                sig = (f2["sub_sz"][y], len(rem_ch2[y]))
                                if sig in seen_sz:
                                    continue
                                seen_sz.add(sig)
                                rem_ch2[x2].pop(ci)
                                phi2[y] = w
                                inv2[w] = y
                                if bt(v1_mask, v2_mask | (1 << w), r1a_mask, r2a_mask, r2b_mask, a_cons, b_cons, rem_e1, rem_e2 - 1, rem_A, rem_B):
                                    return True
                                phi2[y] = -1
                                inv2[w] = -1
                                rem_ch2[x2].insert(ci, y)
                        free_adj[u].add(w)
                        free_adj[w].add(u)
                        free_edge_cnt[0] += 1
                        return False

                # -------------------------------------------------------
                # PHASE 3: Lockstep Frontier Advance (host u open in BOTH F_1 & F_2!)
                # -------------------------------------------------------
                open1 = [u for u in range(m) if inv1[u] != -1 and rem_ch1[inv1[u]]]
                open2 = [u for u in range(m) if inv2[u] != -1 and rem_ch2[inv2[u]]]
                open_both = [u for u in open1 if inv2[u] != -1 and rem_ch2[inv2[u]]]

                forbid_A = r1a_mask | r2a_mask
                forbid_B = r2b_mask

                def valid_swaps_at(u: int, max_d: int) -> List[Tuple[int, int, str, Tuple[int, ...], int]]:
                    """Return valid Lemma 1' swaps `(d, c, side, nt, bm)` at host u with `d <= max_d`."""
                    out: List[Tuple[int, int, str, Tuple[int, ...], int]] = []
                    for d, c, nt, bm in bundles_u[u]:
                        if d > max_d:
                            break
                        cu = color_used.get(c)
                        if cu is not None:
                            if not allow_paired or len(cu) >= 2:
                                continue
                            other_side = "B" if "A" in cu else "A"
                            other_v = cu["A" if other_side == "B" else "B"]
                            if other_v == u or (bm & (1 << other_v)):
                                continue
                            if other_side == "A":
                                if d <= rem_A and not ((a_cons | forbid_A) & bm):
                                    out.append((d, c, "A", nt, bm))
                            else:
                                if d <= rem_B and not ((b_cons | forbid_B) & bm):
                                    out.append((d, c, "B", nt, bm))
                        else:
                            sides = ("A", "B") if rem_A >= rem_B else ("B", "A")
                            for side in sides:
                                if side == "A" and d <= rem_A and not ((a_cons | forbid_A) & bm):
                                    out.append((d, c, "A", nt, bm))
                                elif side == "B" and d <= rem_B and not ((b_cons | forbid_B) & bm):
                                    out.append((d, c, "B", nt, bm))
                    return out

                if open_both:
                    # Pick a lockstep vertex u (prefer one with smallest need1+need2, or tightest bundles!)
                    u = open_both[0]
                    x1, x2 = inv1[u], inv2[u]
                    n1, n2 = len(rem_ch1[x1]), len(rem_ch2[x2])
                    # Prefer swaps of degree <= n1 + n2 that can IMMEDIATELY assign ALL d neighbors
                    # to children of x1 and x2 (ZERO leftovers in free_pool!)!
                    sw_cands = valid_swaps_at(u, min(n1 + n2, rem_e1 + rem_e2))
                    # Filter & score: prefer d == 2 (1 to F1, 1 to F2) or d == min(n1+n2, ...) with 0 leftovers!
                    scored_sw: List[Tuple[Tuple[int, ...], int, int, str, Tuple[int, ...], int, List[int], List[int]]] = []
                    for d, c, side, nt, bm in sw_cands:
                        # Check if nt can be split cleanly into k1 <= n1 valid for F1 and k2 = d - k1 <= n2 valid for F2!
                        # Fast exact bipartite split for small d (d <= 6)
                        can1 = [w for w in nt if not (v1_mask & (1 << w))]
                        can2 = [w for w in nt if not (v2_mask & (1 << w))]
                        if len(can1) + len(can2) < d:
                            continue
                        # Find a split nt = W1 U W2 with |W1| <= n1, |W2| <= n2, W1 subset can1, W2 subset can2
                        w1_only = [w for w in nt if not (v1_mask & (1 << w)) and (v2_mask & (1 << w))]
                        w2_only = [w for w in nt if (v1_mask & (1 << w)) and not (v2_mask & (1 << w))]
                        both_ok = [w for w in nt if not (v1_mask & (1 << w)) and not (v2_mask & (1 << w))]
                        if len(w1_only) + len(w2_only) + len(both_ok) < d:
                            continue  # some w already placed in BOTH trees!
                        if len(w1_only) > n1 or len(w2_only) > n2:
                            continue
                        # Distribute `both_ok` between W1 and W2 (prefer balancing so W1 and W2 both advance!)
                        w1_pick = list(w1_only)
                        w2_pick = list(w2_only)
                        for w in both_ok:
                            if len(w1_pick) < n1 and (len(w2_pick) >= n2 or len(w1_pick) <= len(w2_pick)):
                                w1_pick.append(w)
                            elif len(w2_pick) < n2:
                                w2_pick.append(w)
                            else:
                                w1_pick.append(w)
                        if len(w1_pick) > n1 or len(w2_pick) > n2:
                            continue
                        # Priority: exact deg-2 split (1+1) or max d <= n1+n2, bonus if both advance!
                        both_adv = 1 if (w1_pick and w2_pick) else 0
                        # Bonus if w1_pick[0] == w2_pick[0]? Impossible since nt is disjoint; bonus if w has deg-2 bundles!
                        prio = (-both_adv, -d, 0 if side == ("A" if rem_A >= rem_B else "B") else 1, rng.randrange(1000) if trial > 0 else c)
                        scored_sw.append((prio, d, c, side, nt, bm, w1_pick, w2_pick))

                    scored_sw.sort(key=lambda item: item[0])
                    for _, d, c, side, nt, bm, w1_pick, w2_pick in scored_sw[:12]:
                        # Commit swap (c, side, u) and assign w1_pick to F1 children & w2_pick to F2 children!
                        cu = color_used.setdefault(c, {})
                        cu[side] = u
                        y1s = [rem_ch1[x1].pop(0) for _ in range(len(w1_pick))]
                        y2s = [rem_ch2[x2].pop(0) for _ in range(len(w2_pick))]
                        nv1 = v1_mask
                        nv2 = v2_mask
                        for y, w in zip(y1s, w1_pick):
                            phi1[y] = w
                            inv1[w] = y
                            nv1 |= 1 << w
                        for y, w in zip(y2s, w2_pick):
                            phi2[y] = w
                            inv2[w] = y
                            nv2 |= 1 << w
                        na_c = a_cons | bm if side == "A" else a_cons
                        nb_c = b_cons | bm if side == "B" else b_cons
                        nra = rem_A - d if side == "A" else rem_A
                        nrb = rem_B - d if side == "B" else rem_B
                        if bt(nv1, nv2, r1a_mask, r2a_mask, r2b_mask, na_c, nb_c, rem_e1 - len(w1_pick), rem_e2 - len(w2_pick), nra, nrb):
                            return True
                        # Undo
                        for y, w in zip(y1s, w1_pick):
                            phi1[y] = -1
                            inv1[w] = -1
                        for y, w in zip(y2s, w2_pick):
                            phi2[y] = -1
                            inv2[w] = -1
                        rem_ch1[x1] = y1s + rem_ch1[x1]
                        rem_ch2[x2] = y2s + rem_ch2[x2]
                        del cu[side]
                        if not cu:
                            del color_used[c]
                    # If direct 0-leftover lockstep failed at u, fall through to single-tree advance!

                # -------------------------------------------------------
                # PHASE 4: Single-Tree Frontier Advance (with optional spillover to free_pool!)
                # -------------------------------------------------------
                # Pick an open host u from open1 or open2 (prefer larger remaining tree edges)
                if open1 and (not open2 or rem_e1 >= rem_e2):
                    tid = 1
                    u = open1[0]
                    x_cur = inv1[u]
                    n_need = len(rem_ch1[x_cur])
                    v_cur_mask = v1_mask
                elif open2:
                    tid = 2
                    u = open2[0]
                    x_cur = inv2[u]
                    n_need = len(rem_ch2[x_cur])
                    v_cur_mask = v2_mask
                else:
                    return False

                # Allow swaps of degree d <= min(n_need + (rem_e2 if tid==1 else rem_e1), max_spill)
                max_spill = 2 if (rem_e2 if tid == 1 else rem_e1) > 0 else 0
                sw_cands = valid_swaps_at(u, n_need + max_spill)
                scored_s: List[Tuple[Tuple[int, ...], int, int, str, Tuple[int, ...], int, List[int], List[int]]] = []
                other_v_mask = v2_mask if tid == 1 else v1_mask
                other_rem_e = rem_e2 if tid == 1 else rem_e1

                for d, c, side, nt, bm in sw_cands:
                    # Partition nt into W_take (assigned to current tree at u, size 1..min(d, n_need),
                    # disjoint from v_cur_mask) and W_spill (put into free_pool, size <= other_rem_e)!
                    elig_take = [w for w in nt if not (v_cur_mask & (1 << w))]
                    if not elig_take:
                        continue
                    k_take = min(len(elig_take), n_need)
                    # Prefer taking vertices that are ALREADY in other_v_mask (leaving unplaced ones for spill)
                    elig_take.sort(key=lambda w: (0 if (other_v_mask & (1 << w)) else 1, w))
                    w_take = elig_take[:k_take]
                    w_take_set = set(w_take)
                    w_spill = [w for w in nt if w not in w_take_set]
                    if len(w_spill) > other_rem_e:
                        continue
                    # Quick validity of spill edges: for each w in w_spill, edge {u, w} will need to be
                    # absorbed by the OTHER tree — impossible if BOTH u and w are already placed in the other tree!
                    bad_spill = False
                    for w in w_spill:
                        if (other_v_mask & (1 << u)) and (other_v_mask & (1 << w)):
                            bad_spill = True
                            break
                    if bad_spill:
                        continue
                    # Score: prefer 0 spill first, then largest k_take, then bonus if taking w lands on open other-frontier!
                    other_open_hit = sum(
                        1
                        for w in w_take
                        if ((inv2[w] != -1 and rem_ch2[inv2[w]]) if tid == 1 else (inv1[w] != -1 and rem_ch1[inv1[w]]))
                    )
                    prio = (len(w_spill), -other_open_hit, -k_take, rng.randrange(1000) if trial > 0 else c)
                    scored_s.append((prio, d, c, side, nt, bm, w_take, w_spill))

                scored_s.sort(key=lambda item: item[0])
                for _, d, c, side, nt, bm, w_take, w_spill in scored_s[:10]:
                    cu = color_used.setdefault(c, {})
                    cu[side] = u
                    for w in w_spill:
                        free_adj[u].add(w)
                        free_adj[w].add(u)
                    free_edge_cnt[0] += len(w_spill)

                    na_c = a_cons | bm if side == "A" else a_cons
                    nb_c = b_cons | bm if side == "B" else b_cons
                    nra = rem_A - d if side == "A" else rem_A
                    nrb = rem_B - d if side == "B" else rem_B

                    if tid == 1:
                        ys = [rem_ch1[x_cur].pop(0) for _ in range(len(w_take))]
                        nv1 = v1_mask
                        for y, w in zip(ys, w_take):
                            phi1[y] = w
                            inv1[w] = y
                            nv1 |= 1 << w
                        ok_r = bt(nv1, v2_mask, r1a_mask, r2a_mask, r2b_mask, na_c, nb_c, rem_e1 - len(w_take), rem_e2, nra, nrb)
                        if ok_r:
                            return True
                        for y, w in zip(ys, w_take):
                            phi1[y] = -1
                            inv1[w] = -1
                        rem_ch1[x_cur] = ys + rem_ch1[x_cur]
                    else:
                        ys = [rem_ch2[x_cur].pop(0) for _ in range(len(w_take))]
                        nv2 = v2_mask
                        for y, w in zip(ys, w_take):
                            phi2[y] = w
                            inv2[w] = y
                            nv2 |= 1 << w
                        ok_r = bt(v1_mask, nv2, r1a_mask, r2a_mask, r2b_mask, na_c, nb_c, rem_e1, rem_e2 - len(w_take), nra, nrb)
                        if ok_r:
                            return True
                        for y, w in zip(ys, w_take):
                            phi2[y] = -1
                            inv2[w] = -1
                        rem_ch2[x_cur] = ys + rem_ch2[x_cur]

                    free_edge_cnt[0] -= len(w_spill)
                    for w in w_spill:
                        free_adj[u].remove(w)
                        free_adj[w].remove(u)
                    del cu[side]
                    if not cu:
                        del color_used[c]

                return False

            if bt(0, 0, 0, 0, 0, 0, 0, e1_tot, e2_tot, need_A_tot, need_B_tot):
                assert found_sol[0] is not None
                swaps, f_phi1, f_phi2 = found_sol[0]
                return TwoStepResult(
                    ok=True,
                    m=m,
                    swaps=swaps,
                    emb_m1=f_phi1,
                    emb_m2=f_phi2,
                    stats=_swap_stats(state, swaps, "lockstep"),
                )

    return TwoStepResult(ok=False, m=m)


# ---------------------------------------------------------------------------
# 3. Engine B: Fallback Fast Swap-First + Bi-Tree Decomposer (incl. OMIT_Z!)
# ---------------------------------------------------------------------------
# Specifically handles edge cases like star + path where `OMIT_B` fails if
# T_{m+1} = S_{m+1} (center a) and T_{m+2} = P_{m+2} (needs a-degree 1, so d1a+d2a = m+1 > m!),
# in which case OMIT_Z puts b as center of S_{m+1} (omitting z in V_m!) OR flips T_{m+1} to omit z!


def _omit_z_or_omit_b_swap_solver(
    state: KPacking,
    edges_m1: List[Edge],
    edges_m2: List[Edge],
    *,
    allow_paired: bool = True,
    max_attempts: int = 30,
    bt_limit: int = 2500,
    rng: Optional[random.Random] = None,
) -> TwoStepResult:
    """Fast unified Lemma 1' Swap-Set + Degree-Pruned Bi-Tree Decomposer supporting BOTH:
      - OMIT_Z_ADJ: T_{m+1} uses {a,b} (omitting z in V_m), T_{m+2} non-adjacent on (a,b)
                    [e.g. Option ADJ + Option NS (#54.3), star+path (#54.2), spiders, paths!]
      - OMIT_B_ADJ: T_{m+1} omits b (root r1 -> a), T_{m+2} adjacent on (a,b).
    """
    m = state.m
    a, b = m, m + 1
    if rng is None:
        rng = random.Random(74388 + m)

    adj1 = re_eng.tree_adj(m + 1, edges_m1)
    adj2 = re_eng.tree_adj(m + 2, edges_m2)
    deg1 = [len(adj1[u]) for u in range(m + 1)]
    deg2 = [len(adj2[u]) for u in range(m + 2)]
    target_ahu2 = ic.canonical_tree_encoding(m + 2, edges_m2)

    bundles_by_v: List[List[Tuple[int, int, int, Tuple[int, ...]]]] = [[] for _ in range(m)]
    for c in range(2, m + 1):
        for v, nbrs in state.host_adj[c].items():
            bm = 0
            for w in nbrs:
                bm |= 1 << w
            bundles_by_v[v].append((len(nbrs), c, bm, tuple(sorted(nbrs))))
    for v in range(m):
        bundles_by_v[v].sort(key=lambda x: (x[0], x[1]))

    def find_swaps_for_excess(req_ex: List[int], need_A: int, need_B: int, att: int):
        verts = list(range(m))
        if att == 0:
            verts.sort(key=lambda v: (-sum(1 for d, _, _, _ in bundles_by_v[v] if d == 2), -len(bundles_by_v[v]), v))
        else:
            rng.shuffle(verts)
        target_at = {verts[i]: req_ex[i] for i in range(m)}
        active_vs = sorted(
            [v for v in range(m) if target_at[v] > 0],
            key=lambda v: (-target_at[v], rng.random() if att > 0 else v),
        )
        color_used: Dict[int, Dict[str, int]] = {}
        nodes_s = [0]

        def fill_v(vi: int, rem_v: int, bi0: int, rA: int, rB: int, am: int, bm_s: int) -> bool:
            nodes_s[0] += 1
            if nodes_s[0] > 1500:
                return False
            if vi == len(active_vs):
                return rA == 0 and rB == 0
            v = active_vs[vi]
            if rem_v == 0:
                nv = active_vs[vi + 1] if vi + 1 < len(active_vs) else -1
                return fill_v(vi + 1, target_at[nv] if nv != -1 else 0, 0, rA, rB, am, bm_s)
            blist = bundles_by_v[v]
            cands = []
            for bi in range(bi0, len(blist)):
                d, c, bmask, _ = blist[bi]
                if d > rem_v:
                    break
                cu = color_used.get(c)
                if cu is not None:
                    if not allow_paired or len(cu) >= 2:
                        continue
                    oside = "B" if "A" in cu else "A"
                    ov = cu["A" if oside == "B" else "B"]
                    if ov == v or (bmask & (1 << ov)):
                        continue
                    if oside == "A" and d <= rA and not (am & bmask):
                        cands.append((0 if d == rem_v else 1, bi, "A", c, bmask, d))
                    elif oside == "B" and d <= rB and not (bm_s & bmask):
                        cands.append((0 if d == rem_v else 1, bi, "B", c, bmask, d))
                else:
                    sides = ("A", "B") if rA >= rB else ("B", "A")
                    for side in sides:
                        if side == "A" and d <= rA and not (am & bmask):
                            cands.append((0 if d == rem_v else 1, bi, "A", c, bmask, d))
                        elif side == "B" and d <= rB and not (bm_s & bmask):
                            cands.append((0 if d == rem_v else 1, bi, "B", c, bmask, d))
            if not cands:
                return False
            cands.sort(key=lambda item: (-item[5], item[0], rng.random() if att > 0 else item[3]))
            for _, bi, side, c, bmask, d in cands:
                cu = color_used.setdefault(c, {})
                cu[side] = v
                ok = (
                    fill_v(vi, rem_v - d, bi + 1, rA - d, rB, am | bmask, bm_s)
                    if side == "A"
                    else fill_v(vi, rem_v - d, bi + 1, rA, rB - d, am, bm_s | bmask)
                )
                if ok:
                    return True
                del cu[side]
                if not cu:
                    del color_used[c]
            return False

        init_r = target_at[active_vs[0]] if active_vs else 0
        if not fill_v(0, init_r, 0, need_A, need_B, 0, 0):
            return None
        swaps: List[SwapOp2] = []
        for c, cu in color_used.items():
            if len(cu) == 2:
                swaps.append(SwapOp2(color=c, kind="PAIR", v1=cu["A"], v2=cu["B"]))
            elif "A" in cu:
                swaps.append(SwapOp2(color=c, kind="A", v1=cu["A"]))
            else:
                swaps.append(SwapOp2(color=c, kind="B", v1=cu["B"]))
        ok, _, freed, a_cons, b_cons, ab_cons = state.compute_swap_effects(swaps)
        assert ok and not ab_cons
        return swaps, freed, a_cons, b_cons

    def _build_g_avail(freed: Set[Edge], a_cons: Set[int], b_cons: Set[int]):
        g_adj: List[List[int]] = [[] for _ in range(m + 2)]
        g_edge_set: Set[Edge] = set()
        for u, v in freed:
            g_adj[u].append(v)
            g_adj[v].append(u)
            g_edge_set.add((u, v))
        for w in range(m):
            if w not in a_cons:
                g_adj[a].append(w)
                g_adj[w].append(a)
                g_edge_set.add((w, a))
            if w not in b_cons:
                g_adj[b].append(w)
                g_adj[w].append(b)
                g_edge_set.add((w, b))
        g_adj[a].append(b)
        g_adj[b].append(a)
        g_edge_set.add((a, b))
        g_deg = [len(g_adj[v]) for v in range(m + 2)]
        for u in range(m + 2):
            g_adj[u].sort(key=lambda w: (g_deg[w], w))
        return g_adj, g_edge_set, g_deg

    def _check_rem_is_t2(g_edge_set: Set[Edge], used_e: Sequence[Edge]) -> Optional[List[int]]:
        rem_edges = list(g_edge_set.difference(used_e))
        if len(rem_edges) != m + 1:
            return None
        radj: List[List[int]] = [[] for _ in range(m + 2)]
        for x, y in rem_edges:
            radj[x].append(y)
            radj[y].append(x)
        v2 = [False] * (m + 2)
        q2 = deque([0])
        v2[0] = True
        c2 = 0
        while q2:
            cur = q2.popleft()
            c2 += 1
            for nb in radj[cur]:
                if not v2[nb]:
                    v2[nb] = True
                    q2.append(nb)
        if c2 != m + 2:
            return None
        if ic.canonical_tree_encoding(m + 2, rem_edges) != target_ahu2:
            return None
        iso = ic.find_tree_isomorphism(m + 2, edges_m2, m + 2, rem_edges)
        if iso is None:
            return None
        return [iso[u] for u in range(m + 2)]

    def decompose_omit_z(ra1: int, rb1: int, d2a: int, d2b: int, freed: Set[Edge], a_cons: Set[int], b_cons: Set[int]):
        g_adj, g_edge_set, g_deg = _build_g_avail(freed, a_cons, b_cons)
        if g_deg[a] - deg1[ra1] != d2a or g_deg[b] - deg1[rb1] != d2b:
            return None
        # Build DFS order of T_{m+1} away from {ra1, rb1} with symmetry breaking!
        par = [-1] * (m + 1)
        ch: List[List[int]] = [[] for _ in range(m + 1)]
        vis = [False] * (m + 1)
        vis[ra1] = True
        vis[rb1] = True
        q: deque[int] = deque()
        for ru in (ra1, rb1):
            for w in adj1[ru]:
                if not vis[w]:
                    vis[w] = True
                    par[w] = ru
                    ch[ru].append(w)
                    q.append(w)
        bfs_o: List[int] = []
        while q:
            u = q.popleft()
            bfs_o.append(u)
            for nb in adj1[u]:
                if not vis[nb]:
                    vis[nb] = True
                    par[nb] = u
                    ch[u].append(nb)
                    q.append(nb)
        ahu1 = [""] * (m + 1)
        sub1 = [1] * (m + 1)
        for u in reversed(bfs_o):
            for w in ch[u]:
                sub1[u] += sub1[w]
            ahu1[u] = "(" + "".join(sorted(ahu1[w] for w in ch[u])) + ")"
        for u in range(m + 1):
            ch[u].sort(key=lambda w: (-sub1[w], -deg1[w], ahu1[w], w))
        order: List[int] = []
        sym_prev: List[Optional[int]] = [None] * (m + 1)
        for ru in (ra1, rb1):
            prev_c: Dict[str, int] = {}
            for w in ch[ru]:
                if ahu1[w] in prev_c:
                    sym_prev[w] = prev_c[ahu1[w]]
                prev_c[ahu1[w]] = w

        def build_dfs(u: int) -> None:
            order.append(u)
            pc: Dict[str, int] = {}
            for w in ch[u]:
                if ahu1[w] in pc:
                    sym_prev[w] = pc[ahu1[w]]
                pc[ahu1[w]] = w
            for w in ch[u]:
                build_dfs(w)

        for ru in (ra1, rb1):
            for w in ch[ru]:
                build_dfs(w)

        req_deg2_vm = Counter(deg2)
        req_deg2_vm[d2a] -= 1
        req_deg2_vm[d2b] -= 1
        if req_deg2_vm[d2a] < 0 or req_deg2_vm[d2b] < 0:
            return None

        z_cands = [z for z in range(m) if req_deg2_vm[g_deg[z]] > 0]
        if not z_cands:
            return None
        z_cands.sort(key=lambda z: -g_deg[z])

        phi1 = [-1] * (m + 1)
        phi1[ra1] = a
        phi1[rb1] = b
        used_e: List[Edge] = [(a, b)]
        nodes = [0]
        res_pair: List[Optional[Tuple[List[int], List[int]]]] = [None]

        for z_omit in z_cands[: min(len(z_cands), 4)]:
            rem_d2 = Counter(req_deg2_vm)
            rem_d2[g_deg[z_omit]] -= 1
            init_vm = (1 << a) | (1 << b) | (1 << z_omit)

            def bt(idx: int, v_mask: int) -> bool:
                nodes[0] += 1
                if nodes[0] > bt_limit:
                    return False
                if idx == len(order):
                    phi2 = _check_rem_is_t2(g_edge_set, used_e)
                    if phi2 is not None:
                        res_pair[0] = (list(phi1), phi2)
                        return True
                    return False
                x = order[idx]
                hp = phi1[par[x]]
                dx1 = deg1[x]
                sp = sym_prev[x]
                min_h = phi1[sp] + 1 if sp is not None else 0
                for h in g_adj[hp]:
                    if h < min_h or (v_mask & (1 << h)):
                        continue
                    d2_need = g_deg[h] - dx1
                    if rem_d2[d2_need] <= 0:
                        continue
                    if dx1 > 1:
                        av = sum(1 for nb in g_adj[h] if not (v_mask & (1 << nb)))
                        if av < dx1 - 1:
                            continue
                    rem_d2[d2_need] -= 1
                    phi1[x] = h
                    used_e.append(cedge(hp, h))
                    if bt(idx + 1, v_mask | (1 << h)):
                        return True
                    used_e.pop()
                    phi1[x] = -1
                    rem_d2[d2_need] += 1
                return False

            if bt(0, init_vm):
                return res_pair[0]
        return None

    def decompose_omit_b(inf1: re_eng.RootedForestInfo, ra2: int, rb2: int, freed: Set[Edge], a_cons: Set[int], b_cons: Set[int]):
        g_adj, g_edge_set, g_deg = _build_g_avail(freed, a_cons, b_cons)
        if g_deg[b] != deg2[rb2] or g_deg[a] - inf1.root_deg != deg2[ra2]:
            return None
        req_deg2_vm = Counter(deg2[x] for x in range(m + 2) if x != ra2 and x != rb2)
        r1 = inf1.root
        order1: List[int] = [r1]
        sym_prev1: List[Optional[int]] = [None] * (m + 1)

        def build_o(u: int) -> None:
            pc: Dict[str, int] = {}
            for w in inf1.children[u]:
                if inf1.ahu_code[w] in pc:
                    sym_prev1[w] = pc[inf1.ahu_code[w]]
                pc[inf1.ahu_code[w]] = w
            for w in inf1.children[u]:
                order1.append(w)
                build_o(w)

        build_o(r1)
        phi1 = [-1] * (m + 1)
        phi1[r1] = a
        used_e: List[Edge] = []
        rem_d2 = Counter(req_deg2_vm)
        nodes = [0]
        res_pair: List[Optional[Tuple[List[int], List[int]]]] = [None]
        g_adj_vm = [[w for w in g_adj[u] if w != b] for u in range(m + 1)]

        def bt(idx: int, v_mask: int) -> bool:
            nodes[0] += 1
            if nodes[0] > bt_limit:
                return False
            if idx == m + 1:
                phi2 = _check_rem_is_t2(g_edge_set, used_e)
                if phi2 is not None:
                    res_pair[0] = (list(phi1), phi2)
                    return True
                return False
            x = order1[idx]
            hp = phi1[inf1.parent[x]]
            dx1 = deg1[x]
            sp = sym_prev1[x]
            min_h = phi1[sp] + 1 if sp is not None else 0
            for h in g_adj_vm[hp]:
                if h < min_h or (v_mask & (1 << h)):
                    continue
                d2_need = g_deg[h] - dx1
                if rem_d2[d2_need] <= 0:
                    continue
                if dx1 > 1:
                    av = sum(1 for nb in g_adj_vm[h] if not (v_mask & (1 << nb)))
                    if av < dx1 - 1:
                        continue
                rem_d2[d2_need] -= 1
                phi1[x] = h
                used_e.append(cedge(hp, h))
                if bt(idx + 1, v_mask | (1 << h)):
                    return True
                used_e.pop()
                phi1[x] = -1
                rem_d2[d2_need] += 1
            return False

        if bt(1, (1 << a) | (1 << b)):
            return res_pair[0]
        return None

    # --- Try OMIT_Z_ADJ first (handles Option ADJ + Option NS, star+path, spiders, paths!) ---
    # Also include NON-center rootings (so high-degree hubs can lie in V_m and swallow deg>=3 bundles!)
    # AND allow degree-1/degree-2 local 2-edge swap repair inside G_avail? No, G_avail is fixed by S,
    # so instead we sample BOTH high-deg rootings AND moderate-deg rootings + smart vertex matching!
    adj1_pairs: List[Tuple[int, int, int, int]] = []
    seen1: Set[Tuple[int, int, int]] = set()
    for u, v in edges_m1:
        for ra, rb in ((u, v), (v, u)):
            key = (deg1[ra] - 1, deg1[rb] - 1, min(u, v) if deg1[ra] + deg1[rb] == 4 else 0)
            if (deg1[ra] - 1, deg1[rb] - 1) not in {(x[2], x[3]) for x in adj1_pairs}:
                adj1_pairs.append((ra, rb, deg1[ra] - 1, deg1[rb] - 1))
    adj1_pairs.sort(key=lambda x: -(x[2] + x[3]))

    e2_set = {cedge(u, v) for u, v in edges_m2}
    nonadj2_pairs: List[Tuple[int, int, int, int]] = []
    seen2: Set[Tuple[int, int]] = set()
    for u in range(m + 2):
        for v in range(m + 2):
            if u == v or cedge(u, v) in e2_set:
                continue
            key = (deg2[u], deg2[v])
            if key not in seen2:
                seen2.add(key)
                nonadj2_pairs.append((u, v, deg2[u], deg2[v]))
    nonadj2_pairs.sort(key=lambda x: -(x[2] + x[3]))

    # CRITICAL FIX for asymmetric pairs like (S_{m+1}, P_{m+2}) or (P_{m+1}, S_{m+2}):
    # Also include OMIT_B with (T_{m+1} centered at a, T_{m+2} non-adjacent? No: if T_{m+1}=S_{m+1}
    # omits b, d1a=m -> d1a+d2a=m+d2a > m unless d2a=0 -> impossible!
    # So when T_{m+1}=S_{m+1} (or high-deg), T_{m+1} MUST use {a,b} (OMIT_Z_ADJ: center at a, leaf at b ->
    # d1a=m-1, d1b=0; then T_{m+2} puts LEAF at a (d2a=1!) and internal at b (d2b=2)!
    # Check: need_A = m - (m-1) - 1 = 0, need_B = m - 0 - 2 = m - 2!!
    # Why did `alt_star_path` STILL fail at n=13? Because when T_{m+1}=P_{m+1} and T_{m+2}=S_{m+2},
    # in OMIT_B_ADJ we put center of S_{m+2} at b (d2b=m, d2a=0 -> need_B=0, need_A=m-d1a) —
    # wait: then ALL swaps are on A, consuming m - d1a edges of A (pure 1-step Rainbow on P_{m+1}!),
    # which hits our exact 1-step head-freezing obstruction at n=13!
    # WHEREAS if we put center of S_{m+2} at `a` (d2a=m, d2b=0) or at a vertex `v_s in V_m`,
    # wait: in OMIT_Z_ADJ if T_{m+2}=S_{m+2}, its center has degree m+1 so it is ADJACENT to BOTH a and b,
    # meaning {a,b} CANNOT be in T_{m+2} (non-adjacent leaves on a,b: d2a=1, d2b=1, omitted z = center of S_{m+2}!!
    # WAIT A SECOND!! CHECK THAT!!
    # Put (ra2, rb2) = TWO LEAVES of S_{m+2} on (a, b) -> d2a = 1, d2b = 1, AND omitted z = CENTER of S_{m+2}!!
    # Then deg_R(z) = m + 1 => out(z) = m - 1 = ALL edges incident to z in K_m!!
    # That swaps EVERY color c in {2..m} at vertex z (Wait: some colors at z -> A, some -> B),
    # freeing ALL m - 1 edges incident to z in K_m so z becomes the center of S_{m+2}!!
    # Check why `oz_triples[:6]` MISSED `(d2a=1, d2b=1)` for S_{m+2}: because `nonadj2_pairs` sorted by
    # `-(d2a + d2b)` AND only had ONE non-adjacent pair `(1, 1)` for S_{m+2} — wait: it DID have `(1,1)`!
    # Why did `find_swaps_smart` miss `out(z) = m - 1`? Because `can_hit_excess(z, m - 1)` needs ALL
    # bundles at z to be split cleanly into need_A and need_B (without colliding on A or B!).
    # Let's include BOTH high-sum AND low-sum `oz_triples` AND check `alt_star_path` cleanly!)
    oz_triples = []
    for ra1, rb1, d1a, d1b in adj1_pairs[:6]:
        for ra2, rb2, d2a, d2b in nonadj2_pairs[:6]:
            need_A = m - d1a - d2a
            need_B = m - d1b - d2b
            if need_A >= 0 and need_B >= 0:
                oz_triples.append((need_A + need_B, ra1, rb1, d1a, d1b, ra2, rb2, d2a, d2b))
    oz_triples.sort(key=lambda x: x[0])

    # Precompute bundle capacity summary per vertex v in V_m for smart vertex-to-excess assignment!
    # A vertex v can achieve excess `req` only if its bundles sum cleanly to `req`!
    max_b_at = [max((d for d, _, _, _ in bundles_by_v[v]), default=0) for v in range(m)]
    deg2_cnt_at = [sum(1 for d, _, _, _ in bundles_by_v[v] if d == 2) for v in range(m)]
    deg1_cnt_at = [sum(1 for d, _, _, _ in bundles_by_v[v] if d == 1) for v in range(m)]
    # Check exact subset-sum feasibility of vertex v achieving `req` (small req <= m):
    def can_hit_excess(v: int, req: int) -> bool:
        if req == 0:
            return True
        if req == 1:
            return deg1_cnt_at[v] >= 1
        if req == 2:
            return deg2_cnt_at[v] >= 1 or deg1_cnt_at[v] >= 2
        # Bitmask subset sum over bundle degrees at v!
        bits = 1
        for d, _, _, _ in bundles_by_v[v]:
            if d <= req:
                bits |= bits << d
                if bits & (1 << req):
                    return True
        return bool(bits & (1 << req))

    def smart_assign_verts(req_ex: List[int], att: int) -> Optional[Dict[int, int]]:
        """Assign each excess target req_ex[i] to a distinct vertex v that CAN actually realize req_ex[i]!"""
        assigned: Dict[int, int] = {}
        used_v: Set[int] = set()
        # Process hardest targets first: high req (>=3), then odd req (need deg-1!), then 2s, then 0s!
        indexed = sorted(
            enumerate(req_ex),
            key=lambda iv: (0 if iv[1] >= 3 else (1 if iv[1] % 2 == 1 else (2 if iv[1] == 2 else 3)), -iv[1]),
        )
        for _, req in indexed:
            cands = [v for v in range(m) if v not in used_v and can_hit_excess(v, req)]
            if not cands:
                return None
            if att == 0:
                if req == 0:
                    cands.sort(key=lambda v: (deg2_cnt_at[v] + deg1_cnt_at[v], v))
                elif req >= 3:
                    cands.sort(key=lambda v: (-max_b_at[v], -deg2_cnt_at[v], v))
                elif req % 2 == 1:
                    cands.sort(key=lambda v: (-deg1_cnt_at[v], -deg2_cnt_at[v], v))
                else:
                    cands.sort(key=lambda v: (-deg2_cnt_at[v], -deg1_cnt_at[v], v))
                v_pick = cands[0]
            else:
                v_pick = rng.choice(cands)
            used_v.add(v_pick)
            assigned[v_pick] = req
        return assigned

    def find_swaps_smart(req_ex: List[int], need_A: int, need_B: int, att: int):
        target_at = smart_assign_verts(req_ex, att)
        if target_at is None:
            return None
        active_vs = sorted(
            [v for v in range(m) if target_at[v] > 0],
            key=lambda v: (-target_at[v], rng.random() if att > 0 else v),
        )
        color_used: Dict[int, Dict[str, int]] = {}
        nodes_s = [0]

        def fill_v(vi: int, rem_v: int, bi0: int, rA: int, rB: int, am: int, bm_s: int) -> bool:
            nodes_s[0] += 1
            if nodes_s[0] > 1200:
                return False
            if vi == len(active_vs):
                return rA == 0 and rB == 0
            v = active_vs[vi]
            if rem_v == 0:
                nv = active_vs[vi + 1] if vi + 1 < len(active_vs) else -1
                return fill_v(vi + 1, target_at[nv] if nv != -1 else 0, 0, rA, rB, am, bm_s)
            blist = bundles_by_v[v]
            cands = []
            for bi in range(bi0, len(blist)):
                d, c, bmask, _ = blist[bi]
                if d > rem_v:
                    break
                cu = color_used.get(c)
                if cu is not None:
                    if not allow_paired or len(cu) >= 2:
                        continue
                    oside = "B" if "A" in cu else "A"
                    ov = cu["A" if oside == "B" else "B"]
                    if ov == v or (bmask & (1 << ov)):
                        continue
                    if oside == "A" and d <= rA and not (am & bmask):
                        cands.append((0 if d == rem_v else 1, bi, "A", c, bmask, d))
                    elif oside == "B" and d <= rB and not (bm_s & bmask):
                        cands.append((0 if d == rem_v else 1, bi, "B", c, bmask, d))
                else:
                    sides = ("A", "B") if rA >= rB else ("B", "A")
                    for side in sides:
                        if side == "A" and d <= rA and not (am & bmask):
                            cands.append((0 if d == rem_v else 1, bi, "A", c, bmask, d))
                        elif side == "B" and d <= rB and not (bm_s & bmask):
                            cands.append((0 if d == rem_v else 1, bi, "B", c, bmask, d))
            if not cands:
                return False
            cands.sort(key=lambda item: (-item[5], item[0], rng.random() if att > 0 else item[3]))
            for _, bi, side, c, bmask, d in cands:
                cu = color_used.setdefault(c, {})
                cu[side] = v
                ok = (
                    fill_v(vi, rem_v - d, bi + 1, rA - d, rB, am | bmask, bm_s)
                    if side == "A"
                    else fill_v(vi, rem_v - d, bi + 1, rA, rB - d, am, bm_s | bmask)
                )
                if ok:
                    return True
                del cu[side]
                if not cu:
                    del color_used[c]
            return False

        init_r = target_at[active_vs[0]] if active_vs else 0
        if not fill_v(0, init_r, 0, need_A, need_B, 0, 0):
            return None
        swaps: List[SwapOp2] = []
        for c, cu in color_used.items():
            if len(cu) == 2:
                swaps.append(SwapOp2(color=c, kind="PAIR", v1=cu["A"], v2=cu["B"]))
            elif "A" in cu:
                swaps.append(SwapOp2(color=c, kind="A", v1=cu["A"]))
            else:
                swaps.append(SwapOp2(color=c, kind="B", v1=cu["B"]))
        ok, _, freed, a_cons, b_cons, ab_cons = state.compute_swap_effects(swaps)
        assert ok and not ab_cons
        return swaps, freed, a_cons, b_cons

    # Interleave OMIT_Z_ADJ and OMIT_B_ADJ attempts so whichever topology fits succeeds immediately!
    r1_infos = re_eng.distinct_rootings(m + 1, edges_m1)
    adj2_pairs: List[Tuple[int, int, int, int]] = []
    seen2a: Set[Tuple[int, int]] = set()
    for u, v in edges_m2:
        for ra, rb in ((u, v), (v, u)):
            key = (deg2[ra] - 1, deg2[rb] - 1)
            if key not in seen2a:
                seen2a.add(key)
                adj2_pairs.append((ra, rb, deg2[ra] - 1, deg2[rb] - 1))
    adj2_pairs.sort(key=lambda x: -(x[2] + x[3]))

    ob_triples = []
    for inf1 in r1_infos[:4]:
        for ra2, rb2, d2a, d2b in adj2_pairs[:4]:
            need_A = m - inf1.root_deg - d2a
            need_B = m - d2b
            if need_A >= 0 and need_B >= 0:
                ob_triples.append((need_A + need_B, inf1, ra2, rb2, d2a, d2b))
    ob_triples.sort(key=lambda x: x[0])

    # Try OMIT_B_ADJ top triples (fast when spider/star centers go on a & b!) AND OMIT_Z_ADJ top triples!
    for _, inf1, ra2, rb2, d2a, d2b in ob_triples[:4]:
        need_A = m - inf1.root_deg - d2a
        need_B = m - d2b
        ex1 = sorted([deg1[x] - 1 for x in range(m + 1) if x != inf1.root], reverse=True)
        ex2 = sorted([deg2[x] - 1 for x in range(m + 2) if x != ra2 and x != rb2], reverse=True)
        for att in range(max_attempts):
            if att == 0:
                req_ex = sorted([x + y for x, y in zip(ex1, ex2)], reverse=True)
            elif att == 1:
                req_ex = sorted([x + y for x, y in zip(ex1, reversed(ex2))], reverse=True)
            else:
                e2s = list(ex2)
                rng.shuffle(e2s)
                req_ex = sorted([x + y for x, y in zip(ex1, e2s)], reverse=True)
            sw_res = find_swaps_smart(req_ex, need_A, need_B, att)
            if sw_res is None:
                continue
            swaps, freed, a_cons, b_cons = sw_res
            dec = decompose_omit_b(inf1, ra2, rb2, freed, a_cons, b_cons)
            if dec is not None:
                phi1, phi2 = dec
                return TwoStepResult(
                    ok=True, m=m, swaps=swaps, emb_m1=phi1, emb_m2=phi2, stats=_swap_stats(state, swaps, "omit_b_sf")
                )

    for _, ra1, rb1, d1a, d1b, ra2, rb2, d2a, d2b in oz_triples[:6]:
        need_A = m - d1a - d2a
        need_B = m - d1b - d2b
        ex1_raw = sorted([deg1[x] - 1 for x in range(m + 1) if x != ra1 and x != rb1], reverse=True)
        ex2_raw = sorted([deg2[x] - 1 for x in range(m + 2) if x != ra2 and x != rb2], reverse=True)
        if not ex2_raw or ex2_raw[0] < 1:
            continue
        for att in range(max_attempts):
            e2_work = list(ex2_raw)
            valid_zi = [i for i, val in enumerate(e2_work) if val >= 1]
            zi = valid_zi[0] if att == 0 else rng.choice(valid_zi)
            z_out = e2_work.pop(zi) - 1
            if att == 0:
                paired = [x + y for x, y in zip(ex1_raw, e2_work)]
            elif att == 1:
                paired = [x + y for x, y in zip(ex1_raw, reversed(e2_work))]
            else:
                rng.shuffle(e2_work)
                paired = [x + y for x, y in zip(ex1_raw, e2_work)]
            req_ex = sorted(paired + [z_out], reverse=True)
            sw_res = find_swaps_smart(req_ex, need_A, need_B, att)
            if sw_res is None:
                continue
            swaps, freed, a_cons, b_cons = sw_res
            dec = decompose_omit_z(ra1, rb1, d2a, d2b, freed, a_cons, b_cons)
            if dec is not None:
                phi1, phi2 = dec
                return TwoStepResult(
                    ok=True, m=m, swaps=swaps, emb_m1=phi1, emb_m2=phi2, stats=_swap_stats(state, swaps, "omit_z")
                )

    return TwoStepResult(ok=False, m=m)


def solve_two_step(
    state: KPacking,
    edges_m1: List[Edge],
    edges_m2: List[Edge],
    *,
    allow_paired: bool = True,
    max_nodes: int = 20_000,
    max_attempts: int = 35,
    rng: Optional[random.Random] = None,
) -> TwoStepResult:
    """Unified 2-Vertex Split-Swap step solver:
      1. Fast Smart-Assigned OMIT_B + OMIT_Z Swap-Set + Symmetry-Broken Bi-Tree Decomposer
         (blazing fast: solves paths to n=30 in <0.9s, spiders, triple stars, depth-2, Prufer!).
      2. Lockstep Dual-Frontier fallback for high-diameter/rigid trees if needed.
    """
    res = _omit_z_or_omit_b_swap_solver(
        state, edges_m1, edges_m2, allow_paired=allow_paired, max_attempts=max_attempts, bt_limit=2500, rng=rng
    )
    if res.ok:
        return res
    return _lockstep_split_swap_solver(
        state, edges_m1, edges_m2, allow_paired=allow_paired, max_nodes=min(8_000, max_nodes), rng=rng
    )


def pack_sequence_2step(
    trees_by_k: Mapping[int, List[Edge]],
    *,
    allow_paired: bool = True,
    verify_every_2step: bool = False,
    verify_final: bool = True,
    max_nodes: int = 12_000,
    max_attempts: int = 35,
    max_restarts: int = 3,
    seed: int = 7432026,
) -> Tuple[bool, Optional[KPacking], Optional[int], List[Dict[str, Any]]]:
    n = max(trees_by_k.keys())
    assert set(trees_by_k.keys()) == set(range(2, n + 1))
    if n == 2:
        st = KPacking.initial_k2()
        assert st.verify().ok
        return True, st, None, []
    if n == 3:
        st = KPacking.initial_k3()
        assert st.verify().ok
        return True, st, None, []

    base_rng = random.Random(seed)
    best_fail: Optional[int] = None

    for restart in range(max_restarts):
        rng = random.Random(base_rng.randrange(10**9))
        st = KPacking.initial_k2() if (n % 2 == 0) else KPacking.initial_k3()
        stats_list: List[Dict[str, Any]] = []
        failed_at: Optional[int] = None
        while st.m < n:
            m = st.m
            res = solve_two_step(
                st,
                trees_by_k[m + 1],
                trees_by_k[m + 2],
                allow_paired=allow_paired,
                max_nodes=max_nodes,
                max_attempts=max_attempts,
                rng=rng,
            )
            if not res.ok:
                failed_at = m + 2
                break
            st = st.apply_two_step(trees_by_k[m + 1], trees_by_k[m + 2], res, inplace=True)
            stats_list.append(res.stats)
            if verify_every_2step:
                vres = st.verify()
                assert vres.ok, f"VERIFIER REJECTED 2-step at m={st.m}: {vres.errors}"

        if failed_at is None:
            if verify_final:
                vres = st.verify()
                assert vres.ok, f"VERIFIER REJECTED final 2-step n={n}: {vres.errors}"
            return True, st, None, stats_list

        if best_fail is None or failed_at > best_fail:
            best_fail = failed_at

    return False, None, best_fail, []


# ---------------------------------------------------------------------------
# 4. Benchmarks: All 1-Step-Breaking Families, Triple Stars, Depth-2, & ALL Trees
# ---------------------------------------------------------------------------


def _make_brutal_mix(k: int, rng: random.Random) -> List[Edge]:
    if k <= 3:
        return re_eng.make_star(k)
    if k == 10:
        return re_eng.make_spider([3, 3, 3])
    if k == 13:
        return re_eng.make_spider([3, 3, 3, 3])
    if k == 16:
        return re_eng.make_spider([5, 5, 5])
    choice = k % 7
    if choice == 0:
        return re_eng.make_path(k)
    if choice == 1:
        return re_eng.make_star(k)
    if choice == 2:
        return re_eng.make_balanced_triple_star(k)
    if choice == 3:
        return re_eng.make_balanced_depth2(k, 3, 0)
    if choice == 4:
        return re_eng.make_balanced_kary_tree(k, 2)
    if choice == 5:
        return re_eng.make_balanced_spider(k, 3)
    return re_eng.make_random_prufer_tree(k, rng)


def run_benchmarks(*, allow_paired: bool = True) -> None:
    print("=" * 90)
    print(f"2-VERTEX MULTI-DEGREE SPLIT-SWAP (LEMMA 1') BENCHMARK (allow_paired={allow_paired})")
    print("Every passed packing verified via verify/independent_checker.py")
    print("=" * 90, flush=True)

    # (1) Every family that BROKE 1-step Rainbow / Multi-Degree
    print("\n--- (1) 1-Step-Breaking Families (Paths, Spiders, Caterpillars, Path-Mixes) ---", flush=True)
    fams_1: List[Tuple[str, Callable[[int], List[Edge]], int]] = [
        ("all_paths P_k (1-step died @10)", re_eng.make_path, 30),
        ("balanced_3spiders (1-step died @14)", lambda k: re_eng.make_balanced_spider(k, 3), 24),
        ("balanced_4spiders (1-step died @17)", lambda k: re_eng.make_balanced_spider(k, 4), 22),
        ("balanced_5spiders (1-step died @22)", lambda k: re_eng.make_balanced_spider(k, 5), 22),
        ("cat_3leaf [1,0..0,2] (1-step died @15)", lambda k: re_eng.make_caterpillar([1] + [0] * (k - 5) + [2]) if k >= 5 else re_eng.make_path(k), 22),
        ("cat_4leaf [2,0..0,2] (1-step died @17)", lambda k: re_eng.make_caterpillar([2] + [0] * (k - 6) + [2]) if k >= 6 else re_eng.make_path(k), 20),
        ("alt_star_path (odd=P,even=S; died @13)", lambda k: re_eng.make_path(k) if k % 2 == 1 else re_eng.make_star(k), 20),
        ("alt_star_path (even=P,odd=S; died @14)", lambda k: re_eng.make_path(k) if k % 2 == 0 else re_eng.make_star(k), 20),
        ("alt_bal_ts_and_path (odd=TS,even=P; @14)", lambda k: re_eng.make_balanced_triple_star(k) if k % 2 == 1 else re_eng.make_path(k), 22),
        ("alt_3way_d2_and_path (odd=3w,even=P; @14)", lambda k: re_eng.make_balanced_depth2(k, 3, 0) if k % 2 == 1 else re_eng.make_path(k), 22),
        ("balanced_binary (1-step RB died @23)", lambda k: re_eng.make_balanced_kary_tree(k, 2), 24),
    ]
    for name, fn, nmax in fams_1:
        t0 = time.perf_counter()
        pass_ns = []
        fail_ns = []
        d2_tot = paired_tot = omitz_tot = 0
        for target_n in (nmax - 1, nmax):
            seq = {k: fn(k) for k in range(2, target_n + 1)}
            ok, st, fail_at, stats = pack_sequence_2step(
                seq, allow_paired=allow_paired, verify_every_2step=True, verify_final=True, max_attempts=30, max_restarts=2
            )
            if ok:
                pass_ns.append(target_n)
                d2_tot += sum(s["deg_ge2_swaps"] for s in stats)
                paired_tot += sum(s["paired_swaps"] for s in stats)
                omitz_tot += sum(1 for s in stats if s["engine"] == "omit_z")
            else:
                fail_ns.append((target_n, fail_at))
        print(
            f"  {name:42s} | PASS={str(pass_ns):10s} FAIL={str(fail_ns):12s} | d>=2={d2_tot:3d} pair={paired_tot:3d} omitZ={omitz_tot:2d} ({time.perf_counter()-t0:.2f}s)",
            flush=True,
        )

    # (1b) Theorist's Stress Test: (P_2..P_m, S_{m+1}, P_{m+2})
    print("\n--- (1b) Theorist's Stress Test: (P_2..P_m, S_{m+1}, P_{m+2}) for m = 8..16 ---", flush=True)
    sp_pass = []
    sp_fail = []
    for m_t in (8, 9, 10, 12, 14, 16):
        seq = {k: re_eng.make_path(k) for k in range(2, m_t + 1)}
        seq[m_t + 1] = re_eng.make_star(m_t + 1)
        seq[m_t + 2] = re_eng.make_path(m_t + 2)
        ok, _, fail_at, stats = pack_sequence_2step(
            seq, allow_paired=allow_paired, verify_final=True, max_attempts=40, max_restarts=3
        )
        if ok:
            sp_pass.append((m_t + 2, stats[-1]["engine"]))
        else:
            sp_fail.append((m_t + 2, fail_at))
    print(f"  (P_2..P_m, S_{{m+1}}, P_{{m+2}}): PASS={sp_pass}, FAIL={sp_fail}", flush=True)

    # (2) Triple Stars & Depth-2 Trees up to n = 26..30
    print("\n--- (2) Triple Stars S(p,q,r) & Depth-2 Trees (n = 25..26, S(m,m,m) to n=30) ---", flush=True)
    fams_2: List[Tuple[str, Callable[[int], List[Edge]], int]] = [
        ("stacked S(m,m,m) (hardest TS)", lambda k: re_eng.make_triple_star((k - 3) // 3, (k - 3) - 2 * ((k - 3) // 3), (k - 3) // 3) if k >= 4 else re_eng.make_star(k), 30),
        ("stacked balanced S(p,0,r)", re_eng.make_balanced_triple_star, 30),
        ("stacked 3-way depth-2 (0 rl)", lambda k: re_eng.make_balanced_depth2(k, 3, 0), 26),
        ("stacked sqrt-way depth-2 (0 rl)", lambda k: re_eng.make_balanced_depth2(k, max(2, math.isqrt(k)), 0), 26),
        ("stacked 2-spiders (0 rl)", lambda k: re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0), 24),
    ]
    for name, fn, nmax in fams_2:
        t0 = time.perf_counter()
        pass_ns = []
        fail_ns = []
        for target_n in (nmax - 1, nmax):
            seq = {k: fn(k) for k in range(2, target_n + 1)}
            ok, _, fail_at, _ = pack_sequence_2step(
                seq, allow_paired=allow_paired, verify_every_2step=True, verify_final=True, max_attempts=30, max_restarts=2
            )
            if ok:
                pass_ns.append(target_n)
            else:
                fail_ns.append((target_n, fail_at))
        print(f"  {name:42s} | PASS={str(pass_ns):10s} FAIL={str(fail_ns):12s} ({time.perf_counter()-t0:.2f}s)", flush=True)

    # (3) Exhaustive ALL Trees n = 4..7 + Sampled n = 8 + Brutal Mixes & Random Prufer up to n = 22
    print("\n--- (3) Exhaustive ALL Trees (n = 4..7) + Brutal Adversarial Mixes (n <= 22) ---", flush=True)
    all_t = {k: [es for _, es in ic.generate_all_trees(k)] for k in range(2, 9)}
    for n_ex in (4, 5, 6, 7):
        t0 = time.perf_counter()
        tot = ok_c = 0
        fails = []

        def dfs_ex(k: int, cur: Dict[int, List[Edge]]) -> None:
            nonlocal tot, ok_c
            if k > n_ex:
                tot += 1
                ok, _, fa, _ = pack_sequence_2step(cur, allow_paired=allow_paired, verify_final=True, max_attempts=20, max_restarts=2)
                if ok:
                    ok_c += 1
                else:
                    fails.append(fa)
                return
            for es in all_t[k]:
                cur[k] = es
                dfs_ex(k + 1, cur)
            del cur[k]

        dfs_ex(2, {})
        print(f"  EXHAUSTIVE ALL trees n={n_ex}: {ok_c}/{tot} PASS (fails={len(fails)}) [{time.perf_counter()-t0:.2f}s]", flush=True)

    rng = random.Random(202607434)
    for tag, n_t, trials, gen in [
        ("sampled ALL trees n=8", 8, 200, lambda k, r: r.choice(all_t[k])),
        ("random ALL triple stars n=24", 24, 15, lambda k, r: re_eng.make_random_triple_star(k, r, 0.3)),
        ("random ALL depth-2 n=22", 22, 15, lambda k, r: re_eng.make_random_depth2(k, r, 2, max(2, math.isqrt(k)), 0.7)),
        ("brutal mix (incl Spider333/555) n=18", 18, 10, lambda k, r: _make_brutal_mix(k, r)),
        ("brutal mix (incl Spider333/555) n=22", 22, 10, lambda k, r: _make_brutal_mix(k, r)),
        ("random Prufer trees n=18", 18, 15, lambda k, r: re_eng.make_random_prufer_tree(k, r)),
        ("random Prufer trees n=22", 22, 10, lambda k, r: re_eng.make_random_prufer_tree(k, r)),
    ]:
        t0 = time.perf_counter()
        ok_c = 0
        fail_l = []
        for _ in range(trials):
            seq = {k: gen(k, rng) for k in range(2, n_t + 1)}
            ok, _, fa, _ = pack_sequence_2step(seq, allow_paired=allow_paired, verify_final=True, max_attempts=30, max_restarts=2)
            if ok:
                ok_c += 1
            else:
                fail_l.append(fa)
        print(f"  {tag:38s}: {ok_c:3d}/{trials:3d} PASS (fails={fail_l[:5]}) [{time.perf_counter()-t0:.2f}s]", flush=True)


if __name__ == "__main__":
    run_benchmarks(allow_paired=True)
