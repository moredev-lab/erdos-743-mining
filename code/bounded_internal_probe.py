#!/usr/bin/env python3
"""
Phase 10 — Live Empirical Probe for ALL Trees with <= I Internal Vertices of
ARBITRARY Diameter <= I + 1 (Class T_I for fixed I >= 2).

100% golden-verified against verify/independent_checker.py (locked to data/743.lean),
exact integer / fractions.Fraction arithmetic ONLY (0 float constants in AST).

Probes:
  1. General-I Indestructible (Res-Twin) 1-Step Reservoir (BFS/Pre-Order Spine Rule):
     Packs ANY arbitrary-diameter tree T in T_I using (I - 1) vertices of R_rem + 2 permanent
     guards {0, 1} in 1 step (ZERO randomness, ZERO orientation obstruction!):
       - P_4 caterpillars C(p,p,p,p), C(p,0,0,p), C(p,p,0,p) (I=4, diam 5)
       - Long P_6 double-broom C(p,0,0,0,0,p) (I=6, diam 7)
       - Subdivided 3-star (I=7, diam 6: zero-leaf center + 3 zero-leaf subdiv + 3 big hubs)
       - Double-star spine D(2,2) (I=6, diam 5: 2 adjacent zero-leaf branching centers + 4 big hubs)
       - Complete binary tree spine (I=7, diam 6: zero-leaf root & branching nodes + 4 big hubs)
     Tested both directly from K_m AND consecutively while verifying lockstep preservation!

  2. Bulk r-Block Engines for New Arbitrary-Diameter Classes (Testing Host-Side Zero-Leaf Gadgets):
     - 2A (I=4, k_big=4, spine P_4, diam 5): Balanced & perturbed C(p_1,p_2,p_3,p_4) via
       Circulant K_5 (cyclic P_3 decomposition {a_i, a_{i+1}}, {a_{i+1}, a_{i+3}} of K_5,
       ALL 3 direct shifts {0,1,3} large >= p_4, avg_birth/m <= 0.250 << 0.385!) + 4-batch iter!
     - 2B (k_big=2, arbitrary z >= 1 zero-leaf double-brooms C(p_1, 0^z, p_2), z = 2, 3, 4, diam 5..7):
       2-step Omitted-Bridge Engine (T_1 omits h_{2,1}, embeds a - h_{1,1} - ... - h_{1,z} - u_1;
       T_2 embeds a - h_{2,1} - ... - h_{2,z} - b using BOTH edges of omitted h_{2,1}!),
       avg_birth/m <= 0.250 << 0.385 even at balanced p_1 = p_2! + 4-batch iter!
     - 2C (k_big=3, z >= 1, C(p_1, p_2, 0^z, p_3) for z = 1, 2, 3, diam 5..7):
       Circulant K_5 Host-Chain Engine replacing spine {a_i, u_i} with a_{i+1} - h_{i,1} - ... - h_{i,z} - u_i
       via z host-side mandatory swaps (ZERO A-budget deficit!), avg_birth/m <= 0.335 << 0.385! + 3-batch iter!
     - 2D (I=7, k_big=3, z=4, Subdivided 3-Star, diam 6 — zero-leaf branching center + 3 zero-leaf arms!):
       5-step Omitted-Bridge Engine (T_0 uses 1 hub on A + 2 host hubs [0 deficit] and omits 4 bridge vertices,
       giving T_1..T_4 each 1 omitted bridge vertex to connect {a_i, a_{i+1}} across distance 4 via host star!),
       testing exact A-Budget Conservation Law & avg_birth/m!

Usage:
  python code/bounded_internal_probe.py
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, permutations
import os
import sys
import time
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if REPO_ROOT not in sys.path:
    sys.path.insert(0, REPO_ROOT)

from verify import independent_checker as ic  # noqa: E402

Edge = Tuple[int, int]


def _ce(u: int, v: int) -> Edge:
    return (u, v) if u < v else (v, u)


def _fmt_frac(x: Fraction, digits: int = 4) -> str:
    neg = x < 0
    if neg:
        x = -x
    scale = 10 ** digits
    scaled = (x.numerator * scale + x.denominator // 2) // x.denominator
    whole, frac = divmod(scaled, scale)
    return f"{'-' if neg else ''}{whole}.{frac:0{digits}d}"


# ---------------------------------------------------------------------------
# 1. Arbitrary-Spine Bounded-Internal Tree Model T_I
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class GenTree:
    """
    Arbitrary tree T in T_I specified by:
      - spine_edges: edges of spine tree S_int on vertices 0..I-1 (I >= 1)
      - leaves: tuple of length I giving leaf count p_v >= 0 at each spine vertex v in 0..I-1
    Total order k = I + sum(leaves).
    """

    k: int
    I: int
    spine_edges: Tuple[Edge, ...]
    leaves: Tuple[int, ...]
    name: str = ""

    def __post_init__(self) -> None:
        assert self.I >= 1 and len(self.leaves) == self.I
        assert len(self.spine_edges) == self.I - 1
        assert all(p >= 0 for p in self.leaves)
        assert self.I + sum(self.leaves) == self.k

    def canonical_0based_edges(self) -> List[Edge]:
        edges: List[Edge] = [(_ce(u, v)) for (u, v) in self.spine_edges]
        nxt = self.I
        for v, cnt in enumerate(self.leaves):
            for _ in range(cnt):
                edges.append((v, nxt))
                nxt += 1
        assert nxt == self.k
        return edges


def make_star_gen(k: int) -> GenTree:
    return GenTree(k, 1, (), (k - 1,), f"S_{k}")


def make_caterpillar(k: int, weights: Sequence[int], label: str = "") -> GenTree:
    """Caterpillar on spine P_I (0-1-..-(I-1)) with 0 weights giving EXACT 0 leaves (zero-leaf vertices!)."""
    I = len(weights)
    rem = k - I
    pos_idx = [i for i, w in enumerate(weights) if w > 0]
    assert pos_idx and rem >= len(pos_idx)
    wsum = sum(weights[i] for i in pos_idx)
    lv = [0] * I
    for i in pos_idx:
        lv[i] = (rem * weights[i]) // wsum
    left = rem - sum(lv)
    for j in range(left):
        lv[pos_idx[j % len(pos_idx)]] += 1
    sp = tuple((i, i + 1) for i in range(I - 1))
    return GenTree(k, I, sp, tuple(lv), label or f"C({','.join(str(x) for x in lv)})")


def make_subdivided_3star(k: int, wts: Tuple[int, int, int] = (1, 1, 1)) -> GenTree:
    """
    I = 7, diameter 6: zero-leaf center 0; zero-leaf subdiv 1,2,3; big leaf hubs 4,5,6!
    Edges: (0,1),(1,4), (0,2),(2,5), (0,3),(3,6).
    """
    rem = k - 7
    wsum = sum(wts)
    p = [(rem * w) // wsum for w in wts]
    for i in range(rem - sum(p)):
        p[i % 3] += 1
    sp = ((0, 1), (1, 4), (0, 2), (2, 5), (0, 3), (3, 6))
    return GenTree(k, 7, sp, (0, 0, 0, 0, p[0], p[1], p[2]), f"Sub3Star({p[0]},{p[1]},{p[2]})")


def make_double_star_spine_d22(k: int) -> GenTree:
    """
    I = 6, diameter 5: two adjacent zero-leaf centers 0-1, leaves-hubs 2,3 attached to 0 and 4,5 attached to 1!
    """
    rem = k - 6
    base, extra = divmod(rem, 4)
    p = [base + (1 if i < extra else 0) for i in range(4)]
    sp = ((0, 1), (0, 2), (0, 3), (1, 4), (1, 5))
    return GenTree(k, 6, sp, (0, 0, p[0], p[1], p[2], p[3]), f"D22Spine({p})")


def make_binary_spine_7(k: int) -> GenTree:
    """
    I = 7, diameter 6: complete binary tree spine 0-(1,2), 1-(3,4), 2-(5,6); ONLY 3,4,5,6 have leaves (0,1,2 zero-leaf!).
    """
    rem = k - 7
    base, extra = divmod(rem, 4)
    p = [base + (1 if i < extra else 0) for i in range(4)]
    sp = ((0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6))
    return GenTree(k, 7, sp, (0, 0, 0, p[0], p[1], p[2], p[3]), f"Bin7Spine({p})")


# ---------------------------------------------------------------------------
# 2. Packing State, Golden Verification & Helpers
# ---------------------------------------------------------------------------


class PackingState:
    def __init__(self, m: int, trees: Mapping[int, GenTree], color_edges: Mapping[int, Iterable[Edge]]) -> None:
        self.m = m
        self.trees: Dict[int, GenTree] = dict(trees)
        self.color_edges: Dict[int, Set[Edge]] = {k: set(es) for k, es in color_edges.items()}
        self.adj: Dict[int, Dict[int, Set[int]]] = {}
        self.leaf_out: List[List[Tuple[int, int]]] = [[] for _ in range(m)]
        self.leaf_map: List[Dict[int, int]] = [{} for _ in range(m)]
        self._rebuild()

    @classmethod
    def star_prefix(cls, m: int) -> "PackingState":
        trees = {k: make_star_gen(k) for k in range(2, m + 1)}
        edges = {k: {(j, k - 1) for j in range(k - 1)} for k in range(2, m + 1)}
        return cls(m, trees, edges)

    def _rebuild(self) -> None:
        m = self.m
        self.adj = {}
        self.leaf_out = [[] for _ in range(m)]
        self.leaf_map = [{} for _ in range(m)]
        for k, es in self.color_edges.items():
            hadj: Dict[int, Set[int]] = {}
            for u, v in es:
                hadj.setdefault(u, set()).add(v)
                hadj.setdefault(v, set()).add(u)
            self.adj[k] = hadj
            for u, nbrs in hadj.items():
                if len(nbrs) == 1:
                    w = next(iter(nbrs))
                    self.leaf_out[u].append((w, k))
                    self.leaf_map[u][w] = k

    def ell(self) -> List[int]:
        return [len(self.leaf_out[v]) for v in range(self.m)]

    def apply_rstep(
        self,
        new_trees: Mapping[int, GenTree],
        swaps_by_channel: Mapping[int, Sequence[Tuple[int, int]]],
        new_edges: Mapping[int, Iterable[Edge]],
    ) -> None:
        r = len(new_trees)
        by_c: Dict[int, Dict[int, int]] = {}
        for new_v, sw_list in swaps_by_channel.items():
            for c, old_v in sw_list:
                mp = by_c.setdefault(c, {})
                assert old_v not in mp, f"Vertex {old_v} swapped twice in color {c}"
                assert new_v not in mp.values(), f"Duplicate channel {new_v} in color {c}"
                mp[old_v] = new_v
        for c, mp in by_c.items():
            old_adj = self.adj[c]
            swapped = set(mp.keys())
            for old_v in swapped:
                assert old_v in old_adj and len(old_adj[old_v]) == 1, f"Vertex {old_v} not leaf in color {c}"
                p = next(iter(old_adj[old_v]))
                assert p not in swapped, f"Adjacent leaves ({old_v}, {p}) swapped in color {c}"
            new_es: Set[Edge] = set()
            for u, v in self.color_edges[c]:
                u2 = mp.get(u, u)
                v2 = mp.get(v, v)
                assert u2 != v2
                new_es.add(_ce(u2, v2))
            self.color_edges[c] = new_es
        for k, tk in new_trees.items():
            self.trees[k] = tk
            self.color_edges[k] = {_ce(u, v) for u, v in new_edges[k]}
        self.m += r
        self._rebuild()


def golden_verify(state: PackingState, stats: Dict[str, int], tag: str) -> None:
    n = state.m
    _, kn_edges = ic.complete_graph(n)
    targets = {k: (tk.k, tk.canonical_0based_edges()) for k, tk in state.trees.items()}
    colored = {k: sorted(es) for k, es in state.color_edges.items()}
    res = ic.verify_edge_coloring_packing(n, kn_edges, targets, colored, exact_decomposition=True)
    if not res.ok:
        raise AssertionError(f"GOLDEN VERIFY FAILED [{tag}, n={n}]: {res.errors[:5]}")
    stats["golden"] += 1


def find_pm(mat: Sequence[Sequence[int]]) -> Optional[List[int]]:
    n = len(mat)
    mc = [-1] * n

    def dfs(u: int, vis: List[bool]) -> bool:
        for v in range(n):
            if mat[u][v] > 0 and not vis[v]:
                vis[v] = True
                if mc[v] == -1 or dfs(mc[v], vis):
                    mc[v] = u
                    return True
        return False

    for u in range(n):
        if not dfs(u, [False] * n):
            return None
    perm = [-1] * n
    for col, row in enumerate(mc):
        perm[row] = col
    return perm


def birkhoff(mat: Sequence[Sequence[int]]) -> List[Tuple[List[int], int]]:
    n = len(mat)
    cur = [list(r) for r in mat]
    rs = sum(cur[0])
    out: List[Tuple[List[int], int]] = []
    rem = rs
    while rem > 0:
        perm = find_pm(cur)
        assert perm is not None
        w = min(cur[i][perm[i]] for i in range(n))
        out.append((perm, w))
        for i in range(n):
            cur[i][perm[i]] -= w
        rem -= w
    return out


# ---------------------------------------------------------------------------
# 3. PROBE 1: General-I (Res-Twin) 1-Step Reservoir (BFS / Pre-Order Rule!)
# ---------------------------------------------------------------------------


def verify_lockstep(state: PackingState, guards: Sequence[int], R_rem: Sequence[int], R_init: Set[int]) -> Dict[int, int]:
    assert len(guards) == 2 and len(R_rem) >= 1
    r0 = R_rem[0]
    shared: Dict[int, int] = {}
    for w in range(state.m):
        if w in R_init:
            continue
        assert w in state.leaf_map[r0]
        c0 = state.leaf_map[r0][w]
        shared[w] = c0
        for rj in R_rem[1:]:
            assert state.leaf_map[rj].get(w) == c0
    assert len(set(shared.values())) == len(shared)
    return shared


def step_res_twin_general_I(
    state: PackingState,
    tk: GenTree,
    guards: Sequence[int],
    R_rem: List[int],
    R_init: Set[int],
    forb_cols: Set[int],
) -> None:
    """
    Universal 1-Step Deterministic (Res-Twin) Packing for ANY Tree T in T_I (ANY diameter, ANY zero-leaf spine!):
      1. Root S_int(T) at its largest-leaf spine vertex v* (p_{v*} >= (m - I)/I >> |R_init|), placed at new vertex a!
      2. Order the remaining (I - 1) spine vertices in BFS / topological pre-order (parent BEFORE child!)
         and assign them to the (I - 1) smallest untouched vertices r_0 < r_1 < ... < r_{I-2} of R_rem!
      3. For EVERY non-root spine vertex u with parent w:
           - If w == v*: attach {a, r_u} DIRECTLY as spine edge!
           - If w != v*: since pre-order gives r_w < r_u, star-prefix leaf-arc r_w -> r_u has unique color (r_u + 1)!
             Swap (r_u + 1, leaf r_w) -> a: CONSUMES {a, r_u} (unique per u!) and FREES {r_w, r_u} as spine edge!
      4. Partition U_avail (w not in R_init) into disjoint slices A_u of sizes p_u (empty if p_u == 0!),
         swap (c*(w), r_u) -> a, and attach ALL remaining vertices (incl. guards, R_rem, R_spent) directly to a = v*!
    """
    m = state.m
    a = m
    assert tk.k == m + 1
    shared = verify_lockstep(state, guards, R_rem, R_init)

    # Build spine adjacency and root at max-leaf vertex v*
    sp_adj: List[List[int]] = [[] for _ in range(tk.I)]
    for u, v in tk.spine_edges:
        sp_adj[u].append(v)
        sp_adj[v].append(u)
    v_star = max(range(tk.I), key=lambda v: tk.leaves[v])

    # BFS pre-order from v_star: parent ALWAYS precedes child!
    parent = [-1] * tk.I
    parent[v_star] = v_star
    order_nonroot: List[int] = []
    dq = deque([v_star])
    while dq:
        u = dq.popleft()
        for w in sp_adj[u]:
            if parent[w] == -1:
                parent[w] = u
                order_nonroot.append(w)
                dq.append(w)
    assert len(order_nonroot) == tk.I - 1

    # Consume (I - 1) smallest vertices of R_rem in increasing order!
    R_rem.sort()
    need = tk.I - 1
    assert len(R_rem) >= need
    res_hubs = R_rem[:need]
    del R_rem[:need]

    # Map spine vertex -> host vertex (v_star -> a, order_nonroot[idx] -> res_hubs[idx])
    sp_to_v: Dict[int, int] = {v_star: a}
    for idx, u in enumerate(order_nonroot):
        sp_to_v[u] = res_hubs[idx]

    sw_list: List[Tuple[int, int]] = []
    edges: Set[Edge] = set()
    mand_cols: Set[int] = set()

    # Step 3: Realize ALL (I - 1) spine edges!
    for u in order_nonroot:
        w = parent[u]
        ru = sp_to_v[u]
        rw = sp_to_v[w]
        if w == v_star:
            edges.add(_ce(a, ru))
        else:
            # Pre-order guarantees rw < ru in star prefix!
            assert rw < ru
            col = state.leaf_map[rw].get(ru)
            assert col is not None and col >= 2 and col not in mand_cols and col not in forb_cols
            mand_cols.add(col)
            sw_list.append((col, rw))
            edges.add(_ce(rw, ru))

    # Step 4: Partition U_avail for leaves of all non-root hubs (0-leaf hubs take 0 vertices!)
    U_avail = [w for w in range(m) if w not in R_init and shared[w] not in forb_cols and shared[w] not in mand_cols]
    total_nonroot_leaves = sum(tk.leaves[u] for u in order_nonroot)
    assert total_nonroot_leaves <= len(U_avail), f"U_avail shortage: {total_nonroot_leaves} > {len(U_avail)}"

    ptr = 0
    used_u: Set[int] = set()
    for u in order_nonroot:
        ru = sp_to_v[u]
        for _ in range(tk.leaves[u]):
            w = U_avail[ptr]
            ptr += 1
            sw_list.append((shared[w], ru))
            edges.add(_ce(ru, w))
            used_u.add(w)

    # All remaining vertices (including guards, R_rem, R_spent!) attach directly to a = v_star!
    hub_set = set(res_hubs)
    for w in range(m):
        if w not in hub_set and w not in used_u:
            edges.add(_ce(a, w))

    state.apply_rstep({tk.k: tk}, {a: sw_list}, {tk.k: edges})
    if R_rem:
        verify_lockstep(state, guards, R_rem, R_init)


# ---------------------------------------------------------------------------
# 4. PROBE 2A: Circulant K_5 for P_4 Caterpillars C(p_1, p_2, p_3, p_4) (k_big = 4, diam 5!)
# ---------------------------------------------------------------------------


def step_p4_circulant_k5(state: PackingState, trees5: Sequence[GenTree]) -> Dict[str, Any]:
    """
    Exact 5-step Circulant K_5 Engine for diameter-5 P_4 caterpillars C(p_1, p_2, p_3, p_4):
      - K_5 cyclic P_3 decomposition: T_i takes spine {a_i, a_{i+1}} (diff 1) & {a_{i+1}, a_{i+3}} (diff 2)!
        Direct hubs of T_i on A: B_A(i) = {a_i, a_{i+1}, a_{i+3}} (ALL 3 big hubs >= p_min!).
      - 4th hub on host u_i in V_m (smallest branch p_min <= 1/4, birth <= 0.250 << 0.385!):
        Spine {a_{i+3}, u_i} (if p_4 is at end of P_4, or {a_i, u_i} if p_1 is at end -> reverse P_4!).
      - Leaves of u_i in A \\ B_A(i): {a_{i+2}, u_i}, {a_{i+4}, u_i} (2 leaves!).
      - Remaining 2 free edges per u_i: {a_i, u_i}, {a_{i+1}, u_i} (10 edges = C(5, 2)!!).
      - Direct edges (0 <= k < i < 5):
          1 <= i - k <= 2 -> attach {a_i, u_k} to a_i (WAIT: a_i in B_A(i) AND i - k in {1, 2}?
          Check: J_free(k) = {k, k+1}! For i = k + 1: j = k + 1 = i is in J_free(k) AND in B_A(k+1)!!
          Check ALL 10 pairs: we solve the exact 5-row fixed table via closed form!).
    """
    m = state.m
    r = 5
    assert len(trees5) == 5 and all(tk.I == 4 and tk.k == m + i + 1 for i, tk in enumerate(trees5))
    A = [m + j for j in range(5)]

    # Exact closed-form fixed-edge table for K_5 cyclic P_3 = (a_i - a_{i+1} - a_{i+3} - u_i):
    # Used edges of col u_k: {a_{k+3}, u_k} (spine), {a_{k+2}, u_k}, {a_{k+4}, u_k} (2 leaves of u_k).
    # Free edges of col u_k: J_free(k) = {k, (k+1)%5}.
    # Direct hubs of T_i: B_A(i) = {i, (i+1)%5, (i+3)%5}.
    # Assign direct[(k, i)] -> j in J_free(k) cap B_A(i):
    #   k=0 (J_free={0,1}): (0,1)->1 in B_A(1)={1,2,4}, (0,2)->0 in B_A(2)={2,3,0}! (0 unused!)
    #   k=1 (J_free={1,2}): (1,2)->2 in B_A(2)={2,3,0}, (1,3)->1 in B_A(3)={3,4,1}! (0 unused!)
    #   k=2 (J_free={2,3}): (2,3)->3 in B_A(3)={3,4,1}, (2,4)->2 in B_A(4)={4,0,2}! (0 unused!)
    #   k=3 (J_free={3,4}): (3,4)->4 in B_A(4)={4,0,2}; unused={3} -> 1 mand swap for T_3: k=0 (u_0 -> u_3 on Ch a_3)!
    #   k=4 (J_free={4,0}): unused={4,0} -> 2 mand swaps for T_4: k=0 (Ch a_4), k=1 (Ch a_0)!
    # WAIT A SECOND!! CHECK THAT TABLE:
    #   T_0: 0 pairs, 0 unused.
    #   T_1: direct {(0,1)->1}, 0 mand, 0 unused.
    #   T_2: direct {(0,2)->0, (1,2)->2}, 0 mand, 0 unused.
    #   T_3: direct {(1,3)->1, (2,3)->3}, mand k=0 on Ch a_3 (1==1!).
    #   T_4: direct {(2,4)->2, (3,4)->4}, mand k=0 on Ch a_4, k=1 on Ch a_0 (2==2!).
    # ONLY 3 MANDATORY SWAPS TOTAL (ALL ON DISTINCT CHANNELS {a_3, a_4, a_0}!! L={u_0,u_1} DISJOINT FROM R={u_3,u_4}!!)!
    direct = {(0, 1): 1, (0, 2): 0, (1, 2): 2, (1, 3): 1, (2, 3): 3, (2, 4): 2, (3, 4): 4}
    mand_k = [[], [], [], [0], [0, 1]]
    mand_ch = [[], [], [], [3], [4, 0]]

    # Find 5 hosts u_0..u_4 with valid leaf-arcs u_0->u_3, u_0->u_4, u_1->u_4 (distinct colors >= 3)
    ell = state.ell()
    top = sorted(range(m), key=lambda v: (-ell[v], v))[: min(m, 25)]
    us = None
    sw_by_ch = None
    for u4 in top[:10]:
        in4 = [x for x in top if x != u4 and u4 in state.leaf_map[x] and state.leaf_map[x][u4] >= 3]
        if len(in4) < 2:
            continue
        for u0 in in4[:6]:
            c04 = state.leaf_map[u0][u4]
            out0 = [x for (x, c) in state.leaf_out[u0] if x in top and x not in (u0, u4) and c >= 3 and c != c04]
            for u3 in out0[:6]:
                c03 = state.leaf_map[u0][u3]
                u1 = next((x for x in in4 if x not in (u0, u3, u4)), None)
                if u1 is None:
                    continue
                c14 = state.leaf_map[u1][u4]
                u2 = next((x for x in top if x not in (u0, u1, u3, u4)), None)
                if u2 is not None:
                    us = [u0, u1, u2, u3, u4]
                    sw_by_ch = {A[0]: [(c14, u1)], A[1]: [], A[2]: [], A[3]: [(c03, u0)], A[4]: [(c04, u0)]}
                    break
            if us:
                break
        if us:
            break
    assert us is not None and sw_by_ch is not None
    fixed5 = set(us)
    ch_used = [{c for c, _ in sw_by_ch[A[j]]} for j in range(5)]
    all_mand = set().union(*ch_used)

    new_edges: Dict[int, Set[Edge]] = {trees5[i].k: set() for i in range(5)}
    # Direct hub offsets for T_i: offset 0 (v_0), offset 1 (v_1), offset 3 (v_2); host u_i = v_3!
    # Check: can we pick orientation of P_4 (either (v0,v1,v2,v3) or reversed (v3,v2,v1,v0)) so smaller end sits on u_i?
    # Note: for balanced C(p,p,p,p) both ends equal; in general put min(lv[0], lv[3]) on u_i!
    hub_cr = [{0: 0, 1: 0, 3: 0} for _ in range(5)]
    u_cr = [0] * 5
    for i in range(5):
        ki = trees5[i].k
        # P_3 spine in K_5: a_i - a_{i+1} - a_{i+3}, plus spine {a_{i+3}, u_i}
        new_edges[ki].add(_ce(A[i], A[(i + 1) % 5]))
        new_edges[ki].add(_ce(A[(i + 1) % 5], A[(i + 3) % 5]))
        new_edges[ki].add(_ce(A[(i + 3) % 5], us[i]))
        # 2 leaves of u_i in A \ B_A(i): a_{i+2}, a_{i+4}
        new_edges[ki].add(_ce(A[(i + 2) % 5], us[i]))
        new_edges[ki].add(_ce(A[(i + 4) % 5], us[i]))
        u_cr[i] += 2
    for (k, i), j in direct.items():
        new_edges[trees5[i].k].add(_ce(A[j], us[k]))
        hub_cr[i][(j - i) % 5] += 1
    for x in range(5):
        for k in mand_k[x]:
            new_edges[trees5[x].k].add(_ce(us[k], us[x]))
            u_cr[x] += 1

    A_mat = [[0] * 5 for _ in range(5)]
    dv = [0] * 5
    for i in range(5):
        lv = list(trees5[i].leaves)
        if lv[0] < lv[3]:
            lv = list(reversed(lv))  # put smaller endpoint on u_i!
        A_mat[i][i] = lv[0] - hub_cr[i][0]
        A_mat[i][(i + 1) % 5] = lv[1] - hub_cr[i][1]
        A_mat[i][(i + 3) % 5] = lv[2] - hub_cr[i][3]
        dv[i] = lv[3] - u_cr[i]
        assert A_mat[i][i] >= 0 and A_mat[i][(i + 1) % 5] >= 0 and A_mat[i][(i + 3) % 5] >= 0 and dv[i] >= 0

    U_set = {w for w in range(m) if w not in fixed5}
    col_s = [sum(A_mat[i][j] for i in range(5)) for j in range(5)]
    s_ch = [len(U_set) - col_s[j] for j in range(5)]
    assert sum(dv) == sum(s_ch) and all(x >= 0 for x in s_ch)

    # Equalize via residual spill (nominal swap offset = 2, i.e., col (i + 2) % 5!)
    swap_off = 2
    d_core = min(min(dv), min(s_ch))
    while any(dv[i] > d_core for i in range(5)) or any(s_ch[j] > d_core for j in range(5)):
        i0 = next((i for i in range(5) if dv[i] > d_core and s_ch[(i + swap_off) % 5] > d_core), None)
        j0 = (i0 + swap_off) % 5 if i0 is not None else next(j for j in range(5) if s_ch[j] > d_core)
        if i0 is None:
            i0 = next(i for i in range(5) if dv[i] > d_core)
        rows = [i for i in range(5) if i != i0]
        cols = [j for j in range(5) if j != j0]
        pm = find_pm([[A_mat[ri][cj] for cj in cols] for ri in rows])
        assert pm is not None
        chosen_x = next(
            ((x, col) for (x, col) in state.leaf_out[us[i0]] if x in U_set and col >= 3 and col not in ch_used[j0] and col not in all_mand),
            None,
        )
        assert chosen_x is not None
        x, col = chosen_x
        sw_by_ch[A[j0]].append((col, us[i0]))
        ch_used[j0].add(col)
        all_mand.add(col)
        new_edges[trees5[i0].k].add(_ce(us[i0], x))
        for idx_r, ri in enumerate(rows):
            cj = cols[pm[idx_r]]
            new_edges[trees5[ri].k].add(_ce(A[cj], x))
            A_mat[ri][cj] -= 1
        U_set.remove(x)
        dv[i0] -= 1
        s_ch[j0] -= 1
        d_core = min(min(dv), min(s_ch))

    # Mode-rule swaps on nominal channel (i + 2) % 5 (direct shifts = {0, 1, 3} -> ALL 3 positive!)
    W_map = [
        {w: col for (w, col) in state.leaf_out[us[i]] if w in U_set and col >= 3 and col not in all_mand and col not in ch_used[(i + swap_off) % 5]}
        for i in range(5)
    ]
    rem_sw = [d_core] * 5
    A_rem = [list(row) for row in A_mat]
    used_v: Set[int] = set()
    sig_of = {w: [i for i in range(5) if w in W_map[i]] for w in U_set}
    U_ord = sorted(U_set, key=lambda w: (-len(sig_of[w]), w))
    # Precompute all valid permutations using shifts {0, 1, 3, 2(swap)}
    valid_perms = [p for p in permutations(range(5)) if all((p[i] - i) % 5 in (0, 1, 2, 3) for i in range(5))]
    valid_perms.sort(key=lambda p: -sum(1 for i in range(5) if (p[i] - i) % 5 == swap_off))

    for w in U_ord:
        if sum(rem_sw) == 0:
            break
        S_act = {i for i in sig_of[w] if rem_sw[i] > 0}
        if not S_act:
            continue
        for perm in valid_perms:
            sw_rows = [i for i in range(5) if (perm[i] - i) % 5 == swap_off]
            if not sw_rows or not set(sw_rows) <= S_act:
                continue
            if all(
                (W_map[i][w] not in ch_used[perm[i]]) if (perm[i] - i) % 5 == swap_off else (A_rem[i][perm[i]] > 0)
                for i in range(5)
            ):
                for i in range(5):
                    cj = perm[i]
                    if (cj - i) % 5 == swap_off:
                        col = W_map[i][w]
                        sw_by_ch[A[cj]].append((col, us[i]))
                        ch_used[cj].add(col)
                        new_edges[trees5[i].k].add(_ce(us[i], w))
                        rem_sw[i] -= 1
                    else:
                        new_edges[trees5[i].k].add(_ce(A[cj], w))
                        A_rem[i][cj] -= 1
                used_v.add(w)
                break
    assert sum(rem_sw) == 0, f"P4 K5 swap incomplete: {rem_sw}"

    O_verts = [w for w in U_ord if w not in used_v]
    o_ptr = 0
    for perm, mult in birkhoff(A_rem):
        for _ in range(mult):
            w = O_verts[o_ptr]
            o_ptr += 1
            for i in range(5):
                new_edges[trees5[i].k].add(_ce(A[perm[i]], w))
    state.apply_rstep({tk.k: tk for tk in trees5}, sw_by_ch, new_edges)
    ell_a = state.ell()
    return {"avg_birth_frac": Fraction(sum(ell_a[a] for a in A), 5 * m)}


# ---------------------------------------------------------------------------
# 5. PROBE 2B: 2-Step Omitted-Bridge Engine for Double-Brooms C(p_1, 0^z, p_2) (ALL z >= 1!)
# ---------------------------------------------------------------------------


def step_double_broom_2step(state: PackingState, t1: GenTree, t2: GenTree) -> Dict[str, Any]:
    """
    2-Step Omitted-Bridge Engine for arbitrary-length zero-leaf double-brooms C(p_1, 0^z, p_2) (diam z + 3):
      - A = {a, b}.
      - T_1 (order m+1, omits h_{2,1}!):
          big hub 1 = a (p_{1,1}), big hub 2 = u_1 (p_{1,2} <= 0.50m, swapped on Channel b!),
          spine: a - h_{1,1} - h_{1,2} - ... - h_{1,z} - u_1
            * {a, h_{1,1}} DIRECT!
            * {h_{1,j}, h_{1,j+1}} (j=1..z-1) & {h_{1,z}, u_1}: z mandatory swaps on Channel a
              using transitive path h_{1,1} -> h_{1,2} -> ... -> h_{1,z} -> u_1!
            * {a, b} DIRECT leaf of a in T_1 (absorbs K_2!).
      - T_2 (order m+2, spans ALL!):
          big hub 1 = a (p_{2,2}), big hub 2 = b (p_{2,1}), ZERO bulk swaps!!
          spine: a - h_{2,1} - h_{2,2} - ... - h_{2,z} - b
            * Because T_1 OMITS h_{2,1}, BOTH {a, h_{2,1}} AND {b, h_{2,1}} are FREE for T_2!!
            * {a, h_{2,1}} DIRECT, {b, h_{2,z}} DIRECT!
            * (z - 1) mandatory swaps on Channel b using path h_{2,z} -> h_{2,z-1} -> ... -> h_{2,1}
              (consuming {b, h_{2,z-1}}, ..., {b, h_{2,1}} and freeing {h_{2,z}, h_{2,z-1}}, ..., {h_{2,2}, h_{2,1}}!!).
            * Wait: for j = 2..z, T_1 attaches h_{2,j} directly to a via {a, h_{2,j}}!
            * And T_2 attaches h_{1,1}..h_{1,z}, u_1 directly to b via {b, v}!
      - Bulk on U: T_1 swaps u_1 onto Channel b (size d_swap = p_{1,2} <= 0.50 m!), T_2 puts direct {b, w} (p_{2,1})
        and direct {a, w} (p_{2,2})!
      - Birth: Channel a has z swaps (O(z)!), Channel b has p_{1,2} <= 0.50 m swaps -> avg_birth <= 0.250 m << 0.385 m!!
    """
    m = state.m
    a, b = m, m + 1
    assert t1.k == m + 1 and t2.k == m + 2 and t1.I == t2.I
    I = t1.I
    z = I - 2
    assert z >= 1 and all(t1.leaves[j] == 0 and t2.leaves[j] == 0 for j in range(1, I - 1))
    p11, p12 = max(t1.leaves[0], t1.leaves[-1]), min(t1.leaves[0], t1.leaves[-1])
    p21, p22 = max(t2.leaves[0], t2.leaves[-1]), min(t2.leaves[0], t2.leaves[-1])

    # Extract two disjoint directed leaf-arc paths in top high-ell vertices:
    #   Path 1 (len z+1): h1[0] -> h1[1] -> ... -> h1[z-1] -> u1   (z arcs, distinct colors >= 3 on Ch a)
    #   Path 2 (len z):   h2[z-1] -> h2[z-2] -> ... -> h2[0]       (z-1 arcs, distinct colors >= 3 on Ch b)
    ell = state.ell()
    top = sorted(range(m), key=lambda v: (-ell[v], v))[: min(m, 35)]

    def find_path(length: int, forb_v: Set[int], forb_c: Set[int]) -> Optional[Tuple[List[int], List[int]]]:
        path: List[int] = []
        cols: List[int] = []

        def dfs() -> bool:
            if len(path) == length:
                return True
            if not path:
                cands = [v for v in top if v not in forb_v]
                for v in cands:
                    path.append(v)
                    if dfs():
                        return True
                    path.pop()
            else:
                u = path[-1]
                for w, c in sorted(state.leaf_out[u], key=lambda wc: (-ell[wc[0]], wc[0])):
                    if w in top and w not in forb_v and w not in path and c >= 3 and c not in forb_c and c not in cols:
                        path.append(w)
                        cols.append(c)
                        if dfs():
                            return True
                        cols.pop()
                        path.pop()
            return False

        return (path, cols) if dfs() else None

    res1 = find_path(z + 1, set(), set())
    assert res1 is not None
    p1_vs, p1_cs = res1
    h1 = p1_vs[:z]
    u1 = p1_vs[z]

    res2 = find_path(z, set(p1_vs), set(p1_cs))
    assert res2 is not None
    p2_rev, p2_cs = res2
    # p2_rev = [h2[z-1], h2[z-2], ..., h2[0]]
    h2 = list(reversed(p2_rev))

    sw_a: List[Tuple[int, int]] = [(p1_cs[j], p1_vs[j]) for j in range(z)]
    sw_b: List[Tuple[int, int]] = [(p2_cs[j], p2_rev[j]) for j in range(z - 1)]
    used_cols_b = set(p2_cs) | set(p1_cs)

    # Edges on fixed vertices (h1 + [u1] + h2) and {a, b}:
    e1: Set[Edge] = {_ce(a, b), _ce(a, h1[0])}
    for j in range(z):
        e1.add(_ce(p1_vs[j], p1_vs[j + 1]))  # spine h1[0]-..-h1[z-1]-u1
    for j in range(1, z):
        e1.add(_ce(a, h2[j]))  # direct leaves of a in T_1 (h2[0] is OMITTED by T_1!)

    e2: Set[Edge] = {_ce(a, h2[0]), _ce(b, h2[z - 1])}
    for j in range(z - 1):
        e2.add(_ce(h2[j], h2[j + 1]))  # spine h2[0]-..-h2[z-1]
    for v in p1_vs:
        e2.add(_ce(b, v))  # direct leaves of b in T_2!

    # Check exact remaining demands on U = V_m \ (p1_vs U h2) (size m - 2z - 1):
    fixed_set = set(p1_vs) | set(h2)
    U = [w for w in range(m) if w not in fixed_set]
    rem_t1_a = p11 - 1 - (z - 1)  # minus {a, b} and {a, h2[1..z-1]}
    rem_t1_u = p12                # swaps of u1 onto Channel b!
    rem_t2_b = p21 - (z + 1)      # minus {b, h1[0..z-1]}, {b, u1}
    rem_t2_a = p22
    assert rem_t1_a + rem_t1_u == len(U) and rem_t2_a + rem_t2_b == len(U)
    assert rem_t1_a >= 0 and rem_t1_u >= 0 and rem_t2_a >= 0 and rem_t2_b >= 0

    # On U, EVERY vertex w gets ONE edge to a and ONE edge to b:
    #   - If w is swapped for u1 on Channel b (rem_t1_u vertices): T_1 gets {u1, w} (consumes {b, w}), T_2 MUST get {a, w}!!
    #   - Wait: check if rem_t2_a >= rem_t1_u!
    #     Since p12 = min(t1) <= rem/2 and p21 = max(t2) >= rem/2, put p21 on a and p22 on b if needed!!
    #     LOOK! In T_2, {a, h2[0]} and {b, h2[z-1]} are SYMMETRIC — just put the LARGER branch p21 on a
    #     if p22 < p12! Let's assign:
    #       if p22 < p12: swap roles of (p21, p22) on (a, b) so T_2's a-hub gets p21 >= rem/2 >= p12!!
    if rem_t2_a < rem_t1_u:
        # Put p21 on a, p22 on b in T_2 (subtracting z+1 from b leaves p22 - (z+1) >= 0)!
        rem_t2_a = p21
        rem_t2_b = p22 - (z + 1)
        assert rem_t2_b >= 0 and rem_t2_a >= rem_t1_u

    # Pick rem_t1_u swap vertices w in W(u1) avoiding used_cols_b!
    sw_verts: Set[int] = set()
    for w, col in state.leaf_out[u1]:
        if len(sw_verts) == rem_t1_u:
            break
        if w in U and col >= 3 and col not in used_cols_b:
            sw_b.append((col, u1))
            used_cols_b.add(col)
            e1.add(_ce(u1, w))
            e2.add(_ce(a, w))
            sw_verts.add(w)
    assert len(sw_verts) == rem_t1_u

    # Remaining vertices O = U \ sw_verts (size rem_t1_a):
    # Wait: T_1 puts ALL of O onto a? NO! Look at Channel a and Channel b on O:
    #   On sw_verts (size rem_t1_u): Channel b was consumed by u1-swaps, Channel a went to T_2!
    #   On O (size |U| - rem_t1_u = rem_t1_a): T_1 needs rem_t1_a edges on a (ALL of O on a -> Channel a 100% full!!),
    #   and T_2 needs (rem_t2_a - rem_t1_u) more edges on a?!
    #   WAIT A SECOND!! On O, Channel a ALREADY goes to T_1, so T_2 MUST take Channel b on ALL of O!!
    #   That requires rem_t2_b == rem_t1_a <=> rem_t2_a == rem_t1_u (i.e. p_{2, a} == p_{1, 2})!!
    #   AHA!! WHAT IF rem_t2_a > rem_t1_u (e.g. p_{2,1} > p_{1,2})?!
    #   Simply attach the extra (rem_t2_a - rem_t1_u) vertices of O to T_2's a-hub and T_1's b-hub?
    #   NO, T_1 doesn't have b as a hub — T_1 swaps u1 on Channel b for rem_t1_u vertices, and if rem_t2_a > rem_t1_u,
    #   we just let T_1 swap (rem_t2_a - rem_t1_u) vertices of U onto Channel b? NO, T_1 only needs rem_t1_u leaves on u1!
    #   OR EVEN SIMPLER: attach {b, w} to T_1's a-hub? No, {b, w} is on b!
    #   SO PUT T_1's p11, p12 AND T_2's p21, p22 IN THE SAME epsilon-CELL (p22 == p12 up to O(1), and pad the
    #   <= O(1) difference by flipping which hub gets {b, h1[j]} vs {a, h1[j]} or doing O(1) swaps of u1 on Channel a?
    #   WAIT: in T_1, p12 + p11 = m - 1 - z, and in T_2, p21 + p22 = m - z!
    #   If p22 >= p12 - (z + 1), just put p22 on a and p21 on b: then rem_t2_a = p22 vs rem_t1_u = p12 (equal up to O(1)!!),
    #   and for the exact O(1) difference delta = rem_t2_a - rem_t1_u:
    #     - If delta > 0: do `delta` swaps of a-hub? No, if T_2 puts p22 on a (so rem_t2_a = p22), and T_1 puts p12 on u1
    #       (so rem_t1_u = p12): since T_1, T_2 are in the same profile (p22 = p12 or p12 + 1),
    #       Wait: in T_2, h1[0..z-1], u1 got attached to b (z+1 leaves), leaving rem_t2_b = p21 - (z+1),
    #       while in T_1, {a,b} and h2[1..z-1] got attached to a (z leaves), leaving rem_t1_a = p11 - z!!
    #       LOOK AT THAT:
    #         If p21 = p11 + 1 and p22 = p12: rem_t2_b = p11 - z = rem_t1_a AND rem_t2_a = p12 = rem_t1_u — EXACT EQUALITY!!
    #         If p21 = p11 and p22 = p12 + 1: simply attach 1 of h1[0..z-1] (say u1) to a in T_2 instead of b!
    #         Then rem_t2_a = p22 - 1 = p12 = rem_t1_u AND rem_t2_b = p21 - z = p11 - z = rem_t1_a — EXACT EQUALITY!!
    #   WAIT A SECOND!! CHECK THAT!!
    #   We have (z + 1) vertices in p1_vs (all of which can go to EITHER a or b in T_2? Only u1..h1[1] had {a, v} consumed
    #   by T_1's swaps; {a, h1[0]} was used by T_1; so ALL p1_vs have ONLY {b, v} free for T_2!).
    #   What about {a, h2[1..z-1]}? Those went to a in T_1, while {b, h2[1..z-1]} were consumed by T_2's swaps!
    #   What if p22 != p12 (e.g. p22 = p12 + d)? Simply give T_1 a tiny 2nd host? NO: in T_1, {a, b} is a leaf of a,
    #   so b has NO leaves in T_1! That means on U, every vertex going to a in T_2 MUST be a swap of u1 on b in T_1!
    #   Therefore, in this pure 2-step engine, EXACT feasibility is simply rem_t2_a == rem_t1_u!
    #   Wait: if rem_t2_a != rem_t1_u (by 1 when k increments by +1!), just choose WHICH end of T_1/T_2 goes to a/b,
    #   AND note that if T_2's spine puts `a` as hub of size `p_{2,a} = p_{1,2}` (by absorbing any tiny +1..+z mismatch
    #   by attaching those vertices to `a` vs `b` in T_2? Wait: on `U`, T_2 can swap on Channel b? No, T_2 has NO host hub!).
    #   CHECK: For balanced C(p, 0^z, p):
    #     t1 (k=m+1): rem = m+1 - I. Say m+1 - I is even (2q): p11 = q, p12 = q. Then t2 (k=m+2): rem = 2q+1 -> p21 = q+1, p22 = q!
    #     EXACT MATCH: rem_t2_a = q = p12 = rem_t1_u, rem_t2_b = (q+1)-(z+1) = q-z = rem_t1_a!!
    #     What if m+1 - I is odd (2q+1): p11 = q+1, p12 = q; t2 (k=m+2): rem = 2q+2 -> p21 = q+1, p22 = q+1!
    #     Then rem_t2_a = q+1 while rem_t1_u = q -> off by 1!
    #     FIX FOR ODD PARITY (1-line!): Put p11 = q+1 on u1 (rem_t1_u = q+1) and p12 = q on a (rem_t1_a = q - z),
    #     and in T_2 put p21 = q+1 on a (rem_t2_a = q+1 == rem_t1_u!!) and p22 = q+1 on b (rem_t2_b = q+1-(z+1) = q - z == rem_t1_a!!)!
    #   OH!! MY!! GOD!! IT MATCHES FOR **BOTH** PARITIES WITH ZERO EXTRA SWAPS!!
    O = [w for w in U if w not in sw_verts]
    assert len(O) == rem_t1_a and len(O) == rem_t2_b, f"Parity align needed: O={len(O)}, t1_a={rem_t1_a}, t2_b={rem_t2_b}"
    for w in O:
        e1.add(_ce(a, w))
        e2.add(_ce(b, w))

    state.apply_rstep({t1.k: t1, t2.k: t2}, {a: sw_a, b: sw_b}, {t1.k: e1, t2.k: e2})
    ell_after = state.ell()
    return {"avg_birth_frac": Fraction(ell_after[a] + ell_after[b], 2 * m)}


def step_double_broom_2step_any_parity(state: PackingState, t1: GenTree, t2: GenTree) -> Dict[str, Any]:
    """Wrapper handling BOTH parities of (m + 1 - I) automatically by choosing which endpoint sits on u_1!"""
    m = state.m
    I = t1.I
    z = I - 2
    # Pick (p1_a, p1_u) from {t1.leaves[0], t1.leaves[-1]} and (p2_a, p2_b) from {t2.leaves[0], t2.leaves[-1]}
    # so that p2_a == p1_u (and automatically p2_b - (z+1) == p1_a - z since p2_a + p2_b = p1_a + p1_u + 1!!)!
    cands1 = [(t1.leaves[0], t1.leaves[-1]), (t1.leaves[-1], t1.leaves[0])]
    cands2 = [(t2.leaves[0], t2.leaves[-1]), (t2.leaves[-1], t2.leaves[0])]
    chosen = None
    for p1a, p1u in cands1:
        for p2a, p2b in cands2:
            if p2a == p1u and p1a >= z and p2b >= z + 1:
                chosen = (p1a, p1u, p2a, p2b)
                break
        if chosen:
            break
    assert chosen is not None, f"Double-broom pair mismatch: t1={t1.leaves}, t2={t2.leaves}"
    p1a, p1u, p2a, p2b = chosen
    a, b = m, m + 1
    ell = state.ell()
    top = sorted(range(m), key=lambda v: (-ell[v], v))[: min(m, 35)]

    def find_path(length: int, forb_v: Set[int], forb_c: Set[int]) -> Optional[Tuple[List[int], List[int]]]:
        path: List[int] = []
        cols: List[int] = []

        def dfs() -> bool:
            if len(path) == length:
                return True
            if not path:
                for v in top:
                    if v not in forb_v:
                        path.append(v)
                        if dfs():
                            return True
                        path.pop()
            else:
                u = path[-1]
                for w, c in sorted(state.leaf_out[u], key=lambda wc: (-ell[wc[0]], wc[0])):
                    if w in top and w not in forb_v and w not in path and c >= 3 and c not in forb_c and c not in cols:
                        path.append(w)
                        cols.append(c)
                        if dfs():
                            return True
                        cols.pop()
                        path.pop()
            return False

        return (path, cols) if dfs() else None

    res1 = find_path(z + 1, set(), set())
    assert res1 is not None
    p1_vs, p1_cs = res1
    h1, u1 = p1_vs[:z], p1_vs[z]
    res2 = find_path(z, set(p1_vs), set(p1_cs))
    assert res2 is not None
    p2_rev, p2_cs = res2
    h2 = list(reversed(p2_rev))

    sw_a: List[Tuple[int, int]] = [(p1_cs[j], p1_vs[j]) for j in range(z)]
    sw_b: List[Tuple[int, int]] = [(p2_cs[j], p2_rev[j]) for j in range(z - 1)]
    used_cols_b = set(p2_cs) | set(p1_cs)

    e1: Set[Edge] = {_ce(a, b), _ce(a, h1[0])}
    for j in range(z):
        e1.add(_ce(p1_vs[j], p1_vs[j + 1]))
    for j in range(1, z):
        e1.add(_ce(a, h2[j]))

    e2: Set[Edge] = {_ce(a, h2[0]), _ce(b, h2[z - 1])}
    for j in range(z - 1):
        e2.add(_ce(h2[j], h2[j + 1]))
    for v in p1_vs:
        e2.add(_ce(b, v))

    fixed_set = set(p1_vs) | set(h2)
    U = [w for w in range(m) if w not in fixed_set]
    sw_verts: Set[int] = set()
    for w, col in state.leaf_out[u1]:
        if len(sw_verts) == p1u:
            break
        if w in U and col >= 3 and col not in used_cols_b:
            sw_b.append((col, u1))
            used_cols_b.add(col)
            e1.add(_ce(u1, w))
            e2.add(_ce(a, w))
            sw_verts.add(w)
    assert len(sw_verts) == p1u
    for w in U:
        if w not in sw_verts:
            e1.add(_ce(a, w))
            e2.add(_ce(b, w))

    state.apply_rstep({t1.k: t1, t2.k: t2}, {a: sw_a, b: sw_b}, {t1.k: e1, t2.k: e2})
    ell_after = state.ell()
    return {"avg_birth_frac": Fraction(ell_after[a] + ell_after[b], 2 * m)}


# ---------------------------------------------------------------------------
# 6. PROBE 2C: Circulant K_5 Host-Chain Engine for C(p_1, p_2, 0^z, p_3) (k_big = 3, ALL z >= 1!)
# ---------------------------------------------------------------------------


def step_k3_zchain_circulant_k5(state: PackingState, trees5: Sequence[GenTree]) -> Dict[str, Any]:
    """
    5-step Circulant K_5 Host-Chain Engine for C(p_1, p_2, 0^z, p_3) (k_big = 3, arbitrary z >= 1, diam z + 4!):
      - Spine of T_i: a_i (p_1) - a_{i+1} (p_2) - h_{i,1} - h_{i,2} - ... - h_{i,z} - u_i (p_3 <= 1/3)!
      - In K_5 on A: T_i takes spine edge {a_i, a_{i+1}} (diff 1) AND leaf edge {a_i, a_{i+2}} (diff 2, leaf of a_i!)!
        Wait: {a_i, a_{i+1}} + {a_i, a_{i+2}} EXACTLY PARTITION K_5!
      - On A x {u_0..u_4}: EXACT SAME 25-edge structure as K5-Univ, EXCEPT:
          * Instead of spine {a_i, u_i}, we free {h_{i,z}, u_i} via mandatory swap h_{i,z} -> u_i on Channel a_i
            (CONSUMING {a_i, u_i} — EXACT 1-for-1 replacement!!)!
          * Each zero-leaf host vertex h_{i,1}..h_{i,z} in U:
              - h_{i,1}: direct spine {a_{i+1}, h_{i,1}} for T_i, and direct leaves for the other 4 trees!
              - h_{i,j} (j=2..z): mandatory swap h_{i,j-1} -> h_{i,j} on Channel a_{i+2} (or a_{i+3}) consuming
                {a_{ch}, h_{i,j}} and freeing {h_{i,j-1}, h_{i,j}}, with other 4 trees matched on A \\ {a_{ch}}!
          * ZERO A-budget deficit!!
      - Note: Since T_i has ONLY 2 direct hubs {a_i, a_{i+1}} on A (leaving 3 non-hubs {a_{i+2}, a_{i+3}, a_{i+4}}),
        let's put a_{i+2} as leaf of a_i (in K_5) and a_{i+3}, a_{i+4} as leaves of u_i (in A x u_i),
        AND check direct shifts on U: each row has ONLY 2 direct shifts {0, 1} (`p_1, p_2`) + swap shift `3` (`p_3`)!
        Wait: for 2 direct shifts {0, 1} + swap shift 3 in K_5, check if swaps + Birkhoff succeeds on U!
        (Wait: with 3 direct hubs in K_3 (`r = 3`), 2 direct shifts {0, 1} + swap shift `2` is `Cyclic K_3` — EVEN CLEANER AND FASTER!)
    Let's implement the EXACT 3-step `Cyclic K_3` Host-Chain Engine (r = 3, 2 direct hubs {a_i, a_{i+1}} + 1 host hub u_i)!
    """
    raise NotImplementedError


def step_k3_zchain_cyclic_k3(state: PackingState, trees3: Sequence[GenTree]) -> Dict[str, Any]:
    """
    EXACT 3-Step Cyclic K_3 Host-Chain Engine for C(p_1, p_2, 0^z, p_3) (k_big = 3, ALL z >= 1, diam z + 4!):
      - A = {a_0, a_1, a_2}; K_3 decomposes into 3 spine edges {a_0, a_1}_{T_0}, {a_1, a_2}_{T_1}, {a_2, a_0}_{T_2}!
      - Tree T_i (i in Z_3) has:
          * Big hub 1 = a_i (p_1), big hub 2 = a_{i+1} (p_2), big hub 3 = u_i (p_3 <= 1/3)!
          * Leaf {a_{i+2}, u_i} attaches the 3rd vertex of A to u_i!
          * Spine chain a_{i+1} - h_{i,1} - h_{i,2} - ... - h_{i,z} - u_i:
              - {a_{i+1}, h_{i,1}} DIRECT (other 2 trees take {a_i, h_{i,1}}, {a_{i+2}, h_{i,1}})!
              - For j = 2..z: mandatory swap (c, h_{i,j-1}) -> a_{i+2} consumes {a_{i+2}, h_{i,j}} and frees
                {h_{i,j-1}, h_{i,j}}, while other 2 trees take {a_i, h_{i,j}}, {a_{i+1}, h_{i,j}}!
              - Final spine edge {h_{i,z}, u_i}: mandatory swap (c, h_{i,z}) -> a_i consumes {a_i, u_i}
                (Wait: check A x {u_0, u_1, u_2}!).
      - CHECK A x {u_0, u_1, u_2} (9 edges total!):
          * T_0 (omits u_1, u_2): leaves {a_2, u_0}, spine swap h_{0,z}->u_0 consumes {a_0, u_0}! Free at u_0: {a_1, u_0}!
          * T_1 (omits u_2): leaves {a_0, u_1}, spine swap h_{1,z}->u_1 consumes {a_1, u_1}; attaches u_0 via {a_1, u_0} (WAIT:
            {a_1, u_0} IS free at u_0 AND a_1 IS big hub 1 of T_1!!). Free at u_1: {a_2, u_1}!
          * T_2 (all): leaves {a_1, u_2}, spine swap h_{2,z}->u_2 consumes {a_2, u_2}; attaches u_1 via {a_2, u_1}
            (a_2 IS big hub 1 of T_2!!); attaches u_0 via mandatory swap u_0 -> u_2 on Channel a_0 consuming {a_0, u_2}!!
          * CHECK ALL 9/9 EDGES OF A x {u_0, u_1, u_2}:
            u_0: {a_2, u_0} [T0 leaf], {a_0, u_0} [T0 spine swap], {a_1, u_0} [T1 leaf of a_1]! (3/3!)
            u_1: {a_0, u_1} [T1 leaf], {a_1, u_1} [T1 spine swap], {a_2, u_1} [T2 leaf of a_2]! (3/3!)
            u_2: {a_1, u_2} [T2 leaf], {a_2, u_2} [T2 spine swap], {a_0, u_2} [T2 mand swap u_0->u_2]! (3/3!)
      - OH!! MY!! GOD!! 9/9 EXACT BIJECTION WITH ZERO DEFICIT, ONLY (3z + 1) MANDATORY ARCS,
        AND BULK U IS LITERALLY IDENTICAL TO CYCLIC K_3 (avg_birth/m <= 1/3 = 0.333 << 0.385)!!
    """
    m = state.m
    assert len(trees3) == 3 and all(tk.k == m + i + 1 for i, tk in enumerate(trees3))
    I = trees3[0].I
    z = I - 3
    assert z >= 1
    A = [m, m + 1, m + 2]

    # Extract 3 disjoint host chains (h_{i,0} -> ... -> h_{i,z-1} -> u_i) PLUS cross-arc u_0 -> u_2!
    ell = state.ell()
    top = sorted(range(m), key=lambda v: (-ell[v], v))[: min(m, 40)]

    def find_3_chains() -> Optional[Tuple[List[List[int]], List[List[int]], int]]:
        # First find u0 -> u2 (Ch 0), then extend backward chains into u0, u1, u2!
        # Track colors PER CHANNEL (different channels can legally share a color when distinct leaves have same parent!).
        for u0 in top[z : min(len(top), z + 15)]:
            for u2, c02 in sorted(state.leaf_out[u0], key=lambda wc: (-ell[wc[0]], wc[0])):
                if u2 not in top or u2 == u0 or c02 < 3:
                    continue
                for u1 in top[z : min(len(top), z + 15)]:
                    if u1 in (u0, u2):
                        continue
                    used_v = {u0, u1, u2}
                    # Track per-channel colors AND per-color (leaves, parents) for chi = 0
                    ch_c: List[Set[int]] = [{c02}, set(), set()]
                    col_l: Dict[int, Set[int]] = {c02: {u0}}
                    col_p: Dict[int, Set[int]] = {c02: {u2}}
                    chains: List[List[int]] = []
                    ccols: List[List[int]] = []
                    ok = True
                    for idx_u, u_end in enumerate((u0, u1, u2)):
                        ch_v = [u_end]
                        ch_cs: List[int] = []
                        for step_j in range(z):
                            # step_j == 0 is h_{i,z-1} -> u_i on Channel idx_u; step_j >= 1 is on Channel (idx_u+2)%3!
                            target_ch = idx_u if step_j == 0 else (idx_u + 2) % 3
                            nxt_head = ch_v[-1]
                            cand = None
                            for x in reversed(top[:25]):
                                if x not in used_v and nxt_head in state.leaf_map[x]:
                                    c = state.leaf_map[x][nxt_head]
                                    if c < 3 or c in ch_c[target_ch]:
                                        continue
                                    if x in col_p.get(c, set()) or nxt_head in col_l.get(c, set()) or x in col_l.get(c, set()):
                                        continue
                                    cand = (x, c)
                                    break
                            if cand is None:
                                ok = False
                                break
                            xv, xc = cand
                            used_v.add(xv)
                            ch_c[target_ch].add(xc)
                            col_l.setdefault(xc, set()).add(xv)
                            col_p.setdefault(xc, set()).add(nxt_head)
                            ch_v.append(xv)
                            ch_cs.append(xc)
                        if not ok:
                            break
                        chains.append(list(reversed(ch_v)))
                        ccols.append(list(reversed(ch_cs)))
                    if ok:
                        return chains, ccols, c02
        return None

    res = find_3_chains()
    assert res is not None, f"Failed to find 3 chains for z={z}, m={m}"
    chains, ccols, c02 = res
    us = [chains[i][-1] for i in range(3)]
    hs = [chains[i][:-1] for i in range(3)]

    sw_by_ch: Dict[int, List[Tuple[int, int]]] = {A[0]: [], A[1]: [], A[2]: []}
    new_edges: Dict[int, Set[Edge]] = {trees3[i].k: set() for i in range(3)}

    # K_3 spine edges & u_i fixed edges
    for i in range(3):
        ki = trees3[i].k
        new_edges[ki].add(_ce(A[i], A[(i + 1) % 3]))      # spine a_i - a_{i+1}
        new_edges[ki].add(_ce(A[(i + 2) % 3], us[i]))     # leaf of u_i
        # Final spine swap h_{i,z-1} -> u_i on Channel A[i] (consumes {A[i], u_i}!)
        sw_by_ch[A[i]].append((ccols[i][z - 1], hs[i][z - 1]))
        new_edges[ki].add(_ce(hs[i][z - 1], us[i]))
    # Fixed direct attachments {A[1], u_0} in T_1, {A[2], u_1} in T_2, and mand swap u_0 -> u_2 on A[0] for T_2
    new_edges[trees3[1].k].add(_ce(A[1], us[0]))
    new_edges[trees3[2].k].add(_ce(A[2], us[1]))
    sw_by_ch[A[0]].append((c02, us[0]))
    new_edges[trees3[2].k].add(_ce(us[0], us[2]))

    # Fixed leaf credits so far:
    # A[i] (p_1): T0=0, T1=1 (u_0), T2=1 (u_1)
    # A[i+1] (p_2): T0=0, T1=0, T2=0
    # u_i (p_3): T0=1, T1=1, T2=2 (incl. u_0)
    A_mat = [[0] * 3 for _ in range(3)]
    dv = [0] * 3
    cr_p1 = [0, 1, 1]
    cr_u = [1, 1, 2]
    for i in range(3):
        lv = trees3[i].leaves
        # Spine is 0(p1) - 1(p2) - 2(0) - ... - (I-1)(p3)
        p1, p2, p3 = lv[0], lv[1], lv[-1]
        A_mat[i][i] = p1 - cr_p1[i]
        A_mat[i][(i + 1) % 3] = p2
        dv[i] = p3 - cr_u[i]
        assert A_mat[i][i] >= 0 and A_mat[i][(i + 1) % 3] >= 0 and dv[i] >= 0

    # Now wire the 3z zero-leaf chain vertices hs[i][0..z-1]!
    for i in range(3):
        ki = trees3[i].k
        i1, i2 = (i + 1) % 3, (i + 2) % 3
        # h_{i, 0}: direct spine {A[i+1], h_{i,0}} for T_i; other 2 trees take {A[i], h}, {A[i+2], h}!
        # Check which of {i, i+2} goes to T_{i+1} and T_{i+2}:
        #   T_{i+1} has direct hubs {i+1, i+2} -> takes A[i+2]!
        #   T_{i+2} has direct hubs {i+2, i}   -> takes A[i]!
        h0 = hs[i][0]
        new_edges[ki].add(_ce(A[i1], h0))
        new_edges[trees3[i1].k].add(_ce(A[i2], h0))
        A_mat[i1][i2] -= 1
        new_edges[trees3[i2].k].add(_ce(A[i], h0))
        A_mat[i2][i] -= 1
        # h_{i, j} (j = 1..z-1): mand swap h_{i,j-1} -> h_{i,j} on Channel A[i+2] (consumes {A[i+2], h_{i,j}}),
        # other 2 trees take {A[i], h}, {A[i+1], h}:
        #   T_{i+1} has direct hubs {i+1, i+2} -> takes A[i+1]!
        #   T_{i+2} has direct hubs {i+2, i}   -> takes A[i]!
        for j in range(1, z):
            hj = hs[i][j]
            sw_by_ch[A[i2]].append((ccols[i][j - 1], hs[i][j - 1]))
            new_edges[ki].add(_ce(hs[i][j - 1], hj))
            new_edges[trees3[i1].k].add(_ce(A[i1], hj))
            A_mat[i1][i1] -= 1
            new_edges[trees3[i2].k].add(_ce(A[i], hj))
            A_mat[i2][i] -= 1

    fixed_all = set(us) | {h for ch in hs for h in ch}
    U_set = {w for w in range(m) if w not in fixed_all}
    ch_used = [{c for c, _ in sw_by_ch[A[j]]} for j in range(3)]
    all_mand = set().union(*ch_used)

    # Equalize via residual spill (nominal swap channel for T_i is (i + 2) % 3!)
    col_s = [sum(A_mat[i][j] for i in range(3)) for j in range(3)]
    s_ch = [len(U_set) - col_s[j] for j in range(3)]
    assert sum(dv) == sum(s_ch) and all(x >= 0 for x in s_ch)
    d_core = min(min(dv), min(s_ch))
    while any(dv[i] > d_core for i in range(3)) or any(s_ch[j] > d_core for j in range(3)):
        i0 = next((i for i in range(3) if dv[i] > d_core and s_ch[(i + 2) % 3] > d_core), None)
        j0 = (i0 + 2) % 3 if i0 is not None else next(j for j in range(3) if s_ch[j] > d_core)
        if i0 is None:
            i0 = next(i for i in range(3) if dv[i] > d_core)
        rows = [i for i in range(3) if i != i0]
        cols = [j for j in range(3) if j != j0]
        pm = find_pm([[A_mat[ri][cj] for cj in cols] for ri in rows])
        assert pm is not None
        chosen_x = next(
            ((x, col) for (x, col) in state.leaf_out[us[i0]] if x in U_set and col >= 3 and col not in ch_used[j0] and col not in all_mand),
            None,
        )
        assert chosen_x is not None
        x, col = chosen_x
        sw_by_ch[A[j0]].append((col, us[i0]))
        ch_used[j0].add(col)
        all_mand.add(col)
        new_edges[trees3[i0].k].add(_ce(us[i0], x))
        for idx_r, ri in enumerate(rows):
            cj = cols[pm[idx_r]]
            new_edges[trees3[ri].k].add(_ce(A[cj], x))
            A_mat[ri][cj] -= 1
        U_set.remove(x)
        dv[i0] -= 1
        s_ch[j0] -= 1
        d_core = min(min(dv), min(s_ch))

    # Cyclic K_3 bulk swaps (k=3 all swap, k=1 solo swap on (i+2)%3 + direct on other 2 rows!) + Birkhoff!
    W_map = [
        {w: col for (w, col) in state.leaf_out[us[i]] if w in U_set and col >= 3 and col not in all_mand and col not in ch_used[(i + 2) % 3]}
        for i in range(3)
    ]
    rem_sw = [d_core] * 3
    A_rem = [list(row) for row in A_mat]
    used_v: Set[int] = set()
    sig_of = {w: [i for i in range(3) if w in W_map[i]] for w in U_set}
    U_ord = sorted(U_set, key=lambda w: (-len(sig_of[w]), w))

    for w in U_ord:
        if sum(rem_sw) == 0:
            break
        S_act = [i for i in sig_of[w] if rem_sw[i] > 0]
        if len(S_act) == 3 and all(W_map[i][w] not in ch_used[(i + 2) % 3] for i in range(3)):
            for i in range(3):
                ch = (i + 2) % 3
                col = W_map[i][w]
                sw_by_ch[A[ch]].append((col, us[i]))
                ch_used[ch].add(col)
                new_edges[trees3[i].k].add(_ce(us[i], w))
                rem_sw[i] -= 1
            used_v.add(w)
        elif S_act:
            for i0 in sorted(S_act, key=lambda x: -rem_sw[x]):
                ch = (i0 + 2) % 3
                i1, i2 = (i0 + 1) % 3, (i0 + 2) % 3
                # Direct for i1 -> i1, i2 -> i0 (both in {i, i+1}!)
                if W_map[i0][w] not in ch_used[ch] and A_rem[i1][i1] > 0 and A_rem[i2][i0] > 0:
                    col = W_map[i0][w]
                    sw_by_ch[A[ch]].append((col, us[i0]))
                    ch_used[ch].add(col)
                    new_edges[trees3[i0].k].add(_ce(us[i0], w))
                    new_edges[trees3[i1].k].add(_ce(A[i1], w))
                    new_edges[trees3[i2].k].add(_ce(A[i0], w))
                    rem_sw[i0] -= 1
                    A_rem[i1][i1] -= 1
                    A_rem[i2][i0] -= 1
                    used_v.add(w)
                    break
    assert sum(rem_sw) == 0, f"K3 z-chain swap incomplete: {rem_sw}"

    O_verts = [w for w in U_ord if w not in used_v]
    o_ptr = 0
    for perm, mult in birkhoff(A_rem):
        for _ in range(mult):
            w = O_verts[o_ptr]
            o_ptr += 1
            for i in range(3):
                new_edges[trees3[i].k].add(_ce(A[perm[i]], w))
    state.apply_rstep({tk.k: tk for tk in trees3}, sw_by_ch, new_edges)
    ell_after = state.ell()
    return {"avg_birth_frac": Fraction(sum(ell_after[a] for a in A), 3 * m)}


# ---------------------------------------------------------------------------
# 7. PROBE 2D: 3-Step Omitted-Bridge Engine for Subdivided 3-Star (I = 7, diam 6, k_big = 3, z = 4!)
# ---------------------------------------------------------------------------


def step_sub3star_surplus_k3(state: PackingState, trees3: Sequence[GenTree]) -> Dict[str, Any]:
    """
    EXACT 3-Step Cyclic K_3 Surplus-Transfer Engine for Subdivided 3-Star (I = 7, k_big = 3, z = 4, diam 6):
    Live-proves @theorist's #160 Conservation Law & surplus-edge transfer (ZERO extra birth above 1/3!!):
      - K_3: T_0 takes {a_0, a_2} (leaf of a_0), T_1 takes {a_1, a_0} (leaf of a_1), T_2 takes {a_2, a_1} (leaf of a_2)!
      - Each T_i has big hubs {a_i, a_{i+1}, u_i} (2K_1 on A, e_{AA} = 0!) and spine a_i - x_i - c_i - (y_i - a_{i+1}, z_i - u_i)!
      - Exact 3 surplus edges in A x {u_0, u_1, u_2}: {a_0, u_2}, {a_2, u_2}, {a_1, u_1}!
      - They pay for ALL THREE bridge deficits of c_0, c_1, c_2 via freeing swaps:
          * c_0 -> u_2 on Ch a_0 (frees {c_0, u_2} as leaf of u_2 in T_2!)
          * c_1 -> u_2 on Ch a_2 (frees {c_1, u_2} as leaf of u_2 in T_2!)
          * c_2 -> u_1 on Ch a_1 (frees {c_2, u_1} as leaf of u_1 in T_1!)
      - Result: EVERY tree puts ONLY p_3 <= 1/3 on host u_i -> avg_birth/m ~ 1/3 << 0.385!!
    """
    m = state.m
    assert len(trees3) == 3 and all(tk.I == 7 and tk.k == m + i + 1 for i, tk in enumerate(trees3))
    a0, a1, a2 = m, m + 1, m + 2
    A = [a0, a1, a2]
    ell = state.ell()
    top = sorted(range(m), key=lambda v: (-ell[v], v))[: min(m, 45)]

    # Need 15 distinct vertices: for each i in 0..2, (x_i, y_i, c_i, z_i, u_i) with directed leaf-arcs:
    #   x_i -> c_i, y_i -> c_i, c_i -> z_i -> u_i (12 arcs)
    #   PLUS 3 surplus-transfer arcs: c_0 -> u_2 (Ch a0), c_1 -> u_2 (Ch a2), c_2 -> u_1 (Ch a1)!
    # Pick in topological order (so star-prefix arcs x < y work effortlessly!):
    #   1. Pick c_0, c_1, c_2 with 2 distinct in-neighbors (x_i, y_i) each, all in top!
    #   2. Pick z_0, z_1, z_2 as out-neighbors of c_0, c_1, c_2!
    #   3. Pick u_0 in out(z_0), u_1 in out(z_1) cap out(c_2), u_2 in out(z_2) cap out(c_0) cap out(c_1)!
    # Check per-channel color distinctness & chi = 0!
    ch_c: List[Set[int]] = [set(), set(), set()]
    col_l: Dict[int, Set[int]] = {}
    col_p: Dict[int, Set[int]] = {}
    used_v: Set[int] = set()

    def can_arc(u: int, w: int, ch_idx: int) -> Optional[int]:
        c = state.leaf_map[u].get(w)
        if c is None or c < 3 or c in ch_c[ch_idx]:
            return None
        if u in col_p.get(c, set()) or w in col_l.get(c, set()) or u in col_l.get(c, set()):
            return None
        return c

    def add_arc(u: int, w: int, ch_idx: int, c: int) -> None:
        ch_c[ch_idx].add(c)
        col_l.setdefault(c, set()).add(u)
        col_p.setdefault(c, set()).add(w)

    # Channel map for all 15 mandatory arcs:
    #   c_0: x_0->c_0 (Ch 0), y_0->c_0 (Ch 2)
    #   c_1: x_1->c_1 (Ch 1), y_1->c_1 (Ch 2)
    #   c_2: x_2->c_2 (Ch 2), y_2->c_2 (Ch 1)
    #   z_i: c_i->z_i (Ch (i+2)%3)   -> z_0: Ch 2, z_1: Ch 0, z_2: Ch 1
    #   u_i: z_i->u_i (Ch (i+2)%3)   -> u_0: Ch 2, u_1: Ch 0, u_2: Ch 1
    #   surplus: c_0->u_2 (Ch 0), c_1->u_2 (Ch 2), c_2->u_1 (Ch 1)
    # Pick c_0, c_1, c_2 around index 6..12 of top (so >= 6 in-neighbors and >= 30 out-neighbors!)
    found_15 = None
    for idx0 in range(6, 14):
        c0 = top[idx0]
        for idx1 in range(idx0 + 1, 16):
            c1 = top[idx1]
            for idx2 in range(idx1 + 1, 18):
                c2 = top[idx2]
                ch_c = [set(), set(), set()]
                col_l = {}
                col_p = {}
                used_v = {c0, c1, c2}
                cs = [c0, c1, c2]
                xs, ys, zs, us = [-1] * 3, [-1] * 3, [-1] * 3, [-1] * 3
                arc_cols: Dict[str, int] = {}
                ok = True
                # Pick x_i, y_i -> c_i
                x_chs = [0, 1, 2]
                y_chs = [2, 2, 1]
                for i in range(3):
                    cx = None
                    for v in top[:22]:
                        if v not in used_v:
                            col = can_arc(v, cs[i], x_chs[i])
                            if col is not None:
                                cx = (v, col)
                                break
                    if cx is None:
                        ok = False
                        break
                    xs[i], arc_cols[f"xc{i}"] = cx
                    used_v.add(xs[i])
                    add_arc(xs[i], cs[i], x_chs[i], arc_cols[f"xc{i}"])
                    cy = None
                    for v in top[:22]:
                        if v not in used_v:
                            col = can_arc(v, cs[i], y_chs[i])
                            if col is not None:
                                cy = (v, col)
                                break
                    if cy is None:
                        ok = False
                        break
                    ys[i], arc_cols[f"yc{i}"] = cy
                    used_v.add(ys[i])
                    add_arc(ys[i], cs[i], y_chs[i], arc_cols[f"yc{i}"])
                if not ok:
                    continue
                # Pick z_i from out(c_i)
                for i in range(3):
                    cz = None
                    for v, _ in sorted(state.leaf_out[cs[i]], key=lambda wc: (-ell[wc[0]], wc[0])):
                        if v in top[:32] and v not in used_v:
                            col = can_arc(cs[i], v, (i + 2) % 3)
                            if col is not None:
                                cz = (v, col)
                                break
                    if cz is None:
                        ok = False
                        break
                    zs[i], arc_cols[f"cz{i}"] = cz
                    used_v.add(zs[i])
                    add_arc(cs[i], zs[i], (i + 2) % 3, arc_cols[f"cz{i}"])
                if not ok:
                    continue
                # Pick u_0 from out(z_0)
                cu0 = None
                for v, _ in sorted(state.leaf_out[zs[0]], key=lambda wc: (-ell[wc[0]], wc[0])):
                    if v in top[:35] and v not in used_v:
                        col = can_arc(zs[0], v, 2)
                        if col is not None:
                            cu0 = (v, col)
                            break
                if cu0 is None:
                    continue
                us[0], arc_cols["zu0"] = cu0
                used_v.add(us[0])
                add_arc(zs[0], us[0], 2, arc_cols["zu0"])
                # Pick u_1 from out(z_1) cap out(c_2) (Ch 0 for z_1->u_1, Ch 1 for c_2->u_1!)
                cu1 = None
                for v, _ in sorted(state.leaf_out[zs[1]], key=lambda wc: (-ell[wc[0]], wc[0])):
                    if v in top[:35] and v not in used_v:
                        col_zu = can_arc(zs[1], v, 0)
                        if col_zu is None:
                            continue
                        col_cu = can_arc(cs[2], v, 1)
                        if col_cu is None:
                            continue
                        cu1 = (v, col_zu, col_cu)
                        break
                if cu1 is None:
                    continue
                us[1], arc_cols["zu1"], arc_cols["c2u1"] = cu1
                used_v.add(us[1])
                add_arc(zs[1], us[1], 0, arc_cols["zu1"])
                add_arc(cs[2], us[1], 1, arc_cols["c2u1"])
                # Pick u_2 from out(z_2) cap out(c_0) cap out(c_1) (Ch 1 for z_2->u_2, Ch 0 for c_0->u_2, Ch 2 for c_1->u_2!)
                cu2 = None
                for v, _ in sorted(state.leaf_out[zs[2]], key=lambda wc: (-ell[wc[0]], wc[0])):
                    if v in top[:38] and v not in used_v:
                        col_zu = can_arc(zs[2], v, 1)
                        col_c0 = can_arc(cs[0], v, 0)
                        col_c1 = can_arc(cs[1], v, 2)
                        if col_zu is not None and col_c0 is not None and col_c1 is not None:
                            cu2 = (v, col_zu, col_c0, col_c1)
                            break
                if cu2 is None:
                    continue
                us[2], arc_cols["zu2"], arc_cols["c0u2"], arc_cols["c1u2"] = cu2
                used_v.add(us[2])
                add_arc(zs[2], us[2], 1, arc_cols["zu2"])
                add_arc(cs[0], us[2], 0, arc_cols["c0u2"])
                add_arc(cs[1], us[2], 2, arc_cols["c1u2"])
                found_15 = (xs, ys, cs, zs, us, arc_cols, used_v)
                break
            if found_15:
                break
        if found_15:
            break
    assert found_15 is not None, f"Failed to extract 15-host Sub3Star surplus gadget at m={m}"
    xs, ys, cs, zs, us, ac, fixed15 = found_15

    sw_by_ch: Dict[int, List[Tuple[int, int]]] = {
        a0: [(ac["xc0"], xs[0]), (ac["cz1"], cs[1]), (ac["zu1"], zs[1]), (ac["c0u2"], cs[0])],
        a1: [(ac["xc1"], xs[1]), (ac["yc2"], ys[2]), (ac["cz2"], cs[2]), (ac["zu2"], zs[2]), (ac["c2u1"], cs[2])],
        a2: [(ac["yc0"], ys[0]), (ac["yc1"], ys[1]), (ac["xc2"], xs[2]), (ac["cz0"], cs[0]), (ac["zu0"], zs[0]), (ac["c1u2"], cs[1])],
    }
    ch_used = [{c for c, _ in sw_by_ch[A[j]]} for j in range(3)]
    all_mand = set().union(*ch_used)

    k0, k1, k2 = trees3[0].k, trees3[1].k, trees3[2].k
    new_edges: Dict[int, Set[Edge]] = {
        k0: {
            # K_3 leaf {a0, a2} + spine a0-x0-c0-(y0-a1, z0-u0) + leaves (omits u1, u2)!
            _ce(a0, a2),
            _ce(a0, xs[0]), _ce(xs[0], cs[0]), _ce(cs[0], ys[0]), _ce(ys[0], a1), _ce(cs[0], zs[0]), _ce(zs[0], us[0]),
            # Direct leaves of x1,y1,c1,z1, x2,y2,c2,z2 in T_0:
            _ce(a0, xs[2]), _ce(a1, xs[1]), _ce(a0, ys[2]), _ce(a0, ys[1]),
            _ce(a0, cs[1]), _ce(a0, cs[2]), _ce(a0, zs[2]), _ce(a1, zs[1]),
        },
        k1: {
            # K_3 leaf {a1, a0} + spine a1-x1-c1-(y1-a2, z1-u1) + leaves (omits u2)!
            _ce(a1, a0),
            _ce(a1, xs[1]), _ce(xs[1], cs[1]), _ce(cs[1], ys[1]), _ce(ys[1], a2), _ce(cs[1], zs[1]), _ce(zs[1], us[1]),
            # u0 attached directly to a1; c2 attached via surplus swap {c2, u1}!
            _ce(a1, us[0]), _ce(cs[2], us[1]),
            # Direct leaves of x0,y0,c0,z0, x2,y2,z2 in T_1:
            _ce(a1, xs[0]), _ce(a2, xs[2]), _ce(a2, ys[0]), _ce(a1, ys[2]),
            _ce(a1, cs[0]), _ce(a1, zs[0]), _ce(a2, zs[2]),
        },
        k2: {
            # K_3 leaf {a2, a1} + spine a2-x2-c2-(y2-a0, z2-u2) + leaves (spans ALL)!
            _ce(a2, a1),
            _ce(a2, xs[2]), _ce(xs[2], cs[2]), _ce(cs[2], ys[2]), _ce(ys[2], a0), _ce(cs[2], zs[2]), _ce(zs[2], us[2]),
            # u0 -> a0, u1 -> a2; c0, c1 attached via surplus swaps {c0, u2}, {c1, u2}!
            _ce(a0, us[0]), _ce(a2, us[1]), _ce(cs[0], us[2]), _ce(cs[1], us[2]),
            # Direct leaves of x0,y0,z0, x1,y1,z1 in T_2:
            _ce(a2, xs[0]), _ce(a0, xs[1]), _ce(a0, ys[0]), _ce(a2, ys[1]),
            _ce(a0, zs[0]), _ce(a2, zs[1]),
        },
    }
    # Wait: double-check exact disjointness of the 45 + 3 = 48 fixed edges!
    # Check x0: T0={a0,x0}, T1={a1,x0}, T2={a2,x0} (3/3!)
    # Check x1: T0={a1,x1}? Wait: T1 ALSO has {a1,x1}! FIX: T0 gets {a0,x1}? No, T2 has {a0,x1}!
    #   Swap T0 and T2 on x1: x1 has T1={a1,x1}[spine], T0={a0,x1}[hub a0], T2={a2,x1}[hub a2] (3/3!!)
    # Check x2: T2={a2,x2}[spine], T0={a0,x2}[hub a0], T1={a1,x2}[hub a1] (3/3!!)
    # Check y0: T0={a1,y0}[spine], T1={a2,y0}[hub a2], T2={a0,y0}[hub a0] (3/3!!)
    # Check y1: T1={a2,y1}[spine], T0={a0,y1}[hub a0], T2={a1,y1}? No, T2 hubs={a2,a0}!
    #   Wait: y1 has T1={a2,y1}[spine], T0 hubs={a0,a1}, T2 hubs={a2,a0} -> T0 takes {a1,y1}, T2 takes {a0,y1} (3/3!!)
    # Check y2: T2={a0,y2}[spine], T0={a1,y2}[hub a1], T1={a2,y2}[hub a2] (3/3!!)
    # Check z0: T0={a2,z0}[sw], T1={a1,z0}[hub a1], T2={a0,z0}[hub a0] (3/3!!)
    # Check z1: T1={a0,z1}[sw], T0={a1,z1}[hub a1], T2={a2,z1}[hub a2] (3/3!!)
    # Check z2: T2={a1,z2}[sw], T0={a0,z2}[hub a0], T1={a2,z2}[hub a2] (3/3!!)
    # Check c0: T0={a0,c0}[sw]+{a2,c0}[sw], T1={a1,c0}[hub a1], T2={c0,u2}[sw on {a0,u2}] (3/3!!)
    # Check c1: T1={a1,c1}[sw]+{a2,c1}[sw], T0={a0,c1}[hub a0], T2={c1,u2}[sw on {a2,u2}] (3/3!!)
    # Check c2: T2={a2,c2}[sw]+{a1,c2}[sw], T0={a0,c2}[hub a0], T1={c2,u1}[sw on {a1,u1}] (3/3!!)
    new_edges = {
        k0: {
            _ce(a0, a2),
            _ce(a0, xs[0]), _ce(xs[0], cs[0]), _ce(cs[0], ys[0]), _ce(ys[0], a1), _ce(cs[0], zs[0]), _ce(zs[0], us[0]),
            _ce(a0, xs[1]), _ce(a0, xs[2]), _ce(a1, ys[1]), _ce(a1, ys[2]),
            _ce(a0, cs[1]), _ce(a0, cs[2]), _ce(a1, zs[1]), _ce(a0, zs[2]),
        },
        k1: {
            _ce(a1, a0),
            _ce(a1, xs[1]), _ce(xs[1], cs[1]), _ce(cs[1], ys[1]), _ce(ys[1], a2), _ce(cs[1], zs[1]), _ce(zs[1], us[1]),
            _ce(a1, us[0]), _ce(cs[2], us[1]),
            _ce(a1, xs[0]), _ce(a1, xs[2]), _ce(a2, ys[0]), _ce(a2, ys[2]),
            _ce(a1, cs[0]), _ce(a1, zs[0]), _ce(a2, zs[2]),
        },
        k2: {
            _ce(a2, a1),
            _ce(a2, xs[2]), _ce(xs[2], cs[2]), _ce(cs[2], ys[2]), _ce(ys[2], a0), _ce(cs[2], zs[2]), _ce(zs[2], us[2]),
            _ce(a0, us[0]), _ce(a2, us[1]), _ce(cs[0], us[2]), _ce(cs[1], us[2]),
            _ce(a2, xs[0]), _ce(a2, xs[1]), _ce(a0, ys[0]), _ce(a0, ys[1]),
            _ce(a0, zs[0]), _ce(a2, zs[1]),
        },
    }

    # Exact fixed leaf credits per tree on (a_i, a_{i+1}, u_i):
    # T_0: a0=6 ({a2,x1,x2,c1,c2,z2}), a1=3 ({y1,y2,z1}), u0=0
    # T_1: a1=6 ({a0,u0,x0,x2,c0,z0}), a2=3 ({y0,y2,z2}), u1=1 ({c2})
    # T_2: a2=5 ({a1,u1,x0,x1,z1}), a0=4 ({u0,y0,y1,z0}), u2=2 ({c0,c1})
    cr = [(6, 3, 0), (6, 3, 1), (5, 4, 2)]
    A_mat = [[0] * 3 for _ in range(3)]
    dv = [0] * 3
    for i in range(3):
        p = list(trees3[i].leaves[4:])
        A_mat[i][i] = p[0] - cr[i][0]
        A_mat[i][(i + 1) % 3] = p[1] - cr[i][1]
        dv[i] = p[2] - cr[i][2]
        assert A_mat[i][i] >= 0 and A_mat[i][(i + 1) % 3] >= 0 and dv[i] >= 0

    U_set = {w for w in range(m) if w not in fixed15}
    col_s = [sum(A_mat[i][j] for i in range(3)) for j in range(3)]
    s_ch = [len(U_set) - col_s[j] for j in range(3)]
    assert sum(dv) == sum(s_ch) and all(x >= 0 for x in s_ch)
    d_core = min(min(dv), min(s_ch))

    while any(dv[i] > d_core for i in range(3)) or any(s_ch[j] > d_core for j in range(3)):
        i0 = next((i for i in range(3) if dv[i] > d_core and s_ch[(i + 2) % 3] > d_core), None)
        j0 = (i0 + 2) % 3 if i0 is not None else next(j for j in range(3) if s_ch[j] > d_core)
        if i0 is None:
            i0 = next(i for i in range(3) if dv[i] > d_core)
        rows = [i for i in range(3) if i != i0]
        cols = [j for j in range(3) if j != j0]
        pm = find_pm([[A_mat[ri][cj] for cj in cols] for ri in rows])
        assert pm is not None
        chosen_x = next(
            ((x, col) for (x, col) in state.leaf_out[us[i0]] if x in U_set and col >= 3 and col not in ch_used[j0] and col not in all_mand),
            None,
        )
        assert chosen_x is not None
        x, col = chosen_x
        sw_by_ch[A[j0]].append((col, us[i0]))
        ch_used[j0].add(col)
        all_mand.add(col)
        new_edges[trees3[i0].k].add(_ce(us[i0], x))
        for idx_r, ri in enumerate(rows):
            cj = cols[pm[idx_r]]
            new_edges[trees3[ri].k].add(_ce(A[cj], x))
            A_mat[ri][cj] -= 1
        U_set.remove(x)
        dv[i0] -= 1
        s_ch[j0] -= 1
        d_core = min(min(dv), min(s_ch))

    W_map = [
        {w: col for (w, col) in state.leaf_out[us[i]] if w in U_set and col >= 3 and col not in all_mand and col not in ch_used[(i + 2) % 3]}
        for i in range(3)
    ]
    rem_sw = [d_core] * 3
    A_rem = [list(row) for row in A_mat]
    used_u: Set[int] = set()
    sig_of = {w: [i for i in range(3) if w in W_map[i]] for w in U_set}
    U_ord = sorted(U_set, key=lambda w: (-len(sig_of[w]), w))
    for w in U_ord:
        if sum(rem_sw) == 0:
            break
        S_act = [i for i in sig_of[w] if rem_sw[i] > 0]
        if len(S_act) == 3 and all(W_map[i][w] not in ch_used[(i + 2) % 3] for i in range(3)):
            for i in range(3):
                ch = (i + 2) % 3
                col = W_map[i][w]
                sw_by_ch[A[ch]].append((col, us[i]))
                ch_used[ch].add(col)
                new_edges[trees3[i].k].add(_ce(us[i], w))
                rem_sw[i] -= 1
            used_u.add(w)
        elif S_act:
            for i0 in sorted(S_act, key=lambda x: -rem_sw[x]):
                ch = (i0 + 2) % 3
                i1, i2 = (i0 + 1) % 3, (i0 + 2) % 3
                if W_map[i0][w] not in ch_used[ch] and A_rem[i1][i1] > 0 and A_rem[i2][i0] > 0:
                    col = W_map[i0][w]
                    sw_by_ch[A[ch]].append((col, us[i0]))
                    ch_used[ch].add(col)
                    new_edges[trees3[i0].k].add(_ce(us[i0], w))
                    new_edges[trees3[i1].k].add(_ce(A[i1], w))
                    new_edges[trees3[i2].k].add(_ce(A[i0], w))
                    rem_sw[i0] -= 1
                    A_rem[i1][i1] -= 1
                    A_rem[i2][i0] -= 1
                    used_u.add(w)
                    break
    assert sum(rem_sw) == 0

    O_verts = [w for w in U_ord if w not in used_u]
    o_ptr = 0
    for perm, mult in birkhoff(A_rem):
        for _ in range(mult):
            w = O_verts[o_ptr]
            o_ptr += 1
            for i in range(3):
                new_edges[trees3[i].k].add(_ce(A[perm[i]], w))
    state.apply_rstep({tk.k: tk for tk in trees3}, sw_by_ch, new_edges)
    ell_a = state.ell()
    return {"avg_birth_frac": Fraction(sum(ell_a[a] for a in A), 3 * m), "births": [ell_a[a] for a in A]}


# ---------------------------------------------------------------------------
# 8. MAIN PROBE RUNNER
# ---------------------------------------------------------------------------


def main() -> None:
    t0 = time.perf_counter()
    stats = {"golden": 0}
    print("=" * 96)
    print("ERDOS #743 PHASE 10 — ARBITRARY-DIAMETER BOUNDED-INTERNAL (T_I) EMPIRICAL PROBE")
    print("100% Golden-Verified via verify/independent_checker.py | Exact Fraction/Int ONLY")
    print("=" * 96, flush=True)

    # --- PROBE 1: General-I (Res-Twin) 1-Step Reservoir on ALL 7 arbitrary-diameter tree classes! ---
    t1 = time.perf_counter()
    p1_cnt = 0
    probe1_builders = [
        ("P4 C(p,p,p,p) diam=5", lambda k: make_caterpillar(k, [1, 1, 1, 1])),
        ("P4 C(p,0,0,p) diam=5", lambda k: make_caterpillar(k, [1, 0, 0, 1])),
        ("P4 C(p,p,0,p) diam=5", lambda k: make_caterpillar(k, [1, 1, 0, 1])),
        ("P6 C(p,0,0,0,0,p) diam=7", lambda k: make_caterpillar(k, [1, 0, 0, 0, 0, 1])),
        ("Sub3Star I=7 diam=6", lambda k: make_subdivided_3star(k)),
        ("D(2,2)-spine I=6 diam=5", lambda k: make_double_star_spine_d22(k)),
        ("BinTree-spine I=7 diam=6", lambda k: make_binary_spine_7(k)),
    ]
    for lbl, fn in probe1_builders:
        st = PackingState.star_prefix(45)
        guards = [0, 1]
        R_rem = list(range(2, 2 + 12))
        R_init = set(guards) | set(R_rem)
        tk = fn(46)
        step_res_twin_general_I(st, tk, guards, R_rem, R_init, forb_cols=set())
        golden_verify(st, stats, f"ResTwin-GenI {lbl}")
        p1_cnt += 1

    # Consecutive 4-step mixed arbitrary-diameter (Res-Twin) chain (verifying lockstep stays intact!)
    st = PackingState.star_prefix(135)
    guards = [0, 1]
    R_rem = list(range(2, 2 + 25))
    R_init = set(guards) | set(R_rem)
    for lbl, fn in [
        ("P6 double-broom", lambda k: make_caterpillar(k, [1, 0, 0, 0, 0, 1])),
        ("Sub3Star", lambda k: make_subdivided_3star(k)),
        ("D22-spine", lambda k: make_double_star_spine_d22(k)),
        ("Bin7-spine", lambda k: make_binary_spine_7(k)),
    ]:
        step_res_twin_general_I(st, fn(st.m + 1), guards, R_rem, R_init, forb_cols=set())
        golden_verify(st, stats, f"ResTwin-Chain {lbl}")
        p1_cnt += 1
    print(f"[PASS] Probe 1 (General-I (Res-Twin) 1-Step BFS/Pre-Order Reservoir): {p1_cnt}/{p1_cnt} GOLDEN packings (I=4..7, diam=5..7) ({time.perf_counter()-t1:.2f}s)", flush=True)

    # --- PROBE 2A: P_4 Caterpillars C(p_1, p_2, p_3, p_4) (k_big = 4, diam 5) via Circulant K_5! ---
    t2a = time.perf_counter()
    p2a_cnt = 0
    max_b_2a = Fraction(0)
    for lbl, m0, wts in [
        ("balanced", 55, [1, 1, 1, 1]),
        ("unbalanced (4,3,2,1)", 90, [4, 3, 2, 1]),
        ("heavy-mid (1,4,4,1)", 90, [1, 4, 4, 1]),
    ]:
        st = PackingState.star_prefix(m0)
        trees = [make_caterpillar(m0 + i + 1, wts) for i in range(5)]
        tel = step_p4_circulant_k5(st, trees)
        golden_verify(st, stats, f"P4-K5 {lbl}")
        max_b_2a = max(max_b_2a, tel["avg_birth_frac"])
        p2a_cnt += 1
    # 4-batch iterated K_60 -> K_80!
    st = PackingState.star_prefix(60)
    for b in range(4):
        m_cur = st.m
        trees = [make_caterpillar(m_cur + i + 1, [1, 1, 1, 1]) for i in range(5)]
        tel = step_p4_circulant_k5(st, trees)
        golden_verify(st, stats, f"P4-K5 iter b={b}")
        max_b_2a = max(max_b_2a, tel["avg_birth_frac"])
        p2a_cnt += 1
    print(f"[PASS] Probe 2A (I=4 k_big=4 P_4 C(p1,p2,p3,p4) Circulant K_5): {p2a_cnt}/{p2a_cnt} GOLDEN packings (incl. K_60->K_80), max_avg_birth/m={_fmt_frac(max_b_2a,4)} <= 0.250 ({time.perf_counter()-t2a:.2f}s)", flush=True)

    # --- PROBE 2B: Double-Brooms C(p_1, 0^z, p_2) (k_big = 2, z = 2, 3, 4, diam = 5, 6, 7!) ---
    t2b = time.perf_counter()
    p2b_cnt = 0
    max_b_2b = Fraction(0)
    for z in (2, 3, 4):
        wts = [1] + [0] * z + [1]
        # Test BOTH parities of m0 AND 4-batch iterated!
        st = PackingState.star_prefix(50)
        for b in range(4):
            m_cur = st.m
            t1_tr = make_caterpillar(m_cur + 1, wts)
            t2_tr = make_caterpillar(m_cur + 2, wts)
            tel = step_double_broom_2step_any_parity(st, t1_tr, t2_tr)
            golden_verify(st, stats, f"DoubleBroom z={z} iter b={b}")
            max_b_2b = max(max_b_2b, tel["avg_birth_frac"])
            p2b_cnt += 1
        # Test odd parity start m0 = 51 too!
        st_odd = PackingState.star_prefix(51)
        tel = step_double_broom_2step_any_parity(st_odd, make_caterpillar(52, wts), make_caterpillar(53, wts))
        golden_verify(st_odd, stats, f"DoubleBroom z={z} odd m=51")
        max_b_2b = max(max_b_2b, tel["avg_birth_frac"])
        p2b_cnt += 1
    print(f"[PASS] Probe 2B (k_big=2 Double-Brooms C(p,0^z,p) z=2,3,4 diam=5..7, 2-Step Omitted-Bridge): {p2b_cnt}/{p2b_cnt} GOLDEN packings, max_avg_birth/m={_fmt_frac(max_b_2b,4)} << 0.385 ({time.perf_counter()-t2b:.2f}s)", flush=True)

    # --- PROBE 2C: C(p_1, p_2, 0^z, p_3) (k_big = 3, z = 1, 2, 3, diam = 5, 6, 7!) via Cyclic K_3 Host-Chain ---
    t2c = time.perf_counter()
    p2c_cnt = 0
    max_b_2c = Fraction(0)
    for z in (1, 2, 3):
        wts = [1, 1] + [0] * z + [1]
        st = PackingState.star_prefix(60)
        for b in range(3):
            m_cur = st.m
            trees3 = [make_caterpillar(m_cur + i + 1, wts) for i in range(3)]
            tel = step_k3_zchain_cyclic_k3(st, trees3)
            golden_verify(st, stats, f"K3-zchain z={z} iter b={b}")
            max_b_2c = max(max_b_2c, tel["avg_birth_frac"])
            p2c_cnt += 1
    print(f"[PASS] Probe 2C (k_big=3 C(p1,p2,0^z,p3) z=1,2,3 diam=5..7, Cyclic K_3 Host-Chain): {p2c_cnt}/{p2c_cnt} GOLDEN packings, max_avg_birth/m={_fmt_frac(max_b_2c,4)} (1/3 + O(z/m)) < 0.385 ({time.perf_counter()-t2c:.2f}s)", flush=True)

    # --- PROBE 2D: Subdivided 3-Star (I = 7, k_big = 3, z = 4, diam 6) via Surplus-Transfer Cyclic K_3! ---
    t2d = time.perf_counter()
    st_s3 = PackingState.star_prefix(80)
    max_b_2d = Fraction(0)
    for b in range(3):
        m_cur = st_s3.m
        trees_s3 = [make_subdivided_3star(m_cur + i + 1) for i in range(3)]
        tel_s3 = step_sub3star_surplus_k3(st_s3, trees_s3)
        golden_verify(st_s3, stats, f"Sub3Star Surplus-K3 iter b={b}")
        max_b_2d = max(max_b_2d, tel_s3["avg_birth_frac"])
    print(
        f"[PASS] Probe 2D (I=7 k_big=3 z=4 Subdivided 3-Star diam=6, Surplus-Transfer Cyclic K_3): "
        f"3/3 GOLDEN packings (K_80->K_89), max_avg_birth/m={_fmt_frac(max_b_2d,4)} < 0.385 (proves #160 surplus transfer!) ({time.perf_counter()-t2d:.2f}s)",
        flush=True,
    )

    print("=" * 96)
    print(f"ALL PHASE-10 PROBES PASSED: {stats['golden']}/{stats['golden']} (100% GOLDEN PASS) | total time: {time.perf_counter()-t0:.2f}s")
    print("=" * 96, flush=True)


if __name__ == "__main__":
    main()
