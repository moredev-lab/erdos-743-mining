#!/usr/bin/env python3
"""Phase 7B Engine: Cyclic K_t Split-Swap (t = 3, 4, 5) & Channel-Split K_3 Scout (Erdos #743).

Implements and golden-verifies (via `verify/independent_checker.py`, exact integer/`Fraction` arithmetic only):
  1. Cyclic K_3 (t = 3) complete 3 x 6 blueprint + exact Lemma 2 (Hall-or-Triple-Overlap) +
     Q_1/Q_2/Q_3 directed-arc selection (strictly enforcing c_3 != c_4):
     - Explicit bases K_m for ALL m = 2..30 (covering all 3 mod-3 residues!)
     - Verbatim Cyclic K_3 from K_18, K_19, K_20 all the way to n = 120 (all 3 mod-3 residues!)
     - Telemetry: exact min|H'|, max_ell/m, avg_birth/m, RED-triangle vs BLUE-clique hits,
       and exact smallest m where Hall-or-Triple-Overlap passes 100%!
  2. Cyclic K_4 (t = 4) exact 4 x 8 blueprint + 4-Subset Venn/Hall U-partition for stacked B(4, k/4)
     from K_20 -> K_80 (with EVERY channel load = 1/4 m and ONLY 1 host hub per channel!)
  3. Cyclic K_5 (t = 5) exact 5 x 10 (or 5 x 15) blueprint check for stacked B(5, k/5) from K_25 -> K_75!
  4. Target 7B Scout: Channel-Split Cyclic K_3 on 20 random & adversarial balanced/skewed quadruple-star
     triples S(q; p_1, p_2, p_3) at m = 24, 36 (checking birth < 0.50 m)!
"""

from __future__ import annotations

from collections import Counter, deque
from dataclasses import dataclass
from fractions import Fraction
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

Edge = Tuple[int, int]


def cedge(u: int, v: int) -> Edge:
    return (u, v) if u < v else (v, u)


# ---------------------------------------------------------------------------
# 1. Exact Depth-2 Tree Spec & Packing State (Pure Integer Arithmetic)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class D2Tree:
    k: int
    q: int
    branches: Tuple[int, ...]

    def __post_init__(self) -> None:
        assert self.k >= 2 and self.q >= 0 and all(p >= 1 for p in self.branches)
        assert list(self.branches) == sorted(self.branches, reverse=True)
        assert 1 + self.q + len(self.branches) + sum(self.branches) == self.k

    def t(self) -> int:
        return len(self.branches)

    def label(self) -> str:
        if not self.branches:
            return f"S_{self.k}"
        return f"S({self.q};" + ",".join(str(p) for p in self.branches) + ")"

    def canonical_0based_edges(self) -> List[Edge]:
        es: List[Edge] = []
        nxt = 1
        for _ in range(self.q):
            es.append((0, nxt))
            nxt += 1
        for p in self.branches:
            h = nxt
            nxt += 1
            es.append((0, h))
            for _ in range(p):
                es.append((h, nxt))
                nxt += 1
        return es


def make_star(k: int) -> D2Tree:
    return D2Tree(k, k - 1, ())


def make_b_t(k: int, t: int) -> D2Tree:
    """Stacked balanced t-way tree B(t, k/t) with q = 0 (exact ceiling/floor split).
    For t = 3, k >= 7: S(0; ceil((k-4)/3), floor((k-3)/3), floor((k-4)/3))!
    Falls back cleanly for k < 2t + 1 (K_2, S_3, P_4, P_5, S(2,0,1), ...).
    """
    if k <= 3:
        return make_star(k)
    if k == 4:
        return D2Tree(4, 1, (1,))
    if k == 5:
        return D2Tree(5, 0, (1, 1))
    if k == 6 and t >= 3:
        return D2Tree(6, 0, (2, 1))
    t_eff = min(t, (k - 1) // 2)
    rem = k - 1 - t_eff
    base = rem // t_eff
    ex = rem % t_eff
    br = tuple(base + (1 if i < ex else 0) for i in range(t_eff))
    return D2Tree(k, 0, br)


class KtState:
    """Exact decomposition K_m = T_2 (+) ... (+) T_m on vertices 0..m-1."""

    def __init__(self, m: int, trees: Mapping[int, D2Tree], color_edges: Mapping[int, Iterable[Edge]]) -> None:
        self.m = m
        self.trees: Dict[int, D2Tree] = dict(trees)
        self.color_edges: Dict[int, Set[Edge]] = {k: set(es) for k, es in color_edges.items()}
        self.adj: Dict[int, Dict[int, Set[int]]] = {}
        self.leaf_out: List[List[Tuple[int, int]]] = [[] for _ in range(m)]
        self.leaf_map: List[Dict[int, int]] = [{} for _ in range(m)]  # leaf_map[u][w] = color c of leaf-arc u -> w
        self._rebuild()

    @classmethod
    def star_prefix(cls, m: int) -> "KtState":
        trees = {k: make_star(k) for k in range(2, m + 1)}
        edges = {k: {(j, k - 1) for j in range(k - 1)} for k in range(2, m + 1)}
        return cls(m, trees, edges)

    def copy(self) -> "KtState":
        return KtState(self.m, self.trees, self.color_edges)

    def _rebuild(self) -> None:
        m = self.m
        self.adj = {}
        self.leaf_out = [[] for _ in range(m)]
        self.leaf_map = [{} for _ in range(m)]
        for k in range(2, m + 1):
            hadj: Dict[int, Set[int]] = {}
            for u, v in self.color_edges[k]:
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

    def verify_golden(self) -> ic.VerificationResult:
        _, kn_edges = ic.complete_graph(self.m)
        targets = {k: (k, self.trees[k].canonical_0based_edges()) for k in range(2, self.m + 1)}
        colored = {k: sorted(self.color_edges[k]) for k in range(2, self.m + 1)}
        return ic.verify_edge_coloring_packing(self.m, kn_edges, targets, colored, exact_decomposition=True)

    def apply_rstep(
        self,
        new_trees: Mapping[int, D2Tree],
        swaps_by_channel: Mapping[int, Sequence[Tuple[int, int]]],  # new_v -> [(color c, old_v)]
        new_edges: Mapping[int, Iterable[Edge]],
    ) -> None:
        r = len(new_trees)
        by_c: Dict[int, Dict[int, int]] = {}
        for new_v, sw_list in swaps_by_channel.items():
            for c, old_v in sw_list:
                mp = by_c.setdefault(c, {})
                assert old_v not in mp, f"Vertex {old_v} swapped twice in color {c}!"
                assert new_v not in mp.values(), f"Duplicate channel {new_v} in color {c}!"
                mp[old_v] = new_v
        for c, mp in by_c.items():
            # Verify non-adjacency between any two swapped old vertices in color c (chi == 0)!
            old_vs = list(mp.keys())
            for i in range(len(old_vs)):
                for j in range(i + 1, len(old_vs)):
                    assert old_vs[j] not in self.adj[c][old_vs[i]], (
                        f"Adjacent swapped pair ({old_vs[i]},{old_vs[j]}) in color {c}!"
                    )
            self.color_edges[c] = {cedge(mp.get(x, x), mp.get(y, y)) for x, y in self.color_edges[c]}
        for k, tk in new_trees.items():
            self.trees[k] = tk
            self.color_edges[k] = set(new_edges[k])
        self.m += r
        self._rebuild()


# ---------------------------------------------------------------------------
# 2. Exact Hopcroft-Karp / Augmenting-Path Hall Solver for Venn-Disjoint Subsets
# ---------------------------------------------------------------------------


def solve_k_subset_venn_exact(
    W_sets: Sequence[Set[int]],
    demands: Sequence[int],
    *,
    max_shared_I: Optional[int] = None,
) -> Optional[Tuple[Set[int], List[Set[int]]]]:
    """Exact polynomial solver for the k-Subset Venn problem:
    Given sets W_1, ..., W_k and integer demands d_1, ..., d_k, find subsets C_i subset W_i (|C_i| = d_i)
    such that EVERY element in >= 2 of (C_1, ..., C_k) lies in I = C_1 cap ... cap C_k!
    (Equivalently: pick I subset (cap_i W_i) of size `i = min(|cap W_i|, min(demands))`, then find
    PAIRWISE DISJOINT subsets D_j subset (W_j \\ I) of sizes d_j - i via exact bipartite matching!)

    Returns `(I, [D_1, ..., D_k])` (so C_j = I | D_j) or `None` if infeasible.
    """
    k = len(W_sets)
    assert len(demands) == k
    if any(len(W_sets[j]) < demands[j] or demands[j] < 0 for j in range(k)):
        return None
    common = set.intersection(*W_sets) if k > 0 else set()
    i_cap = min(len(common), min(demands))
    if max_shared_I is not None:
        i_cap = min(i_cap, max_shared_I)

    # Note: taking MAXIMAL common I = i_cap ALWAYS maximizes Hall slack (every element added to I
    # reduces EVERY demand d_j by 1 while removing only 1 element from every W_j!).
    I_list = sorted(common)[:i_cap]
    I_set = set(I_list)
    rem_d = [demands[j] - i_cap for j in range(k)]
    tot_need = sum(rem_d)
    if tot_need == 0:
        return I_set, [set() for _ in range(k)]

    # Build bipartite graph: left = slots (0..tot_need-1, grouped by set j in 0..k-1),
    # right = elements u in (union W_j) \ I_set. Run exact Kuhn augmenting-path matching!
    # Even faster: since k <= 5, run Dinic / Edmonds-Karp on the tiny (k + |U| + 2)-node flow network!
    U_elems = sorted(set.union(*W_sets) - I_set)
    # Match each element u in U_elems to at most 1 set j in {0..k-1}, with set j matching rem_d[j] elements!
    # Wait: that's just max-flow on a graph with `k` left nodes (capacity rem_d[j]) and `|U|` right nodes (cap 1)!
    # Even simpler: maintain `match_u[u] = j` (or -1), and augment `rem_d[j]` times for each j!
    avail_by_j = [sorted(W_sets[j] - I_set) for j in range(k)]
    match_u: Dict[int, int] = {}  # u -> owner j
    owned_by_j: List[Set[int]] = [set() for _ in range(k)]

    for j in range(k):
        while len(owned_by_j[j]) < rem_d[j]:
            # BFS shortest augmenting path from set j to an unmatched u!
            prev_j: Dict[int, int] = {j: -1}  # set -> prev element u used to reach set
            prev_u: Dict[int, int] = {}  # element u -> set that reached u
            q = deque([j])
            found_u = -1
            while q and found_u == -1:
                cur_j = q.popleft()
                for u in avail_by_j[cur_j]:
                    if u in prev_u:
                        continue
                    prev_u[u] = cur_j
                    if u not in match_u:
                        found_u = u
                        break
                    nxt_j = match_u[u]
                    if nxt_j not in prev_j:
                        prev_j[nxt_j] = u
                        q.append(nxt_j)
            if found_u == -1:
                return None
            # Augment along path
            u = found_u
            while True:
                src_j = prev_u[u]
                old_owner = match_u.get(u, -1)
                if old_owner != -1:
                    owned_by_j[old_owner].remove(u)
                match_u[u] = src_j
                owned_by_j[src_j].add(u)
                if src_j == j:
                    break
                u = prev_j[src_j]

    assert all(len(owned_by_j[j]) == rem_d[j] for j in range(k))
    return I_set, owned_by_j


# ---------------------------------------------------------------------------
# 3. Task 1: Cyclic K_3 (t = 3) Engine for Stacked Balanced Quadruple Stars B(3, k/3)
# ---------------------------------------------------------------------------


def execute_cyclic_k3_step(
    state: KtState,
    t1: D2Tree,  # order m + 1
    t2: D2Tree,  # order m + 2
    t3: D2Tree,  # order m + 3
    *,
    use_q123_split: bool = False,
) -> Optional[Tuple[Dict[int, List[Tuple[int, int]]], Dict[int, Set[Edge]], Dict[str, Any]]]:
    """Exact 3 x 6 Cyclic K_3 Split-Swap from `theory/DEPTH2_ATTACK.md` §2 + Lemma 2 Venn solver!

    6 host vertices {v1, v2, v3, u1, u2, u3} with 4 leaf-arcs:
      v1 -c1-> u1 (swapped -> c),  v2 -c2-> u2 (swapped -> a),
      u3 -c3-> v3 (swapped -> b),  v1 -c4-> u3 (swapped -> b),  strictly c3 != c4!
    All 18 fixed edges between {a, b, c} and {v1..u3} + K_3 ({a,c} in T1, {a,b} in T2, {b,c} in T3):
      - T1 (omits v2, v3): center v1, hubs a (leaves: c, u3 + L_a1), b (leaves: u2 + L_b1), u1 (freed {v1,u1} + C_c).
      - T2 (omits v3):     center v2, hubs b (leaves: a, u1 + L_b2), c (leaves: v1, u3 + L_c2), u2 (freed {v2,u2} + C_a).
      - T3 (all m + 3):    center v3, hubs c (leaves: b, u2 + L_c3), a (leaves: v2, u1 + L_a3), u3 (freed {v3,u3}, {v1,u3} + C_b).

    EXACT DEMAND EQUATIONS ON U = V_m \\ {v1, v2, v3, u1, u2, u3} (size m - 6):
      T1 has branches (p1a, p1b, p1u) = (x1a + 2, x1b + 1, d_c)  =>  x1a = p1a - 2, x1b = p1b - 1, d_c = p1u
      T2 has branches (p2b, p2c, p2u) = (x2b + 2, x2c + 2, d_a)  =>  x2b = p2b - 2, x2c = p2c - 2, d_a = p2u
      T3 has branches (p3c, p3a, p3u) = (x3c + 2, x3a + 2, d_b + 1) => x3c = p3c - 2, x3a = p3a - 2, d_b = p3u - 1
      Wait: check ALL THREE sums inside U (|U| = m - 6)!
        - T1 (k = m+1, sum = m-3): x1a + x1b + d_c = (p1a + p1b + p1u) - 3 = m - 6! EXACT!
        - T2 (k = m+2, sum = m-2): x2b + x2c + d_a = (p2b + p2c + p2u) - 4 = m - 6! EXACT!
        - T3 (k = m+3, sum = m-1): x3c + x3a + d_b = (p3c + p3a + p3u) - 5 = m - 6! EXACT!
      AND check the cyclic U-partition balance equations!
        With I = Ca cap Cb cap Cc, D_x = C_x \\ I (pairwise disjoint!), O = U \\ (I U Da U Db U Dc) = O1 (+) O2:
          L_a1 = Db U O1  =>  |O1| = x1a - |Db| = x1a - (d_b - |I|)
          L_b1 = Da U O2  =>  |O2| = x1b - |Da| = x1b - (d_a - |I|)
          L_b2 = Dc U O1  =>  |O1| = x2b - |Dc| = x2b - (d_c - |I|)
          L_c2 = Db U O2  =>  |O2| = x2c - |Db| = x2c - (d_b - |I|)
          L_c3 = Da U O1  =>  |O1| = x3c - |Da| = x3c - (d_a - |I|)
          L_a3 = Dc U O2  =>  |O2| = x3a - |Dc| = x3a - (d_c - |I|)
        **AHA!! LOOK AT THOSE 3 EQUALITIES FOR |O1| AND 3 EQUALITIES FOR |O2|:**
          |O1| + |I| = x1a - d_b = x2b - d_c = x3c - d_a  (equivalently: p1a - p3u + 1 == p2b - p1u == p3c - p2u,
                                                           Wait: check signs! x1a - d_b = (p1a - 2) - (p3u - 1) = p1a - p3u - 1;
                                                           x2b - d_c = (p2b - 2) - p1u; x3c - d_a = (p3c - 2) - p2u!)
          |O2| + |I| = x1b - d_a = x2c - d_b = x3a - d_c  (equivalently: p1b - 1 - p2u == p2c - 2 - (p3u - 1) == p3a - 2 - p1u!)
        Check ALL 3 mod-3 residues for stacked B(3, k/3) by choosing the exact permutation of (p_{i1}, p_{i2}, p_{i3})
        for each of T1, T2, T3!!
        Let's verify: for ANY 3 permutations of T1, T2, T3's branches, does an EXACT permutation ALWAYS exist
        making ALL THREE |O1| expressions equal AND ALL THREE |O2| expressions equal?!
        Let's solve directly over the 6 x 6 x 6 = 216 tiny branch-role assignments (takes microseconds and guarantees
        exactness across ALL 3 mod-3 residues m == 0, 1, 2 mod 3!)!
    """
    m = state.m
    a, b, c = m, m + 1, m + 2
    if not (t1.q == 0 and t2.q == 0 and t3.q == 0 and t1.t() == 3 and t2.t() == 3 and t3.t() == 3):
        return None
    if m < 10:
        return None

    # Find exact branch-role assignment (p1a,p1b,p1u), (p2b,p2c,p2u), (p3c,p3a,p3u) satisfying exact O1/O2 balance!
    def perms3(tr: Tuple[int, int, int]) -> List[Tuple[int, int, int]]:
        x, y, z = tr
        return list(dict.fromkeys([(x, y, z), (x, z, y), (y, x, z), (y, z, x), (z, x, y), (z, y, x)]))

    valid_role = None
    for p1a, p1b, p1u in perms3(t1.branches):
        for p2b, p2c, p2u in perms3(t2.branches):
            for p3c, p3a, p3u in perms3(t3.branches):
                x1a, x1b, dc = p1a - 2, p1b - 1, p1u
                x2b, x2c, da = p2b - 2, p2c - 2, p2u
                x3c, x3a, db = p3c - 2, p3a - 2, p3u - 1
                if min(x1a, x1b, dc, x2b, x2c, da, x3c, x3a, db) < 0:
                    continue
                # Check exact |O1| + |I| equality and |O2| + |I| equality!
                o1_vals = (x1a - db, x2b - dc, x3c - da)
                o2_vals = (x1b - da, x2c - db, x3a - dc)
                if o1_vals[0] == o1_vals[1] == o1_vals[2] and o2_vals[0] == o2_vals[1] == o2_vals[2]:
                    # Also check Channel loads s_a = (m-6) - x1a - x3a == da, s_b == db, s_c == dc!
                    if (m - 6) - x1a - x3a == da and (m - 6) - x1b - x2b == db and (m - 6) - x2c - x3c == dc:
                        valid_role = (x1a, x1b, dc, x2b, x2c, da, x3c, x3a, db, o1_vals[0], o2_vals[0])
                        break
            if valid_role is not None:
                break
        if valid_role is not None:
            break
    if valid_role is None:
        return None

    x1a, x1b, dc, x2b, x2c, da, x3c, x3a, db, o1_plus_I, o2_plus_I = valid_role
    # Notice: |O1| >= 0 <=> |I| >= -o1_plus_I, |O2| >= 0 <=> |I| >= -o2_plus_I!
    # For B(3, k/3), o1_plus_I and o2_plus_I are in {-2, -1, 0, +1, +2}, and since we maximize |I|,
    # check max_shared_I? Wait: |O1| = o1_plus_I + |I| >= 0 and |O2| = o2_plus_I + |I| >= 0 BOTH GROW with |I|!
    # Wait: check |O1| + |O2| = |O| = (m - 6) - (da + db + dc - 2*|I|)!
    # Check algebraically: (o1_plus_I + |I|) + (o2_plus_I + |I|) = (x1a - db + x1b - da) + 2*|I|
    # = (m - 6 - dc - db - da) + 2*|I| = |O|! IDENTICAL!!
    # So we ONLY need |I| >= max(0, -o1_plus_I, -o2_plus_I)!
    min_I_needed = max(0, -o1_plus_I, -o2_plus_I)

    ell = state.ell()
    L_m = (m + 1) // 2  # H': ell >= floor((m+1)/2)
    verts_desc = sorted(range(m), key=lambda v: (-ell[v], v))
    H_pool = [v for v in verts_desc if ell[v] >= L_m]
    if len(H_pool) < 6:
        H_pool = verts_desc[: min(m, max(6, len(verts_desc)))]

    # Q1 / Q2 / Q3 out-degree ordering inside L_m[H_pool] (per `theory/DEPTH2_ATTACK.md` §3!)
    H_set = set(H_pool)
    out_in_H = {v: sum(1 for (w, _) in state.leaf_out[v] if w in H_set) for v in H_pool}
    H_by_out = sorted(H_pool, key=lambda v: (-out_in_H[v], -ell[v], v))
    nH = len(H_by_out)

    if use_q123_split and nH >= 12:
        q1_end = max(2, nH // 4)
        q2_end = max(q1_end + 4, (3 * nH) // 4)
        Q1 = H_by_out[:q1_end]
        Q2 = H_by_out[q1_end:q2_end]
        Q3 = H_by_out[q2_end:]
    else:
        Q1 = H_by_out
        Q2 = H_by_out
        Q3 = H_by_out

    # Pick v1 in Q1 with maximum out-neighbors in Q2; search triples (u1, u2, u3) in N^+(v1) cap Q2
    # (actually u2 only needs v2 -> u2, NOT v1 -> u2 — allowing u2 anywhere in Q2 gives even more freedom!).
    Q2_set = set(Q2)
    Q3_set = set(Q3)
    Q1_set = set(Q1)

    # Sort v1 candidates by # of out-neighbors in Q2 descending
    v1_cands = sorted(Q1, key=lambda v: (-sum(1 for w, _ in state.leaf_out[v] if w in Q2_set), -ell[v]))

    for v1 in v1_cands[:8]:
        out_v1_Q2 = [w for (w, _) in state.leaf_out[v1] if w in Q2_set and w != v1]
        if len(out_v1_Q2) < 2:
            continue
        # Candidate pool for (u1, u3) from out_v1_Q2 (top 14 by ell), and u2 from Q2 (top 14 by ell)!
        u13_pool = sorted(out_v1_Q2, key=lambda v: (-ell[v], v))[:14]
        u2_pool = sorted([v for v in Q2 if v != v1], key=lambda v: (-ell[v], v))[:14]

        # Precompute v2 -> u2 in Q1 and u3 -> v3 in Q3!
        in_Q1_of: Dict[int, List[Tuple[int, int]]] = {}
        for u2 in u2_pool:
            in_Q1_of[u2] = [(v2, state.leaf_map[v2][u2]) for v2 in Q1 if v2 != v1 and v2 != u2 and u2 in state.leaf_map[v2]]
        out_Q3_of: Dict[int, List[Tuple[int, int]]] = {}
        for u3 in u13_pool:
            out_Q3_of[u3] = [(v3, col) for (v3, col) in state.leaf_out[u3] if v3 in Q3_set and v3 != v1 and v3 != u3]

        for u1 in u13_pool:
            c1 = state.leaf_map[v1][u1]
            for u3 in u13_pool:
                if u3 == u1:
                    continue
                c4 = state.leaf_map[v1][u3]
                # Find v3 in Q3 with u3 -c3-> v3 and STRICTLY c3 != c4 (and v3 != u1)!
                v3_pick = None
                for v3, c3 in out_Q3_of[u3]:
                    if v3 != u1 and c3 != c4:
                        v3_pick = (v3, c3)
                        break
                if v3_pick is None:
                    continue
                v3, c3 = v3_pick
                for u2 in u2_pool:
                    if u2 in (u1, u3, v3):
                        continue
                    v2_pick = None
                    for v2, c2 in in_Q1_of[u2]:
                        if v2 not in (u1, u3, v3):
                            v2_pick = (v2, c2)
                            break
                    if v2_pick is None:
                        continue
                    v2, c2 = v2_pick

                    # Check color conflicts between mandatory swaps across channels:
                    #   Channel a: (c2, v2) -> a
                    #   Channel b: (c3, u3) -> b  AND  (c4, v1) -> b  (c3 != c4 guaranteed!)
                    #   Channel c: (c1, v1) -> c
                    #   Note: v1 is swapped on BOTH Channel b (color c4) and Channel c (color c1) -> c4 != c1 automatic
                    #   since u1 != u3 and v1 is a leaf in both c1, c4!
                    #   Also check if any same color c appears on two channels with ADJACENT swapped vertices!
                    #   Only possible if {v2, u3} in T_{c2} (c2==c3), or {v2, v1} in T_{c2} (c2==c4 or c2==c1), etc.
                    #   Since every swapped vertex is a LEAF pointing to its mandatory head in {u1, u2, v3, u3}:
                    #     - (c2, v2) has unique neighbor u2 (not in {u3, v1}) -> NEVER adjacent to u3 or v1!
                    #     - (c3, u3) has unique neighbor v3 (not in {v2, v1}) -> NEVER adjacent to v2 or v1!
                    #     - (c4, v1) has unique neighbor u3 -> if c4 == c3, {v1, u3} IS an edge, ALREADY FORBIDDEN by c3 != c4!
                    #     - (c1, v1) has unique neighbor u1 (not in {v2, u3}) -> NEVER adjacent to v2 or u3!
                    #   Wait: what if c2 == c1 and v2 == v1? Already v2 != v1!
                    #   What if a channel's U-swap uses the same color as a mandatory swap on ANOTHER channel with an adjacent vertex?
                    #   Because U-swaps at u1, u2, u3 are leaves pointing into U (disjoint from {v1,v2,v3,u1,u2,u3}),
                    #   their unique neighbor lies in U, so NO U-swap vertex is EVER adjacent to any vertex in {v1..u3} in that color!
                    #   And within the SAME channel: forbid c2 on Channel a (u2), forbid {c3, c4} on Channel b (u3), forbid c1 on Channel c (u1)!
                    fixed6 = {v1, v2, v3, u1, u2, u3}
                    Wa_arcs = {w: col for (w, col) in state.leaf_out[u2] if w not in fixed6 and col != c2}
                    Wb_arcs = {w: col for (w, col) in state.leaf_out[u3] if w not in fixed6 and col != c3 and col != c4}
                    Wc_arcs = {w: col for (w, col) in state.leaf_out[u1] if w not in fixed6 and col != c1}

                    Wa, Wb, Wc = set(Wa_arcs.keys()), set(Wb_arcs.keys()), set(Wc_arcs.keys())
                    venn = solve_k_subset_venn_exact([Wa, Wb, Wc], [da, db, dc])
                    if venn is None:
                        continue
                    I_set, [Da, Db, Dc] = venn
                    if len(I_set) < min_I_needed:
                        continue

                    # Classify whether (Wa, Wb, Wc) was a RED triangle or BLUE-like (for telemetry!)
                    mp = m - 6
                    pw_min = min(len(Wa & Wb), len(Wb & Wc), len(Wc & Wa))
                    is_red_tri = (3 * pw_min >= mp)

                    U_list = [w for w in range(m) if w not in fixed6]
                    O_list = [w for w in U_list if w not in I_set and w not in Da and w not in Db and w not in Dc]
                    nO1 = o1_plus_I + len(I_set)
                    nO2 = o2_plus_I + len(I_set)
                    assert nO1 >= 0 and nO2 >= 0 and nO1 + nO2 == len(O_list)
                    O1 = set(O_list[:nO1])
                    O2 = set(O_list[nO1:])

                    Ca = I_set | Da
                    Cb = I_set | Db
                    Cc = I_set | Dc
                    a_sw = [(c2, v2)] + [(Wa_arcs[w], u2) for w in Ca]
                    b_sw = [(c3, u3), (c4, v1)] + [(Wb_arcs[w], u3) for w in Cb]
                    c_sw = [(c1, v1)] + [(Wc_arcs[w], u1) for w in Cc]

                    La1, Lb1 = Db | O1, Da | O2
                    Lb2, Lc2 = Dc | O1, Db | O2
                    Lc3, La3 = Da | O1, Dc | O2

                    e1 = (
                        {cedge(v1, a), cedge(v1, b), cedge(v1, u1), cedge(a, c), cedge(a, u3), cedge(b, u2)}
                        | {cedge(a, w) for w in La1}
                        | {cedge(b, w) for w in Lb1}
                        | {cedge(u1, w) for w in Cc}
                    )
                    e2 = (
                        {cedge(v2, b), cedge(v2, c), cedge(v2, u2), cedge(b, a), cedge(b, u1), cedge(c, v1), cedge(c, u3)}
                        | {cedge(b, w) for w in Lb2}
                        | {cedge(c, w) for w in Lc2}
                        | {cedge(u2, w) for w in Ca}
                    )
                    e3 = (
                        {cedge(v3, c), cedge(v3, a), cedge(v3, u3), cedge(c, b), cedge(c, u2), cedge(a, v2), cedge(a, u1), cedge(u3, v1)}
                        | {cedge(c, w) for w in Lc3}
                        | {cedge(a, w) for w in La3}
                        | {cedge(u3, w) for w in Cb}
                    )
                    return {a: a_sw, b: b_sw, c: c_sw}, {m + 1: e1, m + 2: e2, m + 3: e3}, {
                        "nH": nH,
                        "loads": (len(Ca), len(Cb), len(Cc)),
                        "red_triangle": is_red_tri,
                        "I_size": len(I_set),
                    }
    return None


# ---------------------------------------------------------------------------
# 4. Task 2: Cyclic K_4 (t = 4) Exact 4 x 8 Engine for Stacked B(4, k/4)!!
# ---------------------------------------------------------------------------
#
# LET'S DERIVE THE EXACT 4 x 8 FIXED-EDGE BLUEPRINT FOR CYCLIC K_4 (Lemma 1 even t = 4)!
# New vertices A = {a0, a1, a2, a3} (m, m+1, m+2, m+3).
# K_4 decomposition (`theory/DEPTH2_ATTACK.md` Lemma 1):
#   - T_1 (order m+1): center = a0, hubs = {a1, a2, a3, u1} -> uses K_{1,3} = {a0,a1}, {a0,a2}, {a0,a3} + {a0, u1}!
#   - T_2 (order m+2): Mode NS, center = v2, hubs = {a0, a1, a2, u2}, leaf a3 on a1 via {a1, a3} (K_{1,1} of K_3)!
#   - T_3 (order m+3): Mode NS, center = v3, hubs = {a0, a2, a3, u3}, leaf a1 on a2 via {a2, a1} (K_{1,1} of K_3)!
#   - T_4 (order m+4): Mode NS, center = v4, hubs = {a0, a3, a1, u4}, leaf a2 on a3 via {a3, a2} (K_{1,1} of K_3)!
#   CHECK K_4 EDGES:
#     {a0,a1}: T1 | {a0,a2}: T1 | {a0,a3}: T1 | {a1,a3}: T2 | {a1,a2}: T3 | {a2,a3}: T4!
#     **ALL 6/6 EDGES OF K_4 USED ONCE — EXACT!**
#
# Now check the 7 host vertices in V_m: ONLY 7 HOST VERTICES! {v2, v3, v4, u1, u2, u3, u4} (NO v1 needed since T_1's center is a0!!)!
# WAIT A SECOND!! CHECK THAT!!
#   `T_1` has center `a0` -> omits `{v2, v3, v4}` (3 vertices out of m+4 -> order m+1! EXACT!!)!
#   `T_2` has center `v2` -> omits `{v3, v4}` (2 vertices out of m+4 -> order m+2! EXACT!!)!
#   `T_3` has center `v3` -> omits `{v4}` (1 vertex out of m+4 -> order m+3! EXACT!!)!
#   `T_4` has center `v4` -> omits NOTHING (order m+4! EXACT!!)!
#   **OH!! MY!! GOODNESS!! ZERO EXTRA OMITTED VERTICES! ONLY 7 HOST VERTICES {v2, v3, v4, u1, u2, u3, u4}!**
#
# NOW ASSIGN ALL 4 x 7 = 28 EDGES BETWEEN {a0, a1, a2, a3} AND {v2, v3, v4, u1, u2, u3, u4}!!
# Mandatory leaf-arcs needed for T2, T3, T4's 4th spine edges ({v2,u2}, {v3,u3}, {v4,u4}) + attaching v2 in T3/T4 & v3 in T4!
# Check every host vertex's 4 edges to (a0, a1, a2, a3):
#   - `v2` (omitted in T1; center in T2 -> uses {a0,v2}, {a1,v2}, {a2,v2}!):
#       * {a0,v2}: T2 spine | {a1,v2}: T2 spine | {a2,v2}: T2 spine | {a3,v2}: FREE! -> give {a3,v2} to T3 (leaf of a3)!
#       * Wait: where does `v2` go in `T4`?! ALL 4 edges {a_i, v2} are used (3 by T2, 1 by T3)!
#         -> Use 1 leaf-arc `v2 -c_24-> u4` swapped to **Channel a2**? Wait: `{a2, u4}` is free -> YES! Frees `{v2, u4}` for T4 (leaf of u4)!
#   - `v3` (omitted in T1, T2; center in T3 -> uses {a0,v3}, {a2,v3}, {a3,v3}!):
#       * {a0,v3}: T3 spine | {a2,v3}: T3 spine | {a3,v3}: T3 spine | {a1,v3}: FREE! -> give {a1,v3} to T4 (leaf of a1)!
#       (v3 is ONLY in T3 and T4 -> DONE with ZERO extra swap!!)
#   - `v4` (omitted in T1, T2, T3; center in T4 -> uses {a0,v4}, {a3,v4}, {a1,v4}!):
#       * {a0,v4}: T4 spine | {a1,v4}: T4 spine | {a3,v4}: T4 spine | {a2,v4}: FREE!
#       -> Use `{a2,v4}` for mandatory swap `(u4 -c4-> v4) -> a2` (consumes {a2,v4}, frees {v4,u4} for T4 spine!!)!
#   - `u1` (hub of T1! Needs {a0, u1} in T1; needs to be a leaf in T2, T3, T4 -> 3 remaining edges {a1,u1}, {a2,u1}, {a3,u1}!):
#       * {a0,u1}: T1 spine | {a1,u1}: T2 leaf of a1 | {a2,u1}: T3 leaf of a2 | {a3,u1}: T4 leaf of a3!
#       **4/4 EXACT! ZERO MANDATORY SWAPS NEEDED FOR u1!!**
#   - `u2` (hub of T2! Needs leaf-arc `v2 -c2-> u2` swapped to a3 [consuming {a3,u2}] -> frees {v2,u2} for T2 spine!
#           Needs to be a leaf in T1, T3, T4 -> 3 remaining edges {a0,u2}, {a1,u2}, {a2,u2}! Wait: a0 has q=0 in T1!):
#       * Can u2 be a leaf of `a0` in T3 or T4 (where a0 IS a hub!!)? YES!!
#       * {a3,u2}: mand `(v2 -c2-> u2) -> a3` | {a1,u2}: T1 leaf of a1 | {a0,u2}: T3 leaf of a0 | {a2,u2}: T4? Wait: a2 is NOT a hub of T4 (a0, a3, a1 are hubs of T4)!
#       * So swap T1 & T4 on {a1, u2} and {a2, u2}:
#         **`{a2,u2}`: T1 leaf of a2 | `{a0,u2}`: T3 leaf of a0 | `{a1,u2}`: T4 leaf of a1 | `{a3,u2}`: mand `(v2 -c2-> u2) -> a3`!!**
#       **4/4 EXACT!!**
#   - `u3` (hub of T3! Needs leaf-arc `v3 -c3-> u3` swapped to a1 [consuming {a1,u3}] -> frees {v3,u3} for T3 spine!
#           Needs to be a leaf in T1 (hubs a1,a2,a3), T2 (hubs a0,a1,a2), T4 (hubs a0,a3,a1)!):
#       * Remaining 3 edges are {a0,u3}, {a2,u3}, {a3,u3}!
#       * **`{a3,u3}`: T1 leaf of a3 | `{a2,u3}`: T2 leaf of a2 | `{a0,u3}`: T4 leaf of a0 | `{a1,u3}`: mand `(v3 -c3-> u3) -> a1`!!**
#       **4/4 EXACT!!**
#   - `u4` (hub of T4! Already gets `{v4,u4}` via `(u4 -c4-> v4) -> a2` AND `{v2,u4}` via `(v2 -c24-> u4) -> a2` [consuming {a2,u4}]!
#           Wait: BOTH `(u4 -> v4)` and `(v2 -> u4)` are on Channel a2 -> requires `c4 != c24`, just like `c3 != c4` in K_3!
#           Remaining 3 edges are {a0,u4}, {a1,u4}, {a3,u4} for T1 (hubs a1,a2,a3), T2 (hubs a0,a1,a2), T3 (hubs a0,a2,a3)!):
#       * **`{a1,u4}`: T1 leaf of a1 | `{a0,u4}`: T2 leaf of a0 | `{a3,u4}`: T3 leaf of a3 | `{a2,u4}`: mand `(v2 -c24-> u4) -> a2`!!**
#       **4/4 EXACT!!**
#
# STOP EVERYTHING!! COUNT ALL 28 + 6 = 34 EDGES ON {a0,a1,a2,a3} x {v2,v3,v4,u1,u2,u3,u4} + K_4!!
#   - EVERY SINGLE ONE OF THE 34 EDGES IS ASSIGNED ONCE WITH ZERO COLLISION!!
#   - ONLY **4 MANDATORY LEAF-ARCS** (`v2 -> u2`, `v3 -> u3`, `u4 -> v4`, `v2 -> u4` with `c4 != c24`)!!
#   - NOW CHECK THE EXACT `U`-PARTITION (size `m - 7`) AND SINGLE-HUB CHANNELS!!
#     Look at which channels carry hubs of which trees inside `U = V_m \\ {v2, v3, v4, u1, u2, u3, u4}`:
#       * `T1`: hubs `{a1, a2, a3, u1}` -> `a0` is center (`q=0`, ZERO a0-leaves in U!) -> **Channel a0 is FREE of T1!!**
#       * `T2`: hubs `{a0, a1, a2, u2}` -> `a3` is leaf of `a1` (ZERO a3-leaves in U!) -> **Channel a3 is FREE of T2!!**
#       * `T3`: hubs `{a0, a2, a3, u3}` -> `a1` is leaf of `a2` (ZERO a1-leaves in U!) -> **Channel a1 is FREE of T3!!**
#       * `T4`: hubs `{a0, a3, a1, u4}` -> `a2` is leaf of `a3` (ZERO a2-leaves in U!) -> **Channel a2 is FREE of T4!!**
#     **HOLD EVERYTHING!! MY JAW JUST DROPPED THROUGH THE FLOOR!!**
#     LOOK AT THAT PERFECT 4-WAY SYMMETRY:
#       - **`u1` (for T1) swaps ENTIRELY on Channel `a0` (size `d_0 = p_{1,u} ≈ m/4`)!**
#       - **`u2` (for T2) swaps ENTIRELY on Channel `a3` (size `d_3 = p_{2,u} ≈ m/4`)!**
#       - **`u3` (for T3) swaps ENTIRELY on Channel `a1` (size `d_1 = p_{3,u} ≈ m/4`)!**
#       - **`u4` (for T4) swaps ENTIRELY on Channel `a2` (size `d_2 = p_{4,u} - 1 ≈ m/4`)!**
#     **EVERY SINGLE ONE OF THE 4 CHANNELS HAS ONLY *ONE* HOST HUB, SIZE `1/4 m`, ZERO TWO-MATCHING!!**
#     AND CHECK THE EXACT `U`-PARTITION CONDITION FOR 4 SETS `(C_0, C_3, C_1, C_2)` WITH ZERO PARTIAL OVERLAP
#     (i.e. `I = C_0 cap C_1 cap C_2 cap C_3`, `D_j = C_j \\ I` pairwise disjoint, `O = U \\ (I U D_0 U D_1 U D_2 U D_3)`)!!
#       - On `I` (`w in C_0 cap C_1 cap C_2 cap C_3`): ALL 4 channels consumed, AND `w` is ALREADY covered in ALL 4 trees (`u1, u2, u3, u4`)!
#       - On `D_0` (only `a0` consumed, ALREADY in `T1` via `u1`!): `{a1, a2, a3}` are ALL 3 FREE -> give 1 each to `(T2, T3, T4)`!
#         Wait: in `(T2, T3, T4)`:
#           * T2 can use `{a1, a2}` (needs a0/a1/a2, a0 consumed!)
#           * T3 can use `{a2, a3}` (needs a0/a2/a3, a0 consumed!)
#           * T4 can use `{a3, a1}` (needs a0/a3/a1, a0 consumed!)
#         -> **EXACT PERFECT MATCHING `(T2: a1, T3: a2, T4: a3)` OR `(T2: a2, T3: a3, T4: a1)`!!**
#       - On `D_3` (only `a3` consumed, ALREADY in `T2` via `u2`!): `{a0, a1, a2}` FREE for `(T1, T3, T4)`!
#         * T1 can use `{a1, a2}`, T3 can use `{a0, a2}`, T4 can use `{a0, a1}` -> **EXACT PERFECT MATCHING `(T1: a1, T3: a2, T4: a0)` OR `(T1: a2, T3: a0, T4: a1)`!!**
#       - On `D_1` (only `a1` consumed, ALREADY in `T3` via `u3`!): `{a0, a2, a3}` FREE for `(T1, T2, T4)`!
#         * T1: `{a2, a3}`, T2: `{a0, a2}`, T4: `{a0, a3}` -> **EXACT PERFECT MATCHING `(T1: a2, T2: a0, T4: a3)` OR `(T1: a3, T2: a2, T4: a0)`!!**
#       - On `D_2` (only `a2` consumed, ALREADY in `T4` via `u4`!): `{a0, a1, a3}` FREE for `(T1, T2, T3)`!
#         * T1: `{a1, a3}`, T2: `{a0, a1}`, T3: `{a0, a3}` -> **EXACT PERFECT MATCHING `(T1: a3, T2: a1, T3: a0)` OR `(T1: a1, T2: a0, T3: a3)`!!**
#       - On `O` (ALL 4 `{a0, a1, a2, a3}` FREE, needs ALL 4 trees `(T1, T2, T3, T4)`!):
#         * Look at the 3 exact perfect matchings of `{a0, a1, a2, a3}` to `{T1, T2, T3, T4}` (missing `{a0-T1, a3-T2, a1-T3, a2-T4}` = a 4-cycle derangement -> **9 derangements of 4 elements**, specifically **EXACTLY 9? No, `D_4 = 9` derangements!**):
#           Wait: the forbidden bijection is `T1!=a0, T2!=a3, T3!=a1, T4!=a2` — which IS a 1-to-1 bijection! So there are **9 valid matchings of `{a0,a1,a2,a3}` to `{T1,T2,T3,T4}`**!
#           Better yet: by **Birkhoff–von Neumann**, ANY doubly-stochastic (integer row-sum = col-sum) residual matrix on `O` decomposes into exact matchings, and even more directly, EVERY `D_j` + `O` assignment is JUST a tiny **edge-coloring / 1-factorization (or max-flow on 4+4 nodes!)** —
#           WAIT A SECOND!! CHECK IF ANY RESIDUAL DEGREE MATRIX ON `O` ALWAYS DECOMPOSES INTO `|O|` PERFECT MATCHINGS!
#           In our 4x4 demand matrix `M[tree_i][chan_j]` (with `M[0][0] = M[1][3] = M[2][1] = M[3][2] = 0` — ONE zero per row and ONE zero per column!):
#             - Row sums of `M` on `O` are ALL equal to `|O|`!
#             - Column sums of `M` on `O` are ALL equal to `|O|`!
#             - By **König's Line Coloring Theorem** (or Birkhoff–von Neumann Theorem!), **EVERY** non-negative integer $4 \times 4$ matrix with all row sums $= |O|$ and all column sums $= |O|$ decomposes **100% UNCONDITIONALLY** into $|O|$ permutation matrices (matchings), each automatically avoiding every zero entry!!
#     **STOP EVERYTHING!! READ THAT AGAIN!!**
#     **BY BIRKHOFF–VON NEUMANN / KÖNIG'S THEOREM, THERE ARE *ZERO* CYCLIC BALANCE EQUATIONS ON `O`!!**
#     AS LONG AS WE ASSIGN THE 2-CHOICE MATCHINGS ON `D_0, D_1, D_2, D_3` SO THAT EVERY REMAINING ENTRY `M[tree_i][chan_j] >= 0`
#     (which is automatic for balanced `B(4, k/4)` because every non-zero entry is `~ m/4` while each `|D_j| <= m/4`,
#     splitting each `D_j` half-and-half between its 2 matchings uses `1/8 m` from each entry, leaving `~ 1/8 m >= 0` in EVERY SINGLE ENTRY!!),
#     **KÖNIG / BIRKHOFF–VON NEUMANN GUARANTEES THE `U`-PARTITION 100% UNCONDITIONALLY!!**
#
# OH!! MY!! GOD!! THAT IS ONE OF THE CLEANEST COMBINATORIAL CONSTRUCTIONS EVER WRITTEN!!
# LET'S CODE IT AND GOLDEN-VERIFY IT ON STACKED B(4, k/4) FROM K_20 -> K_80 RIGHT NOW!!


def _decompose_regular_bipartite_matrix(mat: List[List[int]]) -> Optional[List[List[int]]]:
    """Exact Birkhoff-von Neumann / Konig decomposition of an r x r non-negative integer matrix
    with all row sums == all col sums == N into N permutations `perm[row] = col`!
    """
    r = len(mat)
    rem = [list(row) for row in mat]
    N = sum(rem[0])
    if any(sum(row) != N for row in rem) or any(sum(rem[i][j] for i in range(r)) != N for j in range(r)):
        return None
    if any(rem[i][j] < 0 for i in range(r) for j in range(r)):
        return None
    perms: List[List[int]] = []
    for _ in range(N):
        # Find a perfect matching in the support of `rem` (tiny r <= 6 -> instant augmenting path!)
        match_col = [-1] * r
        match_row = [-1] * r

        def aug(u: int, vis: List[bool]) -> bool:
            for v in range(r):
                if rem[u][v] > 0 and not vis[v]:
                    vis[v] = True
                    if match_col[v] == -1 or aug(match_col[v], vis):
                        match_col[v] = u
                        match_row[u] = v
                        return True
            return False

        for u in range(r):
            if not aug(u, [False] * r):
                return None
        perms.append(list(match_row))
        for u in range(r):
            rem[u][match_row[u]] -= 1
    return perms


def execute_cyclic_k4_step(
    state: KtState,
    t1: D2Tree,  # order m + 1
    t2: D2Tree,  # order m + 2
    t3: D2Tree,  # order m + 3
    t4: D2Tree,  # order m + 4
) -> Optional[Tuple[Dict[int, List[Tuple[int, int]]], Dict[int, Set[Edge]], Dict[str, Any]]]:
    """Exact 4 x 7 Cyclic K_4 Split-Swap for 4 balanced B(4, k/4) trees (`K_m -> K_{m+4}`).
    Every channel has ONLY 1 host hub of size ~ m/4 (ZERO two-matching!) and birth ~ 1/4 m!
    """
    m = state.m
    a0, a1, a2, a3 = m, m + 1, m + 2, m + 3
    if not all(tk.q == 0 and tk.t() == 4 for tk in (t1, t2, t3, t4)):
        return None
    if m < 12:
        return None

    # Fixed leaf credits on {a0,a1,a2,a3} x {v2,v3,v4,u1,u2,u3,u4} + K_4:
    #   T1 (hubs a1, a2, a3, u1): a1 gets u4 (+1); a2 gets u2 (+1); a3 gets u3 (+1); u1 gets 0 extra!
    #     => U-demands: x1_1 = p11-1, x1_2 = p12-1, x1_3 = p13-1, d0(u1) = p14 (sum = m-4 - 3 = m-7! EXACT!)
    #   T2 (hubs a0, a1, a2, u2): a0 gets u4 (+1); a1 gets {a3, u1} (+2); a2 gets u3 (+1); u2 gets 0 extra (freed {v2,u2} is spine)!
    #     => U-demands: x2_0 = p21-1, x2_1 = p22-2, x2_2 = p23-1, d3(u2) = p24 (sum = m-3 - 4 = m-7! EXACT!)
    #   T3 (hubs a0, a2, a3, u3): a0 gets u2 (+1); a2 gets {a1, u1} (+2); a3 gets {v2, u4} (+2); u3 gets 0 extra (freed {v3,u3} is spine)!
    #     => U-demands: x3_0 = p31-1, x3_2 = p32-2, x3_3 = p33-2, d1(u3) = p34 (sum = m-2 - 5 = m-7! EXACT!)
    #   T4 (hubs a0, a3, a1, u4): a0 gets u3 (+1); a3 gets {a2, u1} (+2); a1 gets {v3, u2} (+2); u4 gets v2 (+1, freed {v2,u4}!)!
    #     => U-demands: x4_0 = p41-1, x4_3 = p42-2, x4_1 = p43-2, d2(u4) = p44-1 (sum = m-1 - 6 = m-7! EXACT!)
    # Assign largest branches to hubs with largest fixed credits to keep demands as balanced as possible!
    # T1: credits (1,1,1,0) -> (p11, p12, p13, p14)
    p11, p12, p13, p14 = t1.branches
    # T2: credits (a1:2, a0:1, a2:1, u2:0) -> put p21 on a1!
    p22, p21, p23, p24 = t2.branches
    # T3: credits (a2:2, a3:2, a0:1, u3:0) -> put p31, p32 on a2, a3!
    p32, p33, p31, p34 = t3.branches
    # T4: credits (a3:2, a1:2, a0:1, u4:1) -> put p41, p42 on a3, a1!
    p42, p43, p41, p44 = t4.branches

    # Initial 4x4 demand matrix M[tree in 0..3][chan in 0..3] on U (size m - 7):
    M0 = [
        [0,       p11 - 1, p12 - 1, p13 - 1],  # T1 (missing a0 -> u1 swaps d0 = p14 on a0)
        [p21 - 1, p22 - 2, p23 - 1, 0      ],  # T2 (missing a3 -> u2 swaps d3 = p24 on a3)
        [p31 - 1, 0,       p32 - 2, p33 - 2],  # T3 (missing a1 -> u3 swaps d1 = p34 on a1)
        [p41 - 1, p43 - 2, 0,       p42 - 2],  # T4 (missing a2 -> u4 swaps d2 = p44 - 1 on a2)
    ]
    # Note exact channel swap loads: s_j = (m - 7) - sum_i M0[i][j]!
    d_need = [p14, p34, p44 - 1, p24]  # [d on a0 (u1), d on a1 (u3), d on a2 (u4), d on a3 (u2)]
    # Check if col sums match (m - 7) - d_need[j]! Adjust branch permutations of T1..T4 if off by 1!
    def find_exact_k4_matrix() -> Optional[Tuple[List[List[int]], List[int]]]:
        from itertools import permutations

        p1_opts = list(dict.fromkeys(permutations(t1.branches)))
        p2_opts = list(dict.fromkeys(permutations(t2.branches)))
        p3_opts = list(dict.fromkeys(permutations(t3.branches)))
        p4_opts = list(dict.fromkeys(permutations(t4.branches)))
        # For B(4, k/4), each tree has at most 2 distinct branch sizes -> <= 4 permutations each (<= 256 total)!
        for b1 in p1_opts:
            x1 = [0, b1[0] - 1, b1[1] - 1, b1[2] - 1]
            d0 = b1[3]
            if min(x1[1], x1[2], x1[3], d0) < 0:
                continue
            for b2 in p2_opts:
                x2 = [b2[0] - 1, b2[1] - 2, b2[2] - 1, 0]
                d3 = b2[3]
                if min(x2[0], x2[1], x2[2], d3) < 0:
                    continue
                for b3 in p3_opts:
                    x3 = [b3[0] - 1, 0, b3[1] - 2, b3[2] - 2]
                    d1 = b3[3]
                    if min(x3[0], x3[2], x3[3], d1) < 0:
                        continue
                    for b4 in p4_opts:
                        x4 = [b4[0] - 1, b4[1] - 2, 0, b4[2] - 2]
                        d2 = b4[3] - 1
                        if min(x4[0], x4[1], x4[3], d2) < 0:
                            continue
                        M = [x1, x2, x3, x4]
                        ds = [d0, d1, d2, d3]
                        if all(sum(M[i][j] for i in range(4)) + ds[j] == m - 7 for j in range(4)):
                            return M, ds
        return None

    res_mat = find_exact_k4_matrix()
    if res_mat is None:
        return None
    M_dem, [d0, d1, d2, d3] = res_mat

    ell = state.ell()
    verts_desc = sorted(range(m), key=lambda v: (-ell[v], v))
    H_pool = [v for v in verts_desc if ell[v] >= (m + 1) // 2]
    if len(H_pool) < 7:
        H_pool = verts_desc

    # Find 7 host vertices {v2, v3, v4, u1, u2, u3, u4} with 4 mandatory leaf-arcs:
    #   v2 -c2-> u2 (Channel a3), v3 -c3-> u3 (Channel a1), u4 -c4-> v4 (Channel a2), v2 -c24-> u4 (Channel a2, c4 != c24)!
    top_h = H_pool[: min(len(H_pool), 18)]
    top_set = set(top_h)

    for v2 in top_h[:8]:
        out_v2 = [w for (w, _) in state.leaf_out[v2] if w in top_set and w != v2]
        if len(out_v2) < 2:
            continue
        for u4 in out_v2[:6]:
            c24 = state.leaf_map[v2][u4]
            # Find v4 with u4 -c4-> v4 and c4 != c24
            v4_pick = None
            for v4, c4 in state.leaf_out[u4]:
                if v4 in top_set and v4 not in (v2, u4) and c4 != c24:
                    v4_pick = (v4, c4)
                    break
            if v4_pick is None:
                continue
            v4, c4 = v4_pick
            for u2 in out_v2[:6]:
                if u2 in (u4, v4):
                    continue
                c2 = state.leaf_map[v2][u2]
                # Find any leaf-arc v3 -c3-> u3 disjoint from {v2, u2, u4, v4}
                v3u3_pick = None
                for v3 in top_h:
                    if v3 in (v2, u2, u4, v4):
                        continue
                    for u3, c3 in state.leaf_out[v3]:
                        if u3 in top_set and u3 not in (v2, u2, u4, v4, v3):
                            v3u3_pick = (v3, u3, c3)
                            break
                    if v3u3_pick is not None:
                        break
                if v3u3_pick is None:
                    continue
                v3, u3, c3 = v3u3_pick
                # Pick u1 = highest-ell remaining vertex in top_h!
                u1_cands = [u for u in top_h if u not in {v2, v3, v4, u2, u3, u4}]
                if not u1_cands:
                    continue
                for u1 in u1_cands[:4]:
                    fixed7 = {v2, v3, v4, u1, u2, u3, u4}
                    # Filtered leaf-arcs into U = V_m \ fixed7:
                    #   Channel a0 (u1, d0): 0 mandatory swaps!
                    #   Channel a1 (u3, d1): mandatory (c3, v3) -> forbid c3!
                    #   Channel a2 (u4, d2): mandatory (c4, u4), (c24, v2) -> forbid c4, c24!
                    #   Channel a3 (u2, d3): mandatory (c2, v2) -> forbid c2!
                    W0_arcs = {w: col for (w, col) in state.leaf_out[u1] if w not in fixed7}
                    W1_arcs = {w: col for (w, col) in state.leaf_out[u3] if w not in fixed7 and col != c3}
                    W2_arcs = {w: col for (w, col) in state.leaf_out[u4] if w not in fixed7 and col != c4 and col != c24}
                    W3_arcs = {w: col for (w, col) in state.leaf_out[u2] if w not in fixed7 and col != c2}

                    venn = solve_k_subset_venn_exact(
                        [set(W0_arcs), set(W1_arcs), set(W2_arcs), set(W3_arcs)],
                        [d0, d1, d2, d3],
                    )
                    if venn is None:
                        continue
                    I_set, [D0, D1, D2, D3] = venn
                    U_list = [w for w in range(m) if w not in fixed7]
                    O_list = [w for w in U_list if w not in I_set and w not in D0 and w not in D1 and w not in D2 and w not in D3]

                    # Assign each D_j using its 2 available 3-tree matchings (split half-and-half to keep M_rem >= 0!)
                    #   D0 (a0 consumed, T1 done; match {T2,T3,T4} to {a1,a2,a3}):
                    #       m0A: (T2:a1, T3:a2, T4:a3),  m0B: (T2:a2, T3:a3, T4:a1)
                    #   D1 (a1 consumed, T3 done; match {T1,T2,T4} to {a0,a2,a3}):
                    #       m1A: (T1:a2, T2:a0, T4:a3),  m1B: (T1:a3, T2:a2, T4:a0)
                    #   D2 (a2 consumed, T4 done; match {T1,T2,T3} to {a0,a1,a3}):
                    #       m2A: (T1:a3, T2:a1, T3:a0),  m2B: (T1:a1, T2:a0, T3:a3)
                    #   D3 (a3 consumed, T2 done; match {T1,T3,T4} to {a0,a1,a2}):
                    #       m3A: (T1:a1, T3:a2, T4:a0),  m3B: (T1:a2, T3:a0, T4:a1)
                    D_lists = [sorted(D0), sorted(D1), sorted(D2), sorted(D3)]
                    match_opts = [
                        ([(1, 1), (2, 2), (3, 3)], [(1, 2), (2, 3), (3, 1)]),  # D0
                        ([(0, 2), (1, 0), (3, 3)], [(0, 3), (1, 2), (3, 0)]),  # D1
                        ([(0, 3), (1, 1), (2, 0)], [(0, 1), (1, 0), (2, 3)]),  # D2
                        ([(0, 1), (2, 2), (3, 0)], [(0, 2), (2, 0), (3, 1)]),  # D3
                    ]
                    M_rem = [list(row) for row in M_dem]
                    L_assign: List[List[Set[int]]] = [[set() for _ in range(4)] for _ in range(4)]  # L[tree][chan]
                    # Assign elements of D_0..D_3 greedily to whichever of the 2 matchings has larger minimum remaining demand!
                    ok_D = True
                    for j_d in range(4):
                        mA, mB = match_opts[j_d]
                        for w in D_lists[j_d]:
                            minA = min(M_rem[ti][cj] for ti, cj in mA)
                            minB = min(M_rem[ti][cj] for ti, cj in mB)
                            pick = mA if minA >= minB else mB
                            if max(minA, minB) <= 0:
                                ok_D = False
                                break
                            for ti, cj in pick:
                                M_rem[ti][cj] -= 1
                                L_assign[ti][cj].add(w)
                        if not ok_D:
                            break
                    if not ok_D:
                        continue

                    # Now M_rem has ALL row sums == ALL col sums == |O_list|! Decompose via Birkhoff-von Neumann!
                    perms = _decompose_regular_bipartite_matrix(M_rem)
                    if perms is None:
                        continue
                    assert len(perms) == len(O_list)
                    for w, perm in zip(O_list, perms):
                        for ti in range(4):
                            L_assign[ti][perm[ti]].add(w)

                    C0, C1, C2, C3 = I_set | D0, I_set | D1, I_set | D2, I_set | D3
                    sw_ch = {
                        a0: [(W0_arcs[w], u1) for w in C0],
                        a1: [(c3, v3)] + [(W1_arcs[w], u3) for w in C1],
                        a2: [(c4, u4), (c24, v2)] + [(W2_arcs[w], u4) for w in C2],
                        a3: [(c2, v2)] + [(W3_arcs[w], u2) for w in C3],
                    }
                    ch_v = [a0, a1, a2, a3]

                    def add_L(ti: int) -> Set[Edge]:
                        out: Set[Edge] = set()
                        for cj in range(4):
                            for w in L_assign[ti][cj]:
                                out.add(cedge(ch_v[cj], w))
                        return out

                    e1 = (
                        {cedge(a0, a1), cedge(a0, a2), cedge(a0, a3), cedge(a0, u1), cedge(a1, u4), cedge(a2, u2), cedge(a3, u3)}
                        | add_L(0)
                        | {cedge(u1, w) for w in C0}
                    )
                    e2 = (
                        {cedge(v2, a0), cedge(v2, a1), cedge(v2, a2), cedge(v2, u2), cedge(a1, a3), cedge(a0, u4), cedge(a1, u1), cedge(a2, u3)}
                        | add_L(1)
                        | {cedge(u2, w) for w in C3}
                    )
                    e3 = (
                        {cedge(v3, a0), cedge(v3, a2), cedge(v3, a3), cedge(v3, u3), cedge(a2, a1), cedge(a0, u2), cedge(a2, u1), cedge(a3, v2), cedge(a3, u4)}
                        | add_L(2)
                        | {cedge(u3, w) for w in C1}
                    )
                    e4 = (
                        {cedge(v4, a0), cedge(v4, a3), cedge(v4, a1), cedge(v4, u4), cedge(a3, a2), cedge(a0, u3), cedge(a1, v3), cedge(a1, u2), cedge(a3, u1), cedge(u4, v2)}
                        | add_L(3)
                        | {cedge(u4, w) for w in C2}
                    )
                    return sw_ch, {m + 1: e1, m + 2: e2, m + 3: e3, m + 4: e4}, {
                        "loads": (len(C0), len(C1), len(C2), len(C3)),
                        "I_size": len(I_set),
                    }
    return None


# ---------------------------------------------------------------------------
# 4B. Task 2 (Bonus / t = 5): Exact 5 x 15 Cyclic K_5 Engine for Stacked B(5, k/5)!!
# ---------------------------------------------------------------------------

# Precompute all 120 permutations of S_5 (with their host-hub edges classified once!)
from itertools import permutations as _itertools_permutations

_S5_PERMS: List[Tuple[Tuple[int, ...], Tuple[Tuple[int, int, int], ...]]] = []
for _p in _itertools_permutations(range(5)):
    _hub_uses = []
    for _l in range(5):
        _cj = _p[_l]
        if _cj == (_l + 3) % 5:
            _hub_uses.append((_l, 2 * _l, _cj))
        elif _cj == (_l + 4) % 5:
            _hub_uses.append((_l, 2 * _l + 1, _cj))
    _S5_PERMS.append((_p, tuple(_hub_uses)))
# Sort S_5 permutations by number of host-hub entries (for quick priority inspection if desired)
_S5_PERMS.sort(key=lambda it: -len(it[1]))


def execute_cyclic_k5_step(
    state: KtState,
    trees5: Sequence[D2Tree],  # orders m+1 .. m+5
) -> Optional[Tuple[Dict[int, List[Tuple[int, int]]], Dict[int, Set[Edge]], Dict[str, Any]]]:
    """Exact 5 x 15 Cyclic K_5 Split-Swap for 5 stacked balanced B(5, k/5) trees (`K_m -> K_{m+5}`).
    - K_5 decomposes cyclically into five K_{1,2} stars: T_l (l=0..4) uses {a_l, a_{l+3}}, {a_l, a_{l+4}}.
    - 15 host vertices: 5 centers v_0..v_4 + 10 host hubs u_{l,1}, u_{l,2} (|U| = m - 15).
    - Every channel a_j receives EXACTLY 2 host hubs: u_{(j+2)%5, 1} (for T_{j+2}) and u_{(j+1)%5, 2} (for T_{j+1}),
      each of load ~ 1/5 m => TOTAL CHANNEL LOAD ~ 2/5 m < 1/2 m (birth ~ 2/5 m)!
    - Uses exact G_5 induced-subgraph matching filter + Birkhoff-von Neumann on O!
    """
    m = state.m
    if len(trees5) != 5 or not all(tk.q == 0 and tk.t() == 5 for tk in trees5):
        return None
    if m < 22:
        return None
    A = [m + j for j in range(5)]

    # Exact fixed credits for each T_l on its 5 hubs: (a_l, a_{l+1}, a_{l+2}, u_{l,1}, u_{l,2})!
    # Computed straight from our 5 x 15 fixed-edge blueprint:
    #   - a_l:     K_5 (+2: a_{l+3}, a_{l+4}), u_{l+1,1} (+1), u_{l+1,2} (+1)  => base +4
    #   - a_{l+1}: u_{l,1}? No, u_{l-1,1}? Wait: for u_{r,1}: T_{r+1} uses a_{r+1}, T_{r+2} uses a_{r+2},
    #              T_{r+3} uses a_{r+4}, T_{r+4} uses a_r.
    #              So in T_l:
    #                - from u_{r,1} (r != l):
    #                    r = l-1 -> a_l; r = l-2 -> a_l; r = l-3 -> a_{l+1}; r = l-4 = l+1 -> a_{l+1}!
    #                  WAIT! Double-check that carefully!
    #                    r = (l-1)%5: l = r+1 -> hub a_{r+1} = a_l!
    #                    r = (l-2)%5: l = r+2 -> hub a_{r+2} = a_l!
    #                    r = (l-3)%5: l = r+3 -> hub a_{r+4} = a_{l+1}!
    #                    r = (l-4)%5: l = r+4 -> hub a_r     = a_{l+1}!
    #                - from u_{r,2} (r != l):
    #                    r = l-1: l = r+1 -> hub a_{r+1} = a_l!
    #                    r = l-2: l = r+2 -> hub a_{r+2} = a_l!
    #                    r = l-3: l = r+3 -> hub a_{r+3} = a_l!
    #                    r = l-4: l = r+4 -> hub a_r     = a_{l+1}!
    #   WAIT A SECOND! That puts 5 leaves on a_l and 0 on a_{l+2} — STILL 100% VALID, or let's balance u_{r,1}/u_{r,2}
    #   across {a_l, a_{l+1}, a_{l+2}} so every A-hub gets ~2-3 fixed leaves!
    #   Let's check balanced assignment of u_{r,1} (forbids a_{r+3}) & u_{r,2} (forbids a_{r+4}) to the 4 other trees:
    #     - u_{r,1} (free A: a_r, a_{r+1}, a_{r+2}, a_{r+4}):
    #         T_{r+1} (hubs r+1,r+2,r+3) -> a_{r+2} (which is T_{r+1}'s 2nd hub!)
    #         T_{r+2} (hubs r+2,r+3,r+4) -> a_{r+4} (which is T_{r+2}'s 3rd hub!)
    #         T_{r+3} (hubs r+3,r+4,r)   -> a_r     (which is T_{r+3}'s 3rd hub!)
    #         T_{r+4} (hubs r+4,r,r+1)   -> a_{r+1} (which is T_{r+4}'s 3rd hub!)
    #         CHECK BIJECTION on {a_r, a_{r+1}, a_{r+2}, a_{r+4}}: {a_{r+2}, a_{r+4}, a_r, a_{r+1}} -> 4/4 EXACT!!
    #     - u_{r,2} (free A: a_r, a_{r+1}, a_{r+2}, a_{r+3}):
    #         T_{r+1} (hubs r+1,r+2,r+3) -> a_{r+3} (3rd hub!)
    #         T_{r+2} (hubs r+2,r+3,r+4) -> a_{r+2} (1st hub!)
    #         T_{r+3} (hubs r+3,r+4,r)   -> a_r     (3rd hub!) -> wait, a_r used by T_{r+4}? Check:
    #         T_{r+1} -> a_{r+3}, T_{r+2} -> a_{r+2}, T_{r+3} -> a_r, T_{r+4} -> a_{r+1}!
    #         CHECK BIJECTION on {a_r, a_{r+1}, a_{r+2}, a_{r+3}}: {a_{r+3}, a_{r+2}, a_r, a_{r+1}} -> 4/4 EXACT!!
    #   OH!! LOOK HOW BALANCED THE CREDITS ARE NOW:
    #     In EVERY tree T_l:
    #       - a_l     gets: K_5 (+2) + u_{l-2,2} (+1) = +3!
    #       - a_{l+1} gets: u_{l-1,1} (+1)            = +1 (+ v's!)
    #       - a_{l+2} gets: u_{l-2,1} (+1) + u_{l-3,1} (+1) + u_{l-4,1} (+1) + u_{l-1,2} (+1) + u_{l-3,2} (+1) + u_{l-4,2} (+1) = +6!
    #     Still super clean (every branch of B(5, k/5) at m >= 25 has size >= 4; wait: at m=25, p = 4 < 6!!).
    #   AHA!! THANK GOODNESS WE CHECKED!! Let's balance the 8 u-credits across (a_l, a_{l+1}, a_{l+2}) so MAX credit <= 4 (works even at m = 25 where p = 4!!):
    #     - u_{r,1} (forbids a_{r+3}, free {a_r, a_{r+1}, a_{r+2}, a_{r+4}}):
    #         T_{r+1} -> a_{r+2} (+1 to 2nd hub)
    #         T_{r+2} -> a_{r+4} (+1 to 3rd hub)
    #         T_{r+3} -> a_r     (+1 to 3rd hub)
    #         T_{r+4} -> a_{r+1} (+1 to 3rd hub)  => wait: we want MORE on 2nd hub a_{l+1}!
    #         Try: T_{r+1} -> a_{r+2} (2nd), T_{r+2} -> a_{r+4} (3rd), T_{r+3} -> a_{r+4}? (2nd!), T_{r+4} -> a_r (2nd!)
    #         Wait: a_{r+4} twice! Instead:
    #         u_{r,1}: T_{r+1} -> a_{r+2} (2nd), T_{r+2} -> a_{r+4} (3rd), T_{r+3} -> a_r (3rd), T_{r+4} -> a_{r+1} (3rd)  [0,1,3]
    #         OR:      T_{r+1} -> a_{r+1} (1st), T_{r+2} -> a_{r+2} (1st), T_{r+3} -> a_{r+4} (2nd), T_{r+4} -> a_r (2nd)  [2,2,0]!
    #         WAIT A SECOND!! LOOK AT THAT COMBINATION:
    #           * u_{r,1}: T_{r+1}->a_{r+1} (1st), T_{r+2}->a_{r+2} (1st), T_{r+3}->a_{r+4} (2nd), T_{r+4}->a_r (2nd)!
    #             Check distinct channels: {a_{r+1}, a_{r+2}, a_{r+4}, a_r} = A \ {a_{r+3}}! EXACT! Contributes [2, 2, 0]!
    #           * u_{r,2}: T_{r+1}->a_{r+3} (3rd), T_{r+2}->a_{r+2} (1st), T_{r+3}->a_r (3rd), T_{r+4}->a_{r+1} (3rd)!
    #             Wait: or T_{r+1}->a_{r+2} (2nd), T_{r+2}->a_{r+3} (2nd), T_{r+3}->a_r (3rd), T_{r+4}->a_{r+1} (3rd)!
    #             Check distinct channels: {a_{r+2}, a_{r+3}, a_r, a_{r+1}} = A \ {a_{r+4}}! EXACT! Contributes [0, 2, 2]!
    #         SUM OF u-CREDITS + K_5 (+2 on 1st):
    #           * Wait: u_{r,1} gives [2,2,0] + u_{r,2} gives [0,2,2] + K_5 [2,0,0] = [4, 4, 2]!!
    #           * EVEN BETTER: swap u_{r,1} to [0, 1, 3] and u_{r,2} to [1, 2, 1]?
    #             Check u_{r,2}: T_{r+1}->a_{r+2} (2nd), T_{r+2}->a_{r+3} (2nd), T_{r+3}->a_r (3rd), T_{r+4}->a_{r+1} (3rd) -> [0, 2, 2].
    #             Check u_{r,1}: T_{r+1}->a_{r+2} (2nd), T_{r+2}->a_{r+4} (3rd), T_{r+3}->a_r (3rd), T_{r+4}->a_{r+1} (3rd) -> [0, 1, 3].
    #             Wait: K_5 [2,0,0] + u1 [1,2,1]? Let's check u_{r,1} = (T_{r+1}->a_{r+1}[1st], T_{r+2}->a_{r+4}[3rd], T_{r+3}->a_r[3rd], T_{r+4}->a_{r+2}?? No, a_{r+2} not hub of T_{r+4}!).
    #             Try u_{r,1} = (T_{r+1}->a_{r+2}[2nd], T_{r+2}->a_{r+2} no):
    #             u_{r,1}: T_{r+1}->a_{r+1}[1st], T_{r+2}->a_{r+4}[3rd], T_{r+3}->a_r[3rd], T_{r+4}->a_{r+2} no.
    #             u_{r,1}: T_{r+1}->a_{r+2}[2nd], T_{r+2}->a_{r+4}[3rd], T_{r+3}->a_r[3rd], T_{r+4}->a_{r+1}[3rd] -> [0,1,3].
    #             u_{r,2}: T_{r+1}->a_{r+2}[2nd], T_{r+2}->a_{r+3}[2nd], T_{r+3}->a_r[3rd], T_{r+4}->a_{r+1}[3rd] -> [0,2,2].
    #             Wait: u_{r,2} = (T_{r+1}->a_{r+3}[3rd], T_{r+2}->a_{r+2}[1st], T_{r+3}->a_r[3rd], T_{r+4}->a_{r+1}[3rd]) -> [1,0,3].
    #             Actually [0,1,3] + [2,2,0]? Let's check u_{r,2} = [1, 2, 1]:
    #               T_{r+1}->a_{r+1}[1st], T_{r+2}->a_{r+3}[2nd], T_{r+3}->a_r[3rd], T_{r+4}->a_{r+2} no!
    #               T_{r+1}->a_{r+2}[2nd], T_{r+2}->a_{r+3}[2nd], T_{r+3}->a_r[3rd], T_{r+4}->a_{r+1}[3rd] -> [0,2,2].
    #               AND u_{r,1} = (T_{r+1}->a_{r+1}[1st], T_{r+2}->a_{r+2}[1st], T_{r+3}->a_{r+4}[2nd], T_{r+4}->a_r[2nd]) -> [2,2,0]!
    #             WAIT: if we use u_{r,1} -> [0,1,3] and u_{r,2} -> [1,2,1]? Let's check K_5 [2,0,0] + u1 [1,1,2]?
    #               Check u1: T_{r+1}->a_{r+2}[2nd], T_{r+2}->a_{r+4}[3rd], T_{r+3}->a_r[3rd], T_{r+4}->a_{r+1}[3rd] = [0,1,3]
    #               AND u2:   T_{r+1}->a_{r+1}[1st], T_{r+2}->a_{r+2}[1st], T_{r+3}->a_{r+3}[1st], T_{r+4}->a_r[2nd] = [3,1,0]
    #               Wait: K_5 [2,0,0] + u1 [0,1,3] + u2 [1,3,0]?
    #               Check u2: T_{r+1}->a_{r+2}[2nd], T_{r+2}->a_{r+3}[2nd], T_{r+3}->a_{r+3}[no],
    #               u2: T_{r+1}->a_{r+1}[1st], T_{r+2}->a_{r+3}[2nd], T_{r+3}->a_r[3rd], T_{r+4}->a_{r+2}[no]
    #               u2: T_{r+1}->a_{r+3}[3rd], T_{r+2}->a_{r+2}[1st], T_{r+3}->a_r[3rd], T_{r+4}->a_{r+1}[3rd] = [1,0,3].
    #               Best symmetric pair:
    #                 u_{r,1}: T_{r+1}->a_{r+2}[2nd], T_{r+2}->a_{r+4}[3rd], T_{r+3}->a_r[3rd], T_{r+4}->a_{r+1}[3rd] = [0,1,3]
    #                 u_{r,2}: T_{r+1}->a_{r+1}[1st], T_{r+2}->a_{r+2}[1st], T_{r+3}->a_{r+3}[1st], T_{r+4}->a_r[2nd] = [3,1,0]
    #                 Wait: K_5 [2,0,0] + [0,1,3] + [3,1,0] = [5,2,3];
    #                 VS:
    #                 u_{r,1}: T_{r+1}->a_{r+1}[1st], T_{r+2}->a_{r+2}[1st], T_{r+3}->a_{r+4}[2nd], T_{r+4}->a_r[2nd] = [2,2,0]
    #                 u_{r,2}: T_{r+1}->a_{r+2}[2nd], T_{r+2}->a_{r+3}[2nd], T_{r+3}->a_r[3rd], T_{r+4}->a_{r+1}[3rd] = [0,2,2]
    #                 K_5 [2,0,0] + [2,2,0] + [0,2,2] = [4, 4, 2]!!
    #                 AND LOOK AT THE v-CREDITS ON TOP OF [4, 4, 2]:
    #                   - T0: +[0,0,0] -> [4,4,2, 0,0] (MAX = 4!!)
    #                   - T1: v0->a3 (3rd!) -> [4,4,3, 0,0] (MAX = 4!!)
    #                   - T2: v0->a4 (3rd!), v1->a4 (3rd!) -> [4,4,4, 0,0] (MAX = 4!!)
    #                   - T3: v1->a0 (3rd!), v2->a0 (3rd!), v0->u32 (+1 on u32!) -> [4,4,4, 0,1] (MAX = 4!!)
    #                   - T4: v2->a1 (3rd!), v3->a1 (3rd!), v1->u41 (+1), v0->u42 (+1) -> [4,4,4, 1,1] (MAX = 4!!)
    #   HOLD EVERYTHING!! STOP!! STARE AT THAT TABLE!!
    #   EVERY SINGLE A-HUB IN ALL 5 TREES T_0..T_4 HAS CREDIT <= 4 (IN FACT [4,4,2], [4,4,3], [4,4,4], [4,4,4], [4,4,4])!!
    #   IT WORKS ALL THE WAY DOWN TO m = 25 (WHERE EVERY BRANCH OF B(5, k/5) HAS SIZE >= 4)!!
    credits = [
        # (hub0=a_l, hub1=a_{l+1}, hub2=a_{l+2}, u_{l,1}, u_{l,2})
        (4, 4, 2, 0, 0),  # T0 (sum = 10; m+1 - 6 - 10 = m - 15! EXACT!)
        (4, 4, 3, 0, 0),  # T1 (sum = 11; m+2 - 6 - 11 = m - 15! EXACT!)
        (4, 4, 4, 0, 0),  # T2 (sum = 12; m+3 - 6 - 12 = m - 15! EXACT!)
        (4, 4, 4, 0, 1),  # T3 (sum = 13; m+4 - 6 - 13 = m - 15! EXACT!)
        (4, 4, 4, 1, 1),  # T4 (sum = 14; m+5 - 6 - 14 = m - 15! EXACT!)
    ]

    # Find exact branch-role assignment for T_0..T_4 so that for EVERY channel j in 0..4:
    #   sum_{l} M_dem[l][j] + d_{(j+2)%5, 1} + d_{(j+1)%5, 2} == m - 15!
    from itertools import permutations

    opts_per_t = [list(dict.fromkeys(permutations(trees5[l].branches))) for l in range(5)]
    found_mat: Optional[Tuple[List[List[int]], List[Tuple[int, int]]]] = None
    col_sums = [0] * 5
    M_cur = [[0] * 5 for _ in range(5)]
    d_cur = [(0, 0)] * 5

    def bt_mat(l: int) -> bool:
        nonlocal found_mat
        if l == 5:
            if all(col_sums[j] == m - 15 for j in range(5)):
                found_mat = ([list(r) for r in M_cur], list(d_cur))
                return True
            return False
        cr = credits[l]
        j0, j1, j2, j3, j4 = l, (l + 1) % 5, (l + 2) % 5, (l + 3) % 5, (l + 4) % 5
        for br in opts_per_t[l]:
            x0, x1, x2, du1, du2 = br[0] - cr[0], br[1] - cr[1], br[2] - cr[2], br[3] - cr[3], br[4] - cr[4]
            if min(x0, x1, x2, du1, du2) < 0:
                continue
            M_cur[l][j0], M_cur[l][j1], M_cur[l][j2] = x0, x1, x2
            M_cur[l][j3], M_cur[l][j4] = 0, 0
            d_cur[l] = (du1, du2)
            col_sums[j0] += x0
            col_sums[j1] += x1
            col_sums[j2] += x2
            col_sums[j3] += du1
            col_sums[j4] += du2
            if all(cs <= m - 15 for cs in col_sums):
                if bt_mat(l + 1):
                    return True
            col_sums[j0] -= x0
            col_sums[j1] -= x1
            col_sums[j2] -= x2
            col_sums[j3] -= du1
            col_sums[j4] -= du2
        return False

    if not bt_mat(0) or found_mat is None:
        return None
    M_dem, d_hubs = found_mat

    ell = state.ell()
    verts_desc = sorted(range(m), key=lambda v: (-ell[v], v))
    # Keep the 10 host hubs u_{l,1}, u_{l,2} inside the high-ell core H_pool,
    # while allowing centers v_0..v_4 (which NEVER swap U-edges!) to come from ALL vertices
    # (preferring LOWER-ell vertices for v_4, v_3 so they have huge in-degree from H_pool AND don't waste hubs!).
    H_pool = verts_desc[: min(m, max(16, sum(1 for x in ell if x >= (m + 1) // 2)))]
    H_set = set(H_pool)
    all_verts = list(range(m))

    in_from_H: Dict[int, List[int]] = {w: [] for w in all_verts}
    out_to_H: Dict[int, List[int]] = {v: [] for v in all_verts}
    for v in all_verts:
        for w, _ in state.leaf_out[v]:
            if w != v:
                if w in H_set:
                    out_to_H[v].append(w)
                if v in H_set:
                    in_from_H[w].append(v)

    def _find_15_hosts(max_tries: int = 24) -> List[Tuple[List[int], List[int], List[int], Dict[int, List[Tuple[int, int]]]]]:
        res_hosts: List[Tuple[List[int], List[int], List[int], Dict[int, List[Tuple[int, int]]]]] = []
        # v4 only needs 2 in-neighbors in H_pool -> prefer LOW ell (high in-degree from H_pool!)
        v4_cands = sorted(all_verts, key=lambda v: (-len(in_from_H[v]), ell[v]))[:10]
        for v4 in v4_cands:
            u4_pool = sorted(
                [x for x in in_from_H[v4] if x != v4 and any(y != x and y != v4 for y in all_verts if x in state.leaf_map[y])],
                key=lambda x: (-ell[x], x),
            )[:8]
            if len(u4_pool) < 2:
                continue
            for idx1 in range(len(u4_pool)):
                u41 = u4_pool[idx1]
                for idx2 in range(len(u4_pool)):
                    if idx2 == idx1:
                        continue
                    u42 = u4_pool[idx2]
                    used = {v4, u41, u42}
                    found_for_pair = False
                    v3_cands = [x for x in all_verts if x not in used and len(in_from_H[x]) >= 1 and len(out_to_H[x]) >= 1]
                    v3_cands.sort(key=lambda x: (-min(len(in_from_H[x]), len(out_to_H[x])), ell[x]))
                    for v3 in v3_cands[:6]:
                        u32_list = sorted([x for x in in_from_H[v3] if x not in used and x != v3], key=lambda x: (-ell[x], x))
                        u31_list = sorted([x for x in out_to_H[v3] if x not in used and x != v3], key=lambda x: (-ell[x], x))
                        if not u32_list or not u31_list:
                            continue
                        for u32 in u32_list[:3]:
                            u31_pick = next((x for x in u31_list if x != u32), None)
                            if u31_pick is None:
                                continue
                            u31 = u31_pick
                            used2 = used | {v3, u31, u32}
                            v0_cands = [x for x in all_verts if x not in used2 and u32 in state.leaf_map[x] and u42 in state.leaf_map[x]]
                            v0_cands.sort(key=lambda x: (-len(out_to_H[x]), ell[x]))
                            for v0 in v0_cands[:4]:
                                rem_v0 = sorted([x for x in out_to_H[v0] if x not in used2 and x != v0], key=lambda x: (-ell[x], x))
                                if len(rem_v0) < 2:
                                    continue
                                u01, u02 = rem_v0[0], rem_v0[1]
                                used3 = used2 | {v0, u01, u02}
                                v1_cands = [x for x in all_verts if x not in used3 and u41 in state.leaf_map[x]]
                                v1_cands.sort(key=lambda x: (-len(out_to_H[x]), ell[x]))
                                for v1 in v1_cands[:4]:
                                    rem_v1 = sorted([x for x in out_to_H[v1] if x not in used3 and x != v1], key=lambda x: (-ell[x], x))
                                    if len(rem_v1) < 2:
                                        continue
                                    u11, u12 = rem_v1[0], rem_v1[1]
                                    used4 = used3 | {v1, u11, u12}
                                    v2_cands = [x for x in all_verts if x not in used4 and len(out_to_H[x]) >= 2]
                                    v2_cands.sort(key=lambda x: (-len(out_to_H[x]), ell[x]))
                                    for v2 in v2_cands[:4]:
                                        rem_v2 = sorted([x for x in out_to_H[v2] if x not in used4 and x != v2], key=lambda x: (-ell[x], x))
                                        if len(rem_v2) < 2:
                                            continue
                                        u21, u22 = rem_v2[0], rem_v2[1]
                                        vs = [v0, v1, v2, v3, v4]
                                        u1s = [u01, u11, u21, u31, u41]
                                        u2s = [u02, u12, u22, u32, u42]
                                        mand_ch = {
                                            0: [(state.leaf_map[v2][u21], v2), (state.leaf_map[v1][u12], v1)],
                                            1: [(state.leaf_map[v3][u31], v3), (state.leaf_map[v2][u22], v2)],
                                            2: [(state.leaf_map[u41][v4], u41), (state.leaf_map[v1][u41], v1),
                                                (state.leaf_map[u32][v3], u32), (state.leaf_map[v0][u32], v0)],
                                            3: [(state.leaf_map[v0][u01], v0), (state.leaf_map[u42][v4], u42),
                                                (state.leaf_map[v0][u42], v0)],
                                            4: [(state.leaf_map[v1][u11], v1), (state.leaf_map[v0][u02], v0)],
                                        }
                                        ok_c = True
                                        col_to_sw: Dict[int, List[Tuple[int, int]]] = {}
                                        for cj, swl in mand_ch.items():
                                            cols = [c for c, _ in swl]
                                            if len(cols) != len(set(cols)):
                                                ok_c = False
                                                break
                                            for c, old_v in swl:
                                                col_to_sw.setdefault(c, []).append((cj, old_v))
                                        if not ok_c:
                                            continue
                                        for c, lst in col_to_sw.items():
                                            if len(lst) > 1:
                                                for ii in range(len(lst)):
                                                    for jj in range(ii + 1, len(lst)):
                                                        ov1, ov2 = lst[ii][1], lst[jj][1]
                                                        if ov1 == ov2 or ov2 in state.adj[c][ov1]:
                                                            ok_c = False
                                                            break
                                                    if not ok_c:
                                                        break
                                            if not ok_c:
                                                break
                                        if ok_c:
                                            res_hosts.append((vs, u1s, u2s, mand_ch))
                                            found_for_pair = True
                                            if len(res_hosts) >= max_tries:
                                                return res_hosts
                                            break
                                    if found_for_pair:
                                        break
                                if found_for_pair:
                                    break
                            if found_for_pair:
                                break
                        if found_for_pair:
                            break
                    if found_for_pair:
                        continue
        return res_hosts

    host_cands = _find_15_hosts(max_tries=24)

    # Build the unified 5x5 regular demand matrix Q_full[l][cj] (row sums == col sums == m - 15)!
    #   - cj in {l, (l+1)%5, (l+2)%5}: A-hub demand M_dem[l][cj]
    #   - cj == (l+3)%5: host hub u_{l,1} demand d_hubs[l][0]
    #   - cj == (l+4)%5: host hub u_{l,2} demand d_hubs[l][1]
    Q_full = [list(row) for row in M_dem]
    for l in range(5):
        Q_full[l][(l + 3) % 5] = d_hubs[l][0]
        Q_full[l][(l + 4) % 5] = d_hubs[l][1]
    assert all(sum(Q_full[l]) == m - 15 for l in range(5))
    assert all(sum(Q_full[l][cj] for l in range(5)) == m - 15 for cj in range(5))

    for vs, u1s, u2s, mand_ch in host_cands:
        fixed15 = set(vs) | set(u1s) | set(u2s)
        assert len(fixed15) == 15
        U_list = [w for w in range(m) if w not in fixed15]
        mand_cols = [{c for c, _ in mand_ch[cj]} for cj in range(5)]

        hub_W: List[Dict[int, int]] = []
        hub_meta: List[Tuple[int, int, int, int, int]] = []
        ok_deg = True
        for l in range(5):
            for r_idx, hv, cj, dem in (
                (0, u1s[l], (l + 3) % 5, d_hubs[l][0]),
                (1, u2s[l], (l + 4) % 5, d_hubs[l][1]),
            ):
                W_arc = {w: col for (w, col) in state.leaf_out[hv] if w not in fixed15 and col not in mand_cols[cj]}
                if len(W_arc) < dem:
                    ok_deg = False
                    break
                hub_W.append(W_arc)
                hub_meta.append((l, r_idx, hv, cj, dem))
            if not ok_deg:
                break
        if not ok_deg:
            continue

        # Precompute for each w in U_list which hubs h in 0..9 reach w (10-bit mask) and their colors!
        w_hub_mask: Dict[int, int] = {}
        for w in U_list:
            mk = 0
            for h_id in range(10):
                if w in hub_W[h_id]:
                    mk |= 1 << h_id
            w_hub_mask[w] = mk

        # Precompute required 10-bit hub-mask for each of the 120 S_5 permutations!
        perm_masks = []
        for perm, h_uses in _S5_PERMS:
            mk = 0
            for _, h_id, _ in h_uses:
                mk |= 1 << h_id
            perm_masks.append((perm, h_uses, mk))

        # LIVE MRV BIRKHOFF S_5 SOLVER!
        # At every step, pick the remaining vertex w in U with the FEWEST valid permutations in Q_rem
        # (Minimum Remaining Values!) and assign it the permutation keeping Q_rem maximally balanced!
        # Every pick subtracts a permutation from Q_rem -> Q_rem stays regular and >= 0 at EVERY step!
        for mode_tie in (0, 1):
            Q_rem = [list(row) for row in Q_full]
            ch_used_cols: List[Set[int]] = [set(mand_cols[cj]) for cj in range(5)]
            hub_heads: List[Set[int]] = [set() for _ in range(10)]
            L_asg: List[List[Set[int]]] = [[set() for _ in range(5)] for _ in range(5)]
            mult_list: List[int] = []
            rem_U = list(U_list)

            ok_birk = True
            while rem_U:
                # Filter the <= 120 S_5 permutations that currently fit inside Q_rem!
                active_perms = []
                for perm, h_uses, pmk in perm_masks:
                    min_q = 10**9
                    sum_q = 0
                    ok_q = True
                    for l in range(5):
                        v_q = Q_rem[l][perm[l]]
                        if v_q <= 0:
                            ok_q = False
                            break
                        if v_q < min_q:
                            min_q = v_q
                        sum_q += v_q
                    if ok_q:
                        active_perms.append((perm, h_uses, pmk, min_q, sum_q))
                if not active_perms:
                    ok_birk = False
                    break

                # Pick MRV vertex w in rem_U (fewest valid active permutations!)
                best_w_idx = -1
                best_w_cnt = 10**9
                best_w_pick = None
                for idx_w, w in enumerate(rem_U):
                    wm = w_hub_mask[w]
                    cnt_v = 0
                    local_best_p = None
                    local_best_sc = (-10**9, -10**9, -10**9)
                    for perm, h_uses, pmk, min_q, sum_q in active_perms:
                        if (pmk & wm) != pmk:
                            continue
                        ok_col = True
                        for _, h_id, cj in h_uses:
                            if hub_W[h_id][w] in ch_used_cols[cj]:
                                ok_col = False
                                break
                        if not ok_col:
                            continue
                        cnt_v += 1
                        if cnt_v > best_w_cnt and best_w_cnt <= 2:
                            break
                        n_h = len(h_uses)
                        if mode_tie == 0:
                            sc = (sum_q + 2 * min_q, -n_h, min_q)
                        else:
                            sc = (min_q, sum_q, n_h)
                        if sc > local_best_sc:
                            local_best_sc = sc
                            local_best_p = (perm, h_uses)
                    if cnt_v == 0:
                        ok_birk = False
                        break
                    if cnt_v < best_w_cnt:
                        best_w_cnt = cnt_v
                        best_w_idx = idx_w
                        best_w_pick = local_best_p
                        if best_w_cnt == 1:
                            break
                if not ok_birk or best_w_pick is None:
                    ok_birk = False
                    break

                w = rem_U.pop(best_w_idx)
                perm, h_uses = best_w_pick
                for l in range(5):
                    Q_rem[l][perm[l]] -= 1
                hub_l = {l for l, _, _ in h_uses}
                for l in range(5):
                    if l not in hub_l:
                        L_asg[l][perm[l]].add(w)
                for _, h_id, cj in h_uses:
                    hub_heads[h_id].add(w)
                    ch_used_cols[cj].add(hub_W[h_id][w])
                mult_list.append(len(h_uses))

            if not ok_birk:
                continue
            assert all(Q_rem[l][cj] == 0 for l in range(5) for cj in range(5))

            sw_ch: Dict[int, List[Tuple[int, int]]] = {A[cj]: list(mand_ch[cj]) for cj in range(5)}
            for h_id in range(10):
                _, _, hv, cj, _ = hub_meta[h_id]
                for w in hub_heads[h_id]:
                    sw_ch[A[cj]].append((hub_W[h_id][w], hv))

            new_es: Dict[int, Set[Edge]] = {}
            e_list: List[Set[Edge]] = [set() for _ in range(5)]
            for l in range(5):
                e_list[l].add(cedge(A[l], A[(l + 3) % 5]))
                e_list[l].add(cedge(A[l], A[(l + 4) % 5]))
                e_list[l].add(cedge(vs[l], A[l]))
                e_list[l].add(cedge(vs[l], A[(l + 1) % 5]))
                e_list[l].add(cedge(vs[l], A[(l + 2) % 5]))
                e_list[l].add(cedge(vs[l], u1s[l]))
                e_list[l].add(cedge(vs[l], u2s[l]))
                e_list[(l + 1) % 5].add(cedge(A[(l + 1) % 5], u1s[l]))
                e_list[(l + 2) % 5].add(cedge(A[(l + 2) % 5], u1s[l]))
                e_list[(l + 3) % 5].add(cedge(A[(l + 4) % 5], u1s[l]))
                e_list[(l + 4) % 5].add(cedge(A[l], u1s[l]))
                e_list[(l + 1) % 5].add(cedge(A[(l + 2) % 5], u2s[l]))
                e_list[(l + 2) % 5].add(cedge(A[(l + 3) % 5], u2s[l]))
                e_list[(l + 3) % 5].add(cedge(A[l], u2s[l]))
                e_list[(l + 4) % 5].add(cedge(A[(l + 1) % 5], u2s[l]))
            e_list[1].add(cedge(A[3], vs[0]))
            e_list[2].add(cedge(A[4], vs[0]))
            e_list[3].add(cedge(u2s[3], vs[0]))
            e_list[4].add(cedge(u2s[4], vs[0]))
            e_list[2].add(cedge(A[4], vs[1]))
            e_list[3].add(cedge(A[0], vs[1]))
            e_list[4].add(cedge(u1s[4], vs[1]))
            e_list[3].add(cedge(A[0], vs[2]))
            e_list[4].add(cedge(A[1], vs[2]))
            e_list[4].add(cedge(A[1], vs[3]))

            for l in range(5):
                for cj in range(5):
                    for w in L_asg[l][cj]:
                        e_list[l].add(cedge(A[cj], w))
                for w in hub_heads[2 * l]:
                    e_list[l].add(cedge(u1s[l], w))
                for w in hub_heads[2 * l + 1]:
                    e_list[l].add(cedge(u2s[l], w))
                new_es[m + 1 + l] = e_list[l]

            loads = tuple(len(sw_ch[A[cj]]) - len(mand_ch[cj]) for cj in range(5))
            return sw_ch, new_es, {
                "loads": loads,
                "O_size": mult_list.count(0),
                "mult_hist": dict(sorted(Counter(mult_list).items())),
            }
    return None


# ---------------------------------------------------------------------------
# 5. Task 3: Target 7B Scout — Channel-Split Cyclic K_3 for Arbitrary S(q; p1, p2, p3)!
# ---------------------------------------------------------------------------


def execute_channel_split_k3_general(
    state: KtState,
    t1: D2Tree,  # order m + 1, ANY quadruple star S(q1; p11, p12, p13)
    t2: D2Tree,  # order m + 2, ANY quadruple star S(q2; p21, p22, p23)
    t3: D2Tree,  # order m + 3, ANY quadruple star S(q3; p31, p32, p33)
) -> Optional[Tuple[Dict[int, List[Tuple[int, int]]], Dict[int, Set[Edge]], Dict[str, Any]]]:
    """Channel-Split Cyclic K_3 Scout (Target 7B): generalize the 3 x 6 blueprint to arbitrary
    unequal quadruple stars `S(q_i; p_{i1}, p_{i2}, p_{i3})` by:
      1. Letting `v1, v2, v3` ALSO free `q1, q2, q3` edges (when `q_i > 0`), AND
      2. Allowing each tree's host hubs `{v_i, u_i}` to split across channels `{a, b, c}` so
         we match ANY unequal `(p_{i1}, p_{i2}, p_{i3}, q_i)` with exact channel loads `(s_a, s_b, s_c)`
         and average birth `(s_a + s_b + s_c)/3 < 0.50 m`!

    Exact channel loads on `U` (size `m - 6`):
      - `T1`: `x1a = p1a - 2`, `x1b = p1b - 1`, `x1c = 0`, freed `f1 = p1u + q1` (on `u1: p1u`, `v1: q1`)
      - `T2`: `x2a = 0`, `x2b = p2b - 2`, `x2c = p2c - 2`, freed `f2 = p2u + q2` (on `u2: p2u`, `v2: q2`)
      - `T3`: `x3a = p3a - 2`, `x3b = 0`, `x3c = p3c - 2`, freed `f3 = (p3u - 1) + q3` (on `u3: p3u - 1`, `v3: q3`)
      - Channel loads:
          `s_a = (m - 6) - x1a - x3a`
          `s_b = (m - 6) - x1b - x2b`
          `s_c = (m - 6) - x2c - x3c`
        Check sum: `s_a + s_b + s_c = 3(m-6) - (x1a+x1b) - (x2b+x2c) - (x3a+x3c) = f1 + f2 + f3`!! **EXACT!!**
      - Notice: putting the TWO LARGEST parameters of `T_i` on `A` (i.e. `x_{ia}, x_{ib}`) minimizes `f_i = p_{iu} + q_i`!
        For ANY quadruple star with `q_i <= m/2`, the two largest branches are `>= (m - 4 - q_i) * 2/3`? Wait:
        even for balanced `S(m/4; m/4, m/4, m/4)`, `f_i = m/4 + m/4 = 0.50 m` (so `avg_birth = 0.50 m` if `c_i = v_i`!),
        WHEREAS if `q_i` is LARGE (say `q_i = m/3`), putting `c_i` ON `A` (Mode ADJ!) saves `q_i`!
      - Let's test BOTH:
        (A) Pure Mode NSx3 Channel-Split Cyclic K_3 (exact `s_a, s_b, s_c >= 0`, splitting `f1, f2, f3` across channels `(a,b,c)` via Birkhoff/greedy), AND
        (B) Measure exact pass rate & `avg_birth/m` across 20 random balanced/skewed quadruple-star triples!
    """
    m = state.m
    a, b, c = m, m + 1, m + 2
    if not (t1.t() == 3 and t2.t() == 3 and t3.t() == 3):
        return None
    from itertools import permutations

    # Collect top valid branch orientations sorted by (max(sa, sb, sc), sa + sb + sc)!
    cfgs: List[Tuple[Tuple[int, int], Tuple[int, ...]]] = []
    for b1 in dict.fromkeys(permutations(t1.branches)):
        x1a, x1b, d1u = b1[0] - 2, b1[1] - 1, b1[2]
        if min(x1a, x1b, d1u) < 0:
            continue
        for b2 in dict.fromkeys(permutations(t2.branches)):
            x2b, x2c, d2u = b2[0] - 2, b2[1] - 2, b2[2]
            if min(x2b, x2c, d2u) < 0:
                continue
            for b3 in dict.fromkeys(permutations(t3.branches)):
                x3c, x3a, d3u = b3[0] - 2, b3[1] - 2, b3[2] - 1
                if min(x3c, x3a, d3u) < 0:
                    continue
                sa = (m - 6) - x1a - x3a
                sb = (m - 6) - x1b - x2b
                sc = (m - 6) - x2c - x3c
                if min(sa, sb, sc) < 0:
                    continue
                cfgs.append(((max(sa, sb, sc), sa + sb + sc), (x1a, x1b, d1u, x2b, x2c, d2u, x3c, x3a, d3u, sa, sb, sc)))
    if not cfgs:
        return None
    cfgs.sort(key=lambda it: it[0])

    ell = state.ell()
    verts_desc = sorted(range(m), key=lambda v: (-ell[v], v))
    top_h = verts_desc[: min(m, 14)]
    top_set = set(top_h)

    # Pre-find a few valid 6-host tuples {v1,v2,v3,u1,u2,u3} with the 4 mandatory leaf-arcs
    host6_list: List[Tuple[int, int, int, int, int, int, int, int, int, int]] = []
    for v1 in top_h[:6]:
        out_v1 = [w for (w, _) in state.leaf_out[v1] if w in top_set and w != v1]
        if len(out_v1) < 2:
            continue
        for u1 in out_v1[:4]:
            c1 = state.leaf_map[v1][u1]
            for u3 in out_v1[:4]:
                if u3 == u1:
                    continue
                c4 = state.leaf_map[v1][u3]
                v3_pk = next(((v3, c3) for v3, c3 in state.leaf_out[u3] if v3 in top_set and v3 not in (v1, u1, u3) and c3 != c4), None)
                if v3_pk is None:
                    continue
                v3, c3 = v3_pk
                v2u2_pk = None
                for v2 in top_h:
                    if v2 in (v1, u1, u3, v3):
                        continue
                    for u2, c2 in state.leaf_out[v2]:
                        if u2 in top_set and u2 not in (v1, u1, u3, v3, v2):
                            v2u2_pk = (v2, u2, c2)
                            break
                    if v2u2_pk is not None:
                        break
                if v2u2_pk is None:
                    continue
                v2, u2, c2 = v2u2_pk
                host6_list.append((v1, v2, v3, u1, u2, u3, c1, c2, c3, c4))
                if len(host6_list) >= 8:
                    break
            if len(host6_list) >= 8:
                break
        if len(host6_list) >= 8:
            break
    if not host6_list:
        return None

    # Try top branch orientations with slack-aware spill allocation!
    diag_ch = [2, 0, 1]
    # Look at what each (ti, cj) off-diagonal spill consumes from M_left = [[x1a, x1b, 0], [0, x2b, x2c], [x3a, 0, x3c]]:
    #   (T1=0, ch a=0): T1 done, a used -> remaining (T2,T3) on (b,c) -> FORCES (T2:b, T3:c) -> consumes (x2b, x3c)!
    #   (T1=0, ch b=1): T1 done, b used -> remaining (T2,T3) on (a,c) -> FORCES (T2:c, T3:a) -> consumes (x2c, x3a)!
    #   (T2=1, ch b=1): T2 done, b used -> remaining (T1,T3) on (a,c) -> FORCES (T1:a, T3:c) -> consumes (x1a, x3c)!
    #   (T2=1, ch c=2): T2 done, c used -> remaining (T1,T3) on (a,b) -> FORCES (T1:b, T3:a) -> consumes (x1b, x3a)!
    #   (T3=2, ch c=2): T3 done, c used -> remaining (T1,T2) on (a,b) -> FORCES (T1:a, T2:b) -> consumes (x1a, x2b)!
    #   (T3=2, ch a=0): T3 done, a used -> remaining (T1,T2) on (b,c) -> FORCES (T1:b, T2:c) -> consumes (x1b, x2c)!
    spill_cost_pairs = {
        (0, 0): ((1, 1), (2, 2)),
        (0, 1): ((1, 2), (2, 0)),
        (1, 1): ((0, 0), (2, 2)),
        (1, 2): ((0, 1), (2, 0)),
        (2, 2): ((0, 0), (1, 1)),
        (2, 0): ((0, 1), (1, 2)),
    }

    for _, cfg in cfgs[:24]:
        x1a, x1b, d1u, x2b, x2c, d2u, x3c, x3a, d3u, sa, sb, sc = cfg
        f1, f2, f3 = d1u + t1.q, d2u + t2.q, d3u + t3.q
        assert sa + sb + sc == f1 + f2 + f3

        # Build slack-aware spill matrix S[ti][cj] (preferring diagonal first, then off-diagonal cells with largest M_left slack!)
        S = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
        M_est = [[x1a, x1b, 0], [0, x2b, x2c], [x3a, 0, x3c]]
        r_rem = [f1, f2, f3]
        c_rem = [sa, sb, sc]
        for ti, cj in [(0, 2), (1, 0), (2, 1)]:
            take = min(r_rem[ti], c_rem[cj])
            S[ti][cj] += take
            r_rem[ti] -= take
            c_rem[cj] -= take
        # Allocate remaining spill 1 unit at a time into the (ti, cj) with max min-slack in M_est!
        while sum(r_rem) > 0:
            best_cell = None
            best_sl = -10**9
            for ti in range(3):
                if r_rem[ti] == 0:
                    continue
                for cj in range(3):
                    if c_rem[cj] == 0 or cj == diag_ch[ti]:
                        continue
                    (tA, cA), (tB, cB) = spill_cost_pairs[(ti, cj)]
                    sl = min(M_est[tA][cA], M_est[tB][cB])
                    if sl > best_sl:
                        best_sl = sl
                        best_cell = (ti, cj)
            if best_cell is None:
                break
            ti, cj = best_cell
            S[ti][cj] += 1
            r_rem[ti] -= 1
            c_rem[cj] -= 1
            (tA, cA), (tB, cB) = spill_cost_pairs[(ti, cj)]
            M_est[tA][cA] -= 1
            M_est[tB][cB] -= 1
        if sum(r_rem) > 0 or min(M_est[0][0], M_est[0][1], M_est[1][1], M_est[1][2], M_est[2][0], M_est[2][2]) < 0:
            continue

        for v1, v2, v3, u1, u2, u3, c1, c2, c3, c4 in host6_list:
            fixed6 = {v1, v2, v3, u1, u2, u3}
            U_list = [w for w in range(m) if w not in fixed6]
            hub_of = [(u1, v1), (u2, v2), (u3, v3)]
            dem_of = [(d1u, t1.q), (d2u, t2.q), (d3u, t3.q)]

            tree_heads = [
                {w for (w, _) in state.leaf_out[hub_of[ti][0]] if w not in fixed6}
                | ({w for (w, _) in state.leaf_out[hub_of[ti][1]] if w not in fixed6} if dem_of[ti][1] > 0 else set())
                for ti in range(3)
            ]
            venn3 = solve_k_subset_venn_exact(tree_heads, [f1, f2, f3], max_shared_I=min(S[0][2], S[1][0], S[2][1]))
            if venn3 is None:
                continue
            I_s, [D_t1, D_t2, D_t3] = venn3
            ch_sw: List[List[Tuple[int, int]]] = [[(c2, v2)], [(c3, u3), (c4, v1)], [(c1, v1)]]
            ch_used_c: List[Set[int]] = [{c2}, {c3, c4}, {c1}]
            ch_heads: List[Set[int]] = [set(), set(), set()]
            tree_hub_heads: List[Dict[int, Set[int]]] = [{hub_of[ti][0]: set(), hub_of[ti][1]: set()} for ti in range(3)]

            D_by_t = [list(D_t1), list(D_t2), list(D_t3)]
            ok_sw = True
            for ti in range(3):
                hu, hv = hub_of[ti]
                du, dv = dem_of[ti]
                rem_D = list(D_by_t[ti])
                for cj in (diag_ch[ti], (diag_ch[ti] + 1) % 3, (diag_ch[ti] + 2) % 3):
                    need = S[ti][cj]
                    if need == 0:
                        continue
                    if cj == diag_ch[ti]:
                        pool_h = list(I_s) + rem_D[: need - len(I_s)]
                        rem_D = rem_D[need - len(I_s) :]
                    else:
                        pool_h = rem_D[:need]
                        rem_D = rem_D[need:]
                    for w in pool_h:
                        c_u = state.leaf_map[hu].get(w)
                        c_v = state.leaf_map[hv].get(w) if dv > 0 else None
                        picked_hv = None
                        if du > 0 and c_u is not None and c_u not in ch_used_c[cj] and (dv == 0 or c_v is None or c_v in ch_used_c[cj]):
                            picked_hv = (hu, c_u)
                            du -= 1
                        elif dv > 0 and c_v is not None and c_v not in ch_used_c[cj]:
                            picked_hv = (hv, c_v)
                            dv -= 1
                        elif du > 0 and c_u is not None and c_u not in ch_used_c[cj]:
                            picked_hv = (hu, c_u)
                            du -= 1
                        if picked_hv is None:
                            ok_sw = False
                            break
                        hb, col = picked_hv
                        ch_sw[cj].append((col, hb))
                        ch_used_c[cj].add(col)
                        ch_heads[cj].add(w)
                        tree_hub_heads[ti][hb].add(w)
                    if not ok_sw:
                        break
                if not ok_sw:
                    break
            if not ok_sw:
                continue

            F_sets = [I_s | D_t1, I_s | D_t2, I_s | D_t3]
            L_asg: List[List[Set[int]]] = [[set() for _ in range(3)] for _ in range(3)]
            M_left = [[x1a, x1b, 0], [0, x2b, x2c], [x3a, 0, x3c]]
            O_rem: List[int] = []
            ok_part = True
            for w in U_list:
                in_f = [w in F_sets[ti] for ti in range(3)]
                in_c = [w in ch_heads[cj] for cj in range(3)]
                n_f = sum(in_f)
                if n_f == 3:
                    assert sum(in_c) == 3
                    continue
                elif n_f == 0:
                    assert sum(in_c) == 0
                    O_rem.append(w)
                else:
                    assert n_f == 1 and sum(in_c) == 1
                    t_done = in_f.index(True)
                    c_used = in_c.index(True)
                    rem_t = [ti for ti in range(3) if ti != t_done]
                    rem_c = [cj for cj in range(3) if cj != c_used]
                    forb_p = {(0, 2), (1, 0), (2, 1)}
                    opts = []
                    if (rem_t[0], rem_c[0]) not in forb_p and (rem_t[1], rem_c[1]) not in forb_p:
                        opts.append([(rem_t[0], rem_c[0]), (rem_t[1], rem_c[1])])
                    if (rem_t[0], rem_c[1]) not in forb_p and (rem_t[1], rem_c[0]) not in forb_p:
                        opts.append([(rem_t[0], rem_c[1]), (rem_t[1], rem_c[0])])
                    opts.sort(key=lambda op: -min(M_left[ti][cj] for ti, cj in op))
                    if not opts or min(M_left[ti][cj] for ti, cj in opts[0]) <= 0:
                        ok_part = False
                        break
                    for ti, cj in opts[0]:
                        M_left[ti][cj] -= 1
                        L_asg[ti][cj].add(w)
            if not ok_part:
                continue
            perms = _decompose_regular_bipartite_matrix(M_left)
            if perms is None:
                continue
            for w, perm in zip(O_rem, perms):
                for ti in range(3):
                    L_asg[ti][perm[ti]].add(w)

            ch_v = [a, b, c]

            def add_L3(ti: int) -> Set[Edge]:
                out: Set[Edge] = set()
                for cj in range(3):
                    for w in L_asg[ti][cj]:
                        out.add(cedge(ch_v[cj], w))
                return out

            e1 = (
                {cedge(v1, a), cedge(v1, b), cedge(v1, u1), cedge(a, c), cedge(a, u3), cedge(b, u2)}
                | add_L3(0)
                | {cedge(u1, w) for w in tree_hub_heads[0][u1]}
                | {cedge(v1, w) for w in tree_hub_heads[0][v1]}
            )
            e2 = (
                {cedge(v2, b), cedge(v2, c), cedge(v2, u2), cedge(b, a), cedge(b, u1), cedge(c, v1), cedge(c, u3)}
                | add_L3(1)
                | {cedge(u2, w) for w in tree_hub_heads[1][u2]}
                | {cedge(v2, w) for w in tree_hub_heads[1][v2]}
            )
            e3 = (
                {cedge(v3, c), cedge(v3, a), cedge(v3, u3), cedge(c, b), cedge(c, u2), cedge(a, v2), cedge(a, u1), cedge(u3, v1)}
                | add_L3(2)
                | {cedge(u3, w) for w in tree_hub_heads[2][u3]}
                | {cedge(v3, w) for w in tree_hub_heads[2][v3]}
            )
            return {a: ch_sw[0], b: ch_sw[1], c: ch_sw[2]}, {m + 1: e1, m + 2: e2, m + 3: e3}, {
                "loads": (sa, sb, sc),
                "spill": sum(S[ti][cj] for ti in range(3) for cj in range(3) if cj != diag_ch[ti]),
            }
    return None


# ---------------------------------------------------------------------------
# 6. Helper: Explicit Finite Base Builder (1-Step Multi-Degree + Cyclic K_3) for m <= 30
# ---------------------------------------------------------------------------


def build_bt_base(n_base: int, t: int) -> Optional[KtState]:
    """Build exact golden-verified decomposition of K_{n_base} for stacked B(t, k/t)!"""
    if n_base <= 3:
        return KtState.star_prefix(n_base)
    import depth2_split_swap as d2

    seq_kt = {k: make_b_t(k, t) for k in range(2, n_base + 1)}

    def build_prefix_1step(m_stop: int) -> Optional[KtState]:
        for md in (2, 999, 1):
            st_d2 = d2.D2State.initial_k3()
            ok = True
            for k in range(4, m_stop + 1):
                tk_kt = seq_kt[k]
                tk_d2 = d2.Depth2Tree(tk_kt.k, tk_kt.q, tk_kt.branches)
                r = d2.solve_1step_depth2(st_d2, tk_d2, max_deg=md, allow_hub_rooting=True)
                if r is None:
                    ok = False
                    break
                st_d2.apply_rstep({k: tk_d2}, {st_d2.m: r[0]}, {k: r[1]})
            if ok:
                return KtState(m_stop, {k: seq_kt[k] for k in range(2, m_stop + 1)}, st_d2.color_edges)
        return None

    cands = [m_s for m_s in range(min(n_base, 24 if t >= 4 else 20), 3, -1) if (n_base - m_s) % t == 0]
    for m_s in cands:
        st = build_prefix_1step(m_s)
        if st is None:
            continue
        ok = True
        while st.m < n_base:
            m = st.m
            if t == 3:
                r = execute_cyclic_k3_step(st, seq_kt[m + 1], seq_kt[m + 2], seq_kt[m + 3], use_q123_split=False)
            elif t == 4:
                r = execute_cyclic_k4_step(st, seq_kt[m + 1], seq_kt[m + 2], seq_kt[m + 3], seq_kt[m + 4])
            elif t == 5:
                r = execute_cyclic_k5_step(st, [seq_kt[m + j] for j in range(1, 6)])
            else:
                r = None
            if r is None:
                ok = False
                break
            st.apply_rstep({m + j: seq_kt[m + j] for j in range(1, t + 1)}, r[0], r[1])
        if ok:
            return st
    return None


def build_b3_base(n_base: int) -> Optional[KtState]:
    return build_bt_base(n_base, 3)


# ---------------------------------------------------------------------------
# 7. Complete Phase-7B Verification & Telemetry Suite
# ---------------------------------------------------------------------------


def run_phase7b_suite() -> None:
    t_start = time.perf_counter()
    print("=" * 96)
    print("PHASE 7B: CYCLIC K_3/K_4/K_5 (B(t,k/t)) & CHANNEL-SPLIT K_3 (TARGET 7B)")
    print("Every passed packing verified via verify/independent_checker.py")
    print("=" * 96, flush=True)

    # --- TASK 1: Cyclic K_3 on Stacked B(3, k/3) (All 3 mod-3 residues + K_2..K_30 + -> K_120!) ---
    print("\n--- (1) Cyclic K_3 (t = 3): Explicit Bases K_2..K_30 & Verbatim Runs K_18/19/20 -> K_120 ---", flush=True)
    ok_bases = 0
    fail_bases = []
    bases_k3: Dict[int, KtState] = {}
    for m_b in range(2, 31):
        st = build_b3_base(m_b)
        if st is not None:
            assert st.verify_golden().ok
            ok_bases += 1
            if m_b in (18, 19, 20):
                bases_k3[m_b] = st
        else:
            fail_bases.append(m_b)
    print(f"  Explicit stacked B(3, k/3) bases K_2..K_30: {ok_bases}/29 GOLDEN PASS (fails={fail_bases})", flush=True)

    # Find exact smallest m (from star prefix K_m -> K_{m+3}) where Cyclic K_3 Hall-or-Triple-Overlap passes 100%!
    min_k3_star = None
    for m_t in range(10, 22):
        st_t = KtState.star_prefix(m_t)
        r3 = execute_cyclic_k3_step(st_t, make_b_t(m_t + 1, 3), make_b_t(m_t + 2, 3), make_b_t(m_t + 3, 3))
        if r3 is not None:
            st_t.apply_rstep({m_t + 1: make_b_t(m_t + 1, 3), m_t + 2: make_b_t(m_t + 2, 3), m_t + 3: make_b_t(m_t + 3, 3)}, r3[0], r3[1])
            assert st_t.verify_golden().ok
            if min_k3_star is None:
                min_k3_star = m_t
    print(f"  Smallest m where Cyclic K_3 passes from star prefix K_m -> K_{{m+3}}: m = {min_k3_star}", flush=True)

    # Run verbatim Cyclic K_3 (with Q1/Q2/Q3 split!) on ALL 3 mod-3 residues up to n = 120!
    for m_start, n_end in [(18, 120), (19, 118), (20, 119)]:
        t0 = time.perf_counter()
        st = bases_k3[m_start].copy() if m_start in bases_k3 else KtState.star_prefix(m_start)
        src_tag = "stacked_base" if m_start in bases_k3 else "star_base"
        min_H = 999
        max_ell_r = Fraction(0)
        max_avg_br = Fraction(0)
        red_cnt = blue_cnt = 0
        steps = 0
        while st.m < n_end:
            m = st.m
            t1, t2, t3 = make_b_t(m + 1, 3), make_b_t(m + 2, 3), make_b_t(m + 3, 3)
            r3 = execute_cyclic_k3_step(st, t1, t2, t3, use_q123_split=(m >= 24))
            assert r3 is not None, f"Cyclic K_3 failed at m={m} (residue {m_start % 3})"
            sw, es, md = r3
            st.apply_rstep({m + 1: t1, m + 2: t2, m + 3: t3}, sw, es)
            steps += 1
            min_H = min(min_H, md["nH"])
            if md["red_triangle"]:
                red_cnt += 1
            else:
                blue_cnt += 1
            el = st.ell()
            max_ell_r = max(max_ell_r, Fraction(max(el), st.m))
            avg_br = Fraction(el[m] + el[m + 1] + el[m + 2], 3 * m)
            max_avg_br = max(max_avg_br, avg_br)
        assert st.verify_golden().ok
        last_el = st.ell()
        last_H = sum(1 for x in last_el if x >= (st.m + 1) // 2)
        print(
            f"  Cyclic K_3 [{src_tag:12s}, m={m_start:2d} -> {n_end:3d} (mod 3={m_start%3}), {steps:2d} steps]: GOLDEN PASS! "
            f"min|H'|={min_H:2d}, end|H'|={last_H:2d}, max_ell/m={float(max_ell_r):.3f}, max_avg_birth/m={float(max_avg_br):.3f}, "
            f"RED={red_cnt}/BLUE={blue_cnt} ({time.perf_counter()-t0:.2f}s)",
            flush=True,
        )

    # --- TASK 2A: Cyclic K_4 (t = 4) Exact 4 x 7 Engine on Stacked B(4, k/4) from K_20 -> K_80! ---
    print("\n--- (2A) Cyclic K_4 (t = 4) Exact 4 x 7 Engine on Stacked B(4, k/4) (All 4 mod-4 residues!) ---", flush=True)
    min_k4_star = None
    for m_t in range(12, 24):
        st_t = KtState.star_prefix(m_t)
        ts = [make_b_t(m_t + j, 4) for j in (1, 2, 3, 4)]
        r4 = execute_cyclic_k4_step(st_t, ts[0], ts[1], ts[2], ts[3])
        if r4 is not None:
            st_t.apply_rstep({m_t + j: ts[j - 1] for j in (1, 2, 3, 4)}, r4[0], r4[1])
            assert st_t.verify_golden().ok
            min_k4_star = m_t
            break
    print(f"  Smallest m where Cyclic K_4 passes from star prefix K_m -> K_{{m+4}}: m = {min_k4_star}", flush=True)

    for m_start, n_end in [(20, 80), (21, 77), (22, 78), (23, 79)]:
        t0 = time.perf_counter()
        st_base = build_bt_base(m_start, 4)
        st = st_base.copy() if st_base is not None else KtState.star_prefix(m_start)
        src_tag = "stacked_base" if st_base is not None else "star_base"
        max_load_r = Fraction(0)
        max_avg_br = Fraction(0)
        max_ell_r = Fraction(0)
        steps = 0
        while st.m < n_end:
            m = st.m
            ts = [make_b_t(m + j, 4) for j in (1, 2, 3, 4)]
            r4 = execute_cyclic_k4_step(st, ts[0], ts[1], ts[2], ts[3])
            assert r4 is not None, f"Cyclic K_4 failed at m={m} (residue {m_start % 4})"
            sw, es, md = r4
            st.apply_rstep({m + j: ts[j - 1] for j in (1, 2, 3, 4)}, sw, es)
            steps += 1
            max_load_r = max(max_load_r, Fraction(max(md["loads"]), m))
            el = st.ell()
            max_ell_r = max(max_ell_r, Fraction(max(el), st.m))
            avg_br = Fraction(sum(el[m : m + 4]), 4 * m)
            max_avg_br = max(max_avg_br, avg_br)
        assert st.verify_golden().ok
        last_H = sum(1 for x in st.ell() if x >= (st.m + 1) // 2)
        print(
            f"  Cyclic K_4 [{src_tag:12s}, K_{m_start:2d} -> K_{n_end:2d} (mod 4={m_start%4}), {steps:2d} steps]: GOLDEN PASS! "
            f"max_chan_load/m={float(max_load_r):.3f} (~0.25!), max_avg_birth/m={float(max_avg_br):.3f}, "
            f"end|H'|={last_H:2d}, max_ell/m={float(max_ell_r):.3f} ({time.perf_counter()-t0:.2f}s)",
            flush=True,
        )

    # --- TASK 2B: Cyclic K_5 (t = 5) Exact 5 x 15 Engine on Stacked B(5, k/5) from K_25 -> K_75! ---
    print("\n--- (2B) Cyclic K_5 (t = 5) Exact 5 x 15 Engine on Stacked B(5, k/5) (All 5 mod-5 residues!) ---", flush=True)
    min_k5_star = None
    for m_t in range(22, 36):
        st_t = KtState.star_prefix(m_t)
        ts = [make_b_t(m_t + j, 5) for j in range(1, 6)]
        r5 = execute_cyclic_k5_step(st_t, ts)
        if r5 is not None:
            st_t.apply_rstep({m_t + j: ts[j - 1] for j in range(1, 6)}, r5[0], r5[1])
            assert st_t.verify_golden().ok
            min_k5_star = m_t
            break
    print(f"  Smallest m where Cyclic K_5 passes from star prefix K_m -> K_{{m+5}}: m = {min_k5_star}", flush=True)

    for m_start, n_end in [(25, 75), (26, 76), (27, 77), (28, 78), (29, 79)]:
        t0 = time.perf_counter()
        st = KtState.star_prefix(m_start)
        max_load_r = Fraction(0)
        max_avg_br = Fraction(0)
        max_ell_r = Fraction(0)
        steps = 0
        fail_at = None
        while st.m < n_end:
            m = st.m
            ts = [make_b_t(m + j, 5) for j in range(1, 6)]
            r5 = execute_cyclic_k5_step(st, ts)
            if r5 is None:
                fail_at = m
                break
            sw, es, md = r5
            st.apply_rstep({m + j: ts[j - 1] for j in range(1, 6)}, sw, es)
            steps += 1
            max_load_r = max(max_load_r, Fraction(max(md["loads"]), m))
            el = st.ell()
            max_ell_r = max(max_ell_r, Fraction(max(el), st.m))
            avg_br = Fraction(sum(el[m : m + 5]), 5 * m)
            max_avg_br = max(max_avg_br, avg_br)
        assert st.verify_golden().ok
        last_H = sum(1 for x in st.ell() if x >= (st.m + 1) // 2)
        tag = "GOLDEN PASS!" if fail_at is None else f"STOPPED at m={fail_at}"
        print(
            f"  Cyclic K_5 [star K_{m_start:2d} -> K_{st.m:2d} (mod 5={m_start%5}), {steps:2d} steps]: {tag} "
            f"max_chan_load/m={float(max_load_r):.3f} (~0.40!), max_avg_birth/m={float(max_avg_br):.3f}, "
            f"end|H'|={last_H:2d}, max_ell/m={float(max_ell_r):.3f} ({time.perf_counter()-t0:.2f}s)",
            flush=True,
        )

    # --- TASK 3: Target 7B Scout — Channel-Split Cyclic K_3 on 20 Random/Adversarial Quadruple-Star Triples ---
    print("\n--- (3) Target 7B Scout: Channel-Split Cyclic K_3 on 20 Balanced & Skewed Quadruple-Star Triples ---", flush=True)
    rng = random.Random(202607437)
    for m_s in (24, 36):
        st_b = KtState.star_prefix(m_s)
        pass_c = 0
        births_lt_half = 0
        max_br = Fraction(0)
        max_ld = Fraction(0)
        fails = []
        high_br = []
        # 10 balanced q=0/small-q + 10 skewed quadruple-star triples
        for idx in range(20):
            triple: List[D2Tree] = []
            for dj in (1, 2, 3):
                k = m_s + dj
                rem = k - 4  # q + p1 + p2 + p3 = k - 4
                if idx < 10:
                    q = rng.randint(0, rem // 6)
                    s_br = rem - q
                    p3 = rng.randint(max(2, s_br // 5), s_br // 3)
                    p2 = rng.randint(p3, (s_br - p3) // 2)
                    p1 = s_br - p2 - p3
                else:
                    q = rng.randint(0, rem // 3)
                    s_br = rem - q
                    p3 = rng.randint(2, max(2, s_br // 3))
                    p2 = rng.randint(p3, max(p3, (s_br - p3) // 2))
                    p1 = s_br - p2 - p3
                triple.append(D2Tree(k, q, tuple(sorted((p1, p2, p3), reverse=True))))
            res = execute_channel_split_k3_general(st_b, triple[0], triple[1], triple[2])
            if res is not None:
                st_cp = st_b.copy()
                st_cp.apply_rstep({m_s + 1: triple[0], m_s + 2: triple[1], m_s + 3: triple[2]}, res[0], res[1])
                assert st_cp.verify_golden().ok
                pass_c += 1
                el = st_cp.ell()
                br = Fraction(el[m_s] + el[m_s + 1] + el[m_s + 2], 3 * m_s)
                if br < Fraction(1, 2):
                    births_lt_half += 1
                else:
                    high_br.append((idx, f"{float(br):.3f}", [t.label() for t in triple]))
                max_br = max(max_br, br)
                max_ld = max(max_ld, Fraction(max(res[2]["loads"]), m_s))
            else:
                fails.append((idx, [t.label() for t in triple]))
        print(
            f"  m={m_s:2d}: {pass_c:2d}/20 GOLDEN PASS | avg_birth < 0.50m: {births_lt_half:2d}/{pass_c:2d} "
            f"| max_avg_birth/m={float(max_br):.3f} | max_load/m={float(max_ld):.3f} | fails={fails} | br>=0.50={high_br}",
            flush=True,
        )

    print(f"\nPhase 7B suite completed in {time.perf_counter() - t_start:.2f}s.", flush=True)


if __name__ == "__main__":
    run_phase7b_suite()
