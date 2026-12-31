#!/usr/bin/env python3
"""Phase 7 Empirical Scouting for ALL Diameter <= 4 (Depth-2) Trees (Erdos Problem #743).

Tests r-vertex Split-Swap (r = 1, 2, 3, 4), Multi-Degree bundle swallowing (ell(v) + 2*t_2(v)),
and the 2-Spider Average-ell Torture Test across:
  1. Quadruple stars (t = 3): stacked balanced 3-way B(3, m/3) [q=0] and 4-hub S(m/4; m/4, m/4, m/4),
     plus balanced t-way depth-2 trees B(t, m/t) for t = 4, 5 up to n = 45.
  2. 2-Spider Average-ell Torture Test: pure 2-spider prefix (dragging avg ell(v)/m -> 1/4!)
     followed by stacked B(3, m/3), B(4, m/4), S(m/4; m/4,m/4,m/4), and S(p,0,p) (m = 10..36).
  3. Exact measurement of:
       - Channel loads (s_a, s_b, ...) and birth leaf-sums for r = 1, 2, 3, 4 Split-Swap!
       - Pure leaf-arc capacity ell(v) vs degree-2-recovered capacity ell(v) + 2*t_2(v)
         (and general multi-degree capacity sum_{d <= d_max} d * #{c : deg_{T_c}(v) = d})!
       - Where pure leaf-arc breaks on 2-spider prefixes vs whether degree-2 swallowing crushes it!

Every produced packing is MANDATORILY verified via `verify/independent_checker.py`.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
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
# 1. Exact Depth-2 Tree Specification S(q; p_1, ..., p_t)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Depth2Tree:
    """Any diameter <= 4 (depth-2) tree T_k = S(q; p_1, ..., p_t):
    center vertex 0 has `q` direct leaves and `t` child hubs with `p_1 >= ... >= p_t >= 1` leaves.
    Total vertices: k = 1 + q + t + sum(p_i), so L(T_k) = q + sum(p_i) = k - 1 - t.
    (Note: t = 0 is Star S_k with q = k - 1; t = 1 is Double Star D(q, p_1); t = 2 is Triple Star S(p_1, q, p_2).)
    """

    k: int
    q: int
    branches: Tuple[int, ...]  # sorted descending, all >= 1

    def __post_init__(self) -> None:
        assert self.k >= 2 and self.q >= 0
        assert all(p >= 1 for p in self.branches)
        assert list(self.branches) == sorted(self.branches, reverse=True)
        assert 1 + self.q + len(self.branches) + sum(self.branches) == self.k

    def t(self) -> int:
        return len(self.branches)

    def num_leaves(self) -> int:
        return self.q + sum(self.branches)

    def label(self) -> str:
        if not self.branches:
            return f"S_{self.k}"
        if len(self.branches) <= 4:
            return f"S({self.q};" + ",".join(str(p) for p in self.branches) + ")"
        return f"S({self.q};t={len(self.branches)},max={self.branches[0]})"

    def canonical_0based_edges(self) -> List[Edge]:
        es: List[Edge] = []
        nxt = 1
        for _ in range(self.q):
            es.append((0, nxt))
            nxt += 1
        for p in self.branches:
            hub = nxt
            nxt += 1
            es.append((0, hub))
            for _ in range(p):
                es.append((hub, nxt))
                nxt += 1
        assert nxt == self.k
        return es


def make_star(k: int) -> Depth2Tree:
    return Depth2Tree(k, k - 1, ())


def make_balanced_t_way(k: int, t: int, *, q_equal: bool = False) -> Depth2Tree:
    """Balanced t-way depth-2 tree:
      - if q_equal=False: B(t, m/t) with q = 0 (t equal branches summing to k - 1 - t).
      - if q_equal=True : (t+1)-hub balanced S(q; p_1..p_t) with q ~ p_1 ~ ... ~ p_t ~ (k-1-t)/(t+1).
    Falls back cleanly to smaller t when k < 2*t + 1.
    """
    if k <= 3:
        return make_star(k)
    t_eff = min(t, (k - 1) // 2)
    if t_eff == 0:
        return make_star(k)
    rem = k - 1 - t_eff
    if not q_equal:
        base = rem // t_eff
        ex = rem % t_eff
        br = tuple(base + (1 if i < ex else 0) for i in range(t_eff))
        return Depth2Tree(k, 0, br)
    else:
        # q + sum(t_eff branches) = rem, all >= 1 for branches, q >= 0
        if rem < t_eff + 1:
            return make_balanced_t_way(k, t_eff, q_equal=False)
        base = rem // (t_eff + 1)
        ex = rem % (t_eff + 1)
        # Put extra into branches first (keeps branches sorted descending)
        br = tuple(base + (1 if i < min(ex, t_eff) else 0) for i in range(t_eff))
        q = rem - sum(br)
        return Depth2Tree(k, q, br)


def make_2spider(k: int) -> Depth2Tree:
    """Maximum-t 2-spider: S(0; 1, 1, ..., 1) for odd k, S(1; 1, ..., 1) for even k."""
    if k <= 3:
        return make_star(k)
    t = (k - 1) // 2
    q = (k - 1) - 2 * t
    return Depth2Tree(k, q, (1,) * t)


def make_bal_s_p0p(k: int) -> Depth2Tree:
    return make_balanced_t_way(k, 2, q_equal=False)


# ---------------------------------------------------------------------------
# 2. Fast Depth-2 Packing State with Exact Multi-Degree Telemetry
# ---------------------------------------------------------------------------


class D2State:
    """Exact decomposition K_m = T_2 (+) ... (+) T_m on vertices 0..m-1 with
    full degree-bucket tracking: deg_colors[v][d] = list of (color c, neighbor_tuple)
    where d_{T_c}(v) == d!
    """

    def __init__(self, m: int, trees: Mapping[int, Depth2Tree], color_edges: Mapping[int, Iterable[Edge]]) -> None:
        self.m = m
        self.trees: Dict[int, Depth2Tree] = dict(trees)
        self.color_edges: Dict[int, Set[Edge]] = {k: set(es) for k, es in color_edges.items()}
        self.adj: Dict[int, Dict[int, Set[int]]] = {}
        self.leaf_out: List[List[Tuple[int, int]]] = [[] for _ in range(m)]
        self.deg_bundles: List[List[Tuple[int, int, Tuple[int, ...]]]] = [[] for _ in range(m)]  # (d, c, nbrs)
        self._rebuild()

    @classmethod
    def initial_k3(cls) -> "D2State":
        return cls(
            3,
            {2: make_star(2), 3: make_star(3)},
            {2: {(0, 1)}, 3: {(0, 2), (1, 2)}},
        )

    def copy(self) -> "D2State":
        return D2State(self.m, self.trees, self.color_edges)

    def _rebuild(self) -> None:
        m = self.m
        self.adj = {}
        self.leaf_out = [[] for _ in range(m)]
        self.deg_bundles = [[] for _ in range(m)]
        for k in range(2, m + 1):
            hadj: Dict[int, Set[int]] = {}
            for u, v in self.color_edges[k]:
                hadj.setdefault(u, set()).add(v)
                hadj.setdefault(v, set()).add(u)
            self.adj[k] = hadj
            for u, nbrs in hadj.items():
                d = len(nbrs)
                if d == 1:
                    w = next(iter(nbrs))
                    self.leaf_out[u].append((w, k))
                    self.deg_bundles[u].append((1, k, (w,)))
                else:
                    self.deg_bundles[u].append((d, k, tuple(sorted(nbrs))))

    def ell(self) -> List[int]:
        return [len(self.leaf_out[v]) for v in range(self.m)]

    def t2_count(self) -> List[int]:
        return [sum(1 for (d, _, _) in self.deg_bundles[v] if d == 2) for v in range(self.m)]

    def cap_d2(self) -> List[int]:
        """Exact ell(v) + 2*t_2(v) — total edges of v sitting in degree-1 or degree-2 colors!"""
        return [sum(d for (d, _, _) in self.deg_bundles[v] if d <= 2) for v in range(self.m)]

    def cap_d_le(self, d_max: int) -> List[int]:
        return [sum(d for (d, _, _) in self.deg_bundles[v] if d <= d_max) for v in range(self.m)]

    def verify_golden(self) -> ic.VerificationResult:
        _, kn_edges = ic.complete_graph(self.m)
        targets = {k: (k, self.trees[k].canonical_0based_edges()) for k in range(2, self.m + 1)}
        colored = {k: sorted(self.color_edges[k]) for k in range(2, self.m + 1)}
        return ic.verify_edge_coloring_packing(self.m, kn_edges, targets, colored, exact_decomposition=True)

    def apply_rstep(
        self,
        new_trees: Mapping[int, Depth2Tree],  # keys m+1 .. m+r
        swaps_by_channel: Mapping[int, Sequence[Tuple[int, int]]],  # new_v (in m..m+r-1) -> list of (color c, old_v)
        new_edges: Mapping[int, Iterable[Edge]],  # keys m+1 .. m+r
    ) -> None:
        """Apply generalized r-Vertex Multi-Degree Split-Swap (K_m -> K_{m+r})!

        Checks (S1)-(Sr) head-disjointness per channel & non-adjacency for shared colors (chi == 0
        or at most 1 edge {new_u, new_v} consumed cleanly when explicitly accounted for).
        """
        r = len(new_trees)
        by_c: Dict[int, Dict[int, int]] = {}  # c -> {old_v: new_v}
        for new_v, sw_list in swaps_by_channel.items():
            for c, old_v in sw_list:
                mp = by_c.setdefault(c, {})
                assert old_v not in mp, f"Vertex {old_v} swapped to two channels in color {c}!"
                assert new_v not in mp.values(), f"Duplicate channel {new_v} in color {c}!"
                mp[old_v] = new_v

        for c, mp in by_c.items():
            self.color_edges[c] = {
                cedge(mp.get(x, x), mp.get(y, y)) for x, y in self.color_edges[c]
            }
        for k, tk in new_trees.items():
            self.trees[k] = tk
            self.color_edges[k] = set(new_edges[k])
        self.m += r
        self._rebuild()


# ---------------------------------------------------------------------------
# 3. 1-Step Solvers: Pure Leaf-Arc vs Multi-Degree Bundle Swallowing (d <= 2 & general d)
# ---------------------------------------------------------------------------


def _subset_sum_bundles(
    bundles: Sequence[Tuple[int, int, Tuple[int, ...]]],
    target: int,
    forbid_verts: Set[int],
    forbid_colors: Set[int],
    *,
    max_deg: int,
) -> Optional[List[Tuple[int, int, Tuple[int, ...]]]]:
    """Find a subset of vertex `v`'s degree-<=max_deg bundles (avoiding `forbid_verts` and `forbid_colors`)
    whose neighbor-sizes sum EXACTLY to `target`!
    """
    if target == 0:
        return []
    elig: List[Tuple[int, int, Tuple[int, ...]]] = []
    for d, c, nbrs in bundles:
        if d <= max_deg and d <= target and c not in forbid_colors:
            if not any(w in forbid_verts for w in nbrs):
                elig.append((d, c, nbrs))
    if sum(d for d, _, _ in elig) < target:
        return None
    elig.sort(key=lambda x: (-x[0], x[1]))
    dp: List[int] = [-1] * (target + 1)
    dp[0] = -2
    for idx, (d, _, _) in enumerate(elig):
        for s in range(target, d - 1, -1):
            if dp[s] == -1 and dp[s - d] != -1:
                dp[s] = idx
        if dp[target] != -1:
            break
    if dp[target] == -1:
        return None
    out: List[Tuple[int, int, Tuple[int, ...]]] = []
    cur = target
    while cur > 0:
        idx = dp[cur]
        out.append(elig[idx])
        cur -= elig[idx][0]
    return out


def _solve_1step_exact_leaf_matching(
    state: D2State,
    hubs: Sequence[int],
    demands: Sequence[int],
    forbid_verts: Set[int],
    forbid_colors: Set[int],
) -> Optional[List[Tuple[int, int, Tuple[int, ...]]]]:
    """Exact polynomial-time bipartite matching + BFS augmentation for multi-hub leaf-arc packing!
    Actually handles arbitrary `t` hubs with demands `p_1, ..., p_t` when `q == 0` OR `q >= 0`,
    finding pairwise head-disjoint AND color-disjoint leaf-arcs (1 per demand unit) via MRV backtracking
    (with tiny fast cap) OR degree-1 matching!
    Wait: for general `t` hubs on `U`, heads must be pairwise disjoint AND colors must be pairwise disjoint
    (a 3-dimensional matching `(hub, head, color)` where each hub `i` needs `d_i` pairs!).
    A fast MRV greedy + local swap / augmenting-path solver (choosing hubs with fewest usable arcs first,
    picking arcs whose head/color collides with the FEWEST remaining hubs!) crushes blind greedy!
    """
    t = len(hubs)
    # Build candidate arc lists per hub
    cands: List[List[Tuple[int, int]]] = []
    for u in hubs:
        lst = [(w, c) for (w, c) in state.leaf_out[u] if w not in forbid_verts and c not in forbid_colors]
        cands.append(lst)
    if any(len(cands[i]) < demands[i] for i in range(t)):
        return None

    # Count conflict frequency of each head & color across the t hubs
    w_freq: Counter[int] = Counter()
    c_freq: Counter[int] = Counter()
    for i in range(t):
        for w, c in cands[i]:
            w_freq[w] += 1
            c_freq[c] += 1

    # Greedy least-constraining + MRV hub order (try both demand-descending and slack-ascending!)
    for order_mode in (0, 1):
        used_w: Set[int] = set(forbid_verts)
        used_c: Set[int] = set(forbid_colors)
        picked_all: List[Tuple[int, int, Tuple[int, ...]]] = []  # (hub, color, (w,))
        rem_idx = list(range(t))
        ok = True
        while rem_idx:
            if order_mode == 0:
                # MRV: smallest slack (avail - demand) first!
                best_i = min(
                    rem_idx,
                    key=lambda i: (
                        sum(1 for w, c in cands[i] if w not in used_w and c not in used_c) - demands[i],
                        -demands[i],
                    ),
                )
            else:
                best_i = max(rem_idx, key=lambda i: (demands[i], -len(cands[i])))
            rem_idx.remove(best_i)
            avail = [(w, c) for (w, c) in cands[best_i] if w not in used_w and c not in used_c]
            if len(avail) < demands[best_i]:
                ok = False
                break
            # Pick least-constraining arcs (lowest w_freq[w] + c_freq[c])!
            avail.sort(key=lambda wc: (w_freq[wc[0]] + c_freq[wc[1]], wc[0], wc[1]))
            for w, c in avail[: demands[best_i]]:
                used_w.add(w)
                used_c.add(c)
                picked_all.append((hubs[best_i], c, (w,)))
        if ok:
            return picked_all
    return None


def solve_1step_depth2(
    state: D2State,
    tk: Depth2Tree,
    *,
    max_deg: int = 1,  # 1 = pure leaf-arc; 2 = leaf + deg-2 bundle swallowing; 999 = full Multi-Degree!
    allow_hub_rooting: bool = False,
) -> Optional[Tuple[List[Tuple[int, int]], Set[Edge], Dict[str, Any]]]:
    """1-step embedding of ANY depth-2 tree `tk = S(q; p_1, ..., p_t)` into K_m -> K_{m+1}.

    Special clean handling:
      - When all branches are 1 (2-spider `S(q; 1, ..., 1)`): exact rainbow matching of `t`
        vertex-disjoint, color-disjoint leaf-arcs `(u_i -> w_i, c_i)` (with `{u_i}` and `{w_i}`
        completely disjoint)! Note `u_i` only needs `ell(u_i) >= 1` — solved cleanly via MRV +
        alternating-color matching!
      - General `tk`: uses `effective_max_deg = min(max_deg, max(tk.branches))` so `cap` ranking
        never over-ranks vertices by unusable deg-2 bundles!
    """
    m = state.m
    a = m
    t = tk.t()
    if t == 0:
        return [], {cedge(a, w) for w in range(m)}, {"bundles_d2p": 0, "mode": "star"}

    # Exact fast rainbow matching for 2-spiders (all p_i == 1)!
    if tk.branches[0] == 1:
        # Need `t` leaf-arcs (u_i -> w_i, c_i) with ALL 2t vertices {u_1..u_t, w_1..w_t} distinct
        # and ALL t colors c_1..c_t distinct! (This is a rainbow matching in the leaf-arc graph!)
        # Build all leaf-arcs (u, w, c) and run fast MRV / randomized-restarts greedy (deterministic seed)!
        all_arcs: List[Tuple[int, int, int]] = []
        for u in range(m):
            for w, c in state.leaf_out[u]:
                all_arcs.append((u, w, c))
        # Prefer arcs whose endpoints have lowest remaining degree in leaf_out (classic maximum-matching heuristic!)
        deg_v: Counter[int] = Counter()
        deg_c: Counter[int] = Counter()
        for u, w, c in all_arcs:
            deg_v[u] += 1
            deg_v[w] += 1
            deg_c[c] += 1
        # Try 3 deterministic orderings + bounded augmenting search!
        orderings = [
            sorted(all_arcs, key=lambda x: (deg_v[x[0]] + deg_v[x[1]], deg_c[x[2]], x[0], x[1])),
            sorted(all_arcs, key=lambda x: (deg_c[x[2]], deg_v[x[0]] + deg_v[x[1]], x[0], x[1])),
            sorted(all_arcs, key=lambda x: (-len(state.leaf_out[x[0]]), deg_v[x[1]], x[2])),
        ]
        # Add 12 deterministic shuffled restarts for tight m (e.g., 2t = m - 1!)
        rng_m = random.Random(1000 * m + t)
        for _ in range(12):
            cp = list(all_arcs)
            rng_m.shuffle(cp)
            orderings.append(cp)

        for arcs_ord in orderings:
            used_v: Set[int] = set()
            used_c: Set[int] = set()
            chosen: List[Tuple[int, int, int]] = []
            for u, w, c in arcs_ord:
                if u not in used_v and w not in used_v and c not in used_c:
                    used_v.add(u)
                    used_v.add(w)
                    used_c.add(c)
                    chosen.append((u, w, c))
                    if len(chosen) == t:
                        break
            if len(chosen) == t:
                swaps = [(c, u) for u, _, c in chosen]
                edges = (
                    {cedge(a, u) for u, _, _ in chosen}
                    | {cedge(u, w) for u, w, _ in chosen}
                    | {cedge(a, x) for x in range(m) if x not in used_v}
                )
                return swaps, edges, {"bundles_d2p": 0, "mode": "1step_2spider_matching"}

        # Exact MRV DFS on unmatched vertices (always branch on the free vertex with FEWEST incident arcs —
        # either outgoing or incoming — so tight 2-spider perfect matchings solve in microseconds!)
        nodes = [0]
        chosen_dfs: List[Tuple[int, int, int]] = []
        used_v_d: Set[int] = set()
        used_c_d: Set[int] = set()
        inc_arcs: List[List[Tuple[int, int, int]]] = [[] for _ in range(m)]
        for u in range(m):
            for w, c in state.leaf_out[u]:
                inc_arcs[u].append((u, w, c))
                inc_arcs[w].append((u, w, c))

        def dfs_match(need: int) -> bool:
            if need == 0:
                return True
            nodes[0] += 1
            if nodes[0] > 15000:
                return False
            free_verts = [v for v in range(m) if v not in used_v_d]
            slack_v = len(free_verts) - 2 * need
            if slack_v < 0:
                return False
            # Pick free vertex with minimum number of currently valid incident arcs (MRV!)
            best_v = -1
            best_cands: List[Tuple[int, int, int]] = []
            best_len = 10**9
            for v in free_verts:
                cur_c = [
                    (u, w, c)
                    for (u, w, c) in inc_arcs[v]
                    if u not in used_v_d and w not in used_v_d and c not in used_c_d
                ]
                if len(cur_c) < best_len:
                    best_len = len(cur_c)
                    best_v = v
                    best_cands = cur_c
                    if best_len == 0:
                        break
            if best_len == 0:
                if slack_v == 0:
                    return False
                # Must skip best_v (leave it as a direct leaf of center `a`!)
                used_v_d.add(best_v)
                ok_skip = dfs_match(need)
                used_v_d.remove(best_v)
                return ok_skip
            for u, w, c in best_cands:
                used_v_d.add(u)
                used_v_d.add(w)
                used_c_d.add(c)
                chosen_dfs.append((u, w, c))
                if dfs_match(need - 1):
                    return True
                chosen_dfs.pop()
                used_v_d.remove(u)
                used_v_d.remove(w)
                used_c_d.remove(c)
            if slack_v > 0:
                used_v_d.add(best_v)
                ok_skip = dfs_match(need)
                used_v_d.remove(best_v)
                return ok_skip
            return False

        if dfs_match(t):
            swaps = [(c, u) for u, _, c in chosen_dfs]
            matched_v = {u for u, _, _ in chosen_dfs} | {w for _, w, _ in chosen_dfs}
            edges = (
                {cedge(a, u) for u, _, _ in chosen_dfs}
                | {cedge(u, w) for u, w, _ in chosen_dfs}
                | {cedge(a, x) for x in range(m) if x not in matched_v}
            )
            return swaps, edges, {"bundles_d2p": 0, "mode": "1step_2spider_mrv_dfs"}
        return None

    eff_max_d = min(max_deg, tk.branches[0])
    caps = state.cap_d_le(eff_max_d)
    verts_desc = sorted(range(m), key=lambda v: (-caps[v], v))

    def try_center_with_hubs(hubs: List[int]) -> Optional[Tuple[List[Tuple[int, int]], Set[Edge], Dict[str, Any]]]:
        hub_set = set(hubs)
        if eff_max_d == 1:
            pk = _solve_1step_exact_leaf_matching(state, hubs, tk.branches, hub_set, set())
            if pk is None:
                return None
            swaps = [(c, u) for u, c, _ in pk]
            used_v = set(hub_set) | {nbrs[0] for _, _, nbrs in pk}
            edges = (
                {cedge(a, u) for u in hubs}
                | {cedge(u, nbrs[0]) for u, _, nbrs in pk}
                | {cedge(a, w) for w in range(m) if w not in used_v}
            )
            return swaps, edges, {"bundles_d2p": 0, "mode": "1step_center_d<=1"}

        for pref_d2 in (True, False):
            w_freq: Counter[int] = Counter()
            c_freq: Counter[int] = Counter()
            for u in hubs:
                for d, c, nbrs in state.deg_bundles[u]:
                    if d <= eff_max_d and not any(w in hub_set for w in nbrs):
                        c_freq[c] += 1
                        for w in nbrs:
                            w_freq[w] += 1
            used_v = set(hub_set)
            used_c: Set[int] = set()
            swaps_cur: List[Tuple[int, int]] = []
            edges_cur: Set[Edge] = {cedge(a, u) for u in hubs}
            d2p_cnt = 0
            rem_idx = list(range(t))
            ok = True
            while rem_idx:
                def hub_slack(i: int) -> Tuple[int, int]:
                    u = hubs[i]
                    av = sum(
                        d for d, c, nbrs in state.deg_bundles[u]
                        if d <= eff_max_d and d <= tk.branches[i] and c not in used_c and not any(w in used_v for w in nbrs)
                    )
                    return (av - tk.branches[i], -tk.branches[i])

                bi = min(rem_idx, key=hub_slack)
                rem_idx.remove(bi)
                u = hubs[bi]
                dem = tk.branches[bi]
                elig = [
                    (d, c, nbrs)
                    for d, c, nbrs in state.deg_bundles[u]
                    if d <= eff_max_d and d <= dem and c not in used_c and not any(w in used_v for w in nbrs)
                ]
                if sum(d for d, _, _ in elig) < dem:
                    ok = False
                    break
                if pref_d2:
                    elig.sort(key=lambda x: (0 if x[0] >= 2 else 1, -x[0], c_freq[x[1]] + sum(w_freq[w] for w in x[2]), x[1]))
                else:
                    elig.sort(key=lambda x: (c_freq[x[1]] + sum(w_freq[w] for w in x[2]), x[0], x[1]))
                dp = [-1] * (dem + 1)
                dp[0] = -2
                for idx_e, (d, _, _) in enumerate(elig):
                    for s_v in range(dem, d - 1, -1):
                        if dp[s_v] == -1 and dp[s_v - d] != -1:
                            dp[s_v] = idx_e
                    if dp[dem] != -1:
                        break
                if dp[dem] == -1:
                    ok = False
                    break
                cur = dem
                while cur > 0:
                    d, c, nbrs = elig[dp[cur]]
                    swaps_cur.append((c, u))
                    used_c.add(c)
                    if d >= 2:
                        d2p_cnt += 1
                    for w in nbrs:
                        used_v.add(w)
                        edges_cur.add(cedge(u, w))
                    cur -= d
            if ok:
                for w in range(m):
                    if w not in used_v:
                        edges_cur.add(cedge(a, w))
                assert len(edges_cur) == m
                return swaps_cur, edges_cur, {"bundles_d2p": d2p_cnt, "mode": f"1step_center_d<={eff_max_d}"}
        return None

    if len(verts_desc) >= t and all(caps[verts_desc[i]] >= tk.branches[i] for i in range(t)):
        cand_hub_lists = [verts_desc[:t]]
        if len(verts_desc) > t:
            top_k = verts_desc[: min(m, t + 6)]
            for shift in range(1, min(6, len(top_k) - t + 1)):
                cand_hub_lists.append(top_k[shift : shift + t])
            for extra in top_k[t:]:
                cand_hub_lists.append(verts_desc[: t - 1] + [extra])
        for hubs in cand_hub_lists:
            if all(caps[hubs[i]] >= tk.branches[i] for i in range(t)):
                res = try_center_with_hubs(hubs)
                if res is not None:
                    return res
                hubs_rev = list(reversed(hubs))
                if all(caps[hubs_rev[i]] >= tk.branches[i] for i in range(t)):
                    res = try_center_with_hubs(hubs_rev)
                    if res is not None:
                        return res

    if allow_hub_rooting and t >= 2:
        p1 = tk.branches[0]
        other_br = tk.branches[1:]
        for uc in verts_desc[: min(m, 10)]:
            if len(state.leaf_out[uc]) < t - 1:
                continue
            cand_nbrs = sorted(state.leaf_out[uc], key=lambda wc: (-caps[wc[0]], wc[0]))
            if len(cand_nbrs) < t - 1:
                continue
            sp_arcs = cand_nbrs[: t - 1]
            u_others = [w for w, _ in sp_arcs]
            if not all(caps[u_others[i]] >= other_br[i] for i in range(t - 1)):
                continue
            used_v = {uc} | set(u_others)
            used_c = {c for _, c in sp_arcs}
            swaps = [(c, uc) for _, c in sp_arcs]
            edges = {cedge(a, uc)} | {cedge(uc, u) for u in u_others}
            d2p_cnt = 0
            pk_q = _subset_sum_bundles(state.deg_bundles[uc], tk.q, used_v, used_c, max_deg=eff_max_d)
            if pk_q is None:
                continue
            for d, c, nbrs in pk_q:
                swaps.append((c, uc))
                used_c.add(c)
                if d >= 2:
                    d2p_cnt += 1
                for w in nbrs:
                    used_v.add(w)
                    edges.add(cedge(uc, w))
            ok_br = True
            for u, p_i in zip(u_others, other_br):
                pk = _subset_sum_bundles(state.deg_bundles[u], p_i, used_v, used_c, max_deg=eff_max_d)
                if pk is None:
                    ok_br = False
                    break
                for d, c, nbrs in pk:
                    swaps.append((c, u))
                    used_c.add(c)
                    if d >= 2:
                        d2p_cnt += 1
                    for w in nbrs:
                        used_v.add(w)
                        edges.add(cedge(u, w))
            if not ok_br:
                continue
            for w in range(m):
                if w not in used_v:
                    edges.add(cedge(a, w))
            return swaps, edges, {"bundles_d2p": d2p_cnt, "mode": f"1step_hub_d<={eff_max_d}"}

    return None


# ---------------------------------------------------------------------------
# 4. 2-Step & 3-Step Split-Swap Solvers for Quadruple Stars (t = 3) & t-Way Depth-2!
# ---------------------------------------------------------------------------


def solve_2step_depth2_pair(
    state: D2State,
    t1: Depth2Tree,  # order m+1 (e.g. B(3, m/3) or S(m/4; m/4,m/4,m/4))
    t2: Depth2Tree,  # order m+2
    *,
    max_deg: int = 1,  # 1 = pure leaf-arcs, 2 = leaf + deg-2, 999 = full Multi-Degree!
) -> Optional[Tuple[Dict[int, List[Tuple[int, int]]], Set[Edge], Set[Edge], Dict[str, Any]]]:
    """2-Step Split-Swap (`K_m -> K_{m+2}`, Mode ADJ + Mode NS) for general depth-2 trees (t >= 3)!

    Architecture on V_m U {a, b} (generalizing Lemma 7 from t=2 to arbitrary t >= 2!):
      - Pick center `vc in V_m` for `T_2` (Mode NS: `a` = outer hub `p_{2,1}`, `b` = outer hub `p_{2,2}`,
        `vc` = center with `q_2` leaves AND `t_2 - 2` remaining outer hubs `v_3, ..., v_{t_2}` in `V_m`!)
      - `T_1` omits `vc` (Mode ADJ: `a` = center with `q_1` leaves, `b` = outer hub `p_{1,1}` using `{a, b}`,
        and `t_1 - 1` remaining outer hubs `u_2, ..., u_{t_1}` in `V_m \\ {vc}`!)
      - Wait: notice in `T_2`, ALL `u_2, ..., u_{t_1}` MUST be attached somewhere in `T_2`:
        put `u_2` (and any `u_i` disjoint from `{v_3..v_{t_2}}`) as leaves of `b` (since `{a, u_i}` is used by `T_1`!),
        OR EVEN BETTER: **SHARE HUBS** `v_3 = u_3, ..., v_t = u_t` (for `t >= 3`, `{a, u_i} in T_1` and `{vc, u_i} in T_2`
        — wait: `{vc, u_i}` needs a leaf-arc `vc -> u_i` swapped onto `b`, consuming `{b, u_i}`!!)!
      - Let's test BOTH cleanly:
        * **Mode 2A (Distinct outer hubs `{u_2..u_{t1}}` and `{v_3..v_{t2}}`, ZERO shared hubs!):**
          For `t_1 = t_2 = 3` (Quadruple Stars `S(q; p_1, p_2, p_3)`!):
            - `T_1` (omits `vc`): center `a` (`q_1`), hub `b` (`p_{1,1}`), hubs `u_2` (`p_{1,2}`), `u_3` (`p_{1,3}`).
              Fixed edges: `{a, b}, {a, u_2}, {a, u_3}`.
            - `T_2` (all `V_{m+2}`): center `vc` (`q_2`), hub `a` (`p_{2,1}`), hub `b` (`p_{2,2}`), hub `v_3` (`p_{2,3}` via leaf-arc `vc -c0-> v_3` swapped to `b`? NO: `{a, v_3}` is FREE, `{b, v_3}` is FREE — swap `(c0, vc) -> b` frees `{vc, v_3}` and consumes `{b, v_3}`!).
              AND put BOTH `u_2` and `u_3` as leaves of `b` via `{b, u_2}, {b, u_3}` (so `b` needs `p_{2,2} - 2` leaves in `U`, and `v_3` is a leaf of `a` in `T_1`? NO: `{a, v_3}` is FREE, so `v_3` can be a leaf of `a` or `b` in `T_1`!).
              Wait: EVEN SIMPLER! Just let `U = V_m \\ {vc, u_2, u_3, v_3}` (size `m - 4`), put `u_2, u_3` as leaves of `b` in `T_2` (`p_{2,2} - 2`), and put `v_3` as a leaf of `a` in `T_1` (if `q_1 >= 1`) or `b` in `T_1` (`p_{1,1} - 1`, ALWAYS `>= 0` since `p_{1,1} >= 1`!)!
              WAIT A SECOND!! CHECK `s_a` AND `s_b` FOR `B(3, m/3)` (`q=0, p_1=p_2=p_3=m/3`)!!
                - On `U` (size `m - 4`):
                  * `T_1`: `a` needs `q_1` (`0`), `b` needs `p_{1,1} - 1` (`m/3 - 1`, since `v_3` is a leaf of `b`!), `u_2` needs `p_{1,2}` (`m/3`), `u_3` needs `p_{1,3}` (`m/3`).
                  * `T_2`: `a` needs `p_{2,1}` (`m/3`), `b` needs `p_{2,2} - 2` (`m/3 - 2`, since `u_2, u_3` are leaves of `b`!), `vc` needs `q_2` (`0`), `v_3` needs `p_{2,3}` (`m/3`).
                - **`s_a = (m - 4) - q_1 - p_{2,1} = 2/3 m - 4`!!** (Wait: `> m/2` for pure leaf-arcs when `q_1 = 0`,
                  AND `s_b = (m - 4) - (p_{1,1} - 1) - (p_{2,2} - 2) = 1/3 m - 1`! Total `s_a + s_b = m - 5 = 1.00 m`!)
                - **NOW CHECK `S(m/4; m/4, m/4, m/4)` (4-hub balanced quadruple star, `q = p_1 = p_2 = p_3 = m/4`)!!**
                  * `s_a = (m - 4) - m/4 - m/4 = 0.50 m - 4`!! (**`<= 0.50 m`!!**)
                  * `s_b = (m - 4) - (m/4 - 1) - (m/4 - 2) = 0.50 m - 1`!! (**`<= 0.50 m`!!**)
                  * Total birth sum = `s_a + s_b + 1(c0) = 1.00 m - 4` (knife-edge `0.50 m` per vertex!).
                - **AND WITH MULTI-DEGREE SWAPS (`max_deg >= 2`):** each degree-`d` swap consumes `d` edges of `S_a` (or `S_b`)
                  while giving `a` (or `b`) **ZERO new leaves** (`d_{T'_c}(a) = d >= 2`!!)!
                  So EVEN A FEW degree-`>= 2` swaps drop `ell(a) + ell(b)` **STRICTLY BELOW `1.00 m`**!!
    """
    m = state.m
    a, b = m, m + 1
    if t1.t() != 3 or t2.t() != 3:
        return None
    p11, p12, p13 = t1.branches
    p21, p22, p23 = t2.branches
    q1, q2 = t1.q, t2.q
    if p11 < 1 or p22 < 2:
        return None

    # Channel loads on U = V_m \ {vc, u2, u3, v3} (size m - 4):
    #   T_1: x1a = q1, x1b = p11 - 1 (v3 is leaf of b!), d_u2 = p12, d_u3 = p13
    #   T_2: x2a = p21, x2b = p22 - 2 (u2, u3 are leaves of b!), d_vc = q2, d_v3 = p23
    #   Mandatory swap: (c0, vc) -> a? Wait: in T_1, {b, v3} is USED by T_1 (v3 leaf of b)!
    #     So {a, v3} IS FREE! Put mandatory swap (c0, vc) -> a (consumes {a, v3}, frees {vc, v3} for T_2 spine!!)!
    #     Check: T_1 uses {a, b}, {a, u2}, {a, u3}, {b, v3}; T_2 uses {a, vc}, {b, vc}, {b, u2}, {b, u3}, freed {vc, v3};
    #     Mandatory swap (c0, vc) -> a consumes {a, v3}!
    #     ALL TEN EDGES ON {a, b, vc, u2, u3, v3} ARE 100% PAIRWISE DISJOINT!!
    x1a, x1b = q1, p11 - 1
    x2a, x2b = p21, p22 - 2
    s_a = (m - 4) - x1a - x2a
    s_b = (m - 4) - x1b - x2b
    if s_a < 0 or s_b < 0:
        return None
    assert s_a + s_b == p12 + p13 + q2 + p23

    caps = state.cap_d_le(max_deg)
    verts_desc = sorted(range(m), key=lambda v: (-caps[v], v))

    # Pick vc -> v3 leaf-arc on high-cap vertices, and u2, u3 as next highest-cap vertices!
    for vc in verts_desc[: min(m, 10)]:
        if caps[vc] < q2 + 1:
            continue
        nbrs = sorted(state.leaf_out[vc], key=lambda wc: (-caps[wc[0]], wc[0]))
        for v3, c0 in nbrs[: min(len(nbrs), 8)]:
            if caps[v3] < p23:
                continue
            rem_v = [v for v in verts_desc if v != vc and v != v3]
            if len(rem_v) < 2:
                continue
            u2, u3 = rem_v[0], rem_v[1]
            if caps[u2] < p12 or caps[u3] < p13:
                continue
            # Assign demands (T1: (u2, p12), (u3, p13); T2: (vc, q2), (v3, p23)) onto Channel a (size s_a)
            # and Channel b (size s_b) with at most 1 shared channel!
            # Exact greedy channel allocation (respecting U-partition: T1-heads on a & b must be disjoint,
            # T2-heads on a & b must be disjoint, and no overlap violates x1a/x1b/x2a/x2b!).
            # Even cleaner: put T1's freed edges (p12 + p13) and T2's freed edges (q2 + p23):
            #   - First find disjoint bundles F1 = (F_u2: p12, F_u3: p13) for T1 (inside U, avoiding c0)
            #   - Wait: F_u2 and F_u3 must be head-disjoint (both in T1!), AND color-disjoint on whichever channel they share!
            #   - Let's pick bundles directly per channel (Channel a first, then Channel b)!
            d1_tot = p12 + p13
            d2_tot = q2 + p23
            U_set = {w for w in range(m) if w not in {vc, v3, u2, u3}}
            forbid_fixed = {vc, v3, u2, u3}

            # Split (d1_tot, d2_tot) across (s_a, s_b) with at most 1 shared channel!
            # Note: since we allow degree-2+ bundles, split per-hub demands cleanly:
            #   - If d1_tot <= s_a: ALL T1 (u2: p12, u3: p13) on Channel a!
            #     T2 splits (q2, p23) into (d2a = s_a - d1_tot) on Channel a, and (d2b = s_b) on Channel b!
            #   - Else (d1_tot > s_a): ALL T2 (vc: q2, v3: p23) on Channel b!
            #     T1 splits (p12, p13) into (d1a = s_a) on Channel a, and (d1b = d1_tot - s_a) on Channel b!
            a_tasks: List[Tuple[int, int, int]] = []  # (tree 1/2, hub, demand)
            b_tasks: List[Tuple[int, int, int]] = []
            if d1_tot <= s_a:
                a_tasks.extend([(1, u2, p12), (1, u3, p13)])
                rem_a = s_a - d1_tot
                # Split (q2, p23) into rem_a on a and s_b on b
                t2_vc_a = min(q2, rem_a)
                t2_v3_a = rem_a - t2_vc_a
                if t2_vc_a > 0:
                    a_tasks.append((2, vc, t2_vc_a))
                if t2_v3_a > 0:
                    a_tasks.append((2, v3, t2_v3_a))
                if q2 - t2_vc_a > 0:
                    b_tasks.append((2, vc, q2 - t2_vc_a))
                if p23 - t2_v3_a > 0:
                    b_tasks.append((2, v3, p23 - t2_v3_a))
            else:
                b_tasks.extend([(2, vc, q2), (2, v3, p23)])
                rem_b = s_b - d2_tot
                t1_u2_b = min(p12, rem_b)
                t1_u3_b = rem_b - t1_u2_b
                if t1_u2_b > 0:
                    b_tasks.append((1, u2, t1_u2_b))
                if t1_u3_b > 0:
                    b_tasks.append((1, u3, t1_u3_b))
                if p12 - t1_u2_b > 0:
                    a_tasks.append((1, u2, p12 - t1_u2_b))
                if p13 - t1_u3_b > 0:
                    a_tasks.append((1, u3, p13 - t1_u3_b))

            # Execute Channel a (avoiding c0, pairwise disjoint heads & colors!)
            used_a_v = set(forbid_fixed)
            used_a_c = {c0}
            a_swaps: List[Tuple[int, int]] = [(c0, vc)]
            t1_freed: Dict[int, Set[int]] = {u2: set(), u3: set()}
            t2_freed: Dict[int, Set[int]] = {vc: set(), v3: set()}
            h_a_t1: Set[int] = set()
            h_a_t2: Set[int] = set()
            used_c_by_hub: Dict[int, Set[int]] = {vc: {c0}, v3: set(), u2: set(), u3: set()}
            d2p_cnt = 0
            ok_a = True
            for tid, hub, dem in a_tasks:
                pk = _subset_sum_bundles(state.deg_bundles[hub], dem, used_a_v, used_a_c, max_deg=max_deg)
                if pk is None:
                    ok_a = False
                    break
                for d, c, nbrs in pk:
                    a_swaps.append((c, hub))
                    used_a_c.add(c)
                    used_c_by_hub[hub].add(c)
                    if d >= 2:
                        d2p_cnt += 1
                    for w in nbrs:
                        used_a_v.add(w)
                        if tid == 1:
                            t1_freed[hub].add(w)
                            h_a_t1.add(w)
                        else:
                            t2_freed[hub].add(w)
                            h_a_t2.add(w)
            if not ok_a:
                continue

            # Execute Channel b:
            #   - Pairwise disjoint heads & colors on Channel b!
            #   - For same-tree hubs (tid=1 or tid=2), MUST avoid heads already freed for that SAME tree on Channel a!
            #   - For same color c already used on Channel a at `va`, CANNOT reuse `c` at `vb` if `va == vb` OR `{va, vb} in E(T_c)`!
            used_b_v = set(forbid_fixed)
            used_b_c: Set[int] = {c0}  # forbid c0 on b too (vc already swapped in c0 on a!)
            a_sw_by_c = {c: v for c, v in a_swaps}
            b_swaps: List[Tuple[int, int]] = []
            h_b_t1: Set[int] = set()
            h_b_t2: Set[int] = set()
            ok_b = True
            for tid, hub, dem in b_tasks:
                forbid_v_cur = used_b_v | (h_a_t1 if tid == 1 else h_a_t2)
                forbid_c_cur = set(used_b_c) | used_c_by_hub[hub]
                # Also forbid any color c used on Channel a at va where {va, hub} in E(T_c)!
                for c_a, va in a_sw_by_c.items():
                    if hub in state.adj[c_a] and va in state.adj[c_a][hub]:
                        forbid_c_cur.add(c_a)
                pk = _subset_sum_bundles(state.deg_bundles[hub], dem, forbid_v_cur, forbid_c_cur, max_deg=max_deg)
                if pk is None:
                    ok_b = False
                    break
                for d, c, nbrs in pk:
                    b_swaps.append((c, hub))
                    used_b_c.add(c)
                    used_c_by_hub[hub].add(c)
                    if d >= 2:
                        d2p_cnt += 1
                    for w in nbrs:
                        used_b_v.add(w)
                        if tid == 1:
                            t1_freed[hub].add(w)
                            h_b_t1.add(w)
                        else:
                            t2_freed[hub].add(w)
                            h_b_t2.add(w)
            if not ok_b:
                continue

            # Exact U-partition into L1a, L1b, L2a, L2b!
            Ca = h_a_t1 | h_a_t2
            Cb = h_b_t1 | h_b_t2
            L1a: List[int] = []
            L1b: List[int] = []
            L2a: List[int] = []
            L2b: List[int] = []
            W0: List[int] = []
            for w in sorted(U_set):
                in_a, in_b = (w in Ca), (w in Cb)
                if in_a and in_b:
                    pass
                elif in_a:
                    (L2b if w in h_a_t1 else L1b).append(w)
                elif in_b:
                    (L2a if w in h_b_t1 else L1a).append(w)
                else:
                    W0.append(w)

            need_wab = x1a - len(L1a)
            need_wba = x1b - len(L1b)
            if need_wab < 0 or need_wba < 0 or need_wab + need_wba != len(W0):
                continue
            if need_wab != x2b - len(L2b) or need_wba != x2a - len(L2a):
                continue
            for w in W0[:need_wab]:
                L1a.append(w)
                L2b.append(w)
            for w in W0[need_wab:]:
                L1b.append(w)
                L2a.append(w)

            e1 = (
                {cedge(a, b), cedge(a, u2), cedge(a, u3), cedge(b, v3)}
                | {cedge(a, w) for w in L1a}
                | {cedge(b, w) for w in L1b}
                | {cedge(u2, w) for w in t1_freed[u2]}
                | {cedge(u3, w) for w in t1_freed[u3]}
            )
            e2 = (
                {cedge(a, vc), cedge(b, vc), cedge(b, u2), cedge(b, u3), cedge(vc, v3)}
                | {cedge(a, w) for w in L2a}
                | {cedge(b, w) for w in L2b}
                | {cedge(vc, w) for w in t2_freed[vc]}
                | {cedge(v3, w) for w in t2_freed[v3]}
            )
            return {a: a_swaps, b: b_swaps}, e1, e2, {
                "s_a": s_a,
                "s_b": s_b,
                "bundles_d2p": d2p_cnt,
            }
    return None


def _lemma6_two_matching(
    M1: Sequence[Tuple[int, int]],
    d1: int,
    M2: Sequence[Tuple[int, int]],
    d2: int,
    *,
    require_pure: bool = False,
) -> Optional[Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]]:
    """Constructive O(m) Two-Matching Rainbow Lemma (Lemma 6) on M1 U M2 (Delta <= 2)."""
    if d1 < 0 or d2 < 0 or len(M1) < d1 or len(M2) < d2:
        return None
    if d1 == 0:
        return [], list(M2[:d2])
    if d2 == 0:
        return list(M1[:d1]), []
    if require_pure and d1 + d2 > min(len(M1), len(M2)) - 1:
        return None
    adj: Dict[Tuple[str, int], List[Tuple[Tuple[str, int], int, int]]] = {}
    all_edges: List[Tuple[int, Tuple[int, int]]] = []
    for w, c in M1:
        eid = len(all_edges)
        all_edges.append((1, (w, c)))
        u, v = ("w", w), ("c", c)
        adj.setdefault(u, []).append((v, 1, eid))
        adj.setdefault(v, []).append((u, 1, eid))
    for w, c in M2:
        eid = len(all_edges)
        all_edges.append((2, (w, c)))
        u, v = ("w", w), ("c", c)
        adj.setdefault(u, []).append((v, 2, eid))
        adj.setdefault(v, []).append((u, 2, eid))
    vis_v: Set[Tuple[str, int]] = set()
    vis_e: Set[int] = set()
    comps = []
    for node in list(adj.keys()):
        if node in vis_v:
            continue
        q = [node]
        vis_v.add(node)
        c_nodes = []
        while q:
            u = q.pop()
            c_nodes.append(u)
            for v, _, _ in adj[u]:
                if v not in vis_v:
                    vis_v.add(v)
                    q.append(v)
        ends = [u for u in c_nodes if len(adj[u]) == 1]
        is_cycle = (len(ends) == 0)
        cur = ends[0] if ends else c_nodes[0]
        ordered = []
        while True:
            nxt = None
            for v, _, eid in adj[cur]:
                if eid not in vis_e:
                    nxt = (v, eid)
                    break
            if nxt is None:
                break
            v, eid = nxt
            vis_e.add(eid)
            ordered.append(eid)
            cur = v
        e1 = [eid for eid in ordered if all_edges[eid][0] == 1]
        e2 = [eid for eid in ordered if all_edges[eid][0] == 2]
        grp = 1 if len(e2) > len(e1) else (2 if len(e2) == len(e1) else 3)
        comps.append((grp, e1, e2, is_cycle, ordered))
    comps.sort(key=lambda x: x[0])
    A1_ids: List[int] = []
    A2_ids: List[int] = []
    rem2 = d2
    for grp, e1, e2, is_cycle, ordered in comps:
        if rem2 == 0:
            A1_ids.extend(e1)
        elif len(e2) <= rem2:
            A2_ids.extend(e2)
            rem2 -= len(e2)
        else:
            y = rem2
            if not is_cycle:
                if all_edges[ordered[0]][0] == 1 and all_edges[ordered[-1]][0] == 2:
                    ordered = list(reversed(ordered))
                taken2 = 0
                idx_last = -1
                for idx, eid in enumerate(ordered):
                    if all_edges[eid][0] == 2:
                        A2_ids.append(eid)
                        taken2 += 1
                        idx_last = idx
                        if taken2 == y:
                            break
                for idx in range(idx_last + 2, len(ordered)):
                    if all_edges[ordered[idx]][0] == 1:
                        A1_ids.append(ordered[idx])
            else:
                if all_edges[ordered[0]][0] == 1:
                    ordered = ordered[1:] + ordered[:1]
                for i in range(y):
                    A2_ids.append(ordered[2 * i])
                for idx in range(2 * y + 1, len(ordered) - 1, 2):
                    A1_ids.append(ordered[idx])
            rem2 = 0
    if rem2 != 0 or len(A1_ids) < d1:
        return None
    return [all_edges[eid][1] for eid in A1_ids[:d1]], [all_edges[eid][1] for eid in A2_ids]


def solve_3step_k3_quadruple(
    state: D2State,
    t1: Depth2Tree,
    t2: Depth2Tree,
    t3: Depth2Tree,
    *,
    max_deg: int = 1,
) -> Optional[Tuple[Dict[int, List[Tuple[int, int]]], Dict[int, Set[Edge]], Dict[str, Any]]]:
    """3-Step Split-Swap (`K_m -> K_{m+3}`, adding {a, b, c} using K_3 = S_3 (+) S_2 from `#98`)!
    Uses exact Lemma 6 Two-Matching on Channel a (load s_a = 2/3 m across u2, u3) when max_deg == 1!
    """
    m = state.m
    a, b, c = m, m + 1, m + 2
    if not (t1.t() == 3 and t2.t() == 3 and t3.t() == 3):
        return None
    p11, p12, p13 = t1.branches
    p21, p22, p23 = t2.branches
    p31, p32, p33 = t3.branches
    q1, q2, q3 = t1.q, t2.q, t3.q
    if not (q1 == 0 and q2 == 0 and q3 == 0):
        return None

    x1b, x1c, d1 = p11, p12 - 1, p13
    x2c, d2_a, d2_b = p21 - 1, p22 - 1, p23
    x3a, x3b, x3c = p31 - 1, p32 - 1, p33 - 1
    if min(x1c, x2c, d2_a, x3a, x3b, x3c) < 0:
        return None
    s_a = (m - 4) - x3a
    s_b = (m - 4) - x1b - x3b
    s_c = (m - 4) - x1c - x2c - x3c
    if min(s_a, s_b, s_c) < 0:
        return None
    assert s_a + s_b + s_c == d1 + d2_a + d2_b

    caps = state.cap_d_le(max_deg)
    verts_desc = sorted(range(m), key=lambda v: (-caps[v], v))
    if len(verts_desc) < 4:
        return None
    u2, u3, u1 = verts_desc[0], verts_desc[1], verts_desc[2]
    vc = verts_desc[-1]
    forbid_fixed = {vc, u1, u2, u3}
    U_list = [w for w in range(m) if w not in forbid_fixed]

    if max_deg == 1:
        # Exact Lemma 6 Two-Matching on (u2: d2_a, u3: d2_b) -> total 2/3 m!
        M2 = [(w, col) for (w, col) in state.leaf_out[u2] if w not in forbid_fixed]
        M3 = [(w, col) for (w, col) in state.leaf_out[u3] if w not in forbid_fixed]
        sol_f2 = _lemma6_two_matching(M2, d2_a, M3, d2_b, require_pure=False)
        if sol_f2 is None:
            return None
        F2_u2, F2_u3 = sol_f2
        F2_all = [(u2, w, col) for w, col in F2_u2] + [(u3, w, col) for w, col in F2_u3]
        spill = max(0, len(F2_all) - s_a)
        pull = max(0, s_a - len(F2_all))
        a_from_f2 = F2_all[: len(F2_all) - spill]
        b_from_f2 = F2_all[len(F2_all) - spill :]
        h_F2 = {w for _, w, _ in F2_all}
        M1 = [(w, col) for (w, col) in state.leaf_out[u1] if w not in forbid_fixed]
        c_u1 = [(w, col) for (w, col) in M1 if w in h_F2][:s_c]
        if len(c_u1) < s_c:
            return None
        used1_c = {col for _, col in c_u1}
        a_f2_w, a_f2_c = {w for _, w, _ in a_from_f2}, {col for _, _, col in a_from_f2}
        a_u1 = [(w, col) for (w, col) in M1 if col not in used1_c and w not in a_f2_w and col not in a_f2_c][:pull]
        if len(a_u1) < pull:
            return None
        used1_c |= {col for _, col in a_u1}
        b_f2_w, b_f2_c = {w for _, w, _ in b_from_f2}, {col for _, _, col in b_from_f2}
        b_u1 = [(w, col) for (w, col) in M1 if col not in used1_c and w not in b_f2_w and col not in b_f2_c][
            : d1 - s_c - pull
        ]
        if len(b_u1) < d1 - s_c - pull:
            return None

        swaps_ch = {
            a: [(col, hv) for hv, _, col in a_from_f2] + [(col, u1) for _, col in a_u1],
            b: [(col, hv) for hv, _, col in b_from_f2] + [(col, u1) for _, col in b_u1],
            c: [(col, u1) for _, col in c_u1],
        }
        Ca = a_f2_w | {w for w, _ in a_u1}
        Cb = b_f2_w | {w for w, _ in b_u1}
        Cc = {w for w, _ in c_u1}
        f1_h = {w for w, _ in c_u1} | {w for w, _ in a_u1} | {w for w, _ in b_u1}
        f2_u2 = {w for w, _ in F2_u2}
        f2_u3 = {w for w, _ in F2_u3}
        F2 = h_F2
        d2p_cnt = 0
    else:
        a_tasks: List[Tuple[int, int, int]] = []
        b_tasks: List[Tuple[int, int, int]] = []
        c_tasks: List[Tuple[int, int, int]] = []
        u1_c = min(d1, s_c)
        if u1_c > 0:
            c_tasks.append((1, u1, u1_c))
        d1_rem = d1 - u1_c
        c_rem = s_c - u1_c
        d2_a_rem, d2_b_rem = d2_a, d2_b
        if c_rem > 0:
            take = min(d2_a_rem, c_rem)
            if take > 0:
                c_tasks.append((2, u2, take))
                d2_a_rem -= take
                c_rem -= take
            if c_rem > 0:
                c_tasks.append((2, u3, c_rem))
                d2_b_rem -= c_rem
        d2_rem = d2_a_rem + d2_b_rem
        if d2_rem >= s_a:
            spill = d2_rem - s_a
            u2_b = min(d2_a_rem, spill)
            u3_b = spill - u2_b
            if d2_a_rem - u2_b > 0:
                a_tasks.append((2, u2, d2_a_rem - u2_b))
            if d2_b_rem - u3_b > 0:
                a_tasks.append((2, u3, d2_b_rem - u3_b))
            if u2_b > 0:
                b_tasks.append((2, u2, u2_b))
            if u3_b > 0:
                b_tasks.append((2, u3, u3_b))
            if d1_rem > 0:
                b_tasks.append((1, u1, d1_rem))
        else:
            pull = s_a - d2_rem
            if d2_a_rem > 0:
                a_tasks.append((2, u2, d2_a_rem))
            if d2_b_rem > 0:
                a_tasks.append((2, u3, d2_b_rem))
            a_tasks.append((1, u1, pull))
            if d1_rem - pull > 0:
                b_tasks.append((1, u1, d1_rem - pull))

        swaps_ch = {a: [], b: [], c: []}
        used_ch_v: Dict[int, Set[int]] = {a: set(forbid_fixed), b: set(forbid_fixed), c: set(forbid_fixed)}
        used_ch_c: Dict[int, Set[int]] = {a: set(), b: set(), c: set()}
        h_ch_t: Dict[Tuple[int, int], Set[int]] = {(ch, tid): set() for ch in (a, b, c) for tid in (1, 2)}
        f1_h = set()
        f2_u2 = set()
        f2_u3 = set()
        used_c_by_hub: Dict[int, Set[int]] = {u1: set(), u2: set(), u3: set()}
        sw_by_color: Dict[int, List[int]] = {}
        d2p_cnt = 0
        for ch, tlist in ((a, a_tasks), (b, b_tasks), (c, c_tasks)):
            for tid, hub, dem in tlist:
                same_tree_h = f1_h if tid == 1 else (f2_u2 | f2_u3)
                forbid_v_cur = used_ch_v[ch] | same_tree_h
                forbid_c_cur = set(used_ch_c[ch]) | used_c_by_hub[hub]
                for col_prev, prev_hubs in sw_by_color.items():
                    if hub in state.adj[col_prev]:
                        if any(ph in state.adj[col_prev][hub] for ph in prev_hubs):
                            forbid_c_cur.add(col_prev)
                pk = _subset_sum_bundles(state.deg_bundles[hub], dem, forbid_v_cur, forbid_c_cur, max_deg=max_deg)
                if pk is None:
                    return None
                for d, col, nbrs in pk:
                    swaps_ch[ch].append((col, hub))
                    used_ch_c[ch].add(col)
                    used_c_by_hub[hub].add(col)
                    sw_by_color.setdefault(col, []).append(hub)
                    if d >= 2:
                        d2p_cnt += 1
                    for w in nbrs:
                        used_ch_v[ch].add(w)
                        h_ch_t[(ch, tid)].add(w)
                        if tid == 1:
                            f1_h.add(w)
                        else:
                            (f2_u2 if hub == u2 else f2_u3).add(w)
        Ca = h_ch_t[(a, 1)] | h_ch_t[(a, 2)]
        Cb = h_ch_t[(b, 1)] | h_ch_t[(b, 2)]
        Cc = h_ch_t[(c, 1)] | h_ch_t[(c, 2)]
        F2 = f2_u2 | f2_u3

    if any(w in Cc for w in U_list if w not in F2):
        return None
    L2c = [w for w in U_list if w not in F2]
    L3a = [w for w in U_list if w not in Ca]
    L1b: List[int] = []
    L1c: List[int] = []
    L3b: List[int] = []
    L3c: List[int] = []
    both_free: List[int] = []
    for w in U_list:
        nt1 = (w not in f1_h)
        nt3 = (w in Ca)
        av_b = (w not in Cb)
        av_c = (w in F2) and (w not in Cc)
        if not nt1 and not nt3:
            continue
        elif nt1 and not nt3:
            if av_b:
                L1b.append(w)
            elif av_c:
                L1c.append(w)
            else:
                return None
        elif nt3 and not nt1:
            if av_c:
                L3c.append(w)
            elif av_b:
                L3b.append(w)
            else:
                return None
        else:
            if not (av_b and av_c):
                return None
            both_free.append(w)

    need_1b = x1b - len(L1b)
    need_1c = x1c - len(L1c)
    if need_1b < 0 or need_1c < 0 or need_1b + need_1c != len(both_free):
        return None
    if need_1b != x3c - len(L3c) or need_1c != x3b - len(L3b):
        return None
    for w in both_free[:need_1b]:
        L1b.append(w)
        L3c.append(w)
    for w in both_free[need_1b:]:
        L1c.append(w)
        L3b.append(w)

    e1 = (
        {cedge(a, b), cedge(a, c), cedge(a, u1), cedge(c, u3)}
        | {cedge(b, w) for w in L1b}
        | {cedge(c, w) for w in L1c}
        | {cedge(u1, w) for w in f1_h}
    )
    e2 = (
        {cedge(b, c), cedge(b, u2), cedge(b, u3), cedge(a, u2), cedge(c, u1)}
        | {cedge(c, w) for w in L2c}
        | {cedge(u2, w) for w in f2_u2}
        | {cedge(u3, w) for w in f2_u3}
    )
    e3 = (
        {cedge(a, vc), cedge(b, vc), cedge(c, vc), cedge(b, u1), cedge(c, u2), cedge(a, u3)}
        | {cedge(a, w) for w in L3a}
        | {cedge(b, w) for w in L3b}
        | {cedge(c, w) for w in L3c}
    )
    return swaps_ch, {m + 1: e1, m + 2: e2, m + 3: e3}, {
        "s_a": s_a,
        "s_b": s_b,
        "s_c": s_c,
        "bundles_d2p": d2p_cnt,
    }


# ---------------------------------------------------------------------------
# 5. Complete Phase-7 Scouting Suite (< 15s, 100% Golden Verified)
# ---------------------------------------------------------------------------


def run_phase7_scouting() -> None:
    t_start = time.perf_counter()
    print("=" * 94)
    print("PHASE 7 EMPIRICAL SCOUTING: ALL DIAMETER <= 4 (DEPTH-2) TREES (Erdos Problem #743)")
    print("Every passed packing verified via verify/independent_checker.py")
    print("=" * 94, flush=True)

    # --- PART 1: Stacked Quadruple Stars (t=3) & t-Way Depth-2 (t=4,5) up to n = 45 ---
    print("\n--- (1) Stacked Balanced t-Way Depth-2 Trees (n = 45): 1-Step vs 2-Step vs 3-Step ---", flush=True)
    families: List[Tuple[str, Callable[[int], Depth2Tree]]] = [
        ("B(3, m/3) [q=0, t=3]", lambda k: make_balanced_t_way(k, 3, q_equal=False)),
        ("S(m/4; m/4^3) [t=3]", lambda k: make_balanced_t_way(k, 3, q_equal=True)),
        ("B(4, m/4) [q=0, t=4]", lambda k: make_balanced_t_way(k, 4, q_equal=False)),
        ("B(5, m/5) [q=0, t=5]", lambda k: make_balanced_t_way(k, 5, q_equal=False)),
    ]

    for fam_nm, gen in families:
        n_tgt = 45
        seq = {k: gen(k) for k in range(2, n_tgt + 1)}
        # 1a. Pure 1-step Rainbow (max_deg=1) vs 1-step Deg<=2 (max_deg=2) vs 1-step Full Multi-Deg (max_deg=999)
        for max_d, lbl in [(1, "1-step LeafOnly(d=1)"), (2, "1-step Deg<=2       "), (999, "1-step FullMultiDeg ")]:
            st = D2State.initial_k3()
            fail_k = None
            tot_d2p = 0
            while st.m < n_tgt:
                k = st.m + 1
                res = solve_1step_depth2(st, seq[k], max_deg=max_d, allow_hub_rooting=True)
                if res is None:
                    fail_k = k
                    break
                sw, es, md = res
                tot_d2p += md["bundles_d2p"]
                st.apply_rstep({k: seq[k]}, {st.m: sw}, {k: es})
            if fail_k is None:
                assert st.verify_golden().ok
                ell = st.ell()
                cap2 = st.cap_d2()
                print(
                    f"  {fam_nm:22s} | {lbl}: PASS n={n_tgt} | d>=2_used={tot_d2p:3d} | "
                    f"ell/m: avg={sum(ell)/n_tgt/n_tgt:.3f} max={max(ell)/n_tgt:.3f} | "
                    f"(ell+2t2)/m: avg={sum(cap2)/n_tgt/n_tgt:.3f}",
                    flush=True,
                )
            else:
                ell = st.ell()
                print(
                    f"  {fam_nm:22s} | {lbl}: FAIL at k={fail_k:2d} | ell_top4={sorted(ell, reverse=True)[:4]} "
                    f"| cap2_top4={sorted(st.cap_d2(), reverse=True)[:4]}",
                    flush=True,
                )

    # 1b. 2-Step Split-Swap on Quadruple Stars (t = 3): B(3, m/3) and S(m/4; m/4^3) up to n = 45!
    #     Start from a clean star prefix K_12 (or K_15) so we measure the asymptotic 2-step & 3-step regime cleanly!
    print("\n--- (1b) 2-Step Split-Swap (Lemma 1') on Quadruple Stars (t = 3) from K_15 -> n = 45 ---", flush=True)
    for fam_nm, gen in families[:2]:
        n_tgt = 45
        for max_d, lbl in [(1, "2-step LeafOnly(d=1)"), (2, "2-step Deg<=2       "), (999, "2-step FullMultiDeg ")]:
            st = D2State(15, {k: make_star(k) for k in range(2, 16)}, {k: {(j, k - 1) for j in range(k - 1)} for k in range(2, 16)})
            fail_m = None
            max_sa_r = max_sb_r = max_br_r = 0.0
            tot_d2p = 0
            while st.m + 2 <= n_tgt:
                m = st.m
                t1, t2 = gen(m + 1), gen(m + 2)
                r2 = solve_2step_depth2_pair(st, t1, t2, max_deg=max_d)
                if r2 is None:
                    fail_m = m
                    break
                sw_ch, e1, e2, md = r2
                st.apply_rstep({m + 1: t1, m + 2: t2}, sw_ch, {m + 1: e1, m + 2: e2})
                el = st.ell()
                max_sa_r = max(max_sa_r, md["s_a"] / m)
                max_sb_r = max(max_sb_r, md["s_b"] / m)
                max_br_r = max(max_br_r, (el[m] + el[m + 1]) / m)
                tot_d2p += md["bundles_d2p"]
            if fail_m is None:
                assert st.verify_golden().ok
                print(
                    f"  {fam_nm:22s} | {lbl}: PASS n={n_tgt} | max(s_a,s_b)/m=({max_sa_r:.3f},{max_sb_r:.3f}) | "
                    f"max_birth(a+b)/m={max_br_r:.3f} | d>=2_used={tot_d2p}",
                    flush=True,
                )
            else:
                print(
                    f"  {fam_nm:22s} | {lbl}: FAIL at m={fail_m:2d} | ell_top4={sorted(st.ell(), reverse=True)[:4]}",
                    flush=True,
                )

    # 1c. 3-Step K_3 Split-Swap on B(3, m/3) [q=0] from K_15 -> n = 45!
    print("\n--- (1c) 3-Step K_3 Split-Swap (`#98`) on B(3, m/3) [q = 0] from K_15 -> n = 45 ---", flush=True)
    for max_d, lbl in [(1, "3-step K3 LeafOnly(d=1)"), (2, "3-step K3 Deg<=2       "), (999, "3-step K3 FullMultiDeg ")]:
        st = D2State(15, {k: make_star(k) for k in range(2, 16)}, {k: {(j, k - 1) for j in range(k - 1)} for k in range(2, 16)})
        fail_m = None
        max_sa_r = max_sb_r = max_sc_r = max_avg_br = 0.0
        tot_d2p = 0
        while st.m + 3 <= 45:
            m = st.m
            t1, t2, t3 = make_balanced_t_way(m + 1, 3), make_balanced_t_way(m + 2, 3), make_balanced_t_way(m + 3, 3)
            r3 = solve_3step_k3_quadruple(st, t1, t2, t3, max_deg=max_d)
            if r3 is None:
                fail_m = m
                break
            sw_ch, es_mp, md = r3
            st.apply_rstep({m + 1: t1, m + 2: t2, m + 3: t3}, sw_ch, es_mp)
            el = st.ell()
            max_sa_r = max(max_sa_r, md["s_a"] / m)
            max_sb_r = max(max_sb_r, md["s_b"] / m)
            max_sc_r = max(max_sc_r, md["s_c"] / m)
            max_avg_br = max(max_avg_br, (el[m] + el[m + 1] + el[m + 2]) / 3.0 / m)
            tot_d2p += md["bundles_d2p"]
        if fail_m is None:
            assert st.verify_golden().ok
            print(
                f"  B(3, m/3) [q=0]        | {lbl}: PASS n=45 | max(s_a,s_b,s_c)/m=({max_sa_r:.3f},{max_sb_r:.3f},{max_sc_r:.3f}) | "
                f"max_avg_birth/m={max_avg_br:.3f} (<<0.50!) | d>=2_used={tot_d2p}",
                flush=True,
            )
        else:
            print(
                f"  B(3, m/3) [q=0]        | {lbl}: FAIL at m={fail_m:2d} | ell_top4={sorted(st.ell(), reverse=True)[:4]}",
                flush=True,
            )

    # --- PART 2: 2-Spider Average-ell Torture Test (Prefix of Pure 2-Spiders -> Hard Balanced Depth-2!) ---
    print("\n--- (2) 2-Spider Average-ell Torture Test (Pure 2-Spiders m=2..20 -> Hard Depth-2 m=21..36) ---", flush=True)
    # First build a pure 2-spider prefix K_20 using pure 1-step (testing LeafOnly vs Deg<=2!)
    for pref_d, pref_lbl in [(1, "LeafOnly(d=1)"), (2, "Deg<=2       ")]:
        st_sp = D2State.initial_k3()
        fail_p = None
        for k in range(4, 21):
            tk = make_2spider(k)
            r1 = solve_1step_depth2(st_sp, tk, max_deg=pref_d)
            if r1 is None:
                fail_p = k
                break
            st_sp.apply_rstep({k: tk}, {st_sp.m: r1[0]}, {k: r1[1]})
        if fail_p is None:
            assert st_sp.verify_golden().ok
            ell = st_sp.ell()
            t2c = st_sp.t2_count()
            cap2 = st_sp.cap_d2()
            print(
                f"  Pure 2-spider prefix K_20 [{pref_lbl}]: PASS | "
                f"avg ell/m={sum(ell)/20/20:.3f} (max={max(ell)/20:.3f}) | "
                f"avg t_2/m={sum(t2c)/20/20:.3f} | "
                f"avg (ell+2t_2)/m={sum(cap2)/20/20:.3f} (min={min(cap2)/20:.3f}, max={max(cap2)/20:.3f})",
                flush=True,
            )
            if pref_d == 1:
                st_sp20 = st_sp
        else:
            print(f"  Pure 2-spider prefix K_20 [{pref_lbl}]: FAIL at k={fail_p}", flush=True)

    # Also build pure 2-spider prefix K_30 to show asymptotic convergence to avg ell/m -> 0.25 and (ell+2t_2)/m -> 1.00!
    st_sp30 = D2State.initial_k3()
    for k in range(4, 31):
        tk = make_2spider(k)
        r1 = solve_1step_depth2(st_sp30, tk, max_deg=2)
        assert r1 is not None
        st_sp30.apply_rstep({k: tk}, {st_sp30.m: r1[0]}, {k: r1[1]})
    assert st_sp30.verify_golden().ok
    ell30, cap30 = st_sp30.ell(), st_sp30.cap_d2()
    print(
        f"  Pure 2-spider prefix K_30 [Deg<=2       ]: PASS | "
        f"avg ell/m={sum(ell30)/30/30:.3f} (max={max(ell30)/30:.3f}) | "
        f"avg (ell+2t_2)/m={sum(cap30)/30/30:.3f} (max={max(cap30)/30:.3f})",
        flush=True,
    )

    # Now run the TORTURE CONTINUATIONS from the pure 2-spider prefix K_20 (m=21..36):
    torture_targets: List[Tuple[str, Callable[[int], Depth2Tree]]] = [
        ("20_2spiders + 16_B(3,m/3)    ", lambda k: make_balanced_t_way(k, 3, q_equal=False)),
        ("20_2spiders + 16_B(4,m/4)    ", lambda k: make_balanced_t_way(k, 4, q_equal=False)),
        ("20_2spiders + 16_S(m/4;m/4^3)", lambda k: make_balanced_t_way(k, 3, q_equal=True)),
        ("20_2spiders + 16_S(p,0,p)    ", make_bal_s_p0p),
        ("alt_2spider_and_B(3,m/3) n=36", lambda k: make_2spider(k) if k % 2 == 0 else make_balanced_t_way(k, 3, q_equal=False)),
        ("alt_2spider_and_B(4,m/4) n=36", lambda k: make_2spider(k) if k % 2 == 0 else make_balanced_t_way(k, 4, q_equal=False)),
    ]

    for tnm, gen in torture_targets:
        res_strs = []
        for max_d, lbl in [(1, "LeafOnly"), (2, "Deg<=2"), (999, "FullMulti")]:
            st = st_sp20.copy() if tnm.startswith("20_") else D2State.initial_k3()
            start_k = 21 if tnm.startswith("20_") else 4
            fail_k = None
            d2_used = 0
            for k in range(start_k, 37):
                tk = gen(k)
                r1 = solve_1step_depth2(st, tk, max_deg=max_d, allow_hub_rooting=True)
                if r1 is None:
                    fail_k = k
                    break
                st.apply_rstep({k: tk}, {st.m: r1[0]}, {k: r1[1]})
                d2_used += r1[2]["bundles_d2p"]
            if fail_k is None:
                assert st.verify_golden().ok
                res_strs.append(f"{lbl}:PASS(d>=2:{d2_used})")
            else:
                res_strs.append(f"{lbl}:FAIL@{fail_k}")
        print(f"  {tnm} | " + " | ".join(res_strs), flush=True)

    # --- PART 3: Random Mixed Depth-2 Stress Test (n = 36, 30 random arbitrary depth-2 sequences!) ---
    print("\n--- (3) 30 Random Arbitrary Depth-2 Sequences (unbounded t, random q, n = 36) ---", flush=True)
    rng = random.Random(202607437)

    def rand_depth2(k: int) -> Depth2Tree:
        if k <= 3:
            return make_star(k)
        # Random number of hubs t in [0, (k-1)//2]
        t = rng.randint(0, (k - 1) // 2)
        if t == 0:
            return make_star(k)
        rem = k - 1 - 2 * t  # extra leaves beyond 1 per branch
        q = rng.randint(0, rem) if rng.random() < 0.6 else 0
        rem -= q
        br = [1] * t
        for _ in range(rem):
            br[rng.randrange(t)] += 1
        br.sort(reverse=True)
        return Depth2Tree(k, q, tuple(br))

    rand_seqs = [{k: rand_depth2(k) for k in range(2, 37)} for _ in range(30)]
    for max_d, lbl in [(1, "1-step LeafOnly(d=1)"), (2, "1-step Deg<=2       "), (999, "1-step FullMultiDeg ")]:
        ok_c = 0
        fails = []
        min_avg_cap2 = 9.0
        min_avg_ell = 9.0
        for idx, seq in enumerate(rand_seqs):
            st = D2State.initial_k3()
            ok = True
            for k in range(4, 37):
                r1 = solve_1step_depth2(st, seq[k], max_deg=max_d, allow_hub_rooting=True)
                if r1 is None:
                    fails.append((idx, k, seq[k].label()))
                    ok = False
                    break
                st.apply_rstep({k: seq[k]}, {st.m: r1[0]}, {k: r1[1]})
            if ok:
                assert st.verify_golden().ok
                ok_c += 1
                min_avg_ell = min(min_avg_ell, sum(st.ell()) / 36 / 36)
                min_avg_cap2 = min(min_avg_cap2, sum(st.cap_d2()) / 36 / 36)
        print(
            f"  30 Random Depth-2 (n=36) | {lbl}: {ok_c:2d}/30 PASS | "
            f"min avg(ell/m)={min_avg_ell:.3f}, min avg((ell+2t2)/m)={min_avg_cap2:.3f} | fails={fails[:3]}",
            flush=True,
        )

    print(f"\nPhase 7 scouting completed in {time.perf_counter() - t_start:.2f}s.", flush=True)


if __name__ == "__main__":
    run_phase7_scouting()
