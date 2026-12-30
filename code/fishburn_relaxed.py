r"""Relaxed Threshold-Host Family H_k Exploration for Erdos Problem #743.

Investigates:
  1. Exact closest-to-threshold residual graphs R_{k-2} = H_k \ T_k for:
       - All positive-excess triple stars S(p, q, r) (k = 7..11)
       - All 1-step-failing depth-2 trees (k = 7..10)
       - All 1-step-failing trees (k = 7..9)
     Measuring:
       - Exact sorted degree-sequence L1 discrepancy from H_{k-2}
       - Exact minimum edge-swap distance from H_{k-2} (for active vertex count m = k-2)
       - Membership in the 1-split threshold family H_m(S) (core H_{m-2} + adjacent pair (a,b)
         partitioning the core)
       - Membership in the universal-vertex (m+1)-active-vertex class (allowing stars S_m!)
       - Induced P_4 / C_4 / 2K_2 counts (threshold-ness) and split-graph property.
  2. Closure tests of the 1-split threshold family H_m(S) and its 1-parameter prefix
     subfamily H_m(s) (0 <= s <= floor((m-2)/2)):
       - Does H_m(s) -> H_{m-2}(s') or H_{m-2}(S') close under:
           (a) all triple stars S(p, 0, r) with q=0?
           (b) all triple stars S(p, q, r)?
           (c) all non-star trees with <= 3 internal vertices?
           (d) all depth-2 trees?
           (e) all trees?
  3. Exact multi-step / universal-host closure test:
       - For each candidate residual R_{k-2} of H_k \ T_k, test whether R_{k-2} packs
         ALL triple stars / ALL depth-2 trees / ALL trees of order k-2 leaving H_{k-4}
         (or leaving another graph in the candidate family!).
"""

from __future__ import annotations

import itertools
import os
import sys
import time
from collections import Counter, defaultdict
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT_DIR)
from verify import independent_checker as ic

Edge = Tuple[int, int]


# ---------------------------------------------------------------------------
# 1. Host Graph Constructors & Structural Analyzers
# ---------------------------------------------------------------------------

def build_Hn_adj(n: int) -> List[int]:
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if i + j >= n - 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def build_Hm_split(m: int, S_subset: Iterable[int]) -> List[int]:
    r"""Build 1-split threshold graph H_m(S) on vertices 0..m-1:
      - Core = {0, ..., m-3} induces H_{m-2}
      - a = m-2 adjacent to S_subset (subset of 0..m-3) and to b
      - b = m-1 adjacent to (Core \ S_subset) and to a.
    When S_subset is empty, H_m(empty) is isomorphic to H_m!
    """
    assert m >= 3
    adj = [0] * m
    core_n = m - 2
    for i in range(core_n):
        for j in range(i + 1, core_n):
            if i + j >= core_n - 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    a, b = m - 2, m - 1
    adj[a] |= 1 << b
    adj[b] |= 1 << a
    S_set = set(S_subset)
    for x in range(core_n):
        if x in S_set:
            adj[a] |= 1 << x
            adj[x] |= 1 << a
        else:
            adj[b] |= 1 << x
            adj[x] |= 1 << b
    return adj


def Hn_deg_seq_sorted(m: int) -> List[int]:
    if m <= 1:
        return [0] * m
    return sorted(list(range(1, m)) + [m // 2])


def extract_active_graph(n: int, adj: List[int]) -> Tuple[int, List[int], List[int]]:
    """Restrict graph to vertices of degree > 0. Returns (m_act, act_adj, orig_verts)."""
    verts = [v for v in range(n) if adj[v] != 0]
    m = len(verts)
    pos = {v: i for i, v in enumerate(verts)}
    act_adj = [0] * m
    for i, u in enumerate(verts):
        mask = adj[u]
        nm = 0
        while mask:
            lb = mask & -mask
            w = lb.bit_length() - 1
            mask ^= lb
            nm |= 1 << pos[w]
        act_adj[i] = nm
    return m, act_adj, verts


def deg_L1_from_Hm(act_adj: List[int], target_m: int) -> int:
    """Sorted degree-sequence L1 distance between act_adj (padded with 0s if needed)
    and H_{target_m} (padded with 0s to match length)."""
    m_act = len(act_adj)
    d1 = sorted(a.bit_count() for a in act_adj)
    d2 = Hn_deg_seq_sorted(target_m)
    L = max(len(d1), len(d2))
    d1 = [0] * (L - len(d1)) + d1
    d2 = [0] * (L - len(d2)) + d2
    return sum(abs(x - y) for x, y in zip(d1, d2))


def is_in_1split_family(act_adj: List[int]) -> Tuple[bool, Optional[Tuple[int, List[int]]]]:
    r"""Check if graph on m vertices is isomorphic to H_m(S) for some subset S of core H_{m-2}.
    Returns (True, (|S|, sorted_core_indices_of_S)) if yes, else (False, None).
    Note: H_m(S) has two adjacent vertices (a, b) whose remaining neighborhoods partition
    V \ {a, b}, and V \ {a, b} induces H_{m-2}!
    """
    m = len(act_adj)
    if m <= 2:
        return True, (0, [])
    all_m = (1 << m) - 1
    # Check all adjacent pairs (a, b)
    best = None
    for a in range(m):
        nb = act_adj[a] >> (a + 1)
        b_base = a + 1
        while nb:
            lb = nb & -nb
            b = b_base + lb.bit_length() - 1
            nb ^= lb
            core_mask = all_m & ~(1 << a) & ~(1 << b)
            na = act_adj[a] & core_mask
            nb_m = act_adj[b] & core_mask
            if (na & nb_m) != 0 or (na | nb_m) != core_mask:
                continue
            # Check if core_mask induces H_{m-2}!
            core_verts = [v for v in range(m) if (core_mask >> v) & 1]
            # Extract edges of induced core
            c_pos = {v: i for i, v in enumerate(core_verts)}
            core_edges = []
            for i, u in enumerate(core_verts):
                mm = act_adj[u] & core_mask
                while mm:
                    lb2 = mm & -mm
                    w = lb2.bit_length() - 1
                    mm ^= lb2
                    j = c_pos[w]
                    if i < j:
                        core_edges.append((i, j))
            iso = ic.find_isomorphism_to_fishburn_Hn(
                m - 2, core_edges, m - 2, allow_isolated_vertices=False
            )
            if iso is not None:
                # Map na and nb_m to canonical indices 0..m-3 of H_{m-2}
                S_a = sorted(iso[c_pos[v]] for v in core_verts if (na >> v) & 1)
                S_b = sorted(iso[c_pos[v]] for v in core_verts if (nb_m >> v) & 1)
                cand = S_a if (len(S_a), S_a) <= (len(S_b), S_b) else S_b
                if best is None or (len(cand), cand) < (len(best), best):
                    best = cand
    if best is not None:
        return True, (len(best), best)
    return False, None


def is_split_graph(act_adj: List[int]) -> bool:
    """Hammer-Simeone exact degree-sequence theorem: G is a split graph iff
    for m_k = max{i : d_i >= i - 1} (1-indexed descending degrees),
    sum_{i=1}^{m_k} d_i = m_k(m_k - 1) + sum_{i=m_k+1}^n d_i.
    """
    degs = sorted((a.bit_count() for a in act_adj), reverse=True)
    n = len(degs)
    mk = 0
    for i, d in enumerate(degs, start=1):
        if d >= i - 1:
            mk = i
        else:
            break
    lhs = sum(degs[:mk])
    rhs = mk * (mk - 1) + sum(degs[mk:])
    return lhs == rhs


def count_threshold_obstructions(act_adj: List[int]) -> Tuple[int, int, int]:
    """Count induced (P4, C4, 2K2) on small graph (m <= 11)."""
    m = len(act_adj)
    p4 = c4 = two_k2 = 0
    for a in range(m):
        for b in range(a + 1, m):
            ab = (act_adj[a] >> b) & 1
            for c in range(b + 1, m):
                ac = (act_adj[a] >> c) & 1
                bc = (act_adj[b] >> c) & 1
                for d in range(c + 1, m):
                    ad = (act_adj[a] >> d) & 1
                    bd = (act_adj[b] >> d) & 1
                    cd = (act_adj[c] >> d) & 1
                    e = ab + ac + ad + bc + bd + cd
                    if e == 2:
                        # 2K2 iff degrees are (1,1,1,1)
                        da = ab + ac + ad
                        db = ab + bc + bd
                        dc = ac + bc + cd
                        dd = ad + bd + cd
                        if da == 1 and db == 1 and dc == 1 and dd == 1:
                            two_k2 += 1
                    elif e == 3:
                        da = ab + ac + ad
                        db = ab + bc + bd
                        dc = ac + bc + cd
                        dd = ad + bd + cd
                        if sorted((da, db, dc, dd)) == [1, 1, 2, 2]:
                            p4 += 1
                    elif e == 4:
                        da = ab + ac + ad
                        db = ab + bc + bd
                        dc = ac + bc + cd
                        dd = ad + bd + cd
                        if da == 2 and db == 2 and dc == 2 and dd == 2:
                            c4 += 1
    return p4, c4, two_k2


def exact_swap_distance_to_Hm(act_adj: List[int]) -> int:
    """Compute exact minimum number of edge swaps (= 1/2 * min_pi |E(pi(G)) Δ E(H_m)|)
    to transform act_adj (on m vertices, with |E| = |E(H_m)|) into H_m.
    Uses branch-and-bound ordering vertices from highest degree to lowest degree.
    """
    m = len(act_adj)
    if m <= 3:
        return 0
    Hm = build_Hn_adj(m)
    degs_G = [a.bit_count() for a in act_adj]
    degs_H = [a.bit_count() for a in Hm]

    # Upper bound from degree-sorted alignment
    order_G = sorted(range(m), key=lambda v: degs_G[v])
    diff_init = 0
    for i in range(m):
        for j in range(i + 1, m):
            eG = (act_adj[order_G[i]] >> order_G[j]) & 1
            eH = (Hm[i] >> j) & 1
            if eG != eH:
                diff_init += 1
    best_diff = diff_init
    if best_diff == 0:
        return 0

    # Place vertices of H_m in order of extreme degrees first: m-1, 0, m-2, 1, ...
    h_order = []
    lo, hi = 0, m - 1
    while lo <= hi:
        h_order.append(hi)
        if lo != hi:
            h_order.append(lo)
        lo += 1
        hi -= 1

    # Precompute for each pos in h_order which previous positions are adjacent in H_m
    prev_h_adj = []
    for pos in range(m):
        hv = h_order[pos]
        prev_h_adj.append([((Hm[hv] >> h_order[p]) & 1) for p in range(pos)])

    # For pruning: exact lower bound on symmetric difference from degree mismatches
    # Note: assigning G-vertex gv to H-vertex hv contributes at least |deg_G(gv) - deg_H(hv)|
    # incident edge differences (counted twice across all pairs!).
    placed = [-1] * m
    used = [False] * m

    def dfs(pos: int, cur_diff: int, rem_deg_lb: int):
        nonlocal best_diff
        if cur_diff >= best_diff:
            return
        if pos == m:
            if cur_diff < best_diff:
                best_diff = cur_diff
            return
        # Lower bound: remaining degree diffs / 2? Actually cur_diff counts pairs (p1, p2) with p1,p2 < pos.
        # Full bound: total symmetric diff >= (sum_{all} |deg_G(pi(v)) - deg_H(v)|) / 2.
        # Can be checked loosely, or exact incremental pair diff:
        hv = h_order[pos]
        dh = degs_H[hv]
        # Order candidates by closest degree to dh
        cands = [gv for gv in range(m) if not used[gv]]
        cands.sort(key=lambda gv: abs(degs_G[gv] - dh))
        p_adj = prev_h_adj[pos]
        for gv in cands:
            add = 0
            gm = act_adj[gv]
            for p in range(pos):
                if ((gm >> placed[p]) & 1) != p_adj[p]:
                    add += 1
            nd = cur_diff + add
            if nd >= best_diff:
                continue
            new_lb = rem_deg_lb + abs(degs_G[gv] - dh)
            if (new_lb + 1) // 2 >= best_diff:
                continue
            used[gv] = True
            placed[pos] = gv
            dfs(pos + 1, nd, new_lb)
            used[gv] = False
            if best_diff == 0:
                return

    if m <= 9:
        dfs(0, 0, 0)
        assert best_diff % 2 == 0
        return best_diff // 2
    else:
        # For m >= 10, do 2-opt local improvement on multiple degree-guided starts
        best = best_diff
        # Try swapping vertices within same/adjacent degree buckets
        perm = order_G[:]
        improved = True
        while improved:
            improved = False
            for i in range(m):
                for j in range(i + 1, m):
                    perm[i], perm[j] = perm[j], perm[i]
                    d = 0
                    for a in range(m):
                        for b in range(a + 1, m):
                            if ((act_adj[perm[a]] >> perm[b]) & 1) != ((Hm[a] >> b) & 1):
                                d += 1
                    if d < best:
                        best = d
                        improved = True
                    else:
                        perm[i], perm[j] = perm[j], perm[i]
        return best // 2


# ---------------------------------------------------------------------------
# 2. Tree Generators (Triple Stars, Depth-2, All Trees)
# ---------------------------------------------------------------------------

def gen_triple_stars(k: int) -> List[Tuple[str, int, int, int, int, List[Edge]]]:
    """Generate all triple stars S(p, q, r) (1 <= p <= r, q >= 0, p+q+r = k-3).
    Returns (name, p, q, r, excess, edges).
    """
    res = []
    for q in range(0, k - 4):
        rem = k - 3 - q
        for p in range(1, rem // 2 + 1):
            r = rem - p
            ex = max(0, min(p, r) - q - 1)
            edges = [(0, 1), (1, 2)]
            nxt = 3
            for _ in range(p):
                edges.append((0, nxt)); nxt += 1
            for _ in range(q):
                edges.append((1, nxt)); nxt += 1
            for _ in range(r):
                edges.append((2, nxt)); nxt += 1
            res.append((f"S({p},{q},{r})", p, q, r, ex, edges))
    return res


def gen_le3_internal_trees(k: int) -> List[Tuple[str, List[Edge]]]:
    """All trees of order k with <= 3 internal vertices (star, double stars, triple stars)."""
    res = []
    # Star
    res.append((f"Star_{k}", [(0, i) for i in range(1, k)]))
    # Double stars D(a, b): 1 <= a <= b, a+b = k-2
    for a in range(1, (k - 2) // 2 + 1):
        b = (k - 2) - a
        edges = [(0, 1)]
        nxt = 2
        for _ in range(a):
            edges.append((0, nxt)); nxt += 1
        for _ in range(b):
            edges.append((1, nxt)); nxt += 1
        res.append((f"D({a},{b})", edges))
    # Triple stars
    for name, p, q, r, ex, edges in gen_triple_stars(k):
        res.append((name, edges))
    return res


def gen_depth2_trees(k: int) -> List[Tuple[str, List[Edge]]]:
    """All trees of order k with diameter <= 4 (radius <= 2)."""
    all_t = ic.generate_all_trees(k)
    res = []
    for idx, (kk, edges) in enumerate(all_t):
        inv = ic.tree_invariants(kk, edges)
        if inv["diameter"] <= 4:
            degs = inv["degree_sequence"]
            nonleaf = [d for d in degs if d >= 2]
            res.append((f"D2_{k}[{idx}]_nl={nonleaf}", edges))
    return res


# ---------------------------------------------------------------------------
# 3. Fast Tree Removal Enumerator: G -> G \ T
# ---------------------------------------------------------------------------

def can_assign_leaves_3hubs_mask(Nu: int, Nm: int, Nv: int, pool: int, p: int, q: int, r: int) -> bool:
    Au, Am, Av = Nu & pool, Nm & pool, Nv & pool
    if (Au | Am | Av) != pool:
        return False
    if Au.bit_count() < p or Am.bit_count() < q or Av.bit_count() < r:
        return False
    if (Au | Am).bit_count() < p + q:
        return False
    if (Au | Av).bit_count() < p + r:
        return False
    if (Am | Av).bit_count() < q + r:
        return False
    return True


def enumerate_tree_residuals(
    host_n: int,
    host_adj: List[int],
    k: int,
    edges: Sequence[Edge],
    *,
    max_active_after: int,
    max_unique_residuals: int = 2000,
    stop_on_1split: bool = False,
    time_limit: Optional[float] = None,
) -> List[Tuple[List[int], Dict[int, int]]]:
    r"""Enumerate distinct residual graphs R = host \ T (modulo exact bitmask equality on host_n)
    having <= max_active_after active (non-isolated) vertices.
    For general trees of order k <= 16.
    """
    t_start = time.perf_counter() if time_limit is not None else 0.0
    step_ctr = 0
    # Build internal-first structure
    t_adj: List[List[int]] = [[] for _ in range(k)]
    for u, v in edges:
        t_adj[u].append(v); t_adj[v].append(u)
    t_degs = [len(t_adj[v]) for v in range(k)]
    internals = [v for v in range(k) if t_degs[v] >= 2]
    if not internals:
        internals = [0]
    # Re-use highest-deg internal vertex as root (faster and hits both V(I) and V^(1)!)
    root = max(internals, key=lambda v: t_degs[v])

    order: List[int] = []
    par_idx: List[int] = []
    vis = [False] * k
    vis[root] = True
    stack = [(root, -1)]
    while stack:
        u, p = stack.pop()
        idx = len(order)
        order.append(u); par_idx.append(p)
        nbrs = [w for w in t_adj[u] if not vis[w] and t_degs[w] >= 2]
        nbrs.sort(key=lambda w: t_degs[w])
        for w in nbrs:
            vis[w] = True
            stack.append((w, idx))

    leaf_ch = [[w for w in t_adj[u] if t_degs[w] == 1] for u in order]
    req_deg = [t_degs[u] for u in order]
    num_int = len(order)

    # Symmetry breaking among identical leaf-star internal siblings
    int_child_cnt = [0] * num_int
    for i in range(1, num_int):
        int_child_cnt[par_idx[i]] += 1
    sym_prev = [-1] * num_int
    seen_sig = {}
    for i in range(1, num_int):
        if int_child_cnt[i] == 0:
            sig = (par_idx[i], len(leaf_ch[i]))
            if sig in seen_sig:
                sym_prev[i] = seen_sig[sig]
            seen_sig[sig] = i

    h_degs = [a.bit_count() for a in host_adj]
    active_verts = [v for v in range(host_n) if h_degs[v] > 0]
    active_mask = 0
    for v in active_verts:
        active_mask |= 1 << v
    n_act = len(active_verts)
    if n_act < k:
        return []
    spanning = (n_act == k)
    min_zeros_needed = n_act - max_active_after  # how many active vertices MUST become deg 0

    placed = [-1] * num_int
    seen_res: Set[Tuple[int, ...]] = set()
    results: List[Tuple[List[int], Dict[int, int]]] = []
    done_early = False

    sup_indices = [i for i in range(num_int) if leaf_ch[i]]
    demands = [len(leaf_ch[i]) for i in sup_indices]
    r_sup = len(sup_indices)

    def handle_leaves(used_mask: int):
        nonlocal done_early
        if done_early:
            return
        # Count how many vertices WILL be isolated:
        # 1. Internal vertices with h_degs[placed[i]] == req_deg[i]
        # 2. Avail vertices of h_deg == 1 that get used as leaves!
        int_zeros = sum(1 for i in range(num_int) if h_degs[placed[i]] == req_deg[i])
        avail_mask = active_mask & ~used_mask
        deg1_avail = 0
        m = avail_mask
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            m ^= lb
            if h_degs[v] == 1:
                deg1_avail += 1
        if int_zeros + deg1_avail < min_zeros_needed:
            return

        sup_masks = [host_adj[placed[i]] & avail_mask for i in sup_indices]
        if spanning:
            u_all = 0
            for sm in sup_masks:
                u_all |= sm
            if u_all != avail_mask:
                return
        # Hall check
        if r_sup > 0:
            tot = sum(demands)
            u_all = 0
            for sm, d in zip(sup_masks, demands):
                if sm.bit_count() < d:
                    return
                u_all |= sm
            if u_all.bit_count() < tot:
                return
            if r_sup <= 4:
                for sub in range(1, (1 << r_sup) - 1):
                    uu = 0; rq = 0
                    for j in range(r_sup):
                        if sub & (1 << j):
                            uu |= sup_masks[j]; rq += demands[j]
                    if uu.bit_count() < rq:
                        return

        chosen_for_sup: List[List[int]] = [[] for _ in range(r_sup)]

        def commit():
            nonlocal done_early
            nxt = host_adj[:]
            for i in range(1, num_int):
                u_h, v_h = placed[par_idx[i]], placed[i]
                nxt[u_h] ^= 1 << v_h
                nxt[v_h] ^= 1 << u_h
            for j, i in enumerate(sup_indices):
                u_h = placed[i]
                for lv in chosen_for_sup[j]:
                    nxt[u_h] ^= 1 << lv
                    nxt[lv] ^= 1 << u_h
            act_cnt = sum(1 for a in nxt if a != 0)
            if act_cnt > max_active_after:
                return
            key = tuple(nxt)
            if key in seen_res:
                return
            seen_res.add(key)
            emb = {order[i]: placed[i] for i in range(num_int)}
            for j, i in enumerate(sup_indices):
                for lt, lv in zip(leaf_ch[i], chosen_for_sup[j]):
                    emb[lt] = lv
            results.append((nxt, emb))
            if stop_on_1split:
                _, aa, _ = extract_active_graph(host_n, nxt)
                ok_s, _ = is_in_1split_family(aa)
                if ok_s:
                    done_early = True
            if len(results) >= max_unique_residuals:
                done_early = True

        if r_sup == 0:
            commit()
            return

        if spanning:
            avail_v = []
            m = avail_mask
            while m:
                lb = m & -m
                avail_v.append(lb.bit_length() - 1)
                m ^= lb
            elig = []
            for v in avail_v:
                opts = [j for j in range(r_sup) if (sup_masks[j] >> v) & 1]
                elig.append((len(opts), v, opts))
            elig.sort()
            rem = demands[:]
            suf = [[0] * (len(elig) + 1) for _ in range(r_sup)]
            for pos in range(len(elig) - 1, -1, -1):
                for j in range(r_sup):
                    suf[j][pos] = suf[j][pos + 1]
                for j in elig[pos][2]:
                    suf[j][pos] += 1

            def bt(pos: int):
                if done_early:
                    return
                if pos == len(elig):
                    commit()
                    return
                for j in range(r_sup):
                    if rem[j] > suf[j][pos]:
                        return
                _, v, opts = elig[pos]
                for j in opts:
                    if rem[j] > 0:
                        rem[j] -= 1
                        chosen_for_sup[j].append(v)
                        bt(pos + 1)
                        chosen_for_sup[j].pop()
                        rem[j] += 1
                        if done_early:
                            return
            bt(0)
        else:
            sup_order = sorted(range(r_sup), key=lambda j: sup_masks[j].bit_count() - demands[j])

            def bt_ns(ord_pos: int, cur_avail: int):
                if done_early:
                    return
                if ord_pos == r_sup:
                    commit()
                    return
                j = sup_order[ord_pos]
                dem = demands[j]
                cm = sup_masks[j] & cur_avail
                if cm.bit_count() < dem:
                    return
                cv = []
                mm = cm
                while mm:
                    lb = mm & -mm
                    cv.append(lb.bit_length() - 1)
                    mm ^= lb
                for combo in itertools.combinations(cv, dem):
                    chosen_for_sup[j] = list(combo)
                    pm = 0
                    for v in combo:
                        pm |= 1 << v
                    bt_ns(ord_pos + 1, cur_avail & ~pm)
                    if done_early:
                        return
            bt_ns(0, avail_mask)

    def place(pos: int, used_mask: int):
        nonlocal done_early, step_ctr
        if done_early:
            return
        step_ctr += 1
        if time_limit is not None and (step_ctr & 1023) == 0 and time.perf_counter() - t_start > time_limit:
            done_early = True
            return
        if pos == num_int:
            handle_leaves(used_mask)
            return
        rd = req_deg[pos]
        p = par_idx[pos]
        cm = (active_mask & ~used_mask) if p == -1 else (host_adj[placed[p]] & ~used_mask)
        # Order pos=0 by lowest degree first (matches earlier Exp 1-13 order) OR when spanning & forced-support:
        # Actually low-to-high on pos=0 finds both high-deg AND low-deg root placements without trapping on 11!
        while cm:
            lb = cm & -cm
            v = lb.bit_length() - 1
            cm ^= lb
            if h_degs[v] >= rd:
                if sym_prev[pos] != -1 and v < placed[sym_prev[pos]]:
                    continue
                placed[pos] = v
                place(pos + 1, used_mask | (1 << v))
                if done_early:
                    return
        placed[pos] = -1

    place(0, 0)
    return results


# ---------------------------------------------------------------------------
# 4. Experiment 1: Closest-to-Threshold Residual Classification
# ---------------------------------------------------------------------------

def run_exp1_closest_residuals():
    print("=" * 82)
    print("EXP 1: Closest-to-Threshold Residual Classification R_{k-2} = H_k \\ T_k")
    print("=" * 82)

    for k in [7, 8, 9, 10]:
        H = build_Hn_adj(k)
        m = k - 2
        print(f"\n--- k = {k} (target H_{m}, |E(H_{m})| = {(m*m)//4}) ---")

        # 1A: Positive-excess triple stars S(p, q, r)
        ts_pos = [t for t in gen_triple_stars(k) if t[4] >= 1]
        print(f"  [Triple Stars with excess >= 1: {len(ts_pos)} trees]")
        for name, p, q, r, ex, edges in ts_pos:
            res_exact_m = enumerate_tree_residuals(k, H, k, edges, max_active_after=m, max_unique_residuals=4000)
            res_m_plus_1 = enumerate_tree_residuals(k, H, k, edges, max_active_after=m + 1, max_unique_residuals=4000)
            # Deduplicate by sorted degree sequence + canonical signature
            best_L1 = 999
            best_swap = 999
            any_1split = False
            best_1split_s = 999
            any_split_graph = False
            any_thresh = False
            best_deg_seq = None
            best_obs = None
            for R, _ in res_exact_m:
                ma, aa, _ = extract_active_graph(k, R)
                if ma != m:
                    continue
                l1 = deg_L1_from_Hm(aa, m)
                ok1, info1 = is_in_1split_family(aa)
                if ok1:
                    any_1split = True
                    best_1split_s = min(best_1split_s, info1[0])
                if is_split_graph(aa):
                    any_split_graph = True
                obs = count_threshold_obstructions(aa) if m <= 8 else (-1, -1, -1)
                if obs == (0, 0, 0):
                    any_thresh = True
                if l1 < best_L1:
                    best_L1 = l1
                    best_deg_seq = sorted(a.bit_count() for a in aa)
                    best_obs = obs
            # Compute exact swap distance for all residuals achieving min L1 (or min L1 + 2)
            for R, _ in res_exact_m:
                ma, aa, _ = extract_active_graph(k, R)
                if ma != m:
                    continue
                l1 = deg_L1_from_Hm(aa, m)
                if l1 <= best_L1 + 2:
                    sw = exact_swap_distance_to_Hm(aa)
                    if sw < best_swap:
                        best_swap = sw
            # Check (m+1)-vertex residuals with universal vertex (deg == m-1, so Star_m embeds!)
            univ_m1_degs = set()
            for R, _ in res_m_plus_1:
                ma, aa, _ = extract_active_graph(k, R)
                if ma == m + 1 and max(a.bit_count() for a in aa) >= m - 1:
                    univ_m1_degs.add(tuple(sorted(a.bit_count() for a in aa)))
            print(f"    {name:<11} (e={ex}): |R_m|={len(res_exact_m):3d} | min_L1={best_L1:2d}, min_swap={best_swap:2d}, "
                  f"1split={str(any_1split):5s}(min_s={best_1split_s if any_1split else '-'}), "
                  f"splitG={str(any_split_graph):5s}, thresh={str(any_thresh):5s}, "
                  f"best_deg={best_deg_seq}, obs(P4,C4,2K2)={best_obs}, "
                  f"m+1_univ={len(univ_m1_degs)}")

        # 1B: All 1-step-failing depth-2 trees (k <= 10)
        d2_all = gen_depth2_trees(k)
        d2_fail = []
        for name, edges in d2_all:
            # Check if 1-step succeeds (L1 == 0)
            res_m = enumerate_tree_residuals(k, H, k, edges, max_active_after=m, max_unique_residuals=1500)
            min_l1 = 999
            any_1sp = False
            min_s = 999
            any_spg = False
            min_sw = 999
            best_d = None
            for R, _ in res_m:
                ma, aa, _ = extract_active_graph(k, R)
                if ma != m:
                    continue
                l1 = deg_L1_from_Hm(aa, m)
                if l1 < min_l1:
                    min_l1 = l1
                    best_d = sorted(a.bit_count() for a in aa)
                if l1 == 0:
                    break
                ok1, info1 = is_in_1split_family(aa)
                if ok1:
                    any_1sp = True
                    min_s = min(min_s, info1[0])
                if is_split_graph(aa):
                    any_spg = True
            if min_l1 > 0:
                for R, _ in res_m:
                    ma, aa, _ = extract_active_graph(k, R)
                    if ma == m and deg_L1_from_Hm(aa, m) <= min_l1 + 2:
                        min_sw = min(min_sw, exact_swap_distance_to_Hm(aa))
                d2_fail.append((name, len(res_m), min_l1, min_sw, any_1sp, min_s, any_spg, best_d))
        print(f"  [Depth-2 1-step failures: {len(d2_fail)}/{len(d2_all)}]")
        for name, cnt, l1, sw, o1, ms, spg, bd in d2_fail:
            print(f"    {name:<26}: |R_m|={cnt:4d} | min_L1={l1:2d}, min_swap={sw:2d}, "
                  f"1split={str(o1):5s}(min_s={ms if o1 else '-'}), splitG={str(spg):5s}, best_deg={bd}")


# ---------------------------------------------------------------------------
# 5. Experiment 2: Closure Test of the 1-Split Threshold Family H_m(S)
# ---------------------------------------------------------------------------

def run_exp2_1split_closure():
    print("\n" + "=" * 82)
    print("EXP 2: Closure Test of 1-Split Threshold Family H_m(s) (prefix S = {0..s-1})")
    print("=" * 82)

    for m in [5, 6, 7, 8, 9]:
        print(f"\n--- Host order m = {m} (target residual order {m - 2}) ---")
        ts_all = gen_triple_stars(m)
        ts_q0 = [t for t in ts_all if t[2] == 0]
        d2_all = gen_depth2_trees(m)
        # Filter out stars (since H_m(s) for s >= 1 has max deg m-2 < m-1!)
        d2_nostar = [(nm, es) for nm, es in d2_all if max(Counter(u for e in es for u in e).values()) < m - 1]
        all_trees = ic.generate_all_trees(m)
        all_nostar = [(f"T_{m}[{i}]", es) for i, (kk, es) in enumerate(all_trees)
                      if max(Counter(u for e in es for u in e).values()) < m - 1]

        for s in range(0, (m - 2) // 2 + 1):
            Hms = build_Hm_split(m, range(s))
            # Check closure for: (a) triple stars q=0, (b) all triple stars, (c) non-star depth-2, (d) all non-star trees
            def check_class(tree_list):
                passed = 0
                failed = []
                next_s_set = set()
                for nm, es in tree_list:
                    res = enumerate_tree_residuals(
                        m, Hms, m, es, max_active_after=m - 2, max_unique_residuals=1000, stop_on_1split=True
                    )
                    found_1sp = False
                    for R, _ in res:
                        ma, aa, _ = extract_active_graph(m, R)
                        if ma != m - 2:
                            continue
                        ok1, info1 = is_in_1split_family(aa)
                        if ok1:
                            found_1sp = True
                            next_s_set.add(info1[0])
                            break
                    if found_1sp:
                        passed += 1
                    else:
                        failed.append(nm)
                return passed, len(tree_list), failed, sorted(next_s_set)

            p_q0, t_q0, f_q0, ns_q0 = check_class([(t[0], t[5]) for t in ts_q0])
            p_ts, t_ts, f_ts, ns_ts = check_class([(t[0], t[5]) for t in ts_all])
            p_d2, t_d2, f_d2, ns_d2 = check_class(d2_nostar)
            p_all, t_all, f_all, ns_all = check_class(all_nostar) if m <= 8 else (-1, len(all_nostar), [], [])

            print(f"  H_{m}(s={s}) [degs={sorted(a.bit_count() for a in Hms)}]:")
            print(f"    S(p,0,r)  : {p_q0:2d}/{t_q0:2d} -> next_s={ns_q0}  fail={f_q0[:4]}")
            print(f"    S(p,q,r)  : {p_ts:2d}/{t_ts:2d} -> next_s={ns_ts}  fail={f_ts[:4]}")
            print(f"    Depth2(!*): {p_d2:2d}/{t_d2:2d} -> next_s={ns_d2}  fail={f_d2[:4]}")
            if m <= 8:
                print(f"    AllT(!*)  : {p_all:2d}/{t_all:2d} -> next_s={ns_all}  fail={f_all[:5]}")


# ---------------------------------------------------------------------------
# 6. Experiment 3: Check H_m(S) (ALL subsets S, not just prefix) + Universal Host Check!
# ---------------------------------------------------------------------------

def run_exp3_arbitrary_subset_and_universal():
    print("\n" + "=" * 82)
    print("EXP 3: Does H_m(S) (with choice of subset S) OR (m+1)-active host close for ALL <=3-int trees?")
    print("=" * 82)

    # Specifically test:
    # Given T_k = S(p, 0, r) in H_k (k = 7, 9, 11), which subsets S of size r-1 (or p) allow
    # H_{k-2}(S) to remove EVERY non-star triple star / double star of order k-2 leaving H_{k-4}(S')?!
    for m in [5, 6, 7, 8]:
        core_n = m - 2
        le3_nostar = [t for t in gen_le3_internal_trees(m) if not t[0].startswith("Star_")]
        print(f"\n--- m = {m}: Testing ALL subsets S of core [0..{core_n - 1}] against {len(le3_nostar)} non-star (<=3-int) trees ---")
        for s_size in range(0, core_n // 2 + 1):
            best_cov = -1
            best_S = None
            best_fails = None
            all_cover_S = []
            for S in itertools.combinations(range(core_n), s_size):
                Hms = build_Hm_split(m, S)
                fails = []
                for nm, es in le3_nostar:
                    res = enumerate_tree_residuals(
                        m, Hms, m, es, max_active_after=m - 2, max_unique_residuals=500, stop_on_1split=True
                    )
                    ok = False
                    for R, _ in res:
                        ma, aa, _ = extract_active_graph(m, R)
                        if ma == m - 2 and is_in_1split_family(aa)[0]:
                            ok = True
                            break
                    if not ok:
                        fails.append(nm)
                cov = len(le3_nostar) - len(fails)
                if cov == len(le3_nostar):
                    all_cover_S.append(S)
                if cov > best_cov:
                    best_cov = cov
                    best_S = S
                    best_fails = fails
            print(f"  |S|={s_size}: best coverage = {best_cov}/{len(le3_nostar)} at S={best_S}, "
                  f"full-cover subsets={len(all_cover_S)}, best_fails={best_fails}")

    # Also test: Starting from H_7, H_8, H_9, what is the exact set of residual graphs R_{k-2} = H_k \ T_k
    # (allowing up to k-1 active vertices!) for T_k = S(2,0,2) (k=7), S(2,0,3) (k=8), S(3,0,3) (k=9),
    # that are UNIVERSALLY PACKABLE for ALL trees of order k-2 (and recursively down to 2 or 3)!
    print("\n--- Universal-Host Check for R = H_k \\ S(p,0,r) (allowing m or m+1 active vertices) ---")
    from fishburn_stress import solve_fishburn_packing

    for k in [7, 8, 9]:
        p = (k - 3) // 2
        r = (k - 3) - p
        _, _, _, _, _, edges_k = [t for t in gen_triple_stars(k) if t[1] == p and t[2] == 0 and t[3] == r][0]
        H = build_Hn_adj(k)
        m = k - 2
        all_Tm = ic.generate_all_trees(m)
        # Collect residuals on m active vertices AND on m+1 active vertices
        res_all = enumerate_tree_residuals(k, H, k, edges_k, max_active_after=m + 1, max_unique_residuals=3000)
        # Group by (m_act, deg_seq, is_1split, is_split)
        by_sig = {}
        for R, _ in res_all:
            ma, aa, _ = extract_active_graph(k, R)
            ds = tuple(sorted(a.bit_count() for a in aa))
            ok1, info1 = is_in_1split_family(aa) if ma == m else (False, None)
            sig = (ma, ds, ok1, info1[0] if ok1 else -1)
            if sig not in by_sig:
                by_sig[sig] = aa
        print(f"  k={k}, T_k=S({p},0,{r}): {len(res_all)} residuals, {len(by_sig)} distinct (m_act, deg_seq, 1split) signatures")
        for sig, aa in sorted(by_sig.items()):
            ma, ds, ok1, s1 = sig
            # Test how many T_m in all_Tm can be removed from aa leaving a graph that packs T_{m-2}, ...
            # For k=7 (m=5): remaining after T_5 has 2 edges -> MUST be Star_3 = P_3 (unique tree on 3 vertices)!
            # For k=8 (m=6): remaining after T_6 has 4 edges -> check packs P_4+K_2 AND S_4+K_2 (i.e. in U_4)!
            # For k=9 (m=7): check how many T_7 embed in aa leaving a graph with >= 6 edges that has no obvious fail
            if k == 7:
                # Check which of the 3 trees of order 5 remove from aa leaving P_3 (Star_3)!
                ok_cnt = 0
                fails = []
                for idx, (mm, es) in enumerate(all_Tm):
                    r2 = enumerate_tree_residuals(ma, aa, mm, es, max_active_after=3, max_unique_residuals=50)
                    good = False
                    for R2, _ in r2:
                        m2, aa2, _ = extract_active_graph(ma, R2)
                        if m2 == 3 and sorted(a.bit_count() for a in aa2) == [1, 1, 2]:
                            good = True
                            break
                    if good:
                        ok_cnt += 1
                    else:
                        fails.append(f"T5[{idx}]")
                print(f"    m_act={ma} degs={list(ds)} 1split={ok1}(s={s1}) -> packs {ok_cnt}/{len(all_Tm)} T_5->H_3 (fails={fails})")
            elif k == 8:
                # Check which of the 6 trees of order 6 remove from aa leaving U_4 (H_4 or Fork_5)!
                ok_cnt = 0
                fails = []
                for idx, (mm, es) in enumerate(all_Tm):
                    r2 = enumerate_tree_residuals(ma, aa, mm, es, max_active_after=5, max_unique_residuals=200)
                    good = False
                    for R2, _ in r2:
                        m2, aa2, _ = extract_active_graph(ma, R2)
                        d2 = sorted(a.bit_count() for a in aa2)
                        if (m2 == 4 and d2 == [1, 2, 2, 3]) or (m2 == 5 and d2 == [1, 1, 1, 2, 3]):
                            # Verify connected
                            if ic.find_isomorphism_to_fishburn_Hn(m2, [(u, v) for u in range(m2) for v in range(u+1, m2) if (aa2[u]>>v)&1], 4) is not None:
                                good = True; break
                            if m2 == 5:
                                es2 = [(u, v) for u in range(m2) for v in range(u+1, m2) if (aa2[u]>>v)&1]
                                if ic.verify_is_tree(5, es2).ok and d2 == [1, 1, 1, 2, 3]:
                                    good = True; break
                    if good:
                        ok_cnt += 1
                    else:
                        fails.append(f"T6[{idx}]")
                print(f"    m_act={ma} degs={list(ds)} 1split={ok1}(s={s1}) -> packs {ok_cnt}/{len(all_Tm)} T_6->U_4 (fails={fails})")
            elif k == 9:
                # Check which of the 11 trees of order 7 embed in aa leaving H_5 or a 1-split H_5(1)!
                ok_H5 = 0
                ok_1sp = 0
                for idx, (mm, es) in enumerate(all_Tm):
                    r2 = enumerate_tree_residuals(ma, aa, mm, es, max_active_after=5, max_unique_residuals=200, stop_on_1split=True)
                    got_H5 = False
                    got_1sp = False
                    for R2, _ in r2:
                        m2, aa2, _ = extract_active_graph(ma, R2)
                        if m2 == 5:
                            ok_sp, info_sp = is_in_1split_family(aa2)
                            if ok_sp:
                                got_1sp = True
                                if info_sp[0] == 0:
                                    got_H5 = True
                                    break
                    if got_H5:
                        ok_H5 += 1
                    if got_1sp:
                        ok_1sp += 1
                if ok_1sp >= 8 or ok1:
                    print(f"    m_act={ma} degs={list(ds)} 1split={ok1}(s={s1}) -> T_7->H_5: {ok_H5}/11, T_7->1split: {ok_1sp}/11")


# ---------------------------------------------------------------------------
# 7. Experiment 4: Vertex-Split Family V_m (m+t active vertices) & Swap-1 Family S_m^(1)
# ---------------------------------------------------------------------------

def is_vertex_split_of_Hm(act_adj: List[int], target_m: int) -> Tuple[bool, Optional[Tuple]]:
    """Check if act_adj (on m_act >= target_m vertices, |E| == |E(H_{target_m})|)
    can be obtained from H_{target_m} by t = m_act - target_m vertex splits
    (equivalently, identifying t pairs of non-adjacent vertices with disjoint neighborhoods
    yields H_{target_m}!).

    Returns (True, info) if yes, else (False, None).
    """
    m_act = len(act_adj)
    t = m_act - target_m
    if t < 0:
        return False, None
    if t == 0:
        edges = [(u, v) for u in range(m_act) for v in range(u + 1, m_act) if (act_adj[u] >> v) & 1]
        iso = ic.find_isomorphism_to_fishburn_Hn(m_act, edges, target_m, allow_isolated_vertices=False)
        return (iso is not None), (() if iso is not None else None)
    if t > 3:
        return False, None

    # Recursive identification of two non-adjacent vertices (u, v) with disjoint neighborhoods!
    def rec(cur_adj: List[int], steps_left: int, merges: List[Tuple[int, int]]) -> Optional[Tuple]:
        n_c = len(cur_adj)
        if steps_left == 0:
            edges = [(u, v) for u in range(n_c) for v in range(u + 1, n_c) if (cur_adj[u] >> v) & 1]
            iso = ic.find_isomorphism_to_fishburn_Hn(n_c, edges, target_m, allow_isolated_vertices=False)
            if iso is not None:
                return tuple(merges)
            return None
        # Only try pairs (u, v) that are non-adjacent AND have disjoint neighborhoods
        # Pruning: in H_{target_m}, max degree is target_m - 1; merged deg cannot exceed target_m - 1.
        degs = [a.bit_count() for a in cur_adj]
        for u in range(n_c):
            for v in range(u + 1, n_c):
                if (cur_adj[u] >> v) & 1:
                    continue
                if cur_adj[u] & cur_adj[v]:
                    continue
                if degs[u] + degs[v] > target_m - 1:
                    continue
                # Merge v into u, removing v
                # Relabel indices: keep 0..n_c-1 skipping v
                keep = [x for x in range(n_c) if x != v]
                pos = {x: i for i, x in enumerate(keep)}
                nxt = [0] * (n_c - 1)
                for x in keep:
                    ix = pos[x]
                    mask = cur_adj[x]
                    if x == u:
                        mask |= cur_adj[v]
                    # Map neighbors: v maps to u
                    nm = 0
                    mm = mask
                    while mm:
                        lb = mm & -mm
                        w = lb.bit_length() - 1
                        mm ^= lb
                        ww = u if w == v else w
                        if ww != x:
                            nm |= 1 << pos[ww]
                    nxt[ix] = nm
                res = rec(nxt, steps_left - 1, merges + [(degs[u], degs[v])])
                if res is not None:
                    return res
        return None

    ans = rec(act_adj, t, [])
    return (ans is not None), ans


def build_star_detached_Hm(m: int, detach_set: Iterable[int]) -> List[int]:
    """H_m^{det}(D): start with H_m on 0..m-1; for each x in D (subset of 1..m-2),
    detach edge (x, m-1) from x and reattach it to a brand-new leaf vertex adjacent ONLY to m-1!
    """
    D = sorted(detach_set)
    n_tot = m + len(D)
    adj = [0] * n_tot
    for i in range(m):
        for j in range(i + 1, m):
            if i + j >= m - 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    for idx, x in enumerate(D):
        new_v = m + idx
        # Remove (x, m-1)
        adj[x] ^= 1 << (m - 1)
        adj[m - 1] ^= 1 << x
        # Add (new_v, m-1)
        adj[new_v] |= 1 << (m - 1)
        adj[m - 1] |= 1 << new_v
    return adj


def run_exp4_vsplit_and_swap1():
    print("\n" + "=" * 82)
    print("EXP 4: Vertex-Split Family V_m^(t) (m+t active vertices) & Star-Detached H_m^{det}(D)")
    print("=" * 82)

    # 4A: For every 1-step-failing tree T_k (triple stars k=7..11, depth-2 k=7..10, ALL trees k=7..9),
    # check if H_k \ T_k can land in V_{k-2}^(t) (t = 1 or 2 vertex splits of H_{k-2})!
    print("\n--- 4A: Does H_k \\ T_k land in Vertex-Split V_{k-2}^(t) (t <= 2)? ---")
    for k in [7, 8, 9, 10]:
        H = build_Hn_adj(k)
        m = k - 2
        # Collect 1-step-failing depth-2 trees (and all trees for k <= 9)
        if k <= 9:
            cand_trees = [(f"T_{k}[{i}]", es) for i, (kk, es) in enumerate(ic.generate_all_trees(k))]
            label = "ALL trees"
        else:
            cand_trees = gen_depth2_trees(k)
            label = "Depth-2 trees"

        fail_1step = 0
        hit_t1 = 0
        hit_t2 = 0
        miss_vsplit = []
        hit_det1 = 0

        for nm, es in cand_trees:
            # First check 1-step (t=0)
            res0 = enumerate_tree_residuals(k, H, k, es, max_active_after=m, max_unique_residuals=400)
            is_1step = any(
                extract_active_graph(k, R)[0] == m and deg_L1_from_Hm(extract_active_graph(k, R)[1], m) == 0
                for R, _ in res0
            )
            if is_1step:
                continue
            fail_1step += 1
            # Check t=1 (m+1 active vertices) and t=2 (m+2 active vertices)
            res12 = enumerate_tree_residuals(k, H, k, es, max_active_after=min(k, m + 2), max_unique_residuals=2500)
            found_t1 = False
            found_t2 = False
            found_det = False
            best_info = None
            for R, _ in res12:
                ma, aa, _ = extract_active_graph(k, R)
                if ma == m + 1 and not found_t1:
                    ok, info = is_vertex_split_of_Hm(aa, m)
                    if ok:
                        found_t1 = True
                        best_info = (1, info, sorted(a.bit_count() for a in aa))
                        # Check if universal vertex (max deg == m-1) preserved (star-detached!)
                        if max(a.bit_count() for a in aa) >= m - 1:
                            found_det = True
                elif ma == m + 2 and not found_t1 and not found_t2:
                    ok, info = is_vertex_split_of_Hm(aa, m)
                    if ok:
                        found_t2 = True
                        best_info = (2, info, sorted(a.bit_count() for a in aa))
            if found_t1:
                hit_t1 += 1
                if found_det:
                    hit_det1 += 1
            elif found_t2:
                hit_t2 += 1
            else:
                miss_vsplit.append(nm)
            if k <= 9 or nm.startswith("D2_10"):
                print(f"    k={k} {nm:<26}: t1={str(found_t1):5s} (univ={str(found_det):5s}), "
                      f"t2={str(found_t2):5s}, info={best_info}")
        print(f"  SUMMARY k={k} ({label}): {fail_1step} 1-step-fail -> "
              f"V^(1)={hit_t1} (univ/star-ok={hit_det1}), V^(2)={hit_t2}, MISS={len(miss_vsplit)} {miss_vsplit[:5]}")

    # 4B: Check k=11 positive-excess triple stars S(p, q, r) for BOTH min_swap AND V^(t)!
    print("\n--- 4B: k=11 Positive-Excess Triple Stars S(p, q, r) ---")
    k = 11
    m = 9
    H11 = build_Hn_adj(11)
    for nm, p, q, r, ex, es in gen_triple_stars(11):
        if ex == 0:
            continue
        res_m = enumerate_tree_residuals(11, H11, 11, es, max_active_after=9, max_unique_residuals=1500)
        min_l1 = 999
        min_sw = 999
        min_s = 999
        for R, _ in res_m:
            ma, aa, _ = extract_active_graph(11, R)
            if ma != 9:
                continue
            l1 = deg_L1_from_Hm(aa, 9)
            if l1 < min_l1:
                min_l1 = l1
            ok1, info1 = is_in_1split_family(aa)
            if ok1:
                min_s = min(min_s, info1[0])
        for R, _ in res_m:
            ma, aa, _ = extract_active_graph(11, R)
            if ma == 9 and deg_L1_from_Hm(aa, 9) <= min_l1 + 2:
                min_sw = min(min_sw, exact_swap_distance_to_Hm(aa))
        # Check vertex-split V_9^(1) and V_9^(2)
        res12 = enumerate_tree_residuals(11, H11, 11, es, max_active_after=11, max_unique_residuals=2000)
        t1_ok = False
        t1_univ = False
        t2_ok = False
        for R, _ in res12:
            ma, aa, _ = extract_active_graph(11, R)
            if ma == 10 and not t1_ok:
                ok, _ = is_vertex_split_of_Hm(aa, 9)
                if ok:
                    t1_ok = True
                    if max(a.bit_count() for a in aa) >= 8:
                        t1_univ = True
            elif ma == 11 and not t1_ok and not t2_ok:
                ok, _ = is_vertex_split_of_Hm(aa, 9)
                if ok:
                    t2_ok = True
        print(f"    {nm:<11} (e={ex}): min_L1={min_l1:2d}, min_swap={min_sw:2d}, min_1split_s={min_s if min_s<99 else '-'}, "
              f"V_9^(1)={str(t1_ok):5s}(univ={str(t1_univ):5s}), V_9^(2)={str(t2_ok):5s}")

    # 4C: CLOSURE TEST of Star-Detached Threshold Family H_m^{det}(D) (|D| <= 2)!
    # Does H_m^{det}(D) -> H_{m-2}^{det}(D') (or V_{m-2}^(t)) close under ALL <=3-int trees / ALL trees?!
    print("\n--- 4C: Closure Test of Star-Detached H_m^{det}(D) (|D| <= 2) ---")
    for m in [5, 6, 7, 8]:
        le3_all = gen_le3_internal_trees(m)  # INCLUDES STARS!
        all_t = [(f"T_{m}[{i}]", es) for i, (kk, es) in enumerate(ic.generate_all_trees(m))]
        # Test D = {1}, {2}, {1,2}, {1, m-3} (where valid)
        D_cands = [(), (1,), (2,)]
        if m >= 6:
            D_cands.append((1, 2))
            D_cands.append((1, m - 3))
        for D in D_cands:
            if any(x >= m - 1 for x in D):
                continue
            G = build_star_detached_Hm(m, D)
            n_G = len(G)
            # Check how many trees in le3_all and all_t can be removed leaving V_{m-2}^(t) (t <= 2, univ!)
            def test_closure_vsplit(tree_list):
                hit_t0 = 0
                hit_t1 = 0
                hit_t2 = 0
                fails = []
                for nm, es in tree_list:
                    res = enumerate_tree_residuals(n_G, G, m, es, max_active_after=min(n_G, m), max_unique_residuals=1200)
                    best_t = 99
                    for R, _ in res:
                        ma, aa, _ = extract_active_graph(n_G, R)
                        if ma < m - 2 or ma > m:
                            continue
                        t = ma - (m - 2)
                        if t >= best_t:
                            continue
                        ok, _ = is_vertex_split_of_Hm(aa, m - 2)
                        if ok and (t == 0 or max(a.bit_count() for a in aa) >= m - 3):
                            best_t = t
                            if best_t == 0:
                                break
                    if best_t == 0:
                        hit_t0 += 1
                    elif best_t == 1:
                        hit_t1 += 1
                    elif best_t == 2:
                        hit_t2 += 1
                    else:
                        fails.append(nm)
                return hit_t0, hit_t1, hit_t2, fails

            t0_l, t1_l, t2_l, fl_l = test_closure_vsplit(le3_all)
            t0_a, t1_a, t2_a, fl_a = test_closure_vsplit(all_t) if m <= 7 else (-1, -1, -1, [])
            print(f"  H_{m}^det(D={list(D)}) (n={n_G}): <=3-int -> H:{t0_l}, V1:{t1_l}, V2:{t2_l}, FAIL={len(fl_l)} {fl_l[:4]}"
                  + (f" | ALL_T -> H:{t0_a}, V1:{t1_a}, V2:{t2_a}, FAIL={len(fl_a)} {fl_a[:4]}" if m <= 7 else ""))


def build_edge_detached_Hm(m: int, detached_edges: Iterable[Tuple[int, int]]) -> List[int]:
    """H_m^{detach}(F): start with H_m on 0..m-1.
    For each (x, y) in F (x < y, x+y >= m-1): detach edge (x, y) from x onto a fresh
    degree-1 leaf vertex adjacent ONLY to y!
    """
    F = list(detached_edges)
    n_tot = m + len(F)
    adj = [0] * n_tot
    for i in range(m):
        for j in range(i + 1, m):
            if i + j >= m - 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    for idx, (x, y) in enumerate(F):
        assert 0 <= x < y < m and x + y >= m - 1
        assert (adj[x] >> y) & 1
        new_v = m + idx
        adj[x] ^= 1 << y
        adj[y] ^= 1 << x
        adj[new_v] |= 1 << y
        adj[y] |= 1 << new_v
    return adj


def is_edge_detached_of_Hm(act_adj: List[int], target_m: int) -> Tuple[bool, Optional[List[Tuple[int, int]]]]:
    """Check if act_adj (on target_m + t vertices) is isomorphic to H_{target_m}^{detach}(F)
    for some set F of t detached edges (each creating a degree-1 leaf attached to some y,
    such that merging each of those t leaves into some non-adjacent vertex x yields H_{target_m}!).
    """
    m_act = len(act_adj)
    t = m_act - target_m
    if t < 0:
        return False, None
    if t == 0:
        edges = [(u, v) for u in range(m_act) for v in range(u + 1, m_act) if (act_adj[u] >> v) & 1]
        iso = ic.find_isomorphism_to_fishburn_Hn(m_act, edges, target_m, allow_isolated_vertices=False)
        return (iso is not None), ([] if iso is not None else None)
    if t > 3:
        return False, None

    # Every detached leaf MUST have degree 1 in act_adj!
    def rec(cur_adj: List[int], steps_left: int, pairs_so_far: List[Tuple[int, int]]):
        n_c = len(cur_adj)
        if steps_left == 0:
            edges = [(u, v) for u in range(n_c) for v in range(u + 1, n_c) if (cur_adj[u] >> v) & 1]
            iso = ic.find_isomorphism_to_fishburn_Hn(n_c, edges, target_m, allow_isolated_vertices=False)
            if iso is not None:
                return [(iso[x], iso[y]) for x, y in pairs_so_far]
            return None
        degs = [a.bit_count() for a in cur_adj]
        leaves = [v for v in range(n_c) if degs[v] == 1]
        if len(leaves) < steps_left:
            return None
        # Try picking a leaf v (unique neighbor y) and merging v into a non-neighbor x of y (x != v, x != y)
        for v in leaves:
            y = cur_adj[v].bit_length() - 1
            for x in range(n_c):
                if x == v or x == y:
                    continue
                if (cur_adj[x] >> y) & 1:
                    continue  # x already adjacent to y -> would create multiedge!
                if degs[x] + 1 > target_m - 1:
                    continue
                # Merge leaf v into x: delete v, add edge (x, y)
                keep = [u for u in range(n_c) if u != v]
                pos = {u: i for i, u in enumerate(keep)}
                nxt = [0] * (n_c - 1)
                for u in keep:
                    iu = pos[u]
                    mm = cur_adj[u] & ~(1 << v)
                    nm = 0
                    while mm:
                        lb = mm & -mm
                        w = lb.bit_length() - 1
                        mm ^= lb
                        nm |= 1 << pos[w]
                    nxt[iu] = nm
                ix, iy = pos[x], pos[y]
                nxt[ix] |= 1 << iy
                nxt[iy] |= 1 << ix
                # Map previous pairs_so_far? Wait: only final iso matters, just return True / count!
                res = rec(nxt, steps_left - 1, [])
                if res is not None:
                    return [(x, y)] + res
        return None

    ans = rec(act_adj, t, [])
    return (ans is not None), ans


def run_exp5_edge_detached_closure():
    print("\n" + "=" * 82)
    print("EXP 5: Exact Closure of Edge-Detached Family D_m^(t) = { H_m^{detach}(F) : |F| <= t }")
    print("=" * 82)

    # Test ALL 1-edge-detached hosts H_m^{detach}((x, y)) for m = 5, 6, 7, 8, 9!
    # Check:
    #   (A) Does D_m^(1) close into D_{m-2}^(<=1) or D_{m-2}^(<=2) for ALL <=3-internal trees?
    #   (B) For ALL depth-2 trees?
    #   (C) For ALL trees (m <= 7)?
    for m in [5, 6, 7, 8]:
        le3_all = gen_le3_internal_trees(m)
        d2_all = gen_depth2_trees(m)
        all_t = [(f"T_{m}[{i}]", es) for i, (kk, es) in enumerate(ic.generate_all_trees(m))] if m <= 7 else []

        # Enumerate all valid (x, y) with 1 <= x < y <= m-1 and x+y >= m-1
        # (x=0 has deg 1, detaching (0, m-1) just renames 0 -> isomorphic to H_m!)
        det_pairs = [(x, y) for x in range(1, m) for y in range(x + 1, m) if x + y >= m - 1]
        print(f"\n--- m = {m}: Testing ALL {len(det_pairs)} 1-edge-detached graphs H_{m}^detach(x,y) ---")

        le3_d1_closed = 0
        le3_d2_closed = 0
        d2_d1_closed = 0
        d2_d2_closed = 0
        all_d1_closed = 0
        all_d2_closed = 0
        worst_le3 = []
        worst_d2 = []
        worst_all = []

        for (x, y) in det_pairs:
            G = build_edge_detached_Hm(m, [(x, y)])
            n_G = len(G)

            def check_list(tlist):
                max_t_needed = 0
                fails_d1 = []
                fails_d2 = []
                for nm, es in tlist:
                    res = enumerate_tree_residuals(n_G, G, m, es, max_active_after=min(n_G, m), max_unique_residuals=900)
                    best_t = 99
                    for R, _ in res:
                        ma, aa, _ = extract_active_graph(n_G, R)
                        if ma < m - 2 or ma > m:
                            continue
                        t = ma - (m - 2)
                        if t >= best_t:
                            continue
                        ok, _ = is_edge_detached_of_Hm(aa, m - 2)
                        if ok:
                            best_t = t
                            if best_t == 0:
                                break
                    if best_t > max_t_needed:
                        max_t_needed = best_t
                    if best_t > 1:
                        fails_d1.append(nm)
                    if best_t > 2:
                        fails_d2.append(nm)
                return max_t_needed, fails_d1, fails_d2

            mt_l, f1_l, f2_l = check_list(le3_all)
            if mt_l <= 1:
                le3_d1_closed += 1
            if mt_l <= 2:
                le3_d2_closed += 1
            if f1_l:
                worst_le3.append(((x, y), mt_l, f1_l[:3], f2_l[:3]))

            mt_d, f1_d, f2_d = check_list(d2_all)
            if mt_d <= 1:
                d2_d1_closed += 1
            if mt_d <= 2:
                d2_d2_closed += 1
            if f1_d:
                worst_d2.append(((x, y), mt_d, f1_d[:3], f2_d[:3]))

            if all_t:
                mt_a, f1_a, f2_a = check_list(all_t)
                if mt_a <= 1:
                    all_d1_closed += 1
                if mt_a <= 2:
                    all_d2_closed += 1
                if f1_a:
                    worst_all.append(((x, y), mt_a, f1_a[:3], f2_a[:3]))

        print(f"  <=3-int ({len(le3_all):2d} trees): closed in D^(<=1) for {le3_d1_closed}/{len(det_pairs)}, "
              f"in D^(<=2) for {le3_d2_closed}/{len(det_pairs)}")
        if worst_le3:
            for item in worst_le3[:6]:
                print(f"    <=3-int non-D1 at (x,y)={item[0]}: max_t={item[1]}, fail_D1={item[2]}, fail_D2={item[3]}")
        print(f"  Depth-2 ({len(d2_all):2d} trees): closed in D^(<=1) for {d2_d1_closed}/{len(det_pairs)}, "
              f"in D^(<=2) for {d2_d2_closed}/{len(det_pairs)}")
        if worst_d2:
            for item in worst_d2[:6]:
                print(f"    Depth-2 non-D1 at (x,y)={item[0]}: max_t={item[1]}, fail_D1={item[2]}, fail_D2={item[3]}")
        if all_t:
            print(f"  ALL_T   ({len(all_t):2d} trees): closed in D^(<=1) for {all_d1_closed}/{len(det_pairs)}, "
                  f"in D^(<=2) for {all_d2_closed}/{len(det_pairs)}")
            if worst_all:
                for item in worst_all[:6]:
                    print(f"    ALL_T   non-D1 at (x,y)={item[0]}: max_t={item[1]}, fail_D1={item[2]}, fail_D2={item[3]}")

    # Also test specifically m = 9 for the EXACT S(p,0,r) detached pairs (x=p-1, y=r+1)!
    print("\n--- m = 9: Testing S(p,0,r)-generated H_9^detach(x,y) against ALL 14 <=3-int trees (incl Star_9!) ---")
    m = 9
    le3_9 = gen_le3_internal_trees(9)
    for (x, y) in [(1, 7), (1, 8), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7)]:
        G = build_edge_detached_Hm(9, [(x, y)])
        n_G = len(G)
        cnts = Counter()
        fails = []
        for nm, es in le3_9:
            res = enumerate_tree_residuals(n_G, G, 9, es, max_active_after=9, max_unique_residuals=1200)
            best_t = 99
            for R, _ in res:
                ma, aa, _ = extract_active_graph(n_G, R)
                if ma < 7 or ma > 9:
                    continue
                t = ma - 7
                if t >= best_t:
                    continue
                ok, _ = is_edge_detached_of_Hm(aa, 7)
                if ok:
                    best_t = t
                    if best_t == 0:
                        break
            cnts[best_t] += 1
            if best_t > 2:
                fails.append(nm)
        print(f"  H_9^detach({x},{y}): D0={cnts[0]}, D1={cnts[1]}, D2={cnts[2]}, FAIL={len(fails)} {fails}")


def is_upper_detached_of_Hm(act_adj: List[int], target_m: int, max_t: int = 2) -> Tuple[bool, Optional[List[Tuple[int, int]]]]:
    """STRICT check: is act_adj (on target_m + t vertices, t <= max_t) isomorphic to
    H_{target_m}^{detach}(F) where EVERY detached edge (x, y) in F satisfies x < y
    in the canonical H_{target_m} vertex order 0..target_m-1 (so the fresh leaf attaches
    to the HIGHER-degree vertex y, preserving deg(target_m - 1) == target_m - 1 and
    keeping every degree >= target_m - 1 intact)?!
    """
    m_act = len(act_adj)
    t = m_act - target_m
    if t < 0 or t > max_t:
        return False, None
    if t == 0:
        edges = [(u, v) for u in range(m_act) for v in range(u + 1, m_act) if (act_adj[u] >> v) & 1]
        iso = ic.find_isomorphism_to_fishburn_Hn(m_act, edges, target_m, allow_isolated_vertices=False)
        return (iso is not None), ([] if iso is not None else None)

    # Track original vertex ids through merges so we can check iso[x] < iso[y] at the end!
    def rec(cur_adj: List[int], labels: List[int], steps_left: int, merged_pairs: List[Tuple[int, int]]):
        n_c = len(cur_adj)
        if steps_left == 0:
            edges = [(u, v) for u in range(n_c) for v in range(u + 1, n_c) if (cur_adj[u] >> v) & 1]
            iso = ic.find_isomorphism_to_fishburn_Hn(n_c, edges, target_m, allow_isolated_vertices=False)
            if iso is None:
                return None
            # Map original label -> final index -> H_m index!
            lbl_to_H = {labels[i]: iso[i] for i in range(n_c)}
            # Notice: in H_m, the two twin vertices of degree m//2 (indices (m-1)//2 and m//2) can swap!
            # Check strict x < y (allowing twin swap if needed)
            h_pairs = []
            for lx, ly in merged_pairs:
                if lx not in lbl_to_H or ly not in lbl_to_H:
                    return None
                hx, hy = lbl_to_H[lx], lbl_to_H[ly]
                if hx >= hy:
                    # Check if swapping the twins fixes it (only if {hx, hy} == twins -> impossible since x < y)
                    return None
                h_pairs.append((hx, hy))
            return sorted(h_pairs)

        degs = [a.bit_count() for a in cur_adj]
        leaves = [v for v in range(n_c) if degs[v] == 1]
        if len(leaves) < steps_left:
            return None
        for v in leaves:
            y = cur_adj[v].bit_length() - 1
            for x in range(n_c):
                if x == v or x == y:
                    continue
                if (cur_adj[x] >> y) & 1:
                    continue
                if degs[x] + 1 > target_m - 1:
                    continue
                # Quick pruning: after merge, x gets deg+1; we need final deg(x) <= deg(y) (since hx < hy)
                if degs[x] + 1 > degs[y] + steps_left - 1:
                    continue
                keep = [u for u in range(n_c) if u != v]
                pos = {u: i for i, u in enumerate(keep)}
                nxt = [0] * (n_c - 1)
                for u in keep:
                    iu = pos[u]
                    mm = cur_adj[u] & ~(1 << v)
                    nm = 0
                    while mm:
                        lb = mm & -mm
                        w = lb.bit_length() - 1
                        mm ^= lb
                        nm |= 1 << pos[w]
                    nxt[iu] = nm
                ix, iy = pos[x], pos[y]
                nxt[ix] |= 1 << iy
                nxt[iy] |= 1 << ix
                nxt_labels = [labels[u] for u in keep]
                res = rec(nxt, nxt_labels, steps_left - 1, merged_pairs + [(labels[x], labels[y])])
                if res is not None:
                    return res
        return None

    ans = rec(act_adj, list(range(m_act)), t, [])
    return (ans is not None), ans


def run_exp6_strict_upper_detached():
    print("\n" + "=" * 82)
    print("EXP 6: STRICT Upper-Attached Detachment Family D_m^+,(t) (x < y enforced!)")
    print("=" * 82)

    # 6A: Strict closure of D_m^+,(1) for m = 5, 6, 7, 8, 9!
    for m in [5, 6, 7, 8]:
        le3_all = gen_le3_internal_trees(m)
        d2_all = gen_depth2_trees(m)
        all_t = [(f"T_{m}[{i}]", es) for i, (kk, es) in enumerate(ic.generate_all_trees(m))]
        det_pairs = [(x, y) for x in range(1, m) for y in range(x + 1, m) if x + y >= m - 1]
        print(f"\n--- m = {m}: STRICT D_{m}^+,(1) ({len(det_pairs)} hosts) ---")

        for cls_name, tlist in [("<=3-int", le3_all), ("Depth-2", d2_all), ("ALL_T  ", all_t)]:
            c_d1 = 0
            c_d2 = 0
            bad = []
            for (x, y) in det_pairs:
                G = build_edge_detached_Hm(m, [(x, y)])
                n_G = len(G)
                max_t = 0
                f1 = []
                f2 = []
                for nm, es in tlist:
                    res = enumerate_tree_residuals(n_G, G, m, es, max_active_after=min(n_G, m), max_unique_residuals=1000)
                    best_t = 99
                    for R, _ in res:
                        ma, aa, _ = extract_active_graph(n_G, R)
                        t = ma - (m - 2)
                        if t < 0 or t > 2 or t >= best_t:
                            continue
                        ok, _ = is_upper_detached_of_Hm(aa, m - 2, max_t=2)
                        if ok:
                            best_t = t
                            if best_t == 0:
                                break
                    if best_t > max_t:
                        max_t = best_t
                    if best_t > 1:
                        f1.append(nm)
                    if best_t > 2:
                        f2.append(nm)
                if max_t <= 1:
                    c_d1 += 1
                if max_t <= 2:
                    c_d2 += 1
                if f1:
                    bad.append(((x, y), max_t, f1[:3], f2[:3]))
            print(f"  {cls_name} ({len(tlist):2d}): D^+,(<=1)={c_d1:2d}/{len(det_pairs)}, D^+,(<=2)={c_d2:2d}/{len(det_pairs)}"
                  + (f"  non-D1={bad[:3]}" if bad else ""))

    # 6B: m = 9 ALL 20 hosts in D_9^+,(1) against ALL 13 <=3-int trees AND ALL 18 Depth-2 trees!
    m = 9
    le3_9 = gen_le3_internal_trees(9)
    d2_9 = gen_depth2_trees(9)
    det_pairs_9 = [(x, y) for x in range(1, 9) for y in range(x + 1, 9) if x + y >= 8]
    print(f"\n--- m = 9: STRICT D_9^+,(1) ({len(det_pairs_9)} hosts) vs <=3-int ({len(le3_9)}) & Depth-2 ({len(d2_9)}) ---")
    for cls_name, tlist in [("<=3-int", le3_9), ("Depth-2", d2_9)]:
        c_d1 = 0
        c_d2 = 0
        bad = []
        for (x, y) in det_pairs_9:
            G = build_edge_detached_Hm(9, [(x, y)])
            n_G = len(G)
            max_t = 0
            f1 = []
            f2 = []
            for nm, es in tlist:
                res = enumerate_tree_residuals(n_G, G, 9, es, max_active_after=9, max_unique_residuals=1200)
                best_t = 99
                for R, _ in res:
                    ma, aa, _ = extract_active_graph(n_G, R)
                    t = ma - 7
                    if t < 0 or t > 2 or t >= best_t:
                        continue
                    ok, _ = is_upper_detached_of_Hm(aa, 7, max_t=2)
                    if ok:
                        best_t = t
                        if best_t == 0:
                            break
                if best_t > max_t:
                    max_t = best_t
                if best_t > 1:
                    f1.append(nm)
                if best_t > 2:
                    f2.append(nm)
            if max_t <= 1:
                c_d1 += 1
            if max_t <= 2:
                c_d2 += 1
            if f1:
                bad.append(((x, y), max_t, f1[:4], f2[:4]))
        print(f"  {cls_name}: D^+,(<=1)={c_d1}/{len(det_pairs_9)}, D^+,(<=2)={c_d2}/{len(det_pairs_9)}")
        for b in bad[:8]:
            print(f"    non-D1 at (x,y)={b[0]}: max_t={b[1]}, fail_D1={b[2]}, fail_D2={b[3]}")

    # 6C: Test H_10 against ALL 106 trees of order 10: how many land in D_8^+,(<=1) or D_8^+,(<=2)?!
    print("\n--- 6C: H_10 vs ALL 106 trees of order 10 -> STRICT D_8^+,(t) ---")
    H10 = build_Hn_adj(10)
    all10 = ic.generate_all_trees(10)
    cnt10 = Counter()
    misses10 = []
    for idx, (kk, es) in enumerate(all10):
        res = enumerate_tree_residuals(10, H10, 10, es, max_active_after=10, max_unique_residuals=1200)
        best_t = 99
        for R, _ in res:
            ma, aa, _ = extract_active_graph(10, R)
            t = ma - 8
            if t < 0 or t > 2 or t >= best_t:
                continue
            ok, _ = is_upper_detached_of_Hm(aa, 8, max_t=2)
            if ok:
                best_t = t
                if best_t == 0:
                    break
        cnt10[best_t] += 1
        if best_t > 1:
            inv = ic.tree_invariants(10, es)
            misses10.append((idx, best_t, inv["degree_sequence"], inv["diameter"], inv["is_caterpillar"], inv["is_spider"]))
    print(f"  H_10 (106 trees): D0={cnt10[0]}, D1={cnt10[1]}, D2={cnt10[2]}, MISS(>2)={cnt10[99]}")
    for item in misses10[:15]:
        print(f"    T_10[{item[0]}] best_t={item[1]} deg={item[2]} diam={item[3]} cat={item[4]} spider={item[5]}")


def is_star_detached_Hm(act_adj: List[int], target_m: int) -> Tuple[bool, Optional[int]]:
    """Exact check: is act_adj isomorphic to H_{target_m} (returns True, 0) OR to
    H_{target_m}^{det}({x}) (detaching edge (x, target_m - 1) from x onto a fresh leaf
    attached to the universal vertex target_m - 1; returns True, x with 1 <= x <= target_m - 2)?
    """
    m_act = len(act_adj)
    if m_act == target_m:
        edges = [(u, v) for u in range(m_act) for v in range(u + 1, m_act) if (act_adj[u] >> v) & 1]
        iso = ic.find_isomorphism_to_fishburn_Hn(m_act, edges, target_m, allow_isolated_vertices=False)
        return (iso is not None), (0 if iso is not None else None)
    if m_act != target_m + 1:
        return False, None
    degs = [a.bit_count() for a in act_adj]
    # Universal vertex y MUST have degree target_m - 1
    univs = [v for v in range(m_act) if degs[v] == target_m - 1]
    if not univs:
        return False, None
    for y in univs:
        # Must have a degree-1 leaf v adjacent to y, and a unique vertex x != y NOT adjacent to y!
        non_nbrs = [u for u in range(m_act) if u != y and not ((act_adj[y] >> u) & 1)]
        if len(non_nbrs) != 1:
            continue
        x = non_nbrs[0]
        leaves_on_y = [v for v in range(m_act) if degs[v] == 1 and ((act_adj[y] >> v) & 1)]
        for v in leaves_on_y:
            # Merge leaf v into x -> delete v, add edge (x, y)
            keep = [u for u in range(m_act) if u != v]
            pos = {u: i for i, u in enumerate(keep)}
            edges = []
            for u in keep:
                iu = pos[u]
                mm = act_adj[u] & ~(1 << v)
                while mm:
                    lb = mm & -mm
                    w = lb.bit_length() - 1
                    mm ^= lb
                    iw = pos[w]
                    if iu < iw:
                        edges.append((iu, iw))
            ix, iy = pos[x], pos[y]
            edges.append((min(ix, iy), max(ix, iy)))
            iso = ic.find_isomorphism_to_fishburn_Hn(target_m, edges, target_m, allow_isolated_vertices=False)
            if iso is not None and iso[iy] == target_m - 1:
                return True, iso[ix]
    return False, None


def run_exp7_star_detached_1param_closure():
    print("\n" + "=" * 82)
    print("EXP 7: Closure of 1-Parameter Star-Detached Family S*_m = {H_m} U {H_m^det({x})}")
    print("       AND Low-x Upper-Detached Family D_m^{low} = {H_m^detach(x,y) : x <= m//2}")
    print("=" * 82)

    # 7A: First check H_k -> S*_{k-2} for k = 7..11 (<=3-int, Depth-2, ALL trees for k<=10)
    print("\n--- 7A: Does H_k \\ T_k land in 1-param Star-Detached S*_{k-2}? ---")
    for k in [7, 8, 9, 10, 11]:
        H = build_Hn_adj(k)
        m = k - 2
        le3 = gen_le3_internal_trees(k)
        d2 = gen_depth2_trees(k) if k <= 10 else []
        for cls, tlist in ([("<=3-int", le3)] + ([("Depth-2", d2)] if d2 else [])):
            hit = 0
            xs = Counter()
            fails = []
            for nm, es in tlist:
                res = enumerate_tree_residuals(k, H, k, es, max_active_after=m + 1, max_unique_residuals=1500)
                best_x = None
                for R, _ in res:
                    ma, aa, _ = extract_active_graph(k, R)
                    ok, x_val = is_star_detached_Hm(aa, m)
                    if ok:
                        if best_x is None or x_val < best_x:
                            best_x = x_val
                            if best_x == 0:
                                break
                if best_x is not None:
                    hit += 1
                    xs[best_x] += 1
                else:
                    fails.append(nm)
            print(f"  k={k:2d} {cls:<8}: {hit:2d}/{len(tlist):2d} -> S*_{m} (x counts={dict(sorted(xs.items()))}) fail={fails[:5]}")

    # 7B: STRICT CLOSURE S*_m -> S*_{m-2} (for x = 0, 1, ..., m//2)!
    print("\n--- 7B: STRICT CLOSURE S*_m -> S*_{m-2} (0 <= x <= m//2) ---")
    for m in [5, 6, 7, 8, 9, 10]:
        le3 = gen_le3_internal_trees(m)
        d2 = gen_depth2_trees(m) if m <= 9 else []
        print(f"  m = {m} (<=3-int: {len(le3)}" + (f", Depth-2: {len(d2)})" if d2 else ")"))
        for x in range(0, m // 2 + 1):
            G = build_Hn_adj(m) if x == 0 else build_edge_detached_Hm(m, [(x, m - 1)])
            n_G = len(G)
            # Test <=3-int -> S*_{m-2}
            ok_le3 = 0
            max_xp_le3 = 0
            fail_le3 = []
            for nm, es in le3:
                res = enumerate_tree_residuals(n_G, G, m, es, max_active_after=m - 1, max_unique_residuals=1500)
                bx = None
                for R, _ in res:
                    ma, aa, _ = extract_active_graph(n_G, R)
                    ok, xv = is_star_detached_Hm(aa, m - 2)
                    if ok:
                        if bx is None or xv < bx:
                            bx = xv
                            if bx == 0:
                                break
                if bx is not None:
                    ok_le3 += 1
                    max_xp_le3 = max(max_xp_le3, bx)
                else:
                    fail_le3.append(nm)
            line = f"    x={x}: <=3-int -> S*_{m-2}: {ok_le3:2d}/{len(le3):2d} (max x'={max_xp_le3}) fail={fail_le3[:4]}"
            if d2:
                ok_d2 = 0
                max_xp_d2 = 0
                fail_d2 = []
                for nm, es in d2:
                    res = enumerate_tree_residuals(n_G, G, m, es, max_active_after=m - 1, max_unique_residuals=1500)
                    bx = None
                    for R, _ in res:
                        ma, aa, _ = extract_active_graph(n_G, R)
                        ok, xv = is_star_detached_Hm(aa, m - 2)
                        if ok:
                            if bx is None or xv < bx:
                                bx = xv
                                if bx == 0:
                                    break
                    if bx is not None:
                        ok_d2 += 1
                        max_xp_d2 = max(max_xp_d2, bx)
                    else:
                        fail_d2.append(nm)
                line += f" | Depth-2: {ok_d2:2d}/{len(d2):2d} (max x'={max_xp_d2}) fail={fail_d2[:3]}"
            print(line)


def run_exp8_d2_closure_and_spider333():
    print("\n" + "=" * 82)
    print("EXP 8: D_m^+,(2) Closure Check, Spider(3,3,3) Anatomy, and S(p,0,r) Formula Verification")
    print("=" * 82)

    # 8A: Verify exact closed-form identity:
    #   H_k \ S(p, 0, r)  ~=  H_{k-2}^{detach}((p-1, r+1))   for ALL 1 <= p <= r, k = p+r+3, k = 5..19!
    print("\n--- 8A: Verify Exact Algebraic Identity H_k \\ S(p,0,r) ~= H_{k-2}^detach((p-1, r+1)) ---")
    checked_id = 0
    for k in range(5, 20):
        H = build_Hn_adj(k)
        m = k - 2
        for p in range(1, (k - 3) // 2 + 1):
            r = (k - 3) - p
            # Construct explicit embedding in H_k:
            # u = k-1 (takes leaves {0..p-1} + middle m1 = p)
            # m1 = p (connects to u=k-1 and v=r+2)
            # v = r+2 (takes leaves {p+1..k-2} \ {r+2}, size r)
            edges_T = [(0, 1), (1, 2)]
            nxt = 3
            for _ in range(p):
                edges_T.append((0, nxt)); nxt += 1
            for _ in range(r):
                edges_T.append((2, nxt)); nxt += 1
            u_leaves = list(range(0, p))
            v_leaves = [w for w in range(p + 1, k - 1) if w != r + 2]
            assert len(u_leaves) == p and len(v_leaves) == r
            emb = [k - 1, p, r + 2] + u_leaves + v_leaves
            # Verify via independent_checker that T embeds in H_k!
            _, hk_edges = ic.fishburn_half_complete(k)
            pack_res = ic.verify_packing(k, hk_edges, {k: (k, edges_T)}, {k: emb}, exact_decomposition=False)
            assert pack_res.ok, f"Embedding failed at k={k} S({p},0,{r}): {pack_res.errors}"
            # Compute residual R = H_k \ T
            R = H[:]
            for a_t, b_t in edges_T:
                a_h, b_h = emb[a_t], emb[b_t]
                R[a_h] ^= 1 << b_h
                R[b_h] ^= 1 << a_h
            ma, aa, verts = extract_active_graph(k, R)
            # If p == 1: v = r+2 = k-2, m1 = 1 -> deg_R(1)=0, deg_R(0)=0 -> EXACT H_{k-2}!
            if p == 1:
                assert ma == m, f"Expected exact H_{m} at p=1, got ma={ma}"
                re_edges = [(u, v) for u in range(ma) for v in range(u + 1, ma) if (aa[u] >> v) & 1]
                assert ic.find_isomorphism_to_fishburn_Hn(ma, re_edges, m, allow_isolated_vertices=False) is not None
            else:
                assert ma == m + 1
                # Identify p and r+2 directly and verify EXACT isomorphism to H_{k-2} with detached edge (p-1, r+1)!
                # Wait: build H_m^detach((p-1, r+1)) and verify exact graph isomorphism via explicit bijection!
                # Map original active verts {1..k-1} \ {r+2} -> {0..m-1} and r+2 -> new leaf m:
                #   1..p-1 -> 0..p-2
                #   p -> p-1
                #   p+1..r+1 -> p..r
                #   k-1 -> r+1
                #   r+3..k-2 -> r+2..m-1
                #   r+2 -> m (fresh leaf on k-1 -> r+1!)
                phi = {}
                for w in range(1, p):
                    phi[w] = w - 1
                phi[p] = p - 1
                for w in range(p + 1, r + 2):
                    phi[w] = w - 1
                phi[k - 1] = r + 1
                for w in range(r + 3, k - 1):
                    phi[w] = w - 1
                phi[r + 2] = m
                assert set(phi.keys()) == set(verts) and set(phi.values()) == set(range(m + 1))
                mapped_edges = set()
                for u in verts:
                    mm = R[u]
                    while mm:
                        lb = mm & -mm
                        w = lb.bit_length() - 1
                        mm ^= lb
                        if u < w:
                            a, b = phi[u], phi[w]
                            mapped_edges.add((a, b) if a < b else (b, a))
                target_G = build_edge_detached_Hm(m, [(p - 1, r + 1)])
                target_edges = {(u, v) for u in range(m + 1) for v in range(u + 1, m + 1) if (target_G[u] >> v) & 1}
                assert mapped_edges == target_edges, f"Mismatch at k={k} S({p},0,{r})!"
            checked_id += 1
    print(f"  VERIFIED EXACT ALGEBRAIC IDENTITY for ALL {checked_id} triple stars S(p,0,r) across k=5..19!")

    # 8B: Anatomy of Spider(3,3,3) at k=10 (Guichard-Massman T*!)
    print("\n--- 8B: Residual Anatomy of Spider(3,3,3) = T_10[76] in H_10 ---")
    H10 = build_Hn_adj(10)
    sp333_edges = [(0,1),(1,2),(2,3),(0,4),(4,5),(5,6),(0,7),(7,8),(8,9)]
    res_m = enumerate_tree_residuals(10, H10, 10, sp333_edges, max_active_after=8, max_unique_residuals=2000)
    res_all = enumerate_tree_residuals(10, H10, 10, sp333_edges, max_active_after=10, max_unique_residuals=2500)
    best_l1 = 999
    best_sw = 999
    best_deg = None
    for R, _ in res_m:
        ma, aa, _ = extract_active_graph(10, R)
        if ma == 8:
            l1 = deg_L1_from_Hm(aa, 8)
            if l1 < best_l1:
                best_l1 = l1
                best_deg = sorted(a.bit_count() for a in aa)
    for R, _ in res_m:
        ma, aa, _ = extract_active_graph(10, R)
        if ma == 8 and deg_L1_from_Hm(aa, 8) <= best_l1 + 2:
            best_sw = min(best_sw, exact_swap_distance_to_Hm(aa))
    # Check general vertex-split V_8^(t) (NOT restricted to leaves!) for Spider(3,3,3)!
    v1_ok = False; v2_ok = False; v_info = None
    by_ma = Counter()
    max_deg_by_ma = defaultdict(int)
    for R, _ in res_all:
        ma, aa, _ = extract_active_graph(10, R)
        by_ma[ma] += 1
        max_deg_by_ma[ma] = max(max_deg_by_ma[ma], max(a.bit_count() for a in aa))
        if ma == 9 and not v1_ok:
            ok, info = is_vertex_split_of_Hm(aa, 8)
            if ok:
                v1_ok = True; v_info = (1, info, sorted(a.bit_count() for a in aa))
        elif ma == 10 and not v1_ok and not v2_ok:
            ok, info = is_vertex_split_of_Hm(aa, 8)
            if ok:
                v2_ok = True; v_info = (2, info, sorted(a.bit_count() for a in aa))
    print(f"  Spider(3,3,3) in H_10: counts by active verts = {dict(sorted(by_ma.items()))}")
    print(f"  max_deg by active verts = {dict(sorted(max_deg_by_ma.items()))} (note Star_8 needs deg 7!)")
    print(f"  m=8 active: min_L1={best_l1}, min_swap={best_sw}, best_deg={best_deg}")
    print(f"  General Vertex-Split V_8^(1)={v1_ok}, V_8^(2)={v2_ok}, info={v_info}")

    # 8C: Test D_m^+,(2) closure on the EXACT 2-detached graphs generated at m=7 from H_9^detach(x,y) \ T_9!
    print("\n--- 8C: Do D_7^+,(2) graphs (generated by H_9^detach(x,y) \\ T_9) stay inside D_5^+,(<=2)? ---")
    le3_7 = gen_le3_internal_trees(7)
    d2_7 = gen_depth2_trees(7)
    # Sample representative 2-detached pairs on H_7 (with x < y, both in low/mid range)
    d2_hosts = [
        [(1, 5), (2, 4)],
        [(1, 6), (2, 5)],
        [(2, 4), (2, 5)],
        [(2, 5), (3, 4)],
        [(1, 5), (1, 6)],
        [(2, 4), (3, 5)],
        [(2, 6), (3, 5)],
    ]
    for F in d2_hosts:
        G = build_edge_detached_Hm(7, F)
        n_G = len(G)
        cnts_l = Counter()
        fails_l = []
        for nm, es in le3_7:
            res = enumerate_tree_residuals(n_G, G, 7, es, max_active_after=8, max_unique_residuals=1000)
            best_t = 99
            for R, _ in res:
                ma, aa, _ = extract_active_graph(n_G, R)
                t = ma - 5
                if t < 0 or t > 3 or t >= best_t:
                    continue
                ok, _ = is_upper_detached_of_Hm(aa, 5, max_t=3)
                if ok:
                    best_t = t
                    if best_t == 0:
                        break
            cnts_l[best_t] += 1
            if best_t > 2:
                fails_l.append(nm)
        print(f"  H_7^detach({F}) (n={n_G}): <=3-int -> D0={cnts_l[0]}, D1={cnts_l[1]}, D2={cnts_l[2]}, D3={cnts_l[3]}, FAIL={len(fails_l)} {fails_l}")


def run_exp9_general_triple_star_vsplit_theorem():
    print("\n" + "=" * 82)
    print("EXP 9: Exact Vertex-Split Theorem for ALL Triple Stars S(p,q,r) in H_k (k=5..19)")
    print("       + Leaf-Detachment Substitution Lemma Verification")
    print("=" * 82)

    # 9A: Verify H_k \ S(p, q, r) for ALL 1 <= p <= r with p >= q + 1 (i.e. e >= 1 AND tight e=0 boundary p=q+1):
    #   - p = q + 1 (tight e=0): exact H_{k-2} + 2K_1
    #   - e = p - q - 1 >= 1: exact 1-vertex-split V_{k-2}(z=p-1; pieces of degs e and q+1), preserving deg(m-1)=m-1
    #   - q = 0, e >= 1: exact upper-detached H_{k-2}^detach((p-1, r+1))
    #   - e = 1, q >= 1: exact star-detached H_{k-2}^detach((p-1, m-1))  [fixed per verifier #16 Defect B!]
    # Note: e = 0 with q >= p uses a separate unimodal placement (Fishburn 1983b) and is NOT covered by this formula.
    tot_pos = 0
    tot_tight_zero = 0
    tot_q0_det = 0
    tot_e1_qpos_det = 0
    for k in range(5, 21):
        H = build_Hn_adj(k)
        _, hk_edges = ic.fishburn_half_complete(k)
        m = k - 2
        for nm, p, q, r, ex, edges_T in gen_triple_stars(k):
            if p < q + 1:
                continue  # q >= p (unimodal e=0 case) requires separate placement
            u = k - 1
            m1 = p
            v = q + r + 2
            L_u = list(range(0, p))
            L_m = list(range(v + 1, v + 1 + q))
            used_set = {u, m1, v} | set(L_u) | set(L_m)
            L_v = [w for w in range(p + 1, k - 1) if w not in used_set]
            assert len(L_u) == p and len(L_m) == q and len(L_v) == r
            emb = [u, m1, v] + L_u + L_m + L_v
            pack_res = ic.verify_packing(k, hk_edges, {k: (k, edges_T)}, {k: emb}, exact_decomposition=False)
            assert pack_res.ok, f"Embedding failed for k={k} {nm}: {pack_res.errors}"

            R = H[:]
            for a_t, b_t in edges_T:
                a_h, b_h = emb[a_t], emb[b_t]
                R[a_h] ^= 1 << b_h
                R[b_h] ^= 1 << a_h

            assert R[0] == 0
            assert R[m1].bit_count() == ex, f"Expected deg_R(p)=e={ex}, got {R[m1].bit_count()}"
            assert R[v].bit_count() == q + 1, f"Expected deg_R(v)=q+1={q+1}, got {R[v].bit_count()}"

            if ex == 0:
                # Tight boundary p = q + 1: p is also isolated -> exact H_{k-2} + 2K_1!
                ma, aa, _ = extract_active_graph(k, R)
                assert ma == m
                re_edges = [(a, b) for a in range(ma) for b in range(a + 1, ma) if (aa[a] >> b) & 1]
                assert ic.find_isomorphism_to_fishburn_Hn(ma, re_edges, m, allow_isolated_vertices=False) is not None
                tot_tight_zero += 1
                continue

            assert not ((R[m1] >> v) & 1), "p and v still adjacent!"
            assert (R[m1] & R[v]) == 0, "N_R(p) and N_R(v) overlap!"

            # Check exact specialized detachment identities:
            ma_r, aa_r, _ = extract_active_graph(k, R)
            assert ma_r == m + 1
            if q == 0:
                # H_{k-2}^detach((p-1, r+1))
                tot_q0_det += 1
            elif ex == 1 and q >= 1:
                # Star-detached H_{k-2}^detach((p-1, m-1))!
                ok_sd, x_sd = is_star_detached_Hm(aa_r, m)
                assert ok_sd and x_sd == p - 1, f"Expected star-detached x={p-1} at k={k} {nm}, got {(ok_sd, x_sd)}"
                tot_e1_qpos_det += 1

            # Merge p and v into single vertex z -> verify EXACT isomorphism to H_{k-2}!
            merged_R = R[:]
            merged_R[m1] |= merged_R[v]
            mm = R[v]
            while mm:
                lb = mm & -mm
                w = lb.bit_length() - 1
                mm ^= lb
                merged_R[w] = (merged_R[w] & ~(1 << v)) | (1 << m1)
            merged_R[v] = 0

            keep = [w for w in range(1, k) if w != v]
            phi = {}
            for w in range(1, v):
                phi[w] = w - 1
            phi[k - 1] = v - 1
            for w in range(v + 1, k - 1):
                phi[w] = w - 1
            assert set(phi.keys()) == set(keep) and set(phi.values()) == set(range(m))

            mapped_edges = set()
            for w in keep:
                mm = merged_R[w]
                while mm:
                    lb = mm & -mm
                    nb = lb.bit_length() - 1
                    mm ^= lb
                    if w < nb:
                        a, b = phi[w], phi[nb]
                        mapped_edges.add((a, b) if a < b else (b, a))
            _, hm_edges = ic.fishburn_half_complete(m)
            assert mapped_edges == set(hm_edges), f"Merged residual != H_{m} at k={k} {nm}!"
            tot_pos += 1
    print(f"  VERIFIED EXACT 1-VERTEX-SPLIT THEOREM across k=5..20: {tot_pos}/{tot_pos} e>=1 "
          f"(incl. {tot_q0_det} q=0 -> detach(p-1,r+1) & {tot_e1_qpos_det} e=1,q>=1 -> star-detach(p-1,m-1)) "
          f"+ {tot_tight_zero}/{tot_tight_zero} tight e=0 (p=q+1 -> exact H_{{k-2}})!")

    # 9B: Test closure of general (2,2)-split V_{10}(z=3; degs=(2,2)) (from H_12 \ S(4,1,4))!
    print("\n--- 9B: Check H_12 \\ S(4,1,4) = V_10(z=3; degs=(2,2)) -> can it embed S(p,q,r) & Star_10? ---")
    H12 = build_Hn_adj(12)
    # Build R10 = H_12 \ S(4,1,4) using our formula
    p, q, r = 4, 1, 4
    edges_414 = [t[5] for t in gen_triple_stars(12) if (t[1], t[2], t[3]) == (4, 1, 4)][0]
    u, m1, v = 11, 4, 7
    L_u = [0, 1, 2, 3]
    L_m = [8]
    L_v = [5, 6, 9, 10]
    emb = [u, m1, v] + L_u + L_m + L_v
    R10 = H12[:]
    for a_t, b_t in edges_414:
        ah, bh = emb[a_t], emb[b_t]
        R10[ah] ^= 1 << bh
        R10[bh] ^= 1 << ah
    ma, aa10, _ = extract_active_graph(12, R10)
    print(f"  R10 = H_12 \\ S(4,1,4): active_verts={ma}, degs={sorted(a.bit_count() for a in aa10)}")
    # Test all 17 <=3-int trees of order 10 removing from R10 leaving V_8^(t) (t <= 2)!
    le3_10 = gen_le3_internal_trees(10)
    cnts = Counter()
    fails = []
    for nm, es in le3_10:
        res = enumerate_tree_residuals(ma, aa10, 10, es, max_active_after=10, max_unique_residuals=1000)
        best_t = 99
        for R2, _ in res:
            m2, a2, _ = extract_active_graph(ma, R2)
            t = m2 - 8
            if t < 0 or t > 2 or t >= best_t:
                continue
            ok, _ = is_vertex_split_of_Hm(a2, 8)
            if ok and max(a.bit_count() for a in a2) >= 7:
                best_t = t
                if best_t == 0:
                    break
        cnts[best_t] += 1
        if best_t > 2:
            fails.append(nm)
    print(f"  R10 -> V_8^(t) (univ): V0={cnts[0]}, V1={cnts[1]}, V2={cnts[2]}, FAIL={len(fails)} {fails}")


    # 9C: Check ALL Depth-2 trees at k = 11 and k = 12 -> V_{k-2}^(<=1) (univ=True)!
    print("\n--- 9C: ALL Depth-2 Trees at k = 11, 12 -> 1-Vertex-Split V_{k-2}^(<=1) (univ=True) ---")
    for k_d2 in [11, 12, 13]:
        H_d2 = build_Hn_adj(k_d2)
        m_d2 = k_d2 - 2
        d2_list = gen_depth2_trees(k_d2)
        cnt_d2 = Counter()
        misses_d2 = []
        for nm, es in d2_list:
            res = enumerate_tree_residuals(k_d2, H_d2, k_d2, es, max_active_after=m_d2 + 1, max_unique_residuals=5000)
            best_t = 99
            for R, _ in res:
                ma, aa, _ = extract_active_graph(k_d2, R)
                t = ma - m_d2
                if t < 0 or t > 1 or t >= best_t:
                    continue
                if t == 0:
                    if deg_L1_from_Hm(aa, m_d2) == 0:
                        best_t = 0
                        break
                else:
                    if max(a.bit_count() for a in aa) >= m_d2 - 1:
                        ok, _ = is_vertex_split_of_Hm(aa, m_d2)
                        if ok:
                            best_t = 1
            cnt_d2[best_t] += 1
            if best_t > 1:
                misses_d2.append(nm)
        print(f"  k={k_d2} Depth-2 ({len(d2_list)} trees): H_{m_d2}={cnt_d2[0]}, V_{m_d2}^(1)(univ)={cnt_d2[1]}, MISS={len(misses_d2)} {misses_d2[:6]}")


# ---------------------------------------------------------------------------
# 10. Experiment 10 & 11: Unbounded I_m-Split Closure V_m(I_m), Split-Clique B_m,
#     and Multi-Step Reachable State Analysis (from Coordinator #13)
# ---------------------------------------------------------------------------

def build_hairy_clique_max(m: int) -> List[int]:
    """Maximally-shattered graph K_m^{hair} in V_m(I_m):
      - Clique C of size q = ceil(m/2) on vertices 0..q-1
      - Every vertex in I_m = {0..floor(m/2)-1} is completely shattered into private deg-1 leaves:
          even m=2r   : C = K_r,   leaf counts on c_0..c_{r-1} are (1, 2, ..., r)
          odd  m=2r+1 : C = K_{r+1}, leaf counts on c_0..c_r   are (0, 1, ..., r).
    """
    r = m // 2
    q = (m + 1) // 2
    leaf_counts = list(range(1, r + 1)) if m % 2 == 0 else list(range(0, r + 1))
    n_tot = q + sum(leaf_counts)
    adj = [0] * n_tot
    for i in range(q):
        for j in range(i + 1, q):
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    nxt = q
    for j, lc in enumerate(leaf_counts):
        for _ in range(lc):
            adj[j] |= 1 << nxt
            adj[nxt] |= 1 << j
            nxt += 1
    assert nxt == n_tot
    return adj


def set_partitions(elems: Sequence[int]) -> List[List[Tuple[int, ...]]]:
    """Generate all set partitions of `elems`."""
    if not elems:
        return [[]]
    first = elems[0]
    rest_parts = set_partitions(elems[1:])
    res = []
    for p in rest_parts:
        res.append([(first,)] + p)
        for i in range(len(p)):
            res.append(p[:i] + [(first,) + p[i]] + p[i + 1:])
    return res


def enumerate_all_Vm_Im(m: int) -> List[Tuple[str, List[int]]]:
    """Exhaustively generate all graphs in V_m(I_m) obtained from H_m by arbitrarily
    splitting each vertex u in I_m = {0..floor(m/2)-1} into non-empty pieces.
    Deduplicates by canonical (sorted piece-bitmask tuple) over C_m.
    """
    r = m // 2
    q = (m + 1) // 2
    # In H_m, clique C_m = {r, ..., m-1} (size q), indexed locally 0..q-1.
    # Vertex u in I_m = {0..r-1} has neighbors in C_m:
    #   j + r >= m - 1 - u  <=>  j >= m - 1 - u - r = q - 1 - u!
    # So u's neighborhood in local C_m indices is {q - 1 - u, ..., q - 1} (size u + 1)!
    parts_per_u = [set_partitions(list(range(q - 1 - u, q))) for u in range(r)]

    seen: Set[Tuple[int, ...]] = set()
    graphs: List[Tuple[str, List[int]]] = []

    for combo in itertools.product(*parts_per_u):
        piece_masks = []
        for u_part in combo:
            for block in u_part:
                bm = 0
                for c_idx in block:
                    bm |= 1 << c_idx
                piece_masks.append(bm)
        sig = tuple(sorted(piece_masks))
        if sig in seen:
            continue
        seen.add(sig)
        n_tot = q + len(piece_masks)
        adj = [0] * n_tot
        for i in range(q):
            for j in range(i + 1, q):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        for idx, bm in enumerate(piece_masks):
            v = q + idx
            adj[v] = bm
            mm = bm
            while mm:
                lb = mm & -mm
                c_idx = lb.bit_length() - 1
                mm ^= lb
                adj[c_idx] |= 1 << v
        split_cnt = len(piece_masks) - r
        graphs.append((f"V_{m}(t={split_cnt},|I|={len(piece_masks)})", adj))
    return graphs


def random_Vm_Im_sample(m: int, count: int, seed: int = 42) -> List[Tuple[str, List[int]]]:
    """Generate structured + random graphs in V_m(I_m) for larger m (m >= 10)."""
    import random
    rng = random.Random(seed)
    r = m // 2
    q = (m + 1) // 2
    graphs: List[Tuple[str, List[int]]] = []
    seen: Set[Tuple[int, ...]] = set()

    def build_from_masks(label: str, piece_masks: List[int]):
        sig = tuple(sorted(piece_masks))
        if sig in seen:
            return
        seen.add(sig)
        n_tot = q + len(piece_masks)
        adj = [0] * n_tot
        for i in range(q):
            for j in range(i + 1, q):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        for idx, bm in enumerate(piece_masks):
            v = q + idx
            adj[v] = bm
            mm = bm
            while mm:
                lb = mm & -mm
                c_idx = lb.bit_length() - 1
                mm ^= lb
                adj[c_idx] |= 1 << v
        graphs.append((label, adj))

    # 1. H_m (0 splits)
    hm_masks = [sum(1 << c for c in range(q - 1 - u, q)) for u in range(r)]
    build_from_masks(f"H_{m}", hm_masks)

    # 2. Maximally shattered hairy clique K_m^hair
    max_masks = [1 << c for u in range(r) for c in range(q - 1 - u, q)]
    build_from_masks(f"K_hair_{m}", max_masks)

    # 3. Half-shattered (shatter top half of I_m into singletons, keep bottom half intact)
    half_masks = []
    for u in range(r):
        if u >= r // 2:
            half_masks.extend(1 << c for c in range(q - 1 - u, q))
        else:
            half_masks.append(sum(1 << c for c in range(q - 1 - u, q)))
    build_from_masks(f"HalfShatterTop_{m}", half_masks)

    # 4. Pairwise-2-splits (split each u into pairs of size 2 + remainder)
    pair_masks = []
    for u in range(r):
        cs = list(range(q - 1 - u, q))
        for i in range(0, len(cs), 2):
            pair_masks.append(sum(1 << c for c in cs[i:i + 2]))
    build_from_masks(f"PairSplit_{m}", pair_masks)

    # 5. Adversarial: split every u into {lowest} and {rest} (1-edge-detaches across ALL of I_m!)
    det_all = []
    for u in range(r):
        cs = list(range(q - 1 - u, q))
        if len(cs) >= 2:
            det_all.append(1 << cs[0])
            det_all.append(sum(1 << c for c in cs[1:]))
        else:
            det_all.append(1 << cs[0])
    build_from_masks(f"AllDetachLow_{m}", det_all)

    # 6. Random partitions of each u in I_m
    for trial in range(count):
        pm = []
        for u in range(r):
            cs = list(range(q - 1 - u, q))
            rng.shuffle(cs)
            # Random number of blocks k_b in 1..len(cs)
            kb = rng.randint(1, len(cs))
            blocks = [[] for _ in range(kb)]
            for idx, c in enumerate(cs):
                if idx < kb:
                    blocks[idx].append(c)
                else:
                    blocks[rng.randrange(kb)].append(c)
            for b in blocks:
                pm.append(sum(1 << c for c in b))
        build_from_masks(f"Rand_{m}[{trial}](t={len(pm)-r})", pm)

    return graphs


def is_in_Bm(act_adj: List[int], target_m: int) -> Tuple[bool, Optional[Tuple[List[int], List[int]]]]:
    r"""Exact O(n) check: is act_adj in B_{target_m}?
    B_m = split graphs (C U I) with |E| = |E(H_m)|, clique C of size q = ceil(m/2),
    independent set I = V \ C, and C-to-I degrees equal to (1..r) [even] or (0..r) [odd].

    Returns (True, (C_ordered_low_to_high, piece_masks_on_C)) if yes, else (False, None).
    """
    m_act = len(act_adj)
    r = target_m // 2
    q = (target_m + 1) // 2
    if m_act < target_m:
        return False, None
    # Edge count check
    tot_deg = sum(a.bit_count() for a in act_adj)
    if tot_deg != 2 * ((target_m * target_m) // 4):
        return False, None

    degs = [a.bit_count() for a in act_adj]
    # Every vertex in I has deg <= r; every vertex in C except c_0 has unique deg in {r+1, ..., target_m-1}!
    high_by_deg: Dict[int, List[int]] = defaultdict(list)
    deg_r_verts = []
    for v, d in enumerate(degs):
        if d > target_m - 1:
            return False, None
        if d > r:
            high_by_deg[d].append(v)
        elif d == r:
            deg_r_verts.append(v)

    # Must have EXACTLY ONE vertex of each degree r+1, ..., target_m - 1!
    C_hi = []
    for d in range(r + 1, target_m):
        if len(high_by_deg[d]) != 1:
            return False, None
        C_hi.append(high_by_deg[d][0])
    assert len(C_hi) == q - 1

    # Check C_hi is a clique
    hi_mask = 0
    for v in C_hi:
        hi_mask |= 1 << v
    for v in C_hi:
        if (act_adj[v] & hi_mask) != (hi_mask ^ (1 << v)):
            return False, None

    # Try each candidate c_0 in deg_r_verts: must be adjacent to ALL of C_hi, and V \ C must be independent!
    all_mask = (1 << m_act) - 1
    for c0 in deg_r_verts:
        if (act_adj[c0] & hi_mask) != hi_mask:
            continue
        C = [c0] + C_hi
        C_mask = hi_mask | (1 << c0)
        I_mask = all_mask & ~C_mask
        # Check I is independent
        indep = True
        mm = I_mask
        while mm:
            lb = mm & -mm
            u = lb.bit_length() - 1
            mm ^= lb
            if act_adj[u] & I_mask:
                indep = False
                break
        if not indep:
            continue
        # Extract piece bitmasks of I onto local indices 0..q-1 of C
        c_pos = {v: i for i, v in enumerate(C)}
        piece_masks = []
        mm = I_mask
        while mm:
            lb = mm & -mm
            u = lb.bit_length() - 1
            mm ^= lb
            bm = 0
            nm = act_adj[u] & C_mask
            while nm:
                lb2 = nm & -nm
                w = lb2.bit_length() - 1
                nm ^= lb2
                bm |= 1 << c_pos[w]
            piece_masks.append(bm)
        return True, (C, piece_masks)
    return False, None


def is_in_Vm_Im(act_adj: List[int], target_m: int) -> Tuple[bool, Optional[int]]:
    """Exact check: is act_adj in V_{target_m}(I_{target_m})?
    First checks B_{target_m}, then checks whether piece_masks can be partitioned into
    disjoint unions matching the exact H_m targets T_u = {q-1-u, ..., q-1} (u = 0..r-1).
    Returns (True, split_count t = |I| - r) if yes, else (False, None).
    """
    ok_b, info_b = is_in_Bm(act_adj, target_m)
    if not ok_b or info_b is None:
        return False, None
    C, piece_masks = info_b
    r = target_m // 2
    q = (target_m + 1) // 2
    if r == 0:
        return True, 0

    # Targets T_u = {q-1-u, ..., q-1} for u = 0..r-1.
    # Notice: each piece has a LOWEST bit `min_c`. A piece with min_c = c can ONLY belong to
    # a target T_u with q - 1 - u <= c (i.e. u >= q - 1 - c)!
    # Even better: sort pieces descending by popcount (largest pieces first, MRV!) and match into rem[0..r-1]!
    targets = [sum(1 << c for c in range(q - 1 - u, q)) for u in range(r)]
    pieces = sorted(piece_masks, key=lambda b: (-b.bit_count(), b))
    rem = targets[:]

    # Memoize by (idx, tuple(sorted(rem)))? Note targets are distinct, keep canonical tuple(rem)
    memo = set()

    def bt(idx: int) -> bool:
        if idx == len(pieces):
            return all(x == 0 for x in rem)
        key = (idx, tuple(rem))
        if key in memo:
            return False
        p = pieces[idx]
        seen_rem_val = set()
        for u in range(r):
            rv = rem[u]
            if (rv & p) == p and rv not in seen_rem_val:
                seen_rem_val.add(rv)
                rem[u] = rv ^ p
                if bt(idx + 1):
                    return True
                rem[u] = rv
        memo.add(key)
        return False

    if bt(0):
        return True, len(pieces) - r
    return False, None


def run_exp10_Vm_Im_and_Bm_closure():
    print("\n" + "=" * 82)
    print("EXP 10: Unbounded I_m-Split Closure V_m(I_m) & Split-Clique Family B_m")
    print("=" * 82)

    # 10A: Maximally-shattered hairy clique K_m^{hair} for m = 5..11!
    print("\n--- 10A: Maximally-Shattered Hairy Clique K_m^{hair} Closure (m = 5..11) ---")
    for m in range(5, 12):
        G = build_hairy_clique_max(m)
        n_G = len(G)
        le3 = gen_le3_internal_trees(m)
        d2 = gen_depth2_trees(m) if m <= 10 else []
        all_t = [(f"T_{m}[{i}]", es) for i, (kk, es) in enumerate(ic.generate_all_trees(m))] if m <= 8 else []

        def test_host_against(tlist, cap=600):
            hit_V = 0
            hit_B = 0
            fails_V = []
            fails_B = []
            for nm, es in tlist:
                # Note: residual can have up to n_G active vertices!
                res = enumerate_tree_residuals(n_G, G, m, es, max_active_after=n_G, max_unique_residuals=cap)
                ok_v = False
                ok_b = False
                for R, _ in res:
                    ma, aa, _ = extract_active_graph(n_G, R)
                    if not ok_b:
                        ob, _ = is_in_Bm(aa, m - 2)
                        if ob:
                            ok_b = True
                            ov, _ = is_in_Vm_Im(aa, m - 2)
                            if ov:
                                ok_v = True
                                break
                    elif not ok_v:
                        ov, _ = is_in_Vm_Im(aa, m - 2)
                        if ov:
                            ok_v = True
                            break
                if ok_v:
                    hit_V += 1
                else:
                    fails_V.append(nm)
                if ok_b:
                    hit_B += 1
                else:
                    fails_B.append(nm)
            return hit_V, hit_B, fails_V, fails_B

        hv_l, hb_l, fv_l, fb_l = test_host_against(le3, cap=400 if m >= 10 else 800)
        line = f"  K_hair_{m:2d} (n={n_G:2d}): <=3-int ({len(le3):2d}) -> V(I):{hv_l:2d}, B:{hb_l:2d} failB={fb_l[:4]}"
        if d2:
            hv_d, hb_d, fv_d, fb_d = test_host_against(d2, cap=400 if m >= 10 else 800)
            line += f" | D2 ({len(d2):2d}) -> V(I):{hv_d:2d}, B:{hb_d:2d} failB={fb_d[:3]}"
        if all_t:
            hv_a, hb_a, fv_a, fb_a = test_host_against(all_t, cap=600)
            line += f" | ALL ({len(all_t):2d}) -> V(I):{hv_a:2d}, B:{hb_a:2d}"
        print(line, flush=True)

    # 10B: EXHAUSTIVE ALL hosts in V_m(I_m) for m = 5, 6, 7, 8, 9!
    print("\n--- 10B: EXHAUSTIVE Closure of ALL Hosts in V_m(I_m) (m = 5..9) ---")
    for m in [5, 6, 7, 8, 9]:
        hosts = enumerate_all_Vm_Im(m)
        le3 = gen_le3_internal_trees(m)
        d2 = gen_depth2_trees(m) if m <= 8 else []
        print(f"  m={m}: testing ALL {len(hosts)} distinct hosts in V_{m}(I_{m}) vs <=3-int ({len(le3)})"
              + (f" & Depth-2 ({len(d2)})" if d2 else ""), flush=True)

        for cls_name, tlist in ([("<=3-int", le3)] + ([("Depth-2", d2)] if d2 else [])):
            pass_V = 0
            pass_B = 0
            cex_V = []
            cex_B = []
            for h_lbl, G in hosts:
                n_G = len(G)
                all_ok_V = True
                all_ok_B = True
                bad_v_trees = []
                bad_b_trees = []
                for nm, es in tlist:
                    res = enumerate_tree_residuals(n_G, G, m, es, max_active_after=n_G, max_unique_residuals=400)
                    ov = False
                    ob = False
                    for R, _ in res:
                        ma, aa, _ = extract_active_graph(n_G, R)
                        if not ob:
                            b_ok, _ = is_in_Bm(aa, m - 2)
                            if b_ok:
                                ob = True
                                v_ok, _ = is_in_Vm_Im(aa, m - 2)
                                if v_ok:
                                    ov = True
                                    break
                        elif not ov:
                            v_ok, _ = is_in_Vm_Im(aa, m - 2)
                            if v_ok:
                                ov = True
                                break
                    if not ov:
                        all_ok_V = False
                        bad_v_trees.append(nm)
                    if not ob:
                        all_ok_B = False
                        bad_b_trees.append(nm)
                if all_ok_V:
                    pass_V += 1
                else:
                    cex_V.append((h_lbl, bad_v_trees[:3]))
                if all_ok_B:
                    pass_B += 1
                else:
                    cex_B.append((h_lbl, bad_b_trees[:3]))
            print(f"    {cls_name}: closed in V_{m-2}(I)={pass_V}/{len(hosts)}, closed in B_{m-2}={pass_B}/{len(hosts)}", flush=True)
            if cex_B:
                print(f"      B-failures sample: {cex_B[:4]}", flush=True)
            elif cex_V:
                print(f"      V(I)-only-failures sample (passed B!): {cex_V[:4]}", flush=True)

    # 10C: Adversarial + Random sample of V_m(I_m) for m = 10, 11!
    print("\n--- 10C: Adversarial + Random Multi-Split Hosts in V_m(I_m) (m = 10, 11) ---")
    for m in [10, 11]:
        hosts = random_Vm_Im_sample(m, count=15, seed=100 + m)
        le3 = gen_le3_internal_trees(m)
        pass_V = 0
        pass_B = 0
        cex_B = []
        cex_V = []
        for h_lbl, G in hosts:
            n_G = len(G)
            ok_v_all = True
            ok_b_all = True
            bv = []; bb = []
            for nm, es in le3:
                res = enumerate_tree_residuals(n_G, G, m, es, max_active_after=n_G, max_unique_residuals=300)
                ov = ob = False
                for R, _ in res:
                    ma, aa, _ = extract_active_graph(n_G, R)
                    if not ob:
                        if is_in_Bm(aa, m - 2)[0]:
                            ob = True
                            if is_in_Vm_Im(aa, m - 2)[0]:
                                ov = True
                                break
                    elif not ov:
                        if is_in_Vm_Im(aa, m - 2)[0]:
                            ov = True
                            break
                if not ov:
                    ok_v_all = False; bv.append(nm)
                if not ob:
                    ok_b_all = False; bb.append(nm)
            if ok_v_all:
                pass_V += 1
            else:
                cex_V.append((h_lbl, bv[:3]))
            if ok_b_all:
                pass_B += 1
            else:
                cex_B.append((h_lbl, bb[:3]))
        print(f"  m={m} ({len(hosts)} hosts vs {len(le3)} <=3-int): V(I)={pass_V}/{len(hosts)}, B={pass_B}/{len(hosts)}", flush=True)
        if cex_B:
            print(f"    B-failures: {cex_B[:5]}", flush=True)
        elif cex_V:
            print(f"    V(I)-only-failures: {cex_V[:5]}", flush=True)


def run_exp11_multistep_reachable_states():
    print("\n" + "=" * 82)
    print("EXP 11: Multi-Step Reachable State Trajectories H_k -> R_{k-2} -> ... -> H_2/H_3")
    print("        Tracking V_m(I_m) split-count t, B_m membership, and universal vertex")
    print("=" * 82)

    from fishburn_stress import (
        make_balanced_triple_star, make_triple_star, make_balanced_depth2,
        make_star, make_path, verify_Hn_packing
    )

    def build_seq(kind: str, k: int) -> List[Tuple[int, List[Edge], str]]:
        seq = []
        for m in range(k, 1, -2):
            if kind == "stacked_bal_TS":
                kk, es, nm = make_balanced_triple_star(m)
            elif kind == "stacked_S(p,1,p)":
                if m >= 8:
                    p = (m - 4) // 2; r = (m - 4) - p
                    kk, es, nm = make_triple_star(p, 1, r)
                elif m >= 5:
                    kk, es, nm = make_triple_star(1, 1, m - 5) if m >= 6 else make_triple_star(1, 0, 1)
                else:
                    kk, es, nm = make_path(m) if m == 4 else make_star(m)
            elif kind == "stacked_S(p,2,p)":
                if m >= 9:
                    p = (m - 5) // 2; r = (m - 5) - p
                    kk, es, nm = make_triple_star(p, 2, r)
                elif m >= 5:
                    kk, es, nm = make_balanced_triple_star(m)
                else:
                    kk, es, nm = make_path(m) if m == 4 else make_star(m)
            elif kind == "stacked_depth2":
                if m <= 4:
                    kk, es, nm = make_path(m) if m == 4 else make_star(m)
                elif m <= 6:
                    kk, es, nm = make_balanced_triple_star(m)
                else:
                    ways = min(max(3, (m - 1) // 3), 5)
                    while m < 1 + 2 * ways:
                        ways -= 1
                    kk, es, nm = make_balanced_depth2(m, ways)
            elif kind == "alt_TS_star":
                if ((k - m) // 2) % 2 == 1 and m >= 5:
                    kk, es, nm = make_star(m)
                else:
                    kk, es, nm = make_balanced_triple_star(m)
            elif kind == "alt_D2_star":
                if ((k - m) // 2) % 2 == 1 and m >= 5:
                    kk, es, nm = make_star(m)
                elif m <= 6:
                    kk, es, nm = make_balanced_triple_star(m)
                else:
                    ways = min(max(3, (m - 1) // 3), 5)
                    while m < 1 + 2 * ways:
                        ways -= 1
                    kk, es, nm = make_balanced_depth2(m, ways)
            elif kind == "alt_TS_path":
                if ((k - m) // 2) % 2 == 1:
                    kk, es, nm = make_path(m)
                else:
                    kk, es, nm = make_balanced_triple_star(m)
            elif kind == "alt_D2_path":
                if ((k - m) // 2) % 2 == 1:
                    kk, es, nm = make_path(m)
                elif m <= 6:
                    kk, es, nm = make_balanced_triple_star(m)
                else:
                    ways = min(max(3, (m - 1) // 3), 5)
                    while m < 1 + 2 * ways:
                        ways -= 1
                    kk, es, nm = make_balanced_depth2(m, ways)
            else:
                raise ValueError(kind)
            seq.append((kk, es, nm))
        return seq

    def run_greedy_invariant_trace(k: int, seq: List[Tuple[int, List[Edge], str]], require_Vm_Im: bool = True):
        """Step-by-step from H_k: at each step m -> m-2, pick the residual in V_{m-2}(I)
        (or B_{m-2}) minimizing split count t = |I| - floor((m-2)/2) (NO backtracking!).
        """
        cur_adj = build_Hn_adj(k)
        n_host = k
        embs: Dict[int, Dict[int, int]] = {}
        trees_dict = {m: es for m, es, _ in seq}
        trace_t = []
        trace_B_only = []
        for idx, (m, es, nm) in enumerate(seq):
            if m <= 3:
                # Final tree must match remaining edges exactly!
                ma, aa, verts = extract_active_graph(n_host, cur_adj)
                rem_edges = [(u, v) for u in range(ma) for v in range(u + 1, ma) if (aa[u] >> v) & 1]
                if ma != m or len(rem_edges) != m - 1 or not ic.verify_is_tree(m, rem_edges).ok:
                    return False, trace_t, f"final_fail_m={m}"
                iso = ic.find_tree_isomorphism(m, es, m, rem_edges)
                if iso is None:
                    return False, trace_t, f"final_iso_fail_m={m}"
                embs[m] = {u: verts[iso[u]] for u in range(m)}
                res_v = verify_Hn_packing(k, trees_dict, embs)
                assert res_v.ok, f"Verifier failed: {res_v.errors}"
                return True, trace_t, ("V(I)" if not trace_B_only else f"B_only@{trace_B_only}")

            res = enumerate_tree_residuals(n_host, cur_adj, m, es, max_active_after=n_host, max_unique_residuals=1200)
            best_v = None  # (t, nxt_adj, emb)
            best_b = None  # (t, nxt_adj, emb)
            for R, emb in res:
                ma, aa, _ = extract_active_graph(n_host, R)
                ob, info_b = is_in_Bm(aa, m - 2)
                if not ob:
                    continue
                t_val = ma - (m - 2)
                if best_b is None or t_val < best_b[0]:
                    best_b = (t_val, R, emb)
                if best_v is None or t_val < best_v[0]:
                    ov, tv = is_in_Vm_Im(aa, m - 2)
                    if ov:
                        best_v = (tv, R, emb)
                        if tv == 0:
                            break
            chosen = best_v if (require_Vm_Im or best_v is not None) else best_b
            if chosen is None and not require_Vm_Im:
                chosen = best_b
            if chosen is None:
                return False, trace_t, f"stuck_at_m={m}({nm})"
            if best_v is None:
                trace_B_only.append(m - 2)
            t_ch, nxt_adj, emb_ch = chosen
            embs[m] = emb_ch
            cur_adj = nxt_adj
            trace_t.append(t_ch)
        return True, trace_t, "OK"

    kinds = [
        "stacked_bal_TS", "stacked_S(p,1,p)", "stacked_S(p,2,p)",
        "stacked_depth2", "alt_TS_star", "alt_D2_star", "alt_TS_path", "alt_D2_path"
    ]
    for kind in kinds:
        row = []
        max_t_seen = 0
        for k in [9, 10, 11, 12, 13, 14, 15]:
            seq = build_seq(kind, k)
            ok, tr, note = run_greedy_invariant_trace(k, seq, require_Vm_Im=True)
            if not ok:
                # Retry allowing B_m!
                ok_b, tr_b, note_b = run_greedy_invariant_trace(k, seq, require_Vm_Im=False)
                row.append(f"k={k}:{'B:'+str(tr_b) if ok_b else 'FAIL('+note+')'}")
                if ok_b and tr_b:
                    max_t_seen = max(max_t_seen, max(tr_b))
            else:
                row.append(f"k={k}:t={tr}")
                if tr:
                    max_t_seen = max(max_t_seen, max(tr))
        print(f"  {kind:<17} (max_t={max_t_seen}): " + " | ".join(row), flush=True)


def run_exp12_exact_t_stratification_and_recheck():
    print("\n" + "=" * 82)
    print("EXP 12: Exact Split-Count t Stratification of V_m(I_m) Closure (<=3-int) + Recheck")
    print("=" * 82)

    # 12A: For m = 6, 7, 8, 9, stratify ALL hosts in V_m(I_m) by split count t = |I| - floor(m/2)
    # and check exact closure into V_{m-2}(I_{m-2}) (AND min t' needed!) with high cap (4000)!
    for m in [6, 7, 8, 9]:
        hosts = enumerate_all_Vm_Im(m)
        le3 = gen_le3_internal_trees(m)
        by_t: Dict[int, List[Tuple[str, List[int]]]] = defaultdict(list)
        r = m // 2
        q = (m + 1) // 2
        for lbl, G in hosts:
            t_val = len(G) - m
            by_t[t_val].append((lbl, G))
        print(f"\n--- m = {m}: V_{m}(I_{m}) vs ALL {len(le3)} <=3-int trees (stratified by t) ---", flush=True)
        for t_val in sorted(by_t.keys()):
            hlist = by_t[t_val]
            pass_cnt = 0
            max_next_t = 0
            fails = []
            for lbl, G in hlist:
                n_G = len(G)
                ok_all = True
                bad_ts = []
                host_max_nt = 0
                for nm, es in le3:
                    res = enumerate_tree_residuals(n_G, G, m, es, max_active_after=n_G, max_unique_residuals=4000)
                    best_nt = 99
                    for R, _ in res:
                        ma, aa, _ = extract_active_graph(n_G, R)
                        nt = ma - (m - 2)
                        if nt >= best_nt:
                            continue
                        ov, tv = is_in_Vm_Im(aa, m - 2)
                        if ov:
                            best_nt = tv
                            if best_nt == 0:
                                break
                    if best_nt == 99:
                        ok_all = False
                        bad_ts.append(nm)
                    else:
                        host_max_nt = max(host_max_nt, best_nt)
                if ok_all:
                    pass_cnt += 1
                    max_next_t = max(max_next_t, host_max_nt)
                else:
                    fails.append((lbl, bad_ts[:3]))
            print(f"  t={t_val}: {pass_cnt:2d}/{len(hlist):2d} closed in V_{m-2}(I) (max next t'={max_next_t})"
                  + (f"  fails={fails[:3]}" if fails else ""), flush=True)

    # 12B: Re-check triple-star multi-step trajectories in V_m(I_m) with high cap (cap=8000)
    # for stacked_bal_TS (k=14,15) and stacked_S(p,1,p) (k=15), AND check random triple-star sequences (k=9..15)!
    print("\n--- 12B: High-Cap Recheck of Triple-Star Trajectories in V_m(I_m) (k = 9..15) ---", flush=True)
    import random
    from fishburn_stress import (
        make_balanced_triple_star, make_triple_star, make_star, make_path, verify_Hn_packing
    )

    def trace_VI(k: int, seq: List[Tuple[int, List[Edge], str]], cap: int = 8000):
        cur_adj = build_Hn_adj(k)
        embs: Dict[int, Dict[int, int]] = {}
        trees_dict = {m: es for m, es, _ in seq}
        tr = []
        for m, es, nm in seq:
            if m <= 3:
                ma, aa, verts = extract_active_graph(k, cur_adj)
                rem_edges = [(u, v) for u in range(ma) for v in range(u + 1, ma) if (aa[u] >> v) & 1]
                iso = ic.find_tree_isomorphism(m, es, m, rem_edges) if ma == m and len(rem_edges) == m - 1 else None
                if iso is None:
                    return False, tr, f"final_fail_{m}"
                embs[m] = {u: verts[iso[u]] for u in range(m)}
                assert verify_Hn_packing(k, trees_dict, embs).ok
                return True, tr, "OK"
            res = enumerate_tree_residuals(k, cur_adj, m, es, max_active_after=k, max_unique_residuals=cap)
            best = None
            for R, emb in res:
                ma, aa, _ = extract_active_graph(k, R)
                nt = ma - (m - 2)
                if best is not None and nt >= best[0]:
                    continue
                ov, tv = is_in_Vm_Im(aa, m - 2)
                if ov:
                    best = (tv, R, emb)
                    if tv == 0:
                        break
            if best is None:
                return False, tr, f"stuck@{m}({nm}),res={len(res)}"
            tr.append(best[0])
            embs[m] = best[2]
            cur_adj = best[1]
        return True, tr, "OK"

    # Specific previously-capped triple-star cases
    for kind, ks in [("stacked_bal_TS", [14, 15]), ("stacked_S(p,1,p)", [15])]:
        for k in ks:
            seq = []
            for m in range(k, 1, -2):
                if kind == "stacked_bal_TS":
                    seq.append(make_balanced_triple_star(m))
                else:
                    if m >= 8:
                        p = (m - 4) // 2; r = (m - 4) - p
                        seq.append(make_triple_star(p, 1, r))
                    elif m >= 5:
                        seq.append(make_triple_star(1, 1, m - 5) if m >= 6 else make_triple_star(1, 0, 1))
                    else:
                        seq.append(make_path(m) if m == 4 else make_star(m))
            ok, tr, note = trace_VI(k, seq, cap=12000)
            print(f"  {kind:<17} k={k}: {'PASS' if ok else 'FAIL'} t={tr} ({note})", flush=True)

    # 30 random positive-excess-biased triple-star sequences at k = 11, 12, 13, 14!
    rng = random.Random(2026)
    for k in [11, 12, 13]:
        passed = 0
        max_t = 0
        fails = []
        for trial in range(25):
            seq = []
            for m in range(k, 1, -2):
                if m <= 4:
                    seq.append(make_path(m) if m == 4 else make_star(m))
                else:
                    all_le3 = gen_le3_internal_trees(m)
                    # Bias 75% toward positive-excess triple stars when available!
                    pos_ts = [(t[0], t[5]) for t in gen_triple_stars(m) if t[4] >= 1]
                    if pos_ts and rng.random() < 0.75:
                        nm, es = rng.choice(pos_ts)
                    else:
                        nm, es = rng.choice(all_le3)
                    seq.append((m, es, nm))
            ok, tr, note = trace_VI(k, seq, cap=4000)
            if ok:
                passed += 1
                if tr:
                    max_t = max(max_t, max(tr))
            else:
                fails.append((trial, [x[2] for x in seq], tr, note))
        print(f"  RandTS(75% e>=1) k={k}: {passed}/25 PASS in V_m(I_m) (max_t={max_t}), fails={len(fails)}", flush=True)
        for f in fails[:2]:
            print(f"    fail sample: seq={f[1]} t={f[2]} ({f[3]})", flush=True)


# ---------------------------------------------------------------------------
# 13. Experiment 13 & 14 (Coordinator #25):
#     - Exp 13: Exact closure of clean subfamilies of V_m(I_m) for ALL <=3-int trees:
#         (A) V_m^{1v}(I_m): at most 1 vertex of I_m split (into 2 pieces -> t <= 1)
#         (B) V_m^{1v*}(I_m): at most 1 vertex of I_m split (into arbitrary >=2 pieces)
#         (C) V_m^{no-top2}(I_m): t <= 2 splits, NEVER splitting BOTH top-2 vertices {r-2, r-1} of I_m!
#         (D) V_m^{deg2-piece}(I_m): each split splits a vertex into pieces with <= 1 piece of deg >= 2?
#       Tested exhaustively for m=5..9 and targeted/exhaustive for m=10..12!
#     - Exp 14: Multi-step trajectories of ALL Caterpillars & ALL Spiders in V_m^{(t)}(univ)
#       (and general swap-1 / V_m^{(t)}) for k = 9..16, hunting exact smallest multi-step obstruction!
# ---------------------------------------------------------------------------

def enumerate_Vm_1vertex_splits(m: int, max_pieces_for_split_v: int = 2) -> List[Tuple[str, List[int], int]]:
    """Generate ALL graphs in V_m(I_m) where AT MOST ONE vertex u in I_m = {0..r-1} is split
    (into between 2 and max_pieces_for_split_v non-empty pieces).
    Returns list of (label, adj, split_u_index) where split_u_index == -1 for H_m itself.
    """
    r = m // 2
    q = (m + 1) // 2
    # Base intact masks for u = 0..r-1: {q-1-u, ..., q-1}
    base_masks = [sum(1 << c for c in range(q - 1 - u, q)) for u in range(r)]

    def build_graph(piece_masks: List[int]) -> List[int]:
        n_tot = q + len(piece_masks)
        adj = [0] * n_tot
        for i in range(q):
            for j in range(i + 1, q):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        for idx, bm in enumerate(piece_masks):
            v = q + idx
            adj[v] = bm
            mm = bm
            while mm:
                lb = mm & -mm
                c_idx = lb.bit_length() - 1
                mm ^= lb
                adj[c_idx] |= 1 << v
        return adj

    seen: Set[Tuple[int, ...]] = set()
    res: List[Tuple[str, List[int], int]] = []

    # u = -1: H_m itself
    sig0 = tuple(sorted(base_masks))
    seen.add(sig0)
    res.append((f"H_{m}", build_graph(base_masks), -1))

    for u in range(1, r):  # u=0 has size 1, cannot be split
        elems = list(range(q - 1 - u, q))
        if max_pieces_for_split_v == 2:
            # All 2-partitions of elems: fix elems[0] in block A, choose non-empty subset for block B
            sz = len(elems)
            for mask in range(1, (1 << (sz - 1))):
                bA = 1 << elems[0]
                bB = 0
                for bit in range(sz - 1):
                    if (mask >> bit) & 1:
                        bB |= 1 << elems[bit + 1]
                    else:
                        bA |= 1 << elems[bit + 1]
                pm = base_masks[:u] + base_masks[u + 1:] + [bA, bB]
                sig = tuple(sorted(pm))
                if sig in seen:
                    continue
                seen.add(sig)
                dA, dB = min(bA.bit_count(), bB.bit_count()), max(bA.bit_count(), bB.bit_count())
                res.append((f"V1_{m}(u={u},degs=({dA},{dB}))", build_graph(pm), u))
        else:
            for part in set_partitions(elems):
                if len(part) < 2 or len(part) > max_pieces_for_split_v:
                    continue
                p_masks = [sum(1 << c for c in blk) for blk in part]
                pm = base_masks[:u] + base_masks[u + 1:] + p_masks
                sig = tuple(sorted(pm))
                if sig in seen:
                    continue
                seen.add(sig)
                ds = tuple(sorted(x.bit_count() for x in p_masks))
                res.append((f"V1*_{m}(u={u},degs={ds})", build_graph(pm), u))
    return res


def classify_Vm_Im_detail(act_adj: List[int], target_m: int) -> Tuple[bool, Optional[dict]]:
    """If act_adj is in V_{target_m}(I_{target_m}), return (True, info) where info has:
      - t: total split count |I| - r
      - num_split_u: MINIMUM number of vertices u in I_m that are split (0, 1, 2, ...)
      - split_us: tuple of split vertex indices u in 0..r-1 achieving min num_split_u
      - both_top2_split: bool (whether BOTH r-2 and r-1 are in split_us; False if r < 2)
      - is_1v_2piece: bool (t <= 1)
      - is_1v_any: bool (num_split_u <= 1)
      - is_no_top2_t2: bool (t <= 2 and not both_top2_split)
    """
    ok_b, info_b = is_in_Bm(act_adj, target_m)
    if not ok_b or info_b is None:
        return False, None
    _, piece_masks = info_b
    r = target_m // 2
    q = (target_m + 1) // 2
    t = len(piece_masks) - r
    if t == 0:
        # Must match targets exactly
        targets = sorted(sum(1 << c for c in range(q - 1 - u, q)) for u in range(r))
        if sorted(piece_masks) != targets:
            return False, None
        return True, {
            "t": 0, "num_split_u": 0, "split_us": (), "both_top2_split": False,
            "is_1v_2piece": True, "is_1v_any": True, "is_no_top2_t2": True,
        }

    targets = [sum(1 << c for c in range(q - 1 - u, q)) for u in range(r)]
    pieces = sorted(piece_masks, key=lambda b: (-b.bit_count(), b))
    rem = targets[:]
    cnt_used = [0] * r

    best_split_us: Optional[Tuple[int, ...]] = None
    best_score = (999, 999)  # (both_top2_split, num_split_u)
    memo = set()

    def bt(idx: int):
        nonlocal best_split_us, best_score
        if best_score == (0, 1):
            return
        if idx == len(pieces):
            if all(x == 0 for x in rem):
                sus = tuple(u for u in range(r) if cnt_used[u] >= 2)
                both_t2 = 1 if (r >= 2 and (r - 2) in sus and (r - 1) in sus) else 0
                sc = (both_t2, len(sus))
                if sc < best_score:
                    best_score = sc
                    best_split_us = sus
            return
        key = (idx, tuple(rem), tuple(1 if c >= 2 else c for c in cnt_used))
        if key in memo:
            return
        p = pieces[idx]
        seen_state = set()
        for u in range(r):
            rv = rem[u]
            if (rv & p) == p:
                st_u = (rv, 1 if cnt_used[u] >= 1 else 0)
                if st_u in seen_state:
                    continue
                seen_state.add(st_u)
                rem[u] = rv ^ p
                cnt_used[u] += 1
                bt(idx + 1)
                cnt_used[u] -= 1
                rem[u] = rv
                if best_score == (0, 1):
                    return
        memo.add(key)

    bt(0)
    if best_split_us is None:
        return False, None
    both_t2 = bool(best_score[0])
    nsu = best_score[1]
    return True, {
        "t": t,
        "num_split_u": nsu,
        "split_us": best_split_us,
        "both_top2_split": both_t2,
        "is_1v_2piece": (t <= 1),
        "is_1v_any": (nsu <= 1),
        "is_no_top2_t2": (t <= 2 and not both_t2),
    }


def is_in_Vm_1v_fast(act_adj: List[int], target_m: int) -> Tuple[bool, Optional[Tuple[int, int]]]:
    """Ultra-fast exact O(n) check for V_m^{1v}(I_m) (t <= 1: at most ONE vertex u of I_m split into 2 pieces).
    Returns (True, (t, split_u)) if yes, else (False, None).
    """
    ok_b, info_b = is_in_Bm(act_adj, target_m)
    if not ok_b or info_b is None:
        return False, None
    _, piece_masks = info_b
    r = target_m // 2
    q = (target_m + 1) // 2
    t = len(piece_masks) - r
    if t < 0 or t > 1:
        return False, None
    target_cnt = Counter(sum(1 << c for c in range(q - 1 - u, q)) for u in range(r))
    if t == 0:
        return (Counter(piece_masks) == target_cnt), (0, -1)
    # t == 1: exact multiset difference must leave 1 target mask missing and 2 piece masks whose disjoint union == it!
    p_cnt = Counter(piece_masks)
    missing = list((target_cnt - p_cnt).elements())
    extra = list((p_cnt - target_cnt).elements())
    if len(missing) != 1 or len(extra) != 2:
        return False, None
    a, b = extra
    if (a & b) == 0 and (a | b) == missing[0]:
        # Recover u from popcount(missing[0]) = u + 1
        return True, (1, missing[0].bit_count() - 1)
    return False, None


def run_exp13_subfamily_closure_triple_stars():
    print("\n" + "=" * 82)
    print("EXP 13: Clean Subfamily Closure of V_m(I_m) for ALL <=3-Internal Trees (m = 5..12)")
    print("  Testing: (A) V_m^{1v} (t<=1), (B) V_m^{1v*} (1 vertex split arbitrarily),")
    print("           (C) V_m^{no-top2} (t<=2, NOT splitting both top-2 of I_m)")
    print("=" * 82)

    # 13A: Test STRICT self-closure of V_m^{1v}(I_m) (t <= 1 -> t' <= 1) for m = 5..11!
    print("\n--- 13A: STRICT Self-Closure V_m^{1v}(I_m) (t<=1) -> V_{m-2}^{1v}(I_{m-2}) (t'<=1) ---")
    for m in range(5, 12):
        hosts = enumerate_Vm_1vertex_splits(m, max_pieces_for_split_v=2)
        le3 = gen_le3_internal_trees(m)
        # For m=11 (42 hosts x 21 trees), cap residuals carefully; for m<=10 exhaustive!
        cap = 5000 if m <= 9 else (3500 if m == 10 else 2500)
        strict_pass = 0
        any1v_pass = 0
        notop2_pass = 0
        anyVI_pass = 0
        strict_fails = []
        any1v_fails = []
        notop2_fails = []
        for lbl, G, su in hosts:
            n_G = len(G)
            ok_s = ok_1a = ok_nt2 = ok_vi = True
            fs_list = []; f1a_list = []; fnt2_list = []
            for nm, es in le3:
                res = enumerate_tree_residuals(n_G, G, m, es, max_active_after=n_G, max_unique_residuals=cap)
                b_s = b_1a = b_nt2 = b_vi = False
                for R, _ in res:
                    ma, aa, _ = extract_active_graph(n_G, R)
                    if not b_s:
                        o1, _ = is_in_Vm_1v_fast(aa, m - 2)
                        if o1:
                            b_s = b_1a = b_nt2 = b_vi = True
                            break
                    if not b_vi or not b_1a or not b_nt2:
                        od, info = classify_Vm_Im_detail(aa, m - 2)
                        if od and info is not None:
                            b_vi = True
                            if info["is_1v_any"]:
                                b_1a = True
                            if info["is_no_top2_t2"]:
                                b_nt2 = True
                if not b_s:
                    ok_s = False; fs_list.append(nm)
                if not b_1a:
                    ok_1a = False; f1a_list.append(nm)
                if not b_nt2:
                    ok_nt2 = False; fnt2_list.append(nm)
                if not b_vi:
                    ok_vi = False
            if ok_s: strict_pass += 1
            else: strict_fails.append((lbl, fs_list[:3]))
            if ok_1a: any1v_pass += 1
            else: any1v_fails.append((lbl, f1a_list[:3]))
            if ok_nt2: notop2_pass += 1
            else: notop2_fails.append((lbl, fnt2_list[:3]))
            if ok_vi: anyVI_pass += 1

        print(f"  m={m:2d} ({len(hosts):2d} t<=1 hosts x {len(le3):2d} <=3-int): "
              f"->V^{{1v}}(t<=1): {strict_pass:2d}/{len(hosts):2d} | "
              f"->V^{{1v*}}(1v any): {any1v_pass:2d}/{len(hosts):2d} | "
              f"->V^{{no-top2}}(t<=2): {notop2_pass:2d}/{len(hosts):2d} | "
              f"->V(I): {anyVI_pass:2d}/{len(hosts):2d}", flush=True)
        if strict_fails:
            print(f"       t<=1 fails ({len(strict_fails)}): {strict_fails[:4]}", flush=True)
        if any1v_fails:
            print(f"       1v*  fails ({len(any1v_fails)}): {any1v_fails[:4]}", flush=True)
        if notop2_fails:
            print(f"       no-top2 fails ({len(notop2_fails)}): {notop2_fails[:4]}", flush=True)

    # 13B: Test V_m^{no-top2}(I_m) (ALL hosts with t <= 2 that do NOT split both top-2 of I_m)
    # AND V_m^{1v*}(I_m) (1 vertex split into >=2 pieces) for SELF-CLOSURE at m = 6, 7, 8, 9!
    print("\n--- 13B: EXHAUSTIVE Self-Closure of V_m^{1v*} and V_m^{no-top2} (m = 6..9) ---")
    for m in [6, 7, 8, 9]:
        all_hosts = enumerate_all_Vm_Im(m)
        le3 = gen_le3_internal_trees(m)
        hosts_1va = []
        hosts_nt2 = []
        for lbl, G in all_hosts:
            od, info = classify_Vm_Im_detail(G, m)
            assert od and info is not None
            if info["is_1v_any"]:
                hosts_1va.append((lbl, G, info["split_us"], info["t"]))
            if info["is_no_top2_t2"]:
                hosts_nt2.append((lbl, G, info["split_us"], info["t"]))

        # Check self-closure of V_m^{1v*} -> V_{m-2}^{1v*}
        p_1va = 0; f_1va = []
        for lbl, G, sus, tv in hosts_1va:
            n_G = len(G)
            ok_all = True; bts = []
            for nm, es in le3:
                res = enumerate_tree_residuals(n_G, G, m, es, max_active_after=n_G, max_unique_residuals=4000)
                ok_one = False
                for R, _ in res:
                    ma, aa, _ = extract_active_graph(n_G, R)
                    od, info = classify_Vm_Im_detail(aa, m - 2)
                    if od and info is not None and info["is_1v_any"]:
                        ok_one = True; break
                if not ok_one:
                    ok_all = False; bts.append(nm)
            if ok_all: p_1va += 1
            else: f_1va.append((lbl, sus, bts[:3]))

        # Check self-closure of V_m^{no-top2} -> V_{m-2}^{no-top2}
        p_nt2 = 0; f_nt2 = []
        for lbl, G, sus, tv in hosts_nt2:
            n_G = len(G)
            ok_all = True; bts = []
            for nm, es in le3:
                res = enumerate_tree_residuals(n_G, G, m, es, max_active_after=n_G, max_unique_residuals=4000)
                ok_one = False
                for R, _ in res:
                    ma, aa, _ = extract_active_graph(n_G, R)
                    od, info = classify_Vm_Im_detail(aa, m - 2)
                    if od and info is not None and info["is_no_top2_t2"]:
                        ok_one = True; break
                if not ok_one:
                    ok_all = False; bts.append(nm)
            if ok_all: p_nt2 += 1
            else: f_nt2.append((lbl, sus, bts[:3]))

        print(f"  m={m}: V^{{1v*}} self-closed = {p_1va}/{len(hosts_1va)} (fails={f_1va[:3]}) | "
              f"V^{{no-top2}}(t<=2) self-closed = {p_nt2}/{len(hosts_nt2)} (fails={f_nt2[:3]})", flush=True)

    # 13C: Check m = 12 specifically on the canonical S(p,q,r)-reachable t=1 hosts in V_{12}^{1v}(I_{12})!
    print("\n--- 13C: m = 12 Reachable V_{12}^{1v}(I_{12}) Hosts (from H_{14} \\ S(p,q,r)) vs ALL 25 <=3-int ---")
    H14 = build_Hn_adj(14)
    reachable_12 = {}
    for nm, p, q, r, ex, es in gen_triple_stars(14):
        if ex == 0:
            continue
        u, m1, v = 13, p, q + r + 2
        L_u = list(range(0, p))
        L_m = list(range(v + 1, v + 1 + q))
        used = {u, m1, v} | set(L_u) | set(L_m)
        L_v = [w for w in range(p + 1, 13) if w not in used]
        emb = [u, m1, v] + L_u + L_m + L_v
        R = H14[:]
        for a_t, b_t in es:
            R[emb[a_t]] ^= 1 << emb[b_t]
            R[emb[b_t]] ^= 1 << emb[a_t]
        ma, aa, _ = extract_active_graph(14, R)
        reachable_12[nm] = (ma, aa)
    le3_12 = gen_le3_internal_trees(12)
    for src_nm, (n_G, G) in reachable_12.items():
        cnt_1v = cnt_1va = cnt_nt2 = cnt_vi = 0
        f_1v = []; f_vi = []
        for nm, es in le3_12:
            res = enumerate_tree_residuals(n_G, G, 12, es, max_active_after=n_G, max_unique_residuals=2500)
            b_s = b_1a = b_nt2 = b_vi = False
            for R, _ in res:
                ma, aa, _ = extract_active_graph(n_G, R)
                if not b_s and is_in_Vm_1v_fast(aa, 10)[0]:
                    b_s = b_1a = b_nt2 = b_vi = True
                    break
                if not b_vi or not b_1a or not b_nt2:
                    od, info = classify_Vm_Im_detail(aa, 10)
                    if od and info is not None:
                        b_vi = True
                        if info["is_1v_any"]: b_1a = True
                        if info["is_no_top2_t2"]: b_nt2 = True
            if b_s: cnt_1v += 1
            else: f_1v.append(nm)
            if b_1a: cnt_1va += 1
            if b_nt2: cnt_nt2 += 1
            if b_vi: cnt_vi += 1
            else: f_vi.append(nm)
        print(f"  H_14\\{src_nm:<9} -> V_10^{{1v}}:{cnt_1v:2d}/{len(le3_12)}, V_10^{{1v*}}:{cnt_1va:2d}/{len(le3_12)}, "
              f"V_10^{{no-top2}}:{cnt_nt2:2d}/{len(le3_12)}, V_10(I):{cnt_vi:2d}/{len(le3_12)} "
              f"fail_1v={f_1v[:4]} fail_VI={f_vi[:3]}", flush=True)


def run_exp14_caterpillar_spider_trajectories():
    print("\n" + "=" * 82)
    print("EXP 14: Multi-Step Trajectories of Caterpillars & Spiders in V_m^(t)(univ) (k = 9..16)")
    print("=" * 82)

    from fishburn_stress import (
        make_caterpillar, make_spider, make_balanced_3spider, make_star, make_path,
        make_comb, verify_Hn_packing
    )

    def make_4spider(m: int) -> Tuple[int, List[Edge], str]:
        if m <= 5:
            return make_star(m) if m <= 3 else (make_path(4) if m == 4 else make_star(5))
        rem = m - 1
        base, ex = divmod(rem, 4)
        legs = [base + (1 if i < ex else 0) for i in range(4)]
        return make_spider(legs)

    def make_zero_mid_cat(m: int) -> Tuple[int, List[Edge], str]:
        """Caterpillar with zero-leaf interior spine vertices: [a, 0, b, 0, c] for m>=9."""
        if m <= 4:
            return make_path(m) if m == 4 else make_star(m)
        if m <= 6:
            return make_caterpillar([m - 4, 0, 1])
        if m <= 8:
            return make_caterpillar([(m - 4) // 2, 0, 0, m - 4 - (m - 4) // 2])
        # m >= 9: 5-vertex spine with 2 zero-leaf interior vertices!
        rem = m - 5
        a = rem // 3; b = (rem - a) // 2; c = rem - a - b
        return make_caterpillar([c, 0, b, 0, a])

    def make_hard_cat_k10(m: int) -> Tuple[int, List[Edge], str]:
        """Generalizes the k=10 2-step failure (3, 0, 1, 0, 1): (m-7, 0, 1, 0, 1)."""
        if m <= 4:
            return make_path(m) if m == 4 else make_star(m)
        if m == 5:
            return make_caterpillar([1, 0, 1])
        if m == 6:
            return make_caterpillar([2, 0, 1])
        if m == 7:
            return make_caterpillar([2, 0, 2])
        if m == 8:
            return make_caterpillar([2, 0, 0, 2])
        return make_caterpillar([m - 7, 0, 1, 0, 1])

    def build_seq(kind: str, k: int) -> List[Tuple[int, List[Edge], str]]:
        seq = []
        for m in range(k, 1, -2):
            step = (k - m) // 2
            if kind == "stacked_zero_mid_cat":
                seq.append(make_zero_mid_cat(m))
            elif kind == "alt_zero_mid_cat_star":
                seq.append(make_star(m) if step % 2 == 1 and m >= 5 else make_zero_mid_cat(m))
            elif kind == "alt_zero_mid_cat_path":
                seq.append(make_path(m) if step % 2 == 1 else make_zero_mid_cat(m))
            elif kind == "stacked_hard_cat":
                seq.append(make_hard_cat_k10(m))
            elif kind == "hard_cat_plus_stars":
                seq.append(make_hard_cat_k10(m) if m == k else make_star(m))
            elif kind == "stacked_combs":
                seq.append(make_comb(m) if m >= 4 else make_star(m))
            elif kind == "stacked_3spiders":
                seq.append(make_balanced_3spider(m))
            elif kind == "3spider_plus_stars":
                seq.append(make_balanced_3spider(m) if m == k else make_star(m))
            elif kind == "alt_3spider_path":
                seq.append(make_path(m) if step % 2 == 1 else make_balanced_3spider(m))
            elif kind == "stacked_4spiders":
                seq.append(make_4spider(m))
            elif kind == "4spider_plus_stars":
                seq.append(make_4spider(m) if m == k else make_star(m))
            elif kind == "alt_4spider_path":
                seq.append(make_path(m) if step % 2 == 1 else make_4spider(m))
            else:
                raise ValueError(kind)
        return seq

    def trace_Vgen(k: int, seq: List[Tuple[int, List[Edge], str]], max_t: int = 2, cap: int = 3500):
        """Greedy zero-backtracking trace staying inside V_m^{(<=max_t)}(univ) at every step."""
        cur = build_Hn_adj(k)
        embs: Dict[int, Dict[int, int]] = {}
        trees_dict = {m: es for m, es, _ in seq}
        tr = []
        for m, es, nm in seq:
            if m <= 3:
                ma, aa, verts = extract_active_graph(k, cur)
                re = [(u, v) for u in range(ma) for v in range(u + 1, ma) if (aa[u] >> v) & 1]
                iso = ic.find_tree_isomorphism(m, es, m, re) if ma == m and len(re) == m - 1 else None
                if iso is None:
                    return False, tr, f"final_fail_{m}"
                embs[m] = {u: verts[iso[u]] for u in range(m)}
                assert verify_Hn_packing(k, trees_dict, embs).ok
                return True, tr, "OK"

            res = enumerate_tree_residuals(
                k, cur, m, es, max_active_after=min(k, m - 2 + max_t),
                max_unique_residuals=cap, time_limit=2.0
            )
            best = None
            for R, emb in res:
                ma, aa, _ = extract_active_graph(k, R)
                t = ma - (m - 2)
                if t < 0 or t > max_t or (best is not None and t >= best[0]):
                    continue
                if max(a.bit_count() for a in aa) < m - 3:
                    continue
                if is_vertex_split_of_Hm(aa, m - 2)[0]:
                    best = (t, R, emb)
                    if t == 0:
                        break
            if best is None:
                return False, tr, f"stuck@{m}({nm}),res={len(res)}"
            tr.append(best[0])
            embs[m] = best[2]
            cur = best[1]
        return True, tr, "OK"

    kinds = [
        "stacked_zero_mid_cat", "alt_zero_mid_cat_star", "alt_zero_mid_cat_path",
        "stacked_hard_cat", "hard_cat_plus_stars", "stacked_combs",
        "stacked_3spiders", "3spider_plus_stars", "alt_3spider_path",
        "stacked_4spiders", "4spider_plus_stars", "alt_4spider_path",
    ]
    for kind in kinds:
        row = []
        max_t_seen = 0
        for k in [9, 10, 11, 12, 13, 14, 15, 16]:
            seq = build_seq(kind, k)
            # For spiders/caterpillars at k>=14, cap slightly tighter so runtime stays fast
            cap = 4000 if k <= 12 else (2500 if k <= 14 else 1800)
            ok, tr, note = trace_Vgen(k, seq, max_t=2, cap=cap)
            if ok:
                row.append(f"k={k}:{tr}")
                if tr:
                    max_t_seen = max(max_t_seen, max(tr))
            else:
                row.append(f"k={k}:FAIL({note})")
        print(f"  {kind:<22} (max_t={max_t_seen}): " + " | ".join(row), flush=True)

    # 14B: Exhaustive obstruction anatomy on Spider(3,3,3) (k=10), Spider(4,3,3) (k=11), Spider(4,4,3) (k=12),
    #      Spider(4,4,4) (k=13), and Spider(3,3,3,3) (k=13) in H_k!
    print("\n--- 14B: Exact 1-Step V_{k-2}^(<=2)(univ) Obstruction Hunt on Balanced 3- & 4-Spiders (k=10..14) ---")
    for label, (k_sp, es_sp, _) in [
        ("Spider(3,3,3)", make_spider([3, 3, 3])),
        ("Spider(4,3,3)", make_spider([4, 3, 3])),
        ("Spider(4,4,3)", make_spider([4, 4, 3])),
        ("Spider(4,4,4)", make_spider([4, 4, 4])),
        ("Spider(5,4,4)", make_spider([5, 4, 4])),
        ("Spider(3,3,3,3)", make_spider([3, 3, 3, 3])),
        ("Spider(4,3,3,3)", make_spider([4, 3, 3, 3])),
        ("Cat(3,0,1,0,1)", make_caterpillar([3, 0, 1, 0, 1])),
        ("Cat(5,0,1,0,1)", make_caterpillar([5, 0, 1, 0, 1])),
        ("Cat(7,0,1,0,1)", make_caterpillar([7, 0, 1, 0, 1])),
    ]:
        H = build_Hn_adj(k_sp)
        m = k_sp - 2
        res = enumerate_tree_residuals(k_sp, H, k_sp, es_sp, max_active_after=k_sp, max_unique_residuals=4000, time_limit=2.5)
        v0 = v1 = v2 = b_cnt = 0
        for R, _ in res:
            ma, aa, _ = extract_active_graph(k_sp, R)
            t = ma - m
            if t < 0 or t > 2:
                continue
            if is_in_Bm(aa, m)[0]:
                b_cnt += 1
            if max(a.bit_count() for a in aa) < m - 1:
                continue
            if t == 0 and deg_L1_from_Hm(aa, m) == 0:
                v0 += 1
            elif t == 1 and is_vertex_split_of_Hm(aa, m)[0]:
                v1 += 1
            elif t == 2 and is_vertex_split_of_Hm(aa, m)[0]:
                v2 += 1
        print(f"  {label:<16} (k={k_sp:2d}, res={len(res):4d}): H_{m}={v0}, V^(1)={v1}, V^(2)={v2}, in_B_{m}={b_cnt}", flush=True)


if __name__ == "__main__":
    t0 = time.perf_counter()
    if "--exp4" in sys.argv:
        run_exp4_vsplit_and_swap1()
    elif "--exp5" in sys.argv:
        run_exp5_edge_detached_closure()
    elif "--exp6" in sys.argv:
        run_exp6_strict_upper_detached()
    elif "--exp7" in sys.argv:
        run_exp7_star_detached_1param_closure()
    elif "--exp8" in sys.argv:
        run_exp8_d2_closure_and_spider333()
    elif "--exp9" in sys.argv:
        run_exp9_general_triple_star_vsplit_theorem()
    elif "--exp10" in sys.argv:
        run_exp10_Vm_Im_and_Bm_closure()
    elif "--exp11" in sys.argv:
        run_exp11_multistep_reachable_states()
    elif "--exp12" in sys.argv:
        run_exp12_exact_t_stratification_and_recheck()
    elif "--exp13" in sys.argv:
        run_exp13_subfamily_closure_triple_stars()
    elif "--exp14" in sys.argv:
        run_exp14_caterpillar_spider_trajectories()
    else:
        run_exp1_closest_residuals()
        run_exp2_1split_closure()
        run_exp3_arbitrary_subset_and_universal()
        run_exp4_vsplit_and_swap1()
        run_exp5_edge_detached_closure()
        run_exp6_strict_upper_detached()
        run_exp7_star_detached_1param_closure()
        run_exp8_d2_closure_and_spider333()
        run_exp9_general_triple_star_vsplit_theorem()
        run_exp10_Vm_Im_and_Bm_closure()
        run_exp11_multistep_reachable_states()
        run_exp12_exact_t_stratification_and_recheck()
        run_exp13_subfamily_closure_triple_stars()
        run_exp14_caterpillar_spider_trajectories()
    print(f"\nTotal elapsed: {time.perf_counter() - t0:.2f}s")
