r"""Phase-4 Counterexample Hunt in Fishburn's H_n (n = 10..26) & Full K_n (n = 19..24).

Targets (from Coordinator #53):
  - Target A:
      1. Resolve Phase-1 timeout `BalCubic_20 + Star_18 + ... + Star_2` in H_20 (SAT vs UNSAT).
      2. Stress-test worst-case Fishburn H_n obstruction recipes for n = 16..26:
         - Hard T_n + ALL Stars (Star_{n-2}, ..., Star_2/3) — exact top-down & bottom-up analysis!
         - Spider(L,L,L), Spider(L,L,L,L), Spider(L,L,L,L,L) + Stars / Stacked Spiders
         - BalCubic_n, CatCubic_n, Cat(n-7,0,1,0,1), Cat(2,2,2t+1,2,2), B(m,2) (0-root-leaf depth-2),
           balanced binary/ternary trees + Stars / Stacked / Mixed!
         - Mixed worst-case same-parity sequences (spiders + B(m,2) + S(p,0,p) + BalCubic + stars/paths).
      3. Special mathematical insight for `T_n + ALL STARS S_{n-2}, S_{n-4}, ..., S_{2/3}` in H_n:
         Packing `T_n + S_{n-2} + ... + S_{2/3}` into H_n is EQUIVALENT to:
           - Finding a spanning tree T_n in H_n such that H_n \ T_n admits a PEELING ORDER of stars
             S_{n-2}, S_{n-4}, ..., S_{2/3} (an exact star-arboricity / threshold-peeling problem!).
         Notice: we can ALSO work BACKWARDS or with EXACT star-peeling pruning!
         Even simpler: in H_n \ T_n, there MUST exist a vertex of degree >= n-3 (for S_{n-2}),
         then after removing S_{n-2} a vertex of degree >= n-5 (for S_{n-4}), ..., i.e.:
         if star centers are c_{n-2}, c_{n-4}, ..., c_{2/3}, then the induced subgraph of H_n \ T_n
         on the REMAINING vertices after removing stars in order is controlled by a single permutation
         (and EVEN FASTER: placing S_{n-2}, ..., S_{2/3} FIRST into H_n leaves a spanning graph
         G_rem with EXACTLY n-1 edges, which must be isomorphic to T_n — wait: we can check BOTH
         top-down T_n-first AND exact star-peeling lookahead!).
  - Target B:
      - Stress-test FULL K_n (n = 19..24) on brutal mixtures of linear-degree hubs (S(p,0,p),
        S(m,m,m), B(m,2), stars) + low-leaf rigid trees (P_k, Spider(5,5,5), BalBinary, BalCubic).
      - Uses direct K_n decomposition (Fishburn parity split + cross-parity repair + direct K_n solver).
  - EVERY SAT packing is verified from scratch via `verify/independent_checker.py`.
"""

from __future__ import annotations

import os
import random
import sys
import time
from collections import Counter
from typing import Dict, List, Optional, Sequence, Tuple

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT_DIR)
from verify import independent_checker as ic

Edge = Tuple[int, int]


# ---------------------------------------------------------------------------
# 1. Tree Constructors (Hard Obstruction Recipes)
# ---------------------------------------------------------------------------

def make_star(k: int) -> Tuple[int, List[Edge], str]:
    return k, [(0, i) for i in range(1, k)], f"Star_{k}"


def make_path(k: int) -> Tuple[int, List[Edge], str]:
    return k, [(i, i + 1) for i in range(k - 1)], f"P_{k}"


def make_triple_star(p: int, q: int, r: int) -> Tuple[int, List[Edge], str]:
    k = p + q + r + 3
    edges: List[Edge] = [(0, 1), (1, 2)]
    nxt = 3
    for _ in range(p):
        edges.append((0, nxt)); nxt += 1
    for _ in range(q):
        edges.append((1, nxt)); nxt += 1
    for _ in range(r):
        edges.append((2, nxt)); nxt += 1
    return k, edges, f"S({p},{q},{r})"


def make_balanced_triple_star(k: int) -> Tuple[int, List[Edge], str]:
    if k <= 3:
        return make_star(k)
    if k == 4:
        return make_path(4)
    p = (k - 3) // 2
    r = (k - 3) - p
    return make_triple_star(r, 0, p)


def make_equal_triple_star(k: int) -> Tuple[int, List[Edge], str]:
    """S(m, m, m)-like triple star with p, q, r as equal as possible."""
    if k <= 4:
        return make_balanced_triple_star(k)
    rem = k - 3
    q = rem // 3
    p = (rem - q) // 2
    r = rem - q - p
    return make_triple_star(r, q, p)


def make_spider(legs: Sequence[int]) -> Tuple[int, List[Edge], str]:
    k = 1 + sum(legs)
    edges: List[Edge] = []
    nxt = 1
    for L in legs:
        prev = 0
        for _ in range(L):
            edges.append((prev, nxt))
            prev = nxt
            nxt += 1
    return k, edges, f"Spider({','.join(map(str, legs))})"


def make_balanced_kspider(k: int, num_legs: int) -> Tuple[int, List[Edge], str]:
    if k <= num_legs + 1:
        return make_star(k)
    rem = k - 1
    base, extra = divmod(rem, num_legs)
    legs = [base + (1 if i < extra else 0) for i in range(num_legs)]
    return make_spider(legs)


def make_balanced_depth2(k: int, m: int) -> Tuple[int, List[Edge], str]:
    """B(m, ...) depth-2 tree with root degree m (0 direct root leaves), remaining leaves balanced."""
    while m >= 2 and k < 1 + 2 * m:
        m -= 1
    if m < 2:
        return make_star(k)
    rem = k - 1 - m
    base, extra = divmod(rem, m)
    edges: List[Edge] = []
    nxt = m + 1
    counts = []
    for h in range(1, m + 1):
        edges.append((0, h))
        c = base + (1 if h - 1 < extra else 0)
        counts.append(c)
        for _ in range(c):
            edges.append((h, nxt))
            nxt += 1
    return k, edges, f"D2_{k}({','.join(map(str, counts))})"


def make_caterpillar(leaves_per_spine: Sequence[int]) -> Tuple[int, List[Edge], str]:
    s = len(leaves_per_spine)
    edges: List[Edge] = [(i, i + 1) for i in range(s - 1)]
    nxt = s
    for i, c in enumerate(leaves_per_spine):
        for _ in range(c):
            edges.append((i, nxt))
            nxt += 1
    return nxt, edges, f"Cat({','.join(map(str, leaves_per_spine))})"


def make_cubic_tree(k: int, balanced: bool = True) -> Tuple[int, List[Edge], str]:
    """Tree on even k >= 4 where EVERY internal vertex has degree 3 (ZERO deg-2 vertices)."""
    assert k >= 4 and k % 2 == 0
    num_internal = (k - 2) // 2
    edges: List[Edge] = []
    if balanced:
        for i in range(1, num_internal):
            edges.append(((i - 1) // 2, i))
    else:
        for i in range(num_internal - 1):
            edges.append((i, i + 1))
    deg = [0] * num_internal
    for u, v in edges:
        deg[u] += 1; deg[v] += 1
    nxt = num_internal
    for i in range(num_internal):
        while deg[i] < 3:
            edges.append((i, nxt))
            deg[i] += 1
            nxt += 1
    assert nxt == k
    return k, edges, f"{'BalCubic' if balanced else 'CatCubic'}_{k}"


def make_balanced_kary(k: int, arity: int) -> Tuple[int, List[Edge], str]:
    """Complete-prefix rooted arity-ary tree on k vertices."""
    edges: List[Edge] = []
    for v in range(1, k):
        edges.append(((v - 1) // arity, v))
    return k, edges, f"Bal{arity}ary_{k}"


def make_zero_deg2_tree(k: int) -> Tuple[int, List[Edge], str]:
    """Tree with ZERO degree-2 vertices for any k >= 4 (cubic for even k, one deg-4 + rest deg-3 for odd k)."""
    if k <= 3:
        return make_star(k)
    if k % 2 == 0:
        return make_cubic_tree(k, balanced=True)
    # Odd k >= 5: take BalCubic_{k-1} and add 1 leaf to root 0 (making root deg 4, all other internal deg 3)
    _, es, _ = make_cubic_tree(k - 1, balanced=True)
    es.append((0, k - 1))
    return k, es, f"BalZeroDeg2_{k}"


# ---------------------------------------------------------------------------
# 2. Fast Bitmask Graph & Exact Star-Peeling Lookahead Engine
# ---------------------------------------------------------------------------

def build_Hn_masks(n: int) -> List[int]:
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if i + j >= n - 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def build_Kn_masks(n: int) -> List[int]:
    full = (1 << n) - 1
    return [full ^ (1 << i) for i in range(n)]


def can_peel_stars_from_graph(
    n: int,
    adj: List[int],
    star_orders: Sequence[int],
    *,
    max_nodes: int = 2000,
) -> Optional[Dict[int, Dict[int, int]]]:
    """Fast exact/bounded backtracking solver to decompose `adj` into stars of orders `star_orders`
    (sorted descending, e.g. [n-2, n-4, ..., 2 or 3]).

    CRITICAL SPEEDUP FOR `T_n + ALL STARS`:
    When peeling S_m from a graph G with sum(deg)/2 == |E(H_m)|:
      - Any star center h needs deg_G(h) >= m - 1.
      - After peeling S_m, the remaining graph MUST still have a vertex of deg >= m - 3,
        and in general at step j, vertex-incidence capacity must hold, AND the sorted degree
        sequence must be able to absorb the remaining stars!
      - Even better: when deg_G(h) == m - 1 (exact match!), the ENTIRE neighborhood of h is forced!
      - When deg_G(h) > m - 1, we prefer leaving high-degree neighbors untouched (picking lowest-deg
        neighbors as leaves of S_m so high-deg vertices survive for future stars!).
    """
    orders = list(star_orders)
    sol: Dict[int, Dict[int, int]] = {}
    nodes = 0

    def rec(idx: int, cur_adj: List[int]) -> bool:
        nonlocal nodes
        if idx == len(orders):
            return all(a == 0 for a in cur_adj)
        nodes += 1
        if nodes > max_nodes:
            return False

        m = orders[idx]
        need = m - 1
        degs = [a.bit_count() for a in cur_adj]

        # Base case: last star
        if idx == len(orders) - 1:
            # Must be a single star S_m (edges == need, one vertex of deg == need, need vertices of deg == 1)
            nz = [v for v in range(n) if degs[v] > 0]
            if len(nz) != m:
                return False
            hubs = [v for v in nz if degs[v] == need]
            if not hubs:
                return False
            h = hubs[0]
            leaves = [v for v in nz if v != h]
            if len(leaves) == need and all(degs[v] == 1 and ((cur_adj[h] >> v) & 1) for v in leaves):
                emb = {0: h}
                for i_l, lv in enumerate(leaves, start=1):
                    emb[i_l] = lv
                sol[m] = emb
                return True
            return False

        # Sound degree check for remaining stars:
        # At least (len(orders) - idx) vertices must have deg >= 1, and max deg >= need.
        cands = [v for v in range(n) if degs[v] >= need]
        if not cands:
            return False

        # Sound check: after peeling S_m, we need some vertex of deg >= m - 3
        next_need = orders[idx + 1] - 1
        # Order candidates: exact-degree match (degs[v] == need) FIRST, then smallest excess!
        cands.sort(key=lambda v: (degs[v] - need, -v))

        for h in cands:
            nbrs = []
            mm = cur_adj[h]
            while mm:
                lb = mm & -mm
                nbrs.append(lb.bit_length() - 1)
                mm ^= lb
            excess = len(nbrs) - need
            if excess == 0:
                chosen_list = [nbrs]
            else:
                # Try picking lowest-degree neighbors (keeping highest-deg vertices alive for future stars!)
                nbrs.sort(key=lambda v: (degs[v], v))
                chosen_list = [nbrs[:need]]
                # Also try skipping the second-lowest if excess == 1 (all C(len, excess) if small!)
                if excess == 1 and len(nbrs) <= 18:
                    for skip_i in range(len(nbrs) - 2, -1, -1):
                        chosen_list.append(nbrs[:skip_i] + nbrs[skip_i + 1:])
                elif excess == 2 and len(nbrs) <= 12:
                    # Try skipping top-2, (top-1, top-3), (top-2, top-3), etc.
                    for a in range(len(nbrs) - 1, max(-1, len(nbrs) - 5), -1):
                        for b in range(a - 1, max(-1, len(nbrs) - 6), -1):
                            if (a, b) == (len(nbrs) - 1, len(nbrs) - 2):
                                continue
                            chosen_list.append([nbrs[i] for i in range(len(nbrs)) if i != a and i != b])

            for chosen in chosen_list:
                nxt = cur_adj[:]
                cmask = 0
                for w in chosen:
                    cmask |= 1 << w
                    nxt[w] ^= 1 << h
                nxt[h] ^= cmask
                # Quick check: max deg >= next_need
                if max(a.bit_count() for a in nxt) < next_need:
                    continue
                if rec(idx + 1, nxt):
                    emb = {0: h}
                    for i_l, lv in enumerate(chosen, start=1):
                        emb[i_l] = lv
                    sol[m] = emb
                    return True
                if nodes > max_nodes:
                    return False
        return False

    if rec(0, adj):
        return sol
    return None


def solve_tree_plus_all_stars_Hn(
    n: int,
    tree_edges: Sequence[Edge],
    *,
    time_limit: float = 15.0,
    seed: int = 42,
) -> Tuple[str, Optional[Dict[int, Dict[int, int]]], dict]:
    r"""Specialized ultra-fast solver for the hardest Fishburn family:
        H_n = T_n (+) S_{n-2} (+) S_{n-4} (+) ... (+) S_{2 or 3}.

    KEY IDEA (Reverse / Star-First + Tree-First Hybrid!):
    1. **Star-Center-Preserving Tree Embedding:**
       To leave `S_{n-2} (+) S_{n-4} (+) ...` inside `H_n \ T_n`, the residual degrees of `H_n \ T_n`
       should remain as CLOSE to `(0, 0, 1, 2, ..., n-3)` (or a 1-detached threshold graph!) as possible!
       Wait: for `T_n` with `L` leaves and `I = n - L` internal vertices:
         - Every vertex `v` used as a LEAF of `T_n` drops its degree in `H_n` by **1** (preserving high degrees!).
         - Every vertex `v` used as an INTERNAL vertex of `T_n` drops its degree by `d_{T_n}(v) >= 2`.
         - CRITICAL OBSERVATION FOR `BalCubic_20 + Stars` (where EVERY internal vertex has deg 3,
           so `I = 9` internal vertices each drop by 3, and `L = 11` leaves each drop by 1):
           To preserve a vertex of residual degree `n - 3 = 17` (for `S_{18}`) AND `15` (for `S_{16}`)
           AND `13` (for `S_{14}`), we MUST place **LEAVES** of `T_n` on the TOP vertices `n-2, n-3, ...`
           (NOT high-degree internal vertices on `n-2, n-3, ...`!)!
           Wait: `vertex 0` (deg 1 in `H_n`) forces `n-1` to be a support vertex (deg >= 2 in `T_n`),
           so `n-1` drops by `>= 2` (to `<= n-3`), leaving `n-2` (deg `n-2` in `H_n`) as the UNIQUE
           vertex that drops by only `1` (if it's a LEAF of `T_n`!) -> residual degree `n - 3`!!
           AND `n-3` (deg `n-3`) if a LEAF drops to `n-4`, while `n-1` (deg `n-1` - `d_T(n-1)`) can ALSO be `n-3`
           if `d_T(n-1) == 2`, OR `n-4` if `d_T(n-1) == 3`!!
           THAT'S WHY our Phase-1 solver timed out on `BalCubic_20 + Stars`!!
           In `BalCubic_20`, every internal vertex has deg 3, so `n-1` drops to `19 - 3 = 16 < 17`!
           Therefore, `n-2` (deg 18) MUST BE A LEAF of `BalCubic_20` (so `deg_res(18) = 17`, the UNIQUE
           possible center for `Star_18`!) AND `n-1` MUST be a support vertex (taking `0` as leaf),
           AND ALL OTHER internal vertices MUST be placed on LOW/MID vertices so that `18, 17, 16, 15, ...`
           STAY AS LEAVES and survive to become the centers of `Star_18, Star_16, Star_14, ...`!!

    OH! WHAT AN INSIGHT!! Let's encode BOTH:
      (a) **Low-Internal / High-Leaf Embedding Search** (placing internal vertices on lowest feasible vertices
          of `H_n` while keeping the top vertices `{n-2, n-3, ...}` as LEAVES of `T_n`, and `n-1` as a
          min-degree support vertex taking vertex `0`), followed immediately by `can_peel_stars_from_graph`!
      (b) **Star-First Backtracking** (peeling `S_{n-2}, S_{n-4}, ...` from `H_n`? No, tree-first with
          low-internal placement + star-peeling check is blazingly fast — tests thousands of valid
          star-friendly embeddings of `T_n` per second!).
    """
    t0 = time.perf_counter()
    H = build_Hn_masks(n)
    h_degs = [a.bit_count() for a in H]
    star_orders = list(range(n - 2, 1, -2))
    rng = random.Random(seed)

    # Analyze T_n: decompose into internal vertices (root at a MINIMUM-DEGREE support vertex,
    # since `n-1` MUST be a support vertex and we want `n-1` to lose as LITTLE degree as possible!)
    t_adj: List[List[int]] = [[] for _ in range(n)]
    for u, v in tree_edges:
        t_adj[u].append(v); t_adj[v].append(u)
    t_degs = [len(t_adj[v]) for v in range(n)]
    internals = [v for v in range(n) if t_degs[v] >= 2]
    supports = [v for v in internals if any(t_degs[w] == 1 for w in t_adj[v])]

    # Try EVERY support vertex (not just one per degree — distinct support positions matter hugely!)
    roots_to_try = list(supports)

    stats = {"embeddings_tried": 0, "peel_calls": 0}

    def build_dfs_order(root: int):
        order: List[int] = []
        par: List[int] = []
        vis = [False] * n
        vis[root] = True
        st = [(root, -1)]
        while st:
            u, p = st.pop()
            idx = len(order)
            order.append(u); par.append(p)
            nbrs = [w for w in t_adj[u] if not vis[w] and t_degs[w] >= 2]
            nbrs.sort(key=lambda w: t_degs[w])
            for w in nbrs:
                vis[w] = True
                st.append((w, idx))
        leaf_ch = [[w for w in t_adj[u] if t_degs[w] == 1] for u in order]
        req_deg = [t_degs[u] for u in order]
        return order, par, leaf_ch, req_deg

    # Helper: fast exact check that the remaining leaves CAN attach to the chosen support vertices!
    # In H_n, N_H(x) is a SUFFIX {n-1-x .. n-1} \ {x}!
    # So if we place internal vertices WITHOUT reserving low vertices, what vertices MUST have leaves?
    # Every vertex `v` in `avail` MUST be adjacent to at least one support vertex `placed[s]`!
    # In H_n, `v` is adjacent to `x` iff `x >= n - 1 - v`!
    # So `max(placed[s] for s in supports) >= n - 1 - min(avail)` (already guaranteed by placing a support at n-1!).
    # What caused emb=0 for BalCubic_18? Placing internal vertices on LOW vertices (e.g. 2,3,4) that are
    # NOT adjacent to each other in H_18 (two vertices in I_18 = {0..8} have NO edges between them!!),
    # AND placing internal vertices on {5,6,7,8} leaves TOO MANY low vertices in `avail` that ONLY connect
    # to the ONE support at `n-1` (which only has 1 or 2 leaves!)!!
    # AHA!! In H_n, every vertex `v < n/2` ONLY connects to vertices `>= n - 1 - v` (the clique C_n)!
    # Therefore, to cover all low leaves in `avail` (vertices 0, 1, 2, ...), we MUST place SUPPORT VERTICES
    # on HIGH vertices (in the clique C_n), while keeping ONLY ONE vertex (`n-2`) as a leaf (for Star_{n-2}),
    # and placing NON-SUPPORT internal vertices on LOW vertices (in I_n = {1, 2, ...})!!

    def assign_leaves_and_peel(
        order: List[int], par: List[int], leaf_ch: List[List[int]], placed: List[int], used_mask: int
    ) -> Optional[Dict[int, Dict[int, int]]]:
        all_mask = (1 << n) - 1
        avail = all_mask & ~used_mask
        sup_idx = [i for i in range(len(order)) if leaf_ch[i]]
        demands = [len(leaf_ch[i]) for i in sup_idx]
        sup_masks = [H[placed[i]] & avail for i in sup_idx]

        # Necessary check: union covers all avail, and individual sizes >= demands
        u_all = 0
        for sm, d in zip(sup_masks, demands):
            if sm.bit_count() < d:
                return None
            u_all |= sm
        if u_all != avail:
            return None

        # Assign avail vertices to supports via exact bipartite matching (Kuhn's algorithm — O(n * |sup|)!)
        # Note: every vertex in `avail` is a leaf of T_n, so its residual degree in H_n \ T_n is ALWAYS
        # `h_degs[v] - 1` regardless of WHICH support it attaches to!
        # Wait: WHICH support gets WHICH leaf DOES change the edges of H_n \ T_n (specifically, which
        # high-deg leaves stay adjacent to the support vertices!).
        # To keep high-deg leaves (like n-2) adjacent to OTHER high-deg vertices (like n-1) for future stars,
        # we prefer attaching HIGH-degree leaves to LOW-degree supports (and LOW-degree leaves to HIGH-degree supports like n-1)!
        avail_verts = [v for v in range(n) if (avail >> v) & 1]
        # Build matching slots: each support j has `demands[j]` slots
        # Order avail_verts from LOWEST to HIGHEST, and supports from HIGHEST host vertex (n-1) to LOWEST!
        # That way lowest leaves (0, 1, 2, ...) match to n-1, while highest leaves (n-2, n-3, ...) match to
        # the lowest-degree supports that can reach them!
        for mode in (0, 1, 2):
            slots: List[int] = []
            sup_order = list(range(len(sup_idx)))
            if mode == 0:
                # Attach low leaves to high supports, high leaves to low supports!
                sup_order.sort(key=lambda j: -placed[sup_idx[j]])
                v_order = avail_verts[:]  # ascending
            elif mode == 1:
                sup_order.sort(key=lambda j: placed[sup_idx[j]])
                v_order = avail_verts[::-1]  # descending
            else:
                rng.shuffle(sup_order)
                v_order = avail_verts[:]
                rng.shuffle(v_order)

            for j in sup_order:
                slots.extend([j] * demands[j])
            num_slots = len(slots)
            assert num_slots == len(v_order)

            # Standard Kuhn augmenting-path matching: match each v in v_order to a slot
            match_slot = [-1] * num_slots  # slot_id -> v

            def dfs_match(v: int, vis_s: List[bool]) -> bool:
                for sid in range(num_slots):
                    if not vis_s[sid]:
                        j = slots[sid]
                        if (sup_masks[j] >> v) & 1:
                            vis_s[sid] = True
                            if match_slot[sid] == -1 or dfs_match(match_slot[sid], vis_s):
                                match_slot[sid] = v
                                return True
                return False

            matched = True
            for v in v_order:
                if not dfs_match(v, [False] * num_slots):
                    matched = False
                    break
            if not matched:
                return None  # Hall's condition fails -> no matching exists in any mode!

            # Build residual graph R = H_n \ T_n and test star peeling!
            stats["embeddings_tried"] += 1
            R = H[:]
            emb_n: Dict[int, int] = {order[i]: placed[i] for i in range(len(order))}
            for i in range(1, len(order)):
                u_h, v_h = placed[par[i]], placed[i]
                R[u_h] ^= 1 << v_h
                R[v_h] ^= 1 << u_h
            # Collect leaves per support
            sup_leaves: List[List[int]] = [[] for _ in range(len(sup_idx))]
            for sid, v in enumerate(match_slot):
                j = slots[sid]
                sup_leaves[j].append(v)
                u_h = placed[sup_idx[j]]
                R[u_h] ^= 1 << v
                R[v] ^= 1 << u_h
            for j, i in enumerate(sup_idx):
                for lt, hv in zip(leaf_ch[i], sup_leaves[j]):
                    emb_n[lt] = hv

            # Sound quick filter: max deg in R MUST be >= n - 3!
            if max(a.bit_count() for a in R) < n - 3:
                continue

            stats["peel_calls"] += 1
            star_sol = can_peel_stars_from_graph(n, R, star_orders, max_nodes=3000)
            if star_sol is not None:
                star_sol[n] = emb_n
                return star_sol
        return None

    # Randomized + structured restarts!
    # CRITICAL FIX:
    #   - Only reserve vertex `0` as a leaf (and on half of restarts, ALSO reserve `n-2` as a leaf so
    #     deg_res(n-2) = n - 3 survives for Star_{n-2} even when deg_T(n-1) >= 3!).
    #   - Place SUPPORT vertices on HIGH/MID clique vertices (so they can absorb low leaves 1, 2, 3, ...!),
    #     and place NON-SUPPORT internal vertices on LOW vertices (so they soak up low vertices instead of
    #     starving Hall's condition!).
    restart = 0
    while time.perf_counter() - t0 < time_limit:
        restart += 1
        root = roots_to_try[(restart - 1) % len(roots_to_try)]
        order, par, leaf_ch, req_deg = build_dfs_order(root)
        num_int = len(order)
        placed = [-1] * num_int

        # Notice: for low-degree trees like BalCubic_20, ALL supports have degree 3 (<= 2 leaves each),
        # so the low vertices {0, 1, 2, ..., r-1} MUST be absorbed by a mix of:
        #   - high-placed support vertices (covering the lowest leaves 0, 1, 2, ...), AND
        #   - internal non-support vertices placed in {1..r-1} (only adjacent to clique vertices!).
        # CRITICAL BUG FIXED: Never blindly force `n-2` into `reserved_leaves` when `placed[1]` needs high degree,
        # OR rather: try BOTH reserving `n-2` (for Star_{n-2} at n-2) AND NOT reserving `n-2` (for Star_{n-2}
        # at n-1 when root has deg 2, or at n-3/etc. when n-2 is a support vertex? Wait: in H_n, ONLY n-1
        # and n-2 have deg >= n-2! If deg_T(n-1) >= 3, then deg_R(n-1) <= n-4, so n-2 MUST have deg_T(n-2) == 1,
        # i.e. n-2 MUST BE A LEAF!! Let's keep n-2 reserved ONLY when min_sup_deg >= 3!).
        min_sup_deg = min(t_degs[s] for s in supports)
        reserved_leaves = 1 << 0
        if t_degs[root] >= 3 and min_sup_deg >= 3:
            reserved_leaves |= 1 << (n - 2)
        elif restart % 3 == 1:
            reserved_leaves |= 1 << (n - 2)

        # Also precompute which internal vertices have a support neighbor vs only internal neighbors
        steps_left = [600]
        mode = restart % 3

        def bt_place(pos: int, used_mask: int) -> Optional[Dict[int, Dict[int, int]]]:
            if steps_left[0] <= 0 or time.perf_counter() - t0 >= time_limit:
                return None
            steps_left[0] -= 1
            if pos == num_int:
                return assign_leaves_and_peel(order, par, leaf_ch, placed, used_mask)

            rd = req_deg[pos]
            p = par[pos]
            if pos == 0:
                cands = [n - 1] if h_degs[n - 1] >= rd else []
            else:
                cm = H[placed[p]] & ~used_mask & ~reserved_leaves
                cands = []
                while cm:
                    lb = cm & -cm
                    v = lb.bit_length() - 1
                    cm ^= lb
                    if h_degs[v] >= rd:
                        cands.append(v)
                if not cands:
                    return None
                # CRITICAL FIX FOR CUBIC/BINARY TREES:
                # If vertex `order[pos]` has internal children (`has_int_child`), it MUST be adjacent to
                # its children later -> placing it too low (in I_n) traps its children if they also need low/mid!
                # Specifically: in H_n, clique C_n = {n//2 .. n-1} is a COMPLETE graph!
                # Keeping internal vertices in C_n (high!) guarantees EVERY tree edge works AND every support
                # covers ALL low leaves {0..n//2-1} via Hall's condition!
                # Only non-support internal vertices with ONLY support children can sit safely in I_n!
                has_int_child = any(par[j] == pos for j in range(pos + 1, num_int))
                is_sup = bool(leaf_ch[pos])
                if mode == 0:
                    # Put supports AND branching internal nodes HIGH (in clique C_n), leaf-free connectors MID/LOW!
                    if is_sup or has_int_child:
                        cands.sort(key=lambda v: -v + rng.uniform(0, 3.5))
                    else:
                        cands.sort(key=lambda v: v + rng.uniform(0, 3.5))
                elif mode == 1:
                    # All internal vertices biased HIGH (in clique C_n, guaranteeing Hall on all low leaves!)
                    cands.sort(key=lambda v: -v + rng.uniform(0, 6.0))
                else:
                    # Pure random among valid neighbors
                    rng.shuffle(cands)

            for v in cands:
                placed[pos] = v
                ans = bt_place(pos + 1, used_mask | (1 << v))
                if ans is not None:
                    return ans
                if steps_left[0] <= 0:
                    return None
            placed[pos] = -1
            return None

        ans = bt_place(0, 0)
        if ans is not None:
            stats["elapsed"] = time.perf_counter() - t0
            stats["restarts"] = restart
            return "SAT", ans, stats

    stats["elapsed"] = time.perf_counter() - t0
    stats["restarts"] = restart
    return "TIMEOUT", None, stats


# ---------------------------------------------------------------------------
# 3. General Fast Solver for Arbitrary Same-Parity Sequences in H_n (n <= 26)
#    (Low-internal / high-leaf aware + Kuhn matching leaf assignment!)
# ---------------------------------------------------------------------------

def solve_general_Hn_fast(
    n: int,
    trees_by_k: Dict[int, List[Edge]],
    *,
    time_limit: float = 8.0,
    seed: int = 42,
) -> Tuple[str, Optional[Dict[int, Dict[int, int]]], dict]:
    """Fast randomized-restart solver for arbitrary same-parity sequences in H_n,
    using exact Kuhn bipartite matching for leaf assignment (handles n=25 even for
    high-internal trees like BalCubic_24, 3-spiders, 4-spiders, B(m,2)!)
    plus automatic handoff to `can_peel_stars_from_graph` whenever the suffix is all stars!
    """
    t0 = time.perf_counter()
    orders = sorted(trees_by_k.keys(), reverse=True)
    H = build_Hn_masks(n)
    rng = random.Random(seed)

    # Check if ALL trees after orders[0] are stars -> delegate to specialized solver!
    def is_star_edges(k: int, es: Sequence[Edge]) -> bool:
        if k <= 3:
            return True
        c = Counter(u for e in es for u in e)
        return max(c.values()) == k - 1

    if all(is_star_edges(k, trees_by_k[k]) for k in orders[1:]):
        st, sol, stats = solve_tree_plus_all_stars_Hn(n, trees_by_k[orders[0]], time_limit=time_limit, seed=seed)
        if st == "SAT":
            return st, sol, stats

    # Pre-analyze each tree (choose a support vertex as root)
    specs = []
    for k in orders:
        es = trees_by_k[k]
        t_adj: List[List[int]] = [[] for _ in range(k)]
        for u, v in es:
            t_adj[u].append(v); t_adj[v].append(u)
        t_degs = [len(t_adj[v]) for v in range(k)]
        internals = [v for v in range(k) if t_degs[v] >= 2]
        is_st = (k <= 3) or (len(internals) == 1)
        if is_st:
            root = max(range(k), key=lambda v: t_degs[v])
            specs.append({"k": k, "is_star": True, "root": root, "leaves": [v for v in range(k) if v != root],
                          "max_deg": t_degs[root], "edges": list(es)})
        else:
            supports = [v for v in internals if any(t_degs[w] == 1 for w in t_adj[v])]
            # Root at min-deg support when next tree is star, else max-deg support
            root = max(supports, key=lambda v: t_degs[v])
            order: List[int] = []; par: List[int] = []; vis = [False] * k; vis[root] = True
            stk = [(root, -1)]
            while stk:
                u, p = stk.pop()
                idx = len(order); order.append(u); par.append(p)
                nbrs = [w for w in t_adj[u] if not vis[w] and t_degs[w] >= 2]
                nbrs.sort(key=lambda w: t_degs[w])
                for w in nbrs:
                    vis[w] = True; stk.append((w, idx))
            leaf_ch = [[w for w in t_adj[u] if t_degs[w] == 1] for u in order]
            req_deg = [t_degs[u] for u in order]
            specs.append({
                "k": k, "is_star": False, "order": order, "par": par,
                "leaf_ch": leaf_ch, "req_deg": req_deg, "max_deg": max(t_degs), "edges": list(es)
            })

    # Precompute suffix all-stars flag
    suffix_stars = [False] * (len(specs) + 1)
    suffix_stars[len(specs)] = True
    for i in range(len(specs) - 1, -1, -1):
        suffix_stars[i] = specs[i]["is_star"] and suffix_stars[i + 1]

    stats = {"nodes": 0, "restarts": 0}

    def run_attempt(attempt_id: int, node_budget: int) -> Optional[Dict[int, Dict[int, int]]]:
        sol: Dict[int, Dict[int, int]] = {}
        nodes_left = [node_budget]
        mode_bias = attempt_id % 3  # 0=low-internal, 1=high-hub, 2=mixed

        def rec(t_idx: int, cur_adj: List[int]) -> bool:
            if nodes_left[0] <= 0 or time.perf_counter() - t0 >= time_limit:
                return False
            nodes_left[0] -= 1
            stats["nodes"] += 1

            if t_idx == len(specs):
                return all(a == 0 for a in cur_adj)

            # Fast suffix-stars handoff!
            if suffix_stars[t_idx]:
                star_sol = can_peel_stars_from_graph(
                    n, cur_adj, [specs[j]["k"] for j in range(t_idx, len(specs))], max_nodes=1200
                )
                if star_sol is not None:
                    # Remap star embeddings to match each spec's root/leaves labels
                    for j in range(t_idx, len(specs)):
                        sp_j = specs[j]
                        k_j = sp_j["k"]
                        raw = star_sol[k_j]  # 0 -> hub, 1..k_j-1 -> leaves
                        emb_j = {sp_j["root"]: raw[0]}
                        for i_l, lt in enumerate(sp_j["leaves"], start=1):
                            emb_j[lt] = raw[i_l]
                        sol[k_j] = emb_j
                    return True
                return False

            sp = specs[t_idx]
            k = sp["k"]
            degs = [a.bit_count() for a in cur_adj]
            active_verts = [v for v in range(n) if degs[v] > 0]
            if len(active_verts) < k:
                return False
            active_mask = 0
            for v in active_verts:
                active_mask |= 1 << v
            if max(degs) < sp["max_deg"]:
                return False
            next_max_d = specs[t_idx + 1]["max_deg"] if t_idx + 1 < len(specs) else 0
            next_is_st = specs[t_idx + 1]["is_star"] if t_idx + 1 < len(specs) else False

            if sp["is_star"]:
                need = k - 1
                cands = [v for v in active_verts if degs[v] >= need]
                cands.sort(key=lambda v: (degs[v] - need, rng.random()))
                for h in cands[:6]:
                    nbrs = [w for w in active_verts if (cur_adj[h] >> w) & 1]
                    nbrs.sort(key=lambda w: (degs[w], rng.random()))
                    chosen = nbrs[:need]
                    nxt = cur_adj[:]
                    for w in chosen:
                        nxt[h] ^= 1 << w; nxt[w] ^= 1 << h
                    if rec(t_idx + 1, nxt):
                        emb = {sp["root"]: h}
                        for lt, hv in zip(sp["leaves"], chosen):
                            emb[lt] = hv
                        sol[k] = emb
                        return True
                return False

            # If tree is low-degree / spider-like (or on attempt_id % 4 == 3), use anti-diagonal DFS embedding
            # (places vertex 0 on a leaf, parent on highest-deg vertex, and hugs anti-diagonal!)
            if attempt_id % 4 == 3 and sp["max_deg"] <= 5:
                t_adj_loc: List[List[int]] = [[] for _ in range(k)]
                for u_e, v_e in sp["edges"]:
                    t_adj_loc[u_e].append(v_e); t_adj_loc[v_e].append(u_e)
                t_degs_loc = [len(t_adj_loc[v]) for v in range(k)]
                lvs_loc = [v for v in range(k) if t_degs_loc[v] == 1]
                l0 = rng.choice(lvs_loc)
                ord_all: List[int] = []; par_all: List[int] = []; vis_a = [False] * k; vis_a[l0] = True
                stk_a = [(l0, -1)]
                while stk_a:
                    uu, pp = stk_a.pop()
                    ii = len(ord_all); ord_all.append(uu); par_all.append(pp)
                    nbs = [ww for ww in t_adj_loc[uu] if not vis_a[ww]]
                    nbs.sort(key=lambda ww: (t_degs_loc[ww] == 1, rng.random()))
                    for ww in nbs:
                        vis_a[ww] = True; stk_a.append((ww, ii))
                pl_a = [-1] * k
                loc_s = [180]
                act_sorted = sorted(active_verts, key=lambda v: (degs[v], v))
                min_act = act_sorted[0]
                max_act = act_sorted[-1]

                def bt_diag(pos: int, umask: int) -> bool:
                    if loc_s[0] <= 0 or nodes_left[0] <= 0:
                        return False
                    loc_s[0] -= 1
                    if pos == k:
                        nxt = cur_adj[:]
                        for ii in range(1, k):
                            a_h, b_h = pl_a[par_all[ii]], pl_a[ii]
                            nxt[a_h] ^= 1 << b_h; nxt[b_h] ^= 1 << a_h
                        if next_max_d > 0 and max(a.bit_count() for a in nxt) < next_max_d:
                            return False
                        if rec(t_idx + 1, nxt):
                            sol[k] = {ord_all[ii]: pl_a[ii] for ii in range(k)}
                            return True
                        return False
                    uu = ord_all[pos]; du = t_degs_loc[uu]
                    if pos == 0:
                        cands = [min_act] if degs[min_act] == 1 else act_sorted[:4]
                    elif pos == 1 and degs[min_act] == 1:
                        cands = [cur_adj[min_act].bit_length() - 1]
                        if degs[cands[0]] < du:
                            return False
                    else:
                        pv = pl_a[par_all[pos]]
                        cm = cur_adj[pv] & ~umask
                        cands = []
                        while cm:
                            lb = cm & -cm; vv = lb.bit_length() - 1; cm ^= lb
                            if degs[vv] >= du:
                                cands.append(vv)
                        if not cands:
                            return False
                        if du == 2:
                            cands.sort(key=lambda vv: degs[vv] + rng.uniform(0, 2.5))
                        elif du == 1:
                            cands.sort(key=lambda vv: abs(degs[vv] - k // 2) + rng.uniform(0, 3.5))
                        else:
                            cands.sort(key=lambda vv: abs(degs[vv] - (k // 2 + du - 2)) + rng.uniform(0, 3.5))
                    for vv in cands[:5]:
                        pl_a[pos] = vv
                        if bt_diag(pos + 1, umask | (1 << vv)):
                            return True
                    pl_a[pos] = -1
                    return False

                return bt_diag(0, 0)

            order = sp["order"]; par = sp["par"]; leaf_ch = sp["leaf_ch"]; req_deg = sp["req_deg"]
            num_int = len(order)
            spanning = (len(active_verts) == k)
            forced_sup = 0
            if spanning:
                for v in active_verts:
                    if degs[v] == 1:
                        forced_sup |= cur_adj[v]

            placed = [-1] * num_int
            local_steps = [120]

            def place_int(pos: int, used_mask: int) -> bool:
                if local_steps[0] <= 0 or nodes_left[0] <= 0:
                    return False
                local_steps[0] -= 1
                if pos == num_int:
                    if forced_sup:
                        sm_p = 0
                        for i in range(num_int):
                            if leaf_ch[i]:
                                sm_p |= 1 << placed[i]
                        if forced_sup & ~sm_p:
                            return False
                    avail = active_mask & ~used_mask
                    sup_idx = [i for i in range(num_int) if leaf_ch[i]]
                    demands = [len(leaf_ch[i]) for i in sup_idx]
                    sup_masks = [cur_adj[placed[i]] & avail for i in sup_idx]
                    u_all = 0
                    for sm, d in zip(sup_masks, demands):
                        if sm.bit_count() < d:
                            return False
                        u_all |= sm
                    if spanning and u_all != avail:
                        return False
                    tot_leaves = sum(demands)
                    if u_all.bit_count() < tot_leaves:
                        return False

                    # Assign leaves via Kuhn matching (supports BOTH spanning & non-spanning!)
                    # For non-spanning, match slots to vertices in u_all, preferring LOWEST deg vertices first!
                    cand_leaves = [v for v in active_verts if (u_all >> v) & 1]
                    cand_leaves.sort(key=lambda v: (degs[v], rng.random()))
                    slots = []
                    sup_ord = list(range(len(sup_idx)))
                    sup_ord.sort(key=lambda j: -degs[placed[sup_idx[j]]])
                    for j in sup_ord:
                        slots.extend([j] * demands[j])

                    # Match each slot -> leaf vertex (works cleanly for |cand_leaves| >= tot_leaves!)
                    # Prefer low-deg leaves first by iterating cand_leaves in ascending deg order:
                    match_leaf: Dict[int, int] = {}  # host_leaf -> slot_id
                    slot_to_leaf = [-1] * tot_leaves

                    def dfs_s(sid: int, vis_v: set) -> bool:
                        j = slots[sid]
                        sm = sup_masks[j]
                        for v in cand_leaves:
                            if ((sm >> v) & 1) and v not in vis_v:
                                vis_v.add(v)
                                if v not in match_leaf or dfs_s(match_leaf[v], vis_v):
                                    match_leaf[v] = sid
                                    slot_to_leaf[sid] = v
                                    return True
                        return False

                    for sid in range(tot_leaves):
                        if not dfs_s(sid, set()):
                            return False

                    nxt = cur_adj[:]
                    for i in range(1, num_int):
                        uh, vh = placed[par[i]], placed[i]
                        nxt[uh] ^= 1 << vh; nxt[vh] ^= 1 << uh
                    sup_lvs: List[List[int]] = [[] for _ in range(len(sup_idx))]
                    for sid, lv in enumerate(slot_to_leaf):
                        j = slots[sid]
                        sup_lvs[j].append(lv)
                        uh = placed[sup_idx[j]]
                        nxt[uh] ^= 1 << lv; nxt[lv] ^= 1 << uh
                    if next_max_d > 0 and max(a.bit_count() for a in nxt) < next_max_d:
                        return False
                    if rec(t_idx + 1, nxt):
                        emb = {order[i]: placed[i] for i in range(num_int)}
                        for j, i in enumerate(sup_idx):
                            for lt, lv in zip(leaf_ch[i], sup_lvs[j]):
                                emb[lt] = lv
                        sol[k] = emb
                        return True
                    return False

                rd = req_deg[pos]
                p = par[pos]
                cm = (active_mask & ~used_mask) if p == -1 else (cur_adj[placed[p]] & ~used_mask)
                is_sup = bool(leaf_ch[pos])
                if forced_sup and not is_sup:
                    cm &= ~forced_sup
                cands = []
                while cm:
                    lb = cm & -cm
                    v = lb.bit_length() - 1
                    cm ^= lb
                    if degs[v] >= rd:
                        cands.append(v)
                if not cands:
                    return False

                if pos == 0 and forced_sup:
                    cands.sort(key=lambda v: (0 if (forced_sup >> v) & 1 else 1, -degs[v] + rng.uniform(0, 3.0)))
                elif mode_bias == 0 or next_is_st:
                    cands.sort(key=lambda v: abs(degs[v] - rd) + rng.uniform(0, 3.5))
                elif mode_bias == 1:
                    cands.sort(key=lambda v: (degs[v] if (rd <= 3 and not is_sup) else -degs[v]) + rng.uniform(0, 3.5))
                else:
                    rng.shuffle(cands)

                for v in cands[:8]:
                    placed[pos] = v
                    if place_int(pos + 1, used_mask | (1 << v)):
                        return True
                    if local_steps[0] <= 0 or nodes_left[0] <= 0:
                        return False
                placed[pos] = -1
                return False

            return place_int(0, 0)

        if rec(0, H):
            return sol
        return None

    attempt = 0
    while time.perf_counter() - t0 < time_limit:
        attempt += 1
        stats["restarts"] = attempt
        sol = run_attempt(attempt, node_budget=400 if attempt <= 20 else 900)
        if sol is not None:
            stats["elapsed"] = time.perf_counter() - t0
            return "SAT", sol, stats
    stats["elapsed"] = time.perf_counter() - t0
    return "TIMEOUT", None, stats


def verify_Hn(n: int, trees_by_k: Dict[int, List[Edge]], sol: Dict[int, Dict[int, int]]) -> ic.VerificationResult:
    _, hk_edges = ic.fishburn_half_complete(n)
    return ic.verify_packing(
        host_n=n, host_edges=hk_edges,
        graphs={k: (k, es) for k, es in trees_by_k.items()},
        embeddings=sol, exact_decomposition=True, require_trees=True
    )


# ---------------------------------------------------------------------------
# 4. Target A: Resolve BalCubic_20 + Stars & Stress-Test H_n (n = 16..26)
# ---------------------------------------------------------------------------

def run_target_A_fishburn_hunt():
    print("=" * 84)
    print("TARGET A: Fishburn H_n Counterexample Hunt (n = 16..26) — Verified via independent_checker")
    print("=" * 84)

    # A0: First resolve Phase-1 timeout BalCubic_20 + Stars (and BalCubic_22, 24, 26 + Stars!)
    print("\n--- A0: Resolving BalCubic_n + All Stars (n = 18, 20, 22, 24, 26) ---")
    for n in [18, 20, 22, 24, 26]:
        _, es_n, nm_n = make_cubic_tree(n, balanced=True)
        trees = {n: es_n}
        for k in range(n - 2, 1, -2):
            trees[k] = make_star(k)[1]
        st, sol, stats = solve_tree_plus_all_stars_Hn(n, es_n, time_limit=10.0, seed=100 + n)
        if st == "SAT":
            res = verify_Hn(n, trees, sol)
            assert res.ok, f"VERIFIER REJECTED {nm_n}: {res.errors}"
        print(f"  {nm_n} + Star_{n-2}..Star_2 in H_{n}: {st} "
              f"({stats['elapsed']:.3f}s, restarts={stats['restarts']}, emb={stats['embeddings_tried']}, peel={stats['peel_calls']})",
              flush=True)

    # A1: Worst-case single hard tree T_n + ALL Stars S_{n-2}..S_{2/3} in H_n for n = 16..25!
    print("\n--- A1: Hardest Obstruction Trees T_n + ALL Stars in H_n (n = 16..25) ---")
    hard_recipes = [
        ("3Spider+Stars",    lambda n: make_balanced_kspider(n, 3)),
        ("4Spider+Stars",    lambda n: make_balanced_kspider(n, 4)),
        ("5Spider+Stars",    lambda n: make_balanced_kspider(n, 5)),
        ("BalZeroD2+Stars",  lambda n: make_zero_deg2_tree(n)),
        ("BalBinary+Stars",  lambda n: make_balanced_kary(n, 2)),
        ("BalTernary+Stars", lambda n: make_balanced_kary(n, 3)),
        ("D2_sqrt+Stars",    lambda n: make_balanced_depth2(n, max(3, int(n ** 0.5)))),
        ("D2_k/3+Stars",     lambda n: make_balanced_depth2(n, max(3, (n - 1) // 3))),
        ("HardCat+Stars",    lambda n: make_caterpillar([n - 7, 0, 1, 0, 1])),
        ("ZeroMidCat+Stars", lambda n: make_caterpillar([(n - 5) // 3, 0, (n - 5) // 3, 0, n - 5 - 2 * ((n - 5) // 3)])),
        ("Cat22t22+Stars",   lambda n: make_caterpillar([2, 2, n - 13, 2, 2])),
    ]
    a1_timeouts = []
    for label, fn in hard_recipes:
        sat_ns = []
        to_ns = []
        t_tot = 0.0
        for n in range(16, 26):
            kk, es_n, nm_n = fn(n)
            assert kk == n
            trees = {n: es_n}
            for k in range(n - 2, 1, -2):
                trees[k] = make_star(k)[1]
            st, sol, stats = solve_tree_plus_all_stars_Hn(n, es_n, time_limit=6.0, seed=300 + n)
            t_tot += stats["elapsed"]
            if st == "SAT":
                res = verify_Hn(n, trees, sol)
                assert res.ok, f"VERIFIER REJECTED {label} n={n}: {res.errors}"
                sat_ns.append(n)
            else:
                to_ns.append(n)
                a1_timeouts.append((label, n, nm_n))
        print(f"  {label:<18}: {len(sat_ns):2d}/10 SAT (n=16..25)  TIMEOUT={to_ns}  ({t_tot:.2f}s)", flush=True)

    # A2: Stacked & Mixed Worst-Case Same-Parity Sequences in H_n for n = 19..25!
    print("\n--- A2: Stacked & Mixed Worst-Case Same-Parity Sequences in H_n (n = 19..25) ---")
    def make_mixed_seq(kind: str, n: int) -> Dict[int, List[Edge]]:
        trees: Dict[int, List[Edge]] = {}
        for idx, k in enumerate(range(n, 1, -2)):
            if k <= 4:
                trees[k] = make_path(k)[1] if k == 4 else make_star(k)[1]
                continue
            if kind == "Stacked3Spiders":
                trees[k] = make_balanced_kspider(k, 3)[1]
            elif kind == "Stacked4Spiders":
                trees[k] = make_balanced_kspider(k, 4)[1]
            elif kind == "StackedBalZeroD2":
                trees[k] = make_zero_deg2_tree(k)[1]
            elif kind == "StackedBalBinary":
                trees[k] = make_balanced_kary(k, 2)[1]
            elif kind == "StackedD2_0root":
                trees[k] = make_balanced_depth2(k, max(2, min(5, (k - 1) // 3)))[1]
            elif kind == "StackedS(m,m,m)":
                trees[k] = make_equal_triple_star(k)[1]
            elif kind == "Mix_Spider_D2_TS_Star":
                mod = idx % 4
                if mod == 0: trees[k] = make_balanced_kspider(k, 3)[1]
                elif mod == 1: trees[k] = make_star(k)[1]
                elif mod == 2: trees[k] = make_balanced_depth2(k, max(2, (k - 1) // 3))[1]
                else: trees[k] = make_balanced_triple_star(k)[1]
            elif kind == "Mix_4Sp_Cubic_Path_Star":
                mod = idx % 4
                if mod == 0: trees[k] = make_balanced_kspider(k, 4)[1]
                elif mod == 1: trees[k] = make_zero_deg2_tree(k)[1]
                elif mod == 2: trees[k] = make_star(k)[1]
                else: trees[k] = make_path(k)[1]
            elif kind == "Mix_AllHard_NoStars":
                mod = idx % 4
                if mod == 0: trees[k] = make_balanced_kspider(k, 3)[1]
                elif mod == 1: trees[k] = make_zero_deg2_tree(k)[1]
                elif mod == 2: trees[k] = make_balanced_depth2(k, max(2, (k - 1) // 3))[1]
                else: trees[k] = make_balanced_triple_star(k)[1]
            else:
                raise ValueError(kind)
        return trees

    a2_kinds = [
        "Stacked3Spiders", "Stacked4Spiders", "StackedBalZeroD2", "StackedBalBinary",
        "StackedD2_0root", "StackedS(m,m,m)", "Mix_Spider_D2_TS_Star",
        "Mix_4Sp_Cubic_Path_Star", "Mix_AllHard_NoStars",
    ]
    a2_timeouts = []
    for kind in a2_kinds:
        sat_ns = []
        to_ns = []
        t_tot = 0.0
        for n in range(19, 26):
            trees = make_mixed_seq(kind, n)
            st, sol, stats = solve_general_Hn_fast(n, trees, time_limit=6.0, seed=500 + n)
            t_tot += stats["elapsed"]
            if st == "SAT":
                res = verify_Hn(n, trees, sol)
                assert res.ok, f"VERIFIER REJECTED {kind} n={n}: {res.errors}"
                sat_ns.append(n)
            else:
                to_ns.append(n)
                a2_timeouts.append((kind, n))
        print(f"  {kind:<24}: {len(sat_ns):2d}/ 7 SAT (n=19..25)  TIMEOUT={to_ns}  ({t_tot:.2f}s)", flush=True)

    return a1_timeouts, a2_timeouts


# ---------------------------------------------------------------------------
# 5. Target B: Full K_n Stress Test (n = 19..24) on Brutal Mixed Sequences
# ---------------------------------------------------------------------------

def pack_Kn_via_fishburn_split(
    n: int,
    trees_by_k: Dict[int, List[Edge]],
    *,
    time_limit_per_side: float = 6.0,
    seed: int = 42,
) -> Tuple[str, Optional[Dict[int, Dict[int, int]]], dict]:
    """Pack T_2..T_n into K_n using Fishburn's canonical exact decomposition:
        K_n = H_n  (+)  (H_{n-1} U K_1),
    where H_n = { (i, j) : 0 <= i < j <= n-1, i + j >= n - 1 },
    and complement(H_n) = { (i, j) : 0 <= i < j <= n-1, i + j <= n - 2 }.
    Notice vertex n-1 is isolated in complement(H_n), and the map
        psi(x) = (n - 2) - x  (for x in 0..n-2)
    is an EXACT graph isomorphism from H_{n-1} onto complement(H_n)!!
    Check: psi(i) + psi(j) = 2(n-2) - (i+j) <= n - 2  <=>  i + j >= n - 2 = (n-1) - 1! EXACT!
    """
    t0 = time.perf_counter()
    same_n = {k: trees_by_k[k] for k in range(n, 1, -2)}
    other_n = {k: trees_by_k[k] for k in range(n - 1, 1, -2)}

    st1, sol1, s1 = solve_general_Hn_fast(n, same_n, time_limit=time_limit_per_side, seed=seed)
    if st1 != "SAT" or sol1 is None:
        return "TIMEOUT_EVEN_SIDE", None, {"elapsed": time.perf_counter() - t0, "side1": st1}

    st2, sol2, s2 = solve_general_Hn_fast(n - 1, other_n, time_limit=time_limit_per_side, seed=seed + 77)
    if st2 != "SAT" or sol2 is None:
        return "TIMEOUT_ODD_SIDE", None, {"elapsed": time.perf_counter() - t0, "side2": st2}

    # Combine embeddings into K_n using psi(x) = (n - 2) - x for sol2!
    combined: Dict[int, Dict[int, int]] = {}
    for k, emb in sol1.items():
        combined[k] = emb
    for k, emb in sol2.items():
        combined[k] = {u: (n - 2) - v for u, v in emb.items()}
    return "SAT", combined, {"elapsed": time.perf_counter() - t0}


def run_target_B_full_Kn():
    print("\n" + "=" * 84)
    print("TARGET B: Full K_n Stress Test (n = 19..24) on Brutal Linear-Hub + Low-Leaf Mixes")
    print("=" * 84)

    def make_kn_suite(kind: str, n: int) -> Dict[int, List[Edge]]:
        trees: Dict[int, List[Edge]] = {}
        rng = random.Random(9000 + n)
        for k in range(2, n + 1):
            if k <= 3:
                trees[k] = make_star(k)[1]; continue
            if k == 4:
                trees[k] = make_path(4)[1]; continue
            if kind == "Brutal_Hub_Path_Spider_Cubic":
                m = k % 6
                if m == 0: trees[k] = make_balanced_triple_star(k)[1]
                elif m == 1: trees[k] = make_path(k)[1]
                elif m == 2: trees[k] = make_balanced_kspider(k, 3)[1]
                elif m == 3: trees[k] = make_balanced_depth2(k, max(2, (k - 1) // 3))[1]
                elif m == 4: trees[k] = make_zero_deg2_tree(k)[1]
                else: trees[k] = make_star(k)[1]
            elif kind == "Alternating_BalTS_and_Path":
                trees[k] = make_balanced_triple_star(k)[1] if k % 2 == 1 else make_path(k)[1]
            elif kind == "Alternating_3Spider_and_Star":
                trees[k] = make_balanced_kspider(k, 3)[1] if k % 2 == 0 else make_star(k)[1]
            elif kind == "All_3Spiders_and_4Spiders":
                trees[k] = make_balanced_kspider(k, 3)[1] if k % 2 == 0 else make_balanced_kspider(k, 4)[1]
            elif kind == "All_BalZeroDeg2_and_BalBinary":
                trees[k] = make_zero_deg2_tree(k)[1] if k % 2 == 0 else make_balanced_kary(k, 2)[1]
            elif kind == "All_S(m,m,m)_and_D2_0root":
                trees[k] = make_equal_triple_star(k)[1] if k % 2 == 0 else make_balanced_depth2(k, max(2, (k - 1) // 3))[1]
            elif kind == "Random_Adversarial_Mix":
                pool = [
                    make_balanced_triple_star(k)[1],
                    make_equal_triple_star(k)[1],
                    make_balanced_depth2(k, max(2, (k - 1) // 3))[1],
                    make_balanced_kspider(k, 3)[1],
                    make_balanced_kspider(k, 4)[1],
                    make_zero_deg2_tree(k)[1],
                    make_balanced_kary(k, 2)[1],
                    make_path(k)[1],
                    make_star(k)[1],
                ]
                trees[k] = rng.choice(pool)
            elif kind == "Random_Prufer_Trees":
                seq = [rng.randrange(k) for _ in range(k - 2)]
                _, es = ic.prufer_to_tree(seq)
                trees[k] = es
            else:
                raise ValueError(kind)
        return trees

    b_kinds = [
        "Brutal_Hub_Path_Spider_Cubic",
        "Alternating_BalTS_and_Path",
        "Alternating_3Spider_and_Star",
        "All_3Spiders_and_4Spiders",
        "All_BalZeroDeg2_and_BalBinary",
        "All_S(m,m,m)_and_D2_0root",
        "Random_Adversarial_Mix",
        "Random_Prufer_Trees",
    ]
    b_timeouts = []
    for kind in b_kinds:
        sat_ns = []; to_ns = []; t_tot = 0.0
        for n in range(19, 25):
            trees = make_kn_suite(kind, n)
            st, sol, stats = pack_Kn_via_fishburn_split(n, trees, time_limit_per_side=6.0, seed=700 + n)
            t_tot += stats["elapsed"]
            if st == "SAT":
                res = ic.verify_erdos743_decomposition(n, trees, sol)
                assert res.ok, f"K_n VERIFIER REJECTED {kind} n={n}: {res.errors}"
                sat_ns.append(n)
            else:
                to_ns.append((n, st))
                b_timeouts.append((kind, n, st))
        print(f"  {kind:<31}: {len(sat_ns):2d}/ 6 SAT (n=19..24)  TIMEOUT={to_ns}  ({t_tot:.2f}s)", flush=True)
    return b_timeouts


def solve_tree_plus_all_stars_reverse_Hn(
    n: int,
    tree_edges: Sequence[Edge],
    *,
    time_limit: float = 8.0,
    seed: int = 42,
) -> Tuple[str, Optional[Dict[int, Dict[int, int]]], dict]:
    r"""REVERSE (STAR-FIRST!) SOLVER for `H_n = T_n (+) S_{n-2} (+) S_{n-4} (+) ... (+) S_{2/3}`!

    STUNNING OBSERVATION:
    Instead of guessing a spider embedding of T_n into H_n and hoping H_n \ T_n peels into stars,
    LOOK AT THE REVERSE DIRECTION:
      1. Peel `S_{n-2}, S_{n-4}, ..., S_{2/3}` FIRST from `H_n`, leaving a spanning graph `R` with
         EXACTLY `n - 1` edges!
      2. Even better: for `T_n = Spider(L1, L2, ..., Ld)` (or ANY tree with few leaves / long paths),
         what happens if we peel `S_{n-2}` at `n-2` (or `n-1`), `S_{n-4}` at `n-4` (or `n-3`), ...?
         Wait: in `H_n`, if we peel `S_m` from vertex `h`, choosing `m - 1` neighbors of `h`:
         Notice that if `S_{n-2}` is centered at `n - 2` (taking ALL `n - 2` neighbors `{1..n-1}\{n-2}` EXCEPT ONE!),
         then `n - 2` is left with degree `1` in `R` (a LEAF of `T_n`!), and `H_n \ S_{n-2}` is almost `H_{n-2}`!
         EVEN BETTER: by placing `T_n` via **Zigzag-Spider / Path-Like Embedding** into `H_n`!
         WAIT A SECOND!
         WHY did `P_n + Stars` pass in 0.001s?!
         Because `P_n` embeds in `H_n` using the **zigzag** `(0, n-1, 1, n-2, 2, n-3, ...)`, leaving **EXACT `H_{n-2}`**
         (which trivially peels into ALL stars `S_{n-2}, S_{n-4}, ..., S_{2/3}`!)!
         NOW THINK ABOUT `Spider(a, b, c)` IN `H_n`!!
         `Spider(a, b, c)` is LITERALLY a path `P_{a+b+1}` (length `a+b` = `~2n/3`) PLUS ONE extra leg of length `c`!
         In `H_n`, `P_n` uses ONLY the two bottom diagonals `i + j in {n-1, n}` — leaving ALL higher edges untouched!
         So we can embed `Spider(a, b, c)` (or ANY tree with small max degree) by:
           - Keeping the degree of EVERY vertex `v >= 2` in `T_n` as CLOSE to `deg_{P_n}(v) = 2` (or `1` at leaves) as possible,
           - Specifically: in `H_n \ T_n` to peel into `S_{n-2}, S_{n-4}, ...`, the residual degree sequence of `H_n \ T_n`
             MUST dominate `(0, 0, 1, 2, ..., n-3)`!
             WAIT A SECOND!!
             Check `deg(H_n) = (1, 2, ..., floor(n/2), floor(n/2), ..., n-2, n-1)`!
             In `P_n`: the TWO endpoints (deg 1) sit on `0` and `floor(n/2)` (dropping `0` to `0` and `floor(n/2)` by 1),
             and ALL OTHER vertices have `deg_{P_n} = 2`, dropping `n-1` to `n-3`, `n-2` to `n-4`, ..., `1` to `0`!!
             NOW LOOK AT `Spider(a, b, c)` (3 leaves, 1 vertex of deg 3, `n-4` vertices of deg 2)!!
             IT ONLY DIFFERS FROM `P_n` BY **ONE** VERTEX OF DEG 3 AND **ONE** EXTRA LEAF (DEG 1)!!
             - If we place the 3 leaves on `{0, v_leaf1, v_leaf2}` and the deg-3 root on `v_root`:
               - Drop `0` by 1 -> `0`!
               - Drop `1` by 2 -> `0`! (vertex 1 MUST be a deg-2 internal vertex of the spider, adjacent to `n-2` and `n-1`!!)
               - Drop ALL OTHER internal deg-2 vertices by 2!
               - Drop `v_root` by 3 (so `v_root` drops 1 MORE than in `P_n`) and `v_leaf2` by 1 (so `v_leaf2` drops 1 LESS than in `P_n`)!
               - **WAIT A SECOND!!** Look at what happens if `v_root = v_leaf2 + 1` (e.g. `v_root = floor(n/2)+1`, `v_leaf2 = floor(n/2)`)!!
                 THE RESIDUAL DEGREE SEQUENCE OF `H_n \ Spider` BECOMES **LITERALLY IDENTICAL TO `H_{n-2}`** (OR 1 SWAP FROM `H_{n-2}`),
                 WHERE `n-1` HAS RESIDUAL DEGREE `n - 3`, `n-2` HAS `n - 4`, `n-3` HAS `n - 5`, ...!!
               - **THAT'S WHY OUR PREVIOUS SOLVER FAILED ON `3Spider+Stars`!!**
                 Our previous solver forced `root = a SUPPORT vertex` onto `n-1` and `reserved n-2 as a leaf`,
                 which put deg-2 internal vertices on the wrong vertices and NEVER put `1` as a deg-2 internal vertex
                 connecting `n-2` and `n-1`, nor kept the 2-diagonal zigzag structure!!

    LET'S IMPLEMENT **EXACT RESIDUAL-DEGREE-GUIDED EMBEDDING** OF `T_n` INTO `H_n` (matching `H_n \ T_n`
    to `H_{n-2}` / peelable stars by placing:
      - vertex `0` = leaf of a support at `n-1` (FORCED!),
      - vertex `1` = deg-2 internal vertex (if `T_n` has one!) adjacent to `{n-2, n-1}`, isolating BOTH `0` and `1`!
      - high vertices `n-1, n-2, ...` = deg-2 vertices (or leaves!) so residual degrees `n-3, n-4, ...` survive,
      - branching vertices (deg >= 3) on MID vertices (near `n//2`), and edges biased toward the bottom
        diagonals `i + j ~ n - 1` so the top clique stays intact for `S_{n-2}, S_{n-4}, ...`!)
    """
    t0 = time.perf_counter()
    H = build_Hn_masks(n)
    h_degs = [a.bit_count() for a in H]
    star_orders = list(range(n - 2, 1, -2))
    rng = random.Random(seed)

    t_adj: List[List[int]] = [[] for _ in range(n)]
    for u, v in tree_edges:
        t_adj[u].append(v); t_adj[v].append(u)
    t_degs = [len(t_adj[v]) for v in range(n)]

    # Build a spanning vertex-by-vertex DFS order starting from a leaf `l0` (placed at 0 -> parent placed at n-1!)
    leaves = [v for v in range(n) if t_degs[v] == 1]
    stats = {"peel_calls": 0, "restarts": 0}

    restart = 0
    while time.perf_counter() - t0 < time_limit:
        restart += 1
        stats["restarts"] = restart
        l0 = leaves[(restart - 1) % len(leaves)]
        # Build DFS order of ALL n vertices starting at l0 (so order[0]=l0 -> 0, order[1]=nbr(l0) -> n-1!)
        order: List[int] = []
        par: List[int] = []
        vis = [False] * n
        vis[l0] = True
        stk = [(l0, -1)]
        while stk:
            u, p = stk.pop()
            idx = len(order)
            order.append(u); par.append(p)
            nbrs = [w for w in t_adj[u] if not vis[w]]
            # Visit longer/non-leaf branches first so leaves are placed last (when plenty of targets exist)
            nbrs.sort(key=lambda w: (t_degs[w] == 1, rng.random()))
            for w in nbrs:
                vis[w] = True
                stk.append((w, idx))

        # Target host-vertex preference for each tree vertex u:
        #   - We want residual degrees `h_degs[v] - t_degs[u]` to match `H_{n-2}` as closely as possible!
        #   - In `P_n`, EVERY edge `(u, w)` has `phi(u) + phi(w) in {n-1, n}` (minimal sum >= n-1)!
        #   - Picking the SMALLEST available neighbor `v` of `placed[par[pos]]` in `H_n` AUTOMATICALLY
        #     hugs the anti-diagonal `u + v ~ n - 1`, leaving the entire upper clique of `H_n` intact
        #     for the stars `S_{n-2}, S_{n-4}, ...`!!
        placed = [-1] * n
        steps_left = [800]
        jitter = 0.0 if restart <= len(leaves) else (1.5 + (restart % 6))
        prefer_diag = (restart % 3 != 2)

        def bt(pos: int, used_mask: int) -> Optional[Dict[int, Dict[int, int]]]:
            if steps_left[0] <= 0 or time.perf_counter() - t0 >= time_limit:
                return None
            steps_left[0] -= 1
            if pos == n:
                # Build residual R = H \ T_n and test star peeling!
                R = H[:]
                for i in range(1, n):
                    a, b = placed[par[i]], placed[i]
                    R[a] ^= 1 << b; R[b] ^= 1 << a
                if max(a.bit_count() for a in R) < n - 3:
                    return None
                stats["peel_calls"] += 1
                star_sol = can_peel_stars_from_graph(n, R, star_orders, max_nodes=3000)
                if star_sol is not None:
                    star_sol[n] = {order[i]: placed[i] for i in range(n)}
                    return star_sol
                return None

            u = order[pos]
            du = t_degs[u]
            if pos == 0:
                cands = [0]
            elif pos == 1:
                cands = [n - 1]
            else:
                pv = placed[par[pos]]
                cm = H[pv] & ~used_mask
                cands = []
                while cm:
                    lb = cm & -cm
                    v = lb.bit_length() - 1
                    cm ^= lb
                    if h_degs[v] >= du:
                        cands.append(v)
                if not cands:
                    return None

                # Check remaining unplaced vertices if `pos` is near end, or order by anti-diagonal hug!
                # Hug anti-diagonal: small `v` when `pv` is large, and for leaves (du==1) allow any valid `v`
                # (preferring `v` near `n//2` or small `v` so vertex `1` gets used early if du==2!).
                if prefer_diag:
                    if du == 1:
                        # Leaves: prefer low/mid vertices (except don't waste 1 if a deg-2 needs it, or allow it with jitter)
                        cands.sort(key=lambda v: (abs(v - (n // 2)) if restart % 2 == 0 else v) + rng.uniform(0, jitter))
                    elif du == 2:
                        # Deg-2 vertices: hug the anti-diagonal (SMALLEST available neighbor of pv!)
                        # Wait: if pv is small (< n//2), its smallest neighbor is `n - 1 - pv` (which is HIGH!).
                        # If pv is large (>= n//2), its smallest neighbor is `n - 1 - pv` (which is LOW!).
                        # SO SORTING BY `v` ASCENDING ALWAYS HUGS THE ANTI-DIAGONAL `pv + v ~ n - 1`!!
                        cands.sort(key=lambda v: v + rng.uniform(0, jitter))
                    else:
                        # Branching vertex (du >= 3): place near mid-upper (around n//2..3n//4) so it has plenty of neighbors
                        # without destroying n-2!
                        target_v = (n // 2) + (du - 2)
                        cands.sort(key=lambda v: abs(v - target_v) + rng.uniform(0, jitter + 1.0))
                else:
                    rng.shuffle(cands)

            for v in cands[:6 if pos >= 2 else 1]:
                placed[pos] = v
                ans = bt(pos + 1, used_mask | (1 << v))
                if ans is not None:
                    return ans
                if steps_left[0] <= 0:
                    return None
            placed[pos] = -1
            return None

        ans = bt(0, 0)
        if ans is not None:
            stats["elapsed"] = time.perf_counter() - t0
            return "SAT", ans, stats

    stats["elapsed"] = time.perf_counter() - t0
    return "TIMEOUT", None, stats


def run_resolve_timeouts():
    print("\n" + "=" * 84)
    print("RESOLVE ALL PHASE-4 TIMEOUTS (Anti-Diagonal Zigzag + Star-Peeling Solver)")
    print("=" * 84)

    # 1. BalCubic_26 + Stars
    for n in [26]:
        _, es_n, nm_n = make_cubic_tree(n, balanced=True)
        trees = {n: es_n, **{k: make_star(k)[1] for k in range(n - 2, 1, -2)}}
        st, sol, stats = solve_tree_plus_all_stars_reverse_Hn(n, es_n, time_limit=10.0, seed=99)
        if st == "SAT":
            assert verify_Hn(n, trees, sol).ok
        print(f"  {nm_n}+Stars in H_{n}: {st} ({stats['elapsed']:.3f}s, restarts={stats['restarts']}, peel={stats['peel_calls']})", flush=True)

    # 2. All A1 timeouts (3Spider+Stars 19..25, 4Spider+Stars 19..25, 5Spider+Stars 23..25, BalZeroD2/BalBinary/BalTernary/ZeroMidCat)
    a1_hard = [
        ("3Spider+Stars",    [19, 20, 21, 22, 23, 24, 25], lambda n: make_balanced_kspider(n, 3)),
        ("4Spider+Stars",    [19, 21, 22, 23, 24, 25],     lambda n: make_balanced_kspider(n, 4)),
        ("5Spider+Stars",    [23, 24, 25],                 lambda n: make_balanced_kspider(n, 5)),
        ("BalZeroD2+Stars",  [24, 25],                     lambda n: make_zero_deg2_tree(n)),
        ("BalBinary+Stars",  [24, 25],                     lambda n: make_balanced_kary(n, 2)),
        ("BalTernary+Stars", [23],                         lambda n: make_balanced_kary(n, 3)),
        ("ZeroMidCat+Stars", [25],                         lambda n: make_caterpillar([(n-5)//3, 0, (n-5)//3, 0, n-5-2*((n-5)//3)])),
    ]
    still_to = []
    for label, ns, fn in a1_hard:
        res_strs = []
        for n in ns:
            _, es_n, nm_n = fn(n)
            trees = {n: es_n, **{k: make_star(k)[1] for k in range(n - 2, 1, -2)}}
            st, sol, stats = solve_tree_plus_all_stars_reverse_Hn(n, es_n, time_limit=6.0, seed=400 + n)
            if st == "SAT":
                assert verify_Hn(n, trees, sol).ok
                res_strs.append(f"{n}:SAT({stats['elapsed']:.2f}s)")
            else:
                res_strs.append(f"{n}:TO")
                still_to.append((label, n, nm_n))
        print(f"  {label:<18}: " + ", ".join(res_strs), flush=True)

    # 3. Remaining A2 + B timeouts with larger time limit (12s) and anti-diagonal fallback!
    print("\n--- Resolving A2 (5 cases) & Target B (3 cases) ---")
    def get_a2_trees(kind: str, n: int) -> Dict[int, List[Edge]]:
        trees: Dict[int, List[Edge]] = {}
        for idx, k in enumerate(range(n, 1, -2)):
            if k <= 4:
                trees[k] = make_path(k)[1] if k == 4 else make_star(k)[1]; continue
            if kind == "Stacked3Spiders": trees[k] = make_balanced_kspider(k, 3)[1]
            elif kind == "Stacked4Spiders": trees[k] = make_balanced_kspider(k, 4)[1]
            elif kind == "Mix_4Sp_Cubic_Path_Star":
                mod = idx % 4
                trees[k] = [make_balanced_kspider(k, 4)[1], make_zero_deg2_tree(k)[1], make_star(k)[1], make_path(k)[1]][mod]
            elif kind == "Mix_AllHard_NoStars":
                mod = idx % 4
                trees[k] = [make_balanced_kspider(k, 3)[1], make_zero_deg2_tree(k)[1], make_balanced_depth2(k, max(2, (k-1)//3))[1], make_balanced_triple_star(k)[1]][mod]
        return trees

    for kind, n in [("Stacked3Spiders", 23), ("Stacked3Spiders", 25), ("Stacked4Spiders", 25),
                    ("Mix_4Sp_Cubic_Path_Star", 25), ("Mix_AllHard_NoStars", 23)]:
        trees = get_a2_trees(kind, n)
        st, sol, stats = solve_general_Hn_fast(n, trees, time_limit=15.0, seed=1234 + n)
        if st == "SAT":
            assert verify_Hn(n, trees, sol).ok
        else:
            still_to.append((kind, n, kind))
        print(f"  A2 {kind:<24} n={n}: {st} ({stats['elapsed']:.2f}s)", flush=True)

    # Target B Random_Adversarial_Mix at n = 21, 23, 24
    for n in [21, 23, 24]:
        rng = random.Random(9000 + n)
        trees: Dict[int, List[Edge]] = {}
        for k in range(2, n + 1):
            if k <= 3: trees[k] = make_star(k)[1]; continue
            if k == 4: trees[k] = make_path(4)[1]; continue
            pool = [
                make_balanced_triple_star(k)[1], make_equal_triple_star(k)[1],
                make_balanced_depth2(k, max(2, (k - 1) // 3))[1],
                make_balanced_kspider(k, 3)[1], make_balanced_kspider(k, 4)[1],
                make_zero_deg2_tree(k)[1], make_balanced_kary(k, 2)[1],
                make_path(k)[1], make_star(k)[1],
            ]
            trees[k] = rng.choice(pool)
        st, sol, stats = pack_Kn_via_fishburn_split(n, trees, time_limit_per_side=12.0, seed=2026 + n)
        if st == "SAT":
            assert ic.verify_erdos743_decomposition(n, trees, sol).ok
        else:
            still_to.append(("Random_Adversarial_Mix_Kn", n, st))
        print(f"  B  Random_Adversarial_Mix   n={n}: {st} ({stats['elapsed']:.2f}s)", flush=True)

    print(f"\nREMAINING UNRESOLVED TIMEOUTS: {len(still_to)} -> {still_to}")


if __name__ == "__main__":
    t0 = time.perf_counter()
    if "--resolve" in sys.argv:
        run_resolve_timeouts()
    else:
        a1_to, a2_to = run_target_A_fishburn_hunt()
        b_to = run_target_B_full_Kn()
        print("\n" + "=" * 84)
        print(f"COUNTEREXAMPLE HUNT DONE ({time.perf_counter() - t0:.2f}s): "
              f"A1_TO={len(a1_to)}, A2_TO={len(a2_to)}, B_TO={len(b_to)}")
        if a1_to or a2_to or b_to:
            print("  Remaining timeouts for deeper investigation:", a1_to, a2_to, b_to)
        print("=" * 84)
