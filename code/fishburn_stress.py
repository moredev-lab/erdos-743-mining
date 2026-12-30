"""Stress-testing Fishburn's Conjectures 1 & 2 on H_n (Erdos Problem #743).

Tests:
  1. Explicit closed-form H_m(S) construction for stacked balanced triple stars
     T_k = S(ceil((k-3)/2), 0, floor((k-3)/2)) in H_n for odd n = 7..29 and even n = 8..28,
     verified independently via verify/independent_checker.py.
  2. Exact bitmask/MRV solver for adversarial same-parity sequences in H_n:
     - Hard 1-step-failing trees (triple stars S(p,0,p), S(p,1,p), balanced m-way depth-2 trees,
       spiders (L,L,L), caterpillars (3,0,1,0,1), (2,2,2t+1,2,2), cubic trees with no deg-2 vertices)
     - Star sandwiches, alternating hard+star, Prop-2-inspired mixtures, path mixtures.
  3. Every packing found is verified with verify/independent_checker.py.
  4. Any candidate UNSAT is immediately flagged for exhaustive exact proof.
"""

from __future__ import annotations

import os
import random
import sys
import time
from typing import Dict, List, Optional, Sequence, Tuple

# Import independent verifier
ROOT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT_DIR)
from verify import independent_checker as ic

Edge = Tuple[int, int]


# ---------------------------------------------------------------------------
# 1. Tree Constructors
# ---------------------------------------------------------------------------

def make_star(k: int) -> Tuple[int, List[Edge], str]:
    return k, [(0, i) for i in range(1, k)], f"Star_{k}"


def make_path(k: int) -> Tuple[int, List[Edge], str]:
    return k, [(i, i + 1) for i in range(k - 1)], f"P_{k}"


def make_triple_star(p: int, q: int, r: int) -> Tuple[int, List[Edge], str]:
    """S(p, q, r): spine 0-1-2, p leaves on 0, q leaves on 1, r leaves on 2."""
    k = p + q + r + 3
    edges: List[Edge] = [(0, 1), (1, 2)]
    nxt = 3
    for _ in range(p):
        edges.append((0, nxt))
        nxt += 1
    for _ in range(q):
        edges.append((1, nxt))
        nxt += 1
    for _ in range(r):
        edges.append((2, nxt))
        nxt += 1
    return k, edges, f"S({p},{q},{r})"


def make_balanced_triple_star(k: int) -> Tuple[int, List[Edge], str]:
    if k == 2:
        return make_star(2)
    if k == 3:
        return make_star(3)
    if k == 4:
        return make_path(4)
    p = (k - 3) // 2
    r = (k - 3) - p
    return make_triple_star(r, 0, p)  # S(ceil((k-3)/2), 0, floor((k-3)/2))


def make_balanced_depth2(k: int, m: int) -> Tuple[int, List[Edge], str]:
    """Depth-2 tree of order k with root 0 having degree m (0 root leaves),
    and the remaining k - 1 - m leaves split as evenly as possible among the m hubs."""
    assert m >= 2 and k >= 1 + 2 * m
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
    assert nxt == k
    return k, edges, f"D2_{k}({','.join(map(str, counts))})"


def make_spider(legs: Sequence[int]) -> Tuple[int, List[Edge], str]:
    """Spider with root 0 and leg lengths `legs` (each >= 1)."""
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


def make_balanced_3spider(k: int) -> Tuple[int, List[Edge], str]:
    if k <= 4:
        return make_path(k)
    rem = k - 1
    a = rem // 3
    b = (rem - a) // 2
    c = rem - a - b
    return make_spider([c, b, a])


def make_caterpillar(leaves_per_spine: Sequence[int]) -> Tuple[int, List[Edge], str]:
    """Caterpillar with spine 0-1-...-(s-1) and leaves_per_spine[i] leaves on vertex i."""
    s = len(leaves_per_spine)
    edges: List[Edge] = [(i, i + 1) for i in range(s - 1)]
    nxt = s
    for i, c in enumerate(leaves_per_spine):
        for _ in range(c):
            edges.append((i, nxt))
            nxt += 1
    return nxt, edges, f"Cat({','.join(map(str, leaves_per_spine))})"


def make_cubic_tree(k: int, balanced: bool = True) -> Tuple[int, List[Edge], str]:
    """Tree on even k >= 4 vertices where EVERY internal vertex has degree 3 (ZERO deg-2 vertices!).
    Number of internal vertices I = (k-2)//2, leaves L = (k+2)//2.
    """
    assert k >= 4 and k % 2 == 0
    num_internal = (k - 2) // 2
    edges: List[Edge] = []
    if balanced:
        # Build binary tree on internal vertices, then attach leaves to make all internal deg == 3
        for i in range(1, num_internal):
            edges.append(((i - 1) // 2, i))
    else:
        # Spine of internal vertices (caterpillar with all internal deg 3)
        for i in range(num_internal - 1):
            edges.append((i, i + 1))
    deg = [0] * num_internal
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    nxt = num_internal
    for i in range(num_internal):
        while deg[i] < 3:
            edges.append((i, nxt))
            deg[i] += 1
            nxt += 1
    assert nxt == k
    kind = "BalCubic" if balanced else "CatCubic"
    return k, edges, f"{kind}_{k}"


def make_comb(k: int) -> Tuple[int, List[Edge], str]:
    """Comb P_{k/2} o K_1 (even k) or with one extra leaf (odd k)."""
    s = k // 2
    leaves = [1] * s
    if k % 2 == 1:
        leaves[0] += 1
    return make_caterpillar(leaves)


# ---------------------------------------------------------------------------
# 2. Explicit Closed-Form H_m(S) Packing for Stacked Balanced Triple Stars
# ---------------------------------------------------------------------------

def construct_stacked_balanced_triple_stars_Hn(n: int) -> Tuple[Dict[int, List[Edge]], Dict[int, List[int]]]:
    r"""Construct an exact decomposition of H_n into stacked balanced triple stars
    T_k = S(ceil((k-3)/2), 0, floor((k-3)/2)) for all k in {n, n-2, ..., 2 or 3}.

    Uses the 1-split threshold invariant H_m(S):
      - Core V_core = [lo, hi] induces H_{m-2} (with edge (i,j) iff i+j >= lo+hi)
      - Two adjacent extra vertices (a, b) whose neighborhoods in V_core partition V_core:
          N(a) & V_core = S (prefix [lo, lo + |S| - 1]),
          N(b) & V_core = V_core \ S (suffix [lo + |S|, hi]).
    """
    assert n >= 3
    trees: Dict[int, List[Edge]] = {}
    embeddings: Dict[int, List[int]] = {}

    if n == 3:
        _, e3, _ = make_star(3)
        trees[3] = e3
        embeddings[3] = [2, 0, 1]
        return trees, embeddings
    if n == 4:
        _, e4, _ = make_path(4)
        _, e2, _ = make_star(2)
        trees[4], embeddings[4] = e4, [0, 3, 1, 2]
        trees[2], embeddings[2] = e2, [2, 3]
        return trees, embeddings
    if n == 5:
        # T_5 = S(1,0,1) = P_5, T_3 = Star_3
        _, e5, _ = make_balanced_triple_star(5)  # 0-1-2, 0-3, 2-4
        _, e3, _ = make_star(3)
        # In H_5: 0-4, 1-3, 1-4, 2-3, 2-4, 3-4
        # P_5: 0-4-1-3-2 -> 0:3, 1:1, 2:4, 3:2, 4:0? Wait: spine 0-1-2, leaf 3 on 0, leaf 4 on 2:
        # Map 0->3, 1->1, 2->4, 3->2, 4->0. Edges: (3,1), (1,4), (3,2), (4,0). Left: (2,4), (3,4) = Star_3!
        trees[5], embeddings[5] = e5, [3, 1, 4, 2, 0]
        trees[3], embeddings[3] = e3, [4, 2, 3]
        return trees, embeddings
    if n == 6:
        # T_6 = S(2,0,1), T_4 = P_4, T_2 = K_2
        # Step 1 in H_6: u1=4 (p=2 leaves), m1=1, v1=5 (r=1 leaf: 0)
        # Core = [2, 3], S = {} (empty!), wait: 2, 3 go to u1=4!
        # Then residual on {2,3,4,5} has edges (2,3), (2,5), (3,5), (4,5) = H_4!
        _, e6, _ = make_balanced_triple_star(6)  # S(2,0,1): 0-1-2, 0-3,0-4, 2-5
        _, e4, _ = make_path(4)
        _, e2, _ = make_star(2)
        trees[6], embeddings[6] = e6, [4, 1, 5, 2, 3, 0]
        # Remaining H_4 on [4, 2, 3, 5] -> ordered by deg: 4(1), 2(2), 3(2), 5(3)
        trees[4], embeddings[4] = e4, [4, 5, 2, 3]
        trees[2], embeddings[2] = e2, [3, 5]
        return trees, embeddings

    # General n >= 7:
    # Step 1: Remove T_n = S(R, 0, P) where R = ceil((n-3)/2), P = floor((n-3)/2) from H_n.
    # In make_balanced_triple_star(n): hub 0 has R leaves (indices 3..3+R-1),
    # middle is 1, hub 2 has P leaves (indices 3+R..n-1).
    # Place:
    #   middle 1 -> vertex 1
    #   hub 0 (needs R leaves) -> vertex n-2 (takes R leaves from core [2..n-3])
    #   hub 2 (needs P leaves) -> vertex n-1 (takes 0 + (P-1) leaves from core [2..n-3])
    # Choose the (P-1) core leaves for n-1 to be the PREFIX [2, ..., 2 + P - 2] = S!
    # Then in residual graph H_{n-2}(S):
    #   Core = [2, n-3] (size n-4),
    #   a = n-2 has N(a) & Core = S = [2, 2+P-2] (size P-1),
    #   b = n-1 has N(b) & Core = Core \ S = [2+P-1, n-3] (size R),
    #   edge (a, b) is present!
    P = (n - 3) // 2
    R = (n - 3) - P
    _, en, _ = make_balanced_triple_star(n)
    core_lo, core_hi = 2, n - 3
    s_len = P - 1
    S_prefix = list(range(core_lo, core_lo + s_len))      # size P-1 -> leaves of v1=n-1 (so remain neighbors of a=n-2)
    T_suffix = list(range(core_lo + s_len, core_hi + 1))  # size R   -> leaves of u1=n-2 (so remain neighbors of b=n-1)
    assert len(T_suffix) == R and len(S_prefix) == P - 1

    # Embedding of T_n: [hub0, mid1, hub2, *hub0_leaves, *hub2_leaves]
    emb_n = [n - 2, 1, n - 1] + T_suffix + [0] + S_prefix
    trees[n] = en
    embeddings[n] = emb_n

    # State invariant for H_m(S) (m = n-2, n-4, ...):
    #   Core = [lo, hi] (length m-2) inducing H_{m-2}
    #   a adjacent to prefix [lo, lo + s_a - 1] (length s_a)
    #   b adjacent to suffix [lo + s_a, hi]     (length s_b = m - 2 - s_a)
    #   edge (a, b) present.
    # For odd n: initially m = n-2 = 2P+1, s_a = P-1, s_b = P.
    # For even n: initially m = n-2 = 2P+2, s_a = P-1, s_b = P+1 (Wait! R = P+1, s_a = P-1, s_b = P+1!
    #   WAIT: check even n! For even n, P=(n-3)//2, R=P+1.
    #   At next step m = n-2 = 2P+2: P2 = (m-3)//2 = P-1, R2 = P!
    #   If we instead swap hub0 <-> hub2 in Step 1 for even n:
    #     hub 2 (P leaves) -> n-2 (takes P leaves = suffix)
    #     hub 0 (R = P+1 leaves) -> n-1 (takes 0 + P leaves = prefix)
    #   Then s_a = P, s_b = P! Let's check!)
    if n % 2 == 0:
        # Redo step 1 for even n so s_a = P, s_b = P:
        # hub 0 (R = P+1 leaves) -> n-1 (takes 0 + P leaves = S_prefix)
        # hub 2 (P leaves) -> n-2 (takes P leaves = T_suffix)
        S_prefix = list(range(core_lo, core_lo + P))      # size P
        T_suffix = list(range(core_lo + P, core_hi + 1))  # size P
        assert len(S_prefix) == P and len(T_suffix) == P
        emb_n = [n - 1, 1, n - 2] + [0] + S_prefix + T_suffix
        embeddings[n] = emb_n
        a, b = n - 2, n - 1
        s_a, s_b = P, P
    else:
        a, b = n - 2, n - 1
        s_a, s_b = P - 1, P

    lo, hi = core_lo, core_hi
    m = n - 2

    while m >= 5:
        _, em, _ = make_balanced_triple_star(m)
        Pm = (m - 3) // 2
        Rm = (m - 3) - Pm
        # Check invariant:
        #   Odd m = 2Pm + 3: s_a == Pm, s_b == Pm + 1
        #   Even m = 2Pm + 4: s_a == Pm + 1 == Rm, s_b == Pm + 1 == Rm
        # In BOTH cases:
        #   Vertex `lo` is in S (since s_a >= 1), so `lo` has EXACTLY 2 neighbors: `a` and `hi`!
        #   Vertex `hi` is NOT in S (since s_b >= 1), so `hi` is adjacent to `b` and all of [lo..hi-1]!
        # Embed T_m = S(Rm, 0, Pm):
        #   - middle 1 -> lo
        #   - if odd m: s_a == Pm == Rm.
        #       hub 0 (Rm leaves) -> a: takes S \ {lo} (size s_a - 1) + b (1) = s_a leaves! (a isolated!)
        #       hub 2 (Pm leaves) -> hi: takes (Core \ S) \ {hi} (size s_b - 1 = Pm) leaves!
        #   - if even m: Rm = Pm + 1 = s_a, s_b = Pm + 1.
        #       hub 0 (Rm leaves) -> a: takes S \ {lo} (size s_a - 1) + b (1) = s_a = Rm leaves! (a isolated!)
        #       hub 2 (Pm leaves) -> hi: takes (Core \ S) \ {hi} (size s_b - 1 = Pm) leaves!
        # THEY ARE THE EXACT SAME FORMULA FOR BOTH ODD AND EVEN m!!
        assert s_a == Rm and s_b - 1 == Pm, f"Invariant mismatch at m={m}: s_a={s_a}, s_b={s_b}, Rm={Rm}, Pm={Pm}"
        S_rest = list(range(lo + 1, lo + s_a))        # size s_a - 1
        T_rest = list(range(lo + s_a, hi))            # size s_b - 1
        emb_m = [a, lo, hi] + [b] + S_rest + T_rest
        trees[m] = em
        embeddings[m] = emb_m

        # Update to H_{m-2}(S'):
        #   Isolated: lo, a
        #   New core: [lo+1, hi-1] (length m-4)
        #   New extra pair: (hi, b) — adjacent!
        #     N_res(hi) & new_core = S_rest = [lo+1, lo + s_a - 1] (prefix of size s_a - 1!)
        #     N_res(b)  & new_core = T_rest = [lo + s_a, hi - 1]   (suffix of size s_b - 1!)
        a, b = hi, b
        lo += 1
        hi -= 1
        s_a -= 1
        s_b -= 1
        m -= 2

    if m == 3:
        # Remaining graph on {lo, a, b} has s_a = 0, s_b = 1:
        # edges are (a, b) and (b, lo) -> Star_3 centered at b!
        assert lo == hi and s_a == 0 and s_b == 1
        _, e3, _ = make_star(3)
        trees[3] = e3
        embeddings[3] = [b, a, lo]
    elif m == 4:
        # Remaining graph on {lo, hi, a, b} has s_a = 1, s_b = 1:
        # Core = (lo, hi), a-lo, b-hi, a-b -> 4-cycle lo - hi - b - a - lo!
        assert hi == lo + 1 and s_a == 1 and s_b == 1
        _, e4, _ = make_path(4)
        _, e2, _ = make_star(2)
        trees[4] = e4
        embeddings[4] = [lo, hi, b, a]
        trees[2] = e2
        embeddings[2] = [a, lo]

    return trees, embeddings


# ---------------------------------------------------------------------------
# 3. Fast Exact Bitmask/MRV Backtracking Solver for H_n
# ---------------------------------------------------------------------------

def build_Hn_masks(n: int) -> List[int]:
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if i + j >= n - 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def analyze_tree_for_solver(k: int, edges: Sequence[Edge]):
    """Decompose tree into internal vertices (in DFS order from max-degree root)
    plus leaf counts per internal vertex, plus degree sequence."""
    adj: List[List[int]] = [[] for _ in range(k)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    degs = [len(adj[v]) for v in range(k)]
    deg_seq_desc = tuple(sorted(degs, reverse=True))

    if k == 2:
        return {
            "k": 2,
            "is_star": True,
            "deg_seq": deg_seq_desc,
            "internal_order": [0],
            "parent_idx": [-1],
            "leaf_children": [[1]],
            "internal_req_deg": [1],
            "edges": list(edges),
        }

    # Internal vertices = deg >= 2
    internals = [v for v in range(k) if degs[v] >= 2]
    is_star = (len(internals) == 1)

    # Also prioritize rooting spiders/long trees at a SUPPORT vertex (so forced_support_mask hits pos=0!)
    # Root at highest-degree SUPPORT vertex (fallback to highest-degree internal vertex)
    supports = [v for v in internals if any(degs[w] == 1 for w in adj[v])]
    if supports:
        root = max(supports, key=lambda v: degs[v])
    else:
        root = max(internals, key=lambda v: degs[v])
    order: List[int] = []
    parent_pos: List[int] = []
    visited = [False] * k
    visited[root] = True

    # DFS/BFS order prioritizing highest-degree children first (MRV)
    stack = [(root, -1)]
    while stack:
        u, p_idx = stack.pop()
        my_idx = len(order)
        order.append(u)
        parent_pos.append(p_idx)
        # Push internal neighbors (lowest deg first so highest deg pops first)
        int_nbrs = [w for w in adj[u] if not visited[w] and degs[w] >= 2]
        int_nbrs.sort(key=lambda w: degs[w])
        for w in int_nbrs:
            visited[w] = True
            stack.append((w, my_idx))

    leaf_children: List[List[int]] = []
    for u in order:
        lc = [w for w in adj[u] if degs[w] == 1]
        leaf_children.append(lc)

    # Symmetry breaking: if two internal vertices have the exact same parent and are leaf-stars
    # (no internal children) with the same leaf count, order their host vertices!
    int_child_count = [0] * len(order)
    for idx in range(1, len(order)):
        int_child_count[parent_pos[idx]] += 1

    sym_prev = [-1] * len(order)
    seen_sig: Dict[Tuple[int, int], int] = {}
    for idx in range(1, len(order)):
        if int_child_count[idx] == 0:
            sig = (parent_pos[idx], len(leaf_children[idx]))
            if sig in seen_sig:
                sym_prev[idx] = seen_sig[sig]
            seen_sig[sig] = idx

    return {
        "k": k,
        "is_star": is_star,
        "deg_seq": deg_seq_desc,
        "internal_order": order,
        "parent_idx": parent_pos,
        "leaf_children": leaf_children,
        "internal_req_deg": [degs[u] for u in order],
        "sym_prev": sym_prev,
        "edges": list(edges),
    }


def _check_residual_feasibility(
    n: int,
    adj: List[int],
    rem_specs: Sequence[dict],
) -> bool:
    """100% SOUND necessary conditions for packing rem_specs into adj."""
    if not rem_specs:
        return True
    degs = [a.bit_count() for a in adj]
    degs_nz = sorted((d for d in degs if d > 0), reverse=True)
    next_k = rem_specs[0]["k"]
    if len(degs_nz) < next_k:
        return False

    # 1. Next tree degree sequence dominance
    req = rem_specs[0]["deg_seq"]
    for i in range(next_k):
        if degs_nz[i] < req[i]:
            return False

    # 2. Max degree dominance for ALL remaining trees (fast!)
    max_d = degs_nz[0]
    for sp in rem_specs:
        if sp["deg_seq"][0] > max_d:
            return False

    # 3. Vertex-incidence capacity inequality for prefixes of remaining trees:
    #    sum_v min(s, deg(v)) >= sum_{i < s} k_i
    t = len(rem_specs)
    cum_k = 0
    for s in range(1, t + 1):
        cum_k += rem_specs[s - 1]["k"]
        cap = 0
        for d in degs_nz:
            cap += d if d < s else s
        if cap < cum_k:
            return False

    # 4. Connected component size >= next_k
    visited = 0
    best_comp = 0
    for v in range(n):
        if adj[v] and not (visited & (1 << v)):
            comp = 1 << v
            frontier = 1 << v
            while frontier:
                nxt_f = 0
                f = frontier
                while f:
                    lb = f & -f
                    u = lb.bit_length() - 1
                    f ^= lb
                    nxt_f |= adj[u]
                nxt_f &= ~comp
                comp |= nxt_f
                frontier = nxt_f
            visited |= comp
            sz = comp.bit_count()
            if sz > best_comp:
                best_comp = sz
                if best_comp >= next_k:
                    break
    if best_comp < next_k:
        return False

    return True


def _hall_check_leaves(support_masks: List[int], demands: List[int]) -> bool:
    """Fast sound necessary check (+ exact Hall check for <= 5 support vertices with demand > 0)."""
    active = [(m, d) for m, d in zip(support_masks, demands) if d > 0]
    r = len(active)
    if r == 0:
        return True
    tot = sum(d for _, d in active)
    union_all = 0
    for m, d in active:
        if m.bit_count() < d:
            return False
        union_all |= m
    if union_all.bit_count() < tot:
        return False
    if r <= 5:
        # Exact Hall check over all subsets
        for sub in range(1, (1 << r) - 1):
            u = 0
            req = 0
            for i in range(r):
                if sub & (1 << i):
                    u |= active[i][0]
                    req += active[i][1]
            if u.bit_count() < req:
                return False
    return True


def solve_fishburn_packing(
    n: int,
    trees_by_k: Dict[int, List[Edge]],
    *,
    exact: bool = False,
    time_limit: float = 10.0,
    node_limit: Optional[int] = None,
    max_leaf_samples: int = 4,
    rng_seed: int = 42,
    randomize: bool = False,
    heur_mode: int = 0,
) -> Tuple[str, Optional[Dict[int, Dict[int, int]]], dict]:
    """Search for an exact decomposition of H_n into trees_by_k (same-parity orders).

    Returns (status, embeddings, stats) where status is:
      - 'SAT'     : found and verified packing
      - 'UNSAT'   : PROVEN impossible (only returned when exact=True and search completes!)
      - 'TIMEOUT' : time/node limit reached (or non-exact search exhausted sampled branches)
    """
    t0 = time.perf_counter()
    orders = sorted(trees_by_k.keys(), reverse=True)
    specs = [analyze_tree_for_solver(k, trees_by_k[k]) for k in orders]
    adj = build_Hn_masks(n)
    rng = random.Random(rng_seed)

    stats = {"nodes": 0, "steps": 0, "leaf_checks": 0, "timed_out": False}
    solution: Dict[int, Dict[int, int]] = {}

    # Memoization of failed residual graph states (only safe in exact mode!)
    dead_states = set() if exact else None

    def check_limits() -> bool:
        stats["steps"] += 1
        if stats["timed_out"]:
            return True
        if node_limit is not None and (stats["nodes"] >= node_limit or stats["steps"] >= node_limit * 60):
            stats["timed_out"] = True
            return True
        if (stats["steps"] & 255) == 0 and time.perf_counter() - t0 > time_limit:
            stats["timed_out"] = True
            return True
        return False

    def recurse_tree(tree_idx: int, cur_adj: List[int]) -> bool:
        if check_limits():
            return False

        if tree_idx == len(specs):
            return all(a == 0 for a in cur_adj)

        stats["nodes"] += 1
        if not _check_residual_feasibility(n, cur_adj, specs[tree_idx:]):
            return False

        if dead_states is not None:
            state_key = (tree_idx, tuple(cur_adj))
            if state_key in dead_states:
                return False

        sp = specs[tree_idx]
        k = sp["k"]
        degs = [a.bit_count() for a in cur_adj]
        next_is_star = (tree_idx + 1 < len(specs) and specs[tree_idx + 1]["is_star"])
        next_max_deg = specs[tree_idx + 1]["deg_seq"][0] if tree_idx + 1 < len(specs) else 0

        # Base case: last tree (must match remaining edges exactly!)
        if tree_idx == len(specs) - 1:
            rem_edges = []
            active_verts = [v for v in range(n) if cur_adj[v] != 0]
            if len(active_verts) != k:
                if dead_states is not None:
                    dead_states.add((tree_idx, tuple(cur_adj)))
                return False
            for u in active_verts:
                m = cur_adj[u] >> (u + 1)
                v = u + 1
                while m:
                    lb = m & -m
                    off = lb.bit_length() - 1
                    rem_edges.append((u, v + off))
                    m ^= lb
            if len(rem_edges) != k - 1:
                if dead_states is not None:
                    dead_states.add((tree_idx, tuple(cur_adj)))
                return False
            v_to_loc = {v: i for i, v in enumerate(active_verts)}
            loc_edges = [(v_to_loc[u], v_to_loc[v]) for u, v in rem_edges]
            if not ic.verify_is_tree(k, loc_edges).ok:
                if dead_states is not None:
                    dead_states.add((tree_idx, tuple(cur_adj)))
                return False
            iso = ic.find_tree_isomorphism(k, sp["edges"], k, loc_edges)
            if iso is not None:
                solution[k] = {u: active_verts[iso[u]] for u in range(k)}
                return True
            if dead_states is not None:
                dead_states.add((tree_idx, tuple(cur_adj)))
            return False

        # Fast path for STAR S_k
        if sp["is_star"]:
            root_t = sp["internal_order"][0]
            leaf_ts = sp["leaf_children"][0]
            need = k - 1
            cands = [v for v in range(n) if degs[v] >= need]
            if randomize:
                cands.sort(key=lambda v: (degs[v], rng.random()))
            else:
                cands.sort(key=lambda v: (degs[v], -v))
            for h in cands:
                nbrs = []
                m = cur_adj[h]
                while m:
                    lb = m & -m
                    nbrs.append(lb.bit_length() - 1)
                    m ^= lb
                nbrs.sort(key=lambda v: (degs[v], v))
                if len(nbrs) == need:
                    chosen_sets = [nbrs]
                elif exact:
                    import itertools
                    chosen_sets = list(itertools.combinations(nbrs, need))
                else:
                    chosen_sets = [nbrs[:need]]
                    if len(nbrs) > need:
                        chosen_sets.append(nbrs[-need:])
                        for _ in range(max_leaf_samples):
                            tmp = nbrs[:]
                            rng.shuffle(tmp)
                            chosen_sets.append(tmp[:need])
                for chosen in chosen_sets:
                    nxt_adj = cur_adj[:]
                    cmask = 0
                    for w in chosen:
                        cmask |= 1 << w
                        nxt_adj[w] ^= 1 << h
                    nxt_adj[h] ^= cmask
                    if recurse_tree(tree_idx + 1, nxt_adj):
                        emb = {root_t: h}
                        for lt, hv in zip(leaf_ts, chosen):
                            emb[lt] = hv
                        solution[k] = emb
                        return True
                    if stats["timed_out"]:
                        return False
            if dead_states is not None:
                dead_states.add((tree_idx, tuple(cur_adj)))
            return False

        # General tree: place internal vertices first, then assign leaves!
        int_order = sp["internal_order"]
        par_idx = sp["parent_idx"]
        leaf_ch = sp["leaf_children"]
        req_deg = sp["internal_req_deg"]
        sym_prev = sp["sym_prev"]
        num_int = len(int_order)

        placed = [-1] * num_int

        active_mask = 0
        for v in range(n):
            if cur_adj[v]:
                active_mask |= 1 << v
        active_cnt = active_mask.bit_count()
        spanning_active = (active_cnt == k)
        forced_support_mask = 0
        if spanning_active:
            for v in range(n):
                if degs[v] == 1:
                    forced_support_mask |= cur_adj[v]

        def assign_leaves_and_continue(used_mask: int) -> bool:
            stats["leaf_checks"] += 1
            avail_mask = active_mask & ~used_mask

            # Fast sound lookahead: check if SOME vertex can still reach next_max_deg after this tree!
            # Any placed internal vertex i ends with degs[placed[i]] - req_deg[i];
            # Any avail vertex ends with degs[v] - 1 (if used as leaf) or degs[v] (if unused).
            max_rem_d = 0
            for i in range(num_int):
                rd_left = degs[placed[i]] - req_deg[i]
                if rd_left > max_rem_d:
                    max_rem_d = rd_left
            if max_rem_d < next_max_deg:
                # Check if any avail vertex can achieve next_max_deg
                m_av = avail_mask
                best_av = 0
                while m_av:
                    lb = m_av & -m_av
                    vv = lb.bit_length() - 1
                    m_av ^= lb
                    d_after = degs[vv] - (1 if spanning_active else 0)
                    if d_after > best_av:
                        best_av = d_after
                if best_av < next_max_deg:
                    return False

            sup_indices = [i for i in range(num_int) if leaf_ch[i]]
            sup_masks = [cur_adj[placed[i]] & avail_mask for i in sup_indices]
            demands = [len(leaf_ch[i]) for i in sup_indices]

            if spanning_active:
                union_m = 0
                for sm in sup_masks:
                    union_m |= sm
                if union_m != avail_mask:
                    return False

            if not _hall_check_leaves(sup_masks, demands):
                return False

            r = len(sup_indices)
            chosen_for_sup: List[List[int]] = [[] for _ in range(r)]
            found_count = 0
            limit_here = 10**9 if exact else max_leaf_samples

            if spanning_active:
                avail_verts = []
                m = avail_mask
                while m:
                    lb = m & -m
                    avail_verts.append(lb.bit_length() - 1)
                    m ^= lb
                elig = []
                for v in avail_verts:
                    opts = [j for j in range(r) if (sup_masks[j] >> v) & 1]
                    elig.append((len(opts), degs[v], v, opts))
                elig.sort()
                rem_dem = demands[:]
                suf_cap = [[0] * (len(elig) + 1) for _ in range(r)]
                for pos in range(len(elig) - 1, -1, -1):
                    v_opts = elig[pos][3]
                    for j in range(r):
                        suf_cap[j][pos] = suf_cap[j][pos + 1]
                    for j in v_opts:
                        suf_cap[j][pos] += 1

                def bt_span(pos: int) -> bool:
                    nonlocal found_count
                    if check_limits():
                        return False
                    if pos == len(elig):
                        found_count += 1
                        nxt_adj = cur_adj[:]
                        for i in range(1, num_int):
                            u_h = placed[par_idx[i]]
                            v_h = placed[i]
                            nxt_adj[u_h] ^= 1 << v_h
                            nxt_adj[v_h] ^= 1 << u_h
                        for j, i in enumerate(sup_indices):
                            u_h = placed[i]
                            for lv in chosen_for_sup[j]:
                                nxt_adj[u_h] ^= 1 << lv
                                nxt_adj[lv] ^= 1 << u_h
                        if recurse_tree(tree_idx + 1, nxt_adj):
                            emb = {int_order[i]: placed[i] for i in range(num_int)}
                            for j, i in enumerate(sup_indices):
                                for lt, lv in zip(leaf_ch[i], chosen_for_sup[j]):
                                    emb[lt] = lv
                            solution[k] = emb
                            return True
                        return False

                    for j in range(r):
                        if rem_dem[j] > suf_cap[j][pos]:
                            return False
                    _, _, v, opts = elig[pos]
                    if not exact and len(opts) > 1:
                        if randomize:
                            opts = opts[:]
                            rng.shuffle(opts)
                        else:
                            opts = sorted(opts, key=lambda j: (-rem_dem[j], -degs[placed[sup_indices[j]]]))
                    for j in opts:
                        if rem_dem[j] > 0:
                            rem_dem[j] -= 1
                            chosen_for_sup[j].append(v)
                            if bt_span(pos + 1):
                                return True
                            chosen_for_sup[j].pop()
                            rem_dem[j] += 1
                            if found_count >= limit_here or stats["timed_out"]:
                                return False
                    return False

                return bt_span(0)
            else:
                sup_order = sorted(range(r), key=lambda j: (sup_masks[j].bit_count() - demands[j], -demands[j]))

                def bt_nonspan(ord_pos: int, cur_avail: int) -> bool:
                    nonlocal found_count
                    if check_limits():
                        return False
                    if ord_pos == r:
                        found_count += 1
                        nxt_adj = cur_adj[:]
                        for i in range(1, num_int):
                            u_h = placed[par_idx[i]]
                            v_h = placed[i]
                            nxt_adj[u_h] ^= 1 << v_h
                            nxt_adj[v_h] ^= 1 << u_h
                        for j, i in enumerate(sup_indices):
                            u_h = placed[i]
                            for lv in chosen_for_sup[j]:
                                nxt_adj[u_h] ^= 1 << lv
                                nxt_adj[lv] ^= 1 << u_h
                        if recurse_tree(tree_idx + 1, nxt_adj):
                            emb = {int_order[i]: placed[i] for i in range(num_int)}
                            for j, i in enumerate(sup_indices):
                                for lt, lv in zip(leaf_ch[i], chosen_for_sup[j]):
                                    emb[lt] = lv
                            solution[k] = emb
                            return True
                        return False

                    j = sup_order[ord_pos]
                    dem = demands[j]
                    cand_mask = sup_masks[j] & cur_avail
                    if cand_mask.bit_count() < dem:
                        return False
                    cands_v = []
                    m = cand_mask
                    while m:
                        lb = m & -m
                        cands_v.append(lb.bit_length() - 1)
                        m ^= lb
                    if randomize:
                        # Bias toward low-deg vertices with jitter
                        cands_v.sort(key=lambda v: (degs[v] + rng.uniform(0, 2.5)))
                    else:
                        cands_v.sort(key=lambda v: (degs[v], v))

                    picked: List[int] = []

                    def pick_combo(start_i: int, need_left: int, pick_mask: int) -> bool:
                        if need_left == 0:
                            chosen_for_sup[j] = picked[:]
                            return bt_nonspan(ord_pos + 1, cur_avail & ~pick_mask)
                        if len(cands_v) - start_i < need_left:
                            return False
                        for idx in range(start_i, len(cands_v) - need_left + 1):
                            v = cands_v[idx]
                            picked.append(v)
                            if pick_combo(idx + 1, need_left - 1, pick_mask | (1 << v)):
                                return True
                            picked.pop()
                            if found_count >= limit_here or stats["timed_out"]:
                                return False
                        return False

                    return pick_combo(0, dem, 0)

                return bt_nonspan(0, avail_mask)

        # Precompute last_int_child[i] for O(1) open-slot dead-vertex forward checking (100% SOUND!)
        last_int_child = [-1] * num_int
        for i in range(1, num_int):
            p_i = par_idx[i]
            if i > last_int_child[p_i]:
                last_int_child[p_i] = i

        def place_internal(pos: int, used_mask: int) -> bool:
            if check_limits():
                return False
            if pos == num_int:
                if forced_support_mask:
                    sup_placed_mask = 0
                    for i in range(num_int):
                        if leaf_ch[i]:
                            sup_placed_mask |= 1 << placed[i]
                    if (forced_support_mask & ~sup_placed_mask) != 0:
                        return False
                return assign_leaves_and_continue(used_mask)

            # 100% SOUND PRUNING #0 (dead-vertex forward check when spanning_active):
            # Any unplaced active vertex w must still have at least one neighbor in
            # (avail | open_placed_mask), where open_placed_mask = placed[i] (i < pos) that
            # still have either leaves or an unplaced internal child >= pos!
            if spanning_active and pos > 0:
                avail_now = active_mask & ~used_mask
                open_placed = 0
                for i in range(pos):
                    if leaf_ch[i] or last_int_child[i] >= pos:
                        open_placed |= 1 << placed[i]
                reach = avail_now | open_placed
                mm_av = avail_now
                while mm_av:
                    lb = mm_av & -mm_av
                    w = lb.bit_length() - 1
                    mm_av ^= lb
                    if (cur_adj[w] & reach) == 0:
                        return False

            rdeg = req_deg[pos]
            p = par_idx[pos]
            if p == -1:
                cand_mask = active_mask & ~used_mask
            else:
                cand_mask = cur_adj[placed[p]] & ~used_mask

            # 100% SOUND PRUNING #1: if spanning_active and pos is NOT a support vertex,
            # it CANNOT take any vertex in forced_support_mask (e.g. n-1 in H_n)!
            is_sup_pos = bool(leaf_ch[pos])
            if forced_support_mask and not is_sup_pos:
                cand_mask &= ~forced_support_mask

            # 100% SOUND PRUNING #2 (next_max_deg preservation):
            if next_max_deg > 0:
                already_ok = False
                for i in range(pos):
                    if degs[placed[i]] - req_deg[i] >= next_max_deg:
                        already_ok = True
                        break
                if not already_ok:
                    min_drop_unplaced = 1 if spanning_active else 0
                    surv_mask = 0
                    m_u = active_mask & ~used_mask
                    while m_u:
                        lb = m_u & -m_u
                        u = lb.bit_length() - 1
                        m_u ^= lb
                        if degs[u] - min_drop_unplaced >= next_max_deg:
                            surv_mask |= 1 << u
                    if surv_mask == 0:
                        return False
                    if surv_mask.bit_count() == 1:
                        only_u = surv_mask.bit_length() - 1
                        if degs[only_u] - rdeg < next_max_deg:
                            cand_mask &= ~(1 << only_u)

            cands = []
            m = cand_mask
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                m ^= lb
                if degs[v] >= rdeg:
                    if sym_prev[pos] != -1 and v < placed[sym_prev[pos]]:
                        continue
                    cands.append(v)

            if randomize:
                if pos == 0 and forced_support_mask and heur_mode != 2:
                    cands.sort(key=lambda v: (0 if (forced_support_mask >> v) & 1 else 1, -degs[v] + rng.uniform(0, 4.5)))
                elif heur_mode == 2:
                    rng.shuffle(cands)
                elif heur_mode == 1 or (next_is_star and heur_mode == 0):
                    cands.sort(key=lambda v: abs(degs[v] - rdeg) + rng.uniform(0, 5.0))
                elif rdeg <= 3 and not is_sup_pos:
                    cands.sort(key=lambda v: degs[v] + rng.uniform(0, 4.0))
                else:
                    cands.sort(key=lambda v: -degs[v] + rng.uniform(0, 5.0))
            else:
                if pos == 0 and forced_support_mask:
                    cands.sort(key=lambda v: (0 if (forced_support_mask >> v) & 1 else 1, -degs[v], -v))
                elif next_is_star and heur_mode == 1:
                    cands.sort(key=lambda v: (abs(degs[v] - rdeg), degs[v], v))
                elif rdeg <= 3 and not is_sup_pos:
                    cands.sort(key=lambda v: (degs[v], v))
                else:
                    cands.sort(key=lambda v: (-degs[v], -v))

            for v in cands:
                placed[pos] = v
                if place_internal(pos + 1, used_mask | (1 << v)):
                    return True
                if stats["timed_out"]:
                    return False
            placed[pos] = -1
            return False

        if place_internal(0, 0):
            return True

        if dead_states is not None:
            dead_states.add((tree_idx, tuple(cur_adj)))
        return False

    ok = recurse_tree(0, adj)
    stats["elapsed"] = time.perf_counter() - t0
    if ok:
        return "SAT", solution, stats
    if exact and not stats["timed_out"]:
        return "UNSAT", None, stats
    return "TIMEOUT", None, stats


def solve_with_restarts(
    n: int,
    trees_by_k: Dict[int, List[Edge]],
    *,
    num_restarts: int = 18,
    nodes_per_restart: int = 600,
    total_time_limit: float = 3.0,
) -> Tuple[str, Optional[Dict[int, Dict[int, int]]], dict]:
    """Run deterministic guided search + randomized node-limited restarts."""
    t0 = time.perf_counter()
    tot_nodes = 0
    # Attempt 0 & 1: deterministic (high-deg and low-deg star-friendly modes)
    for hm in (0, 1):
        st, sol, stats = solve_fishburn_packing(
            n, trees_by_k, exact=False, time_limit=min(0.25, total_time_limit),
            node_limit=nodes_per_restart, max_leaf_samples=3, rng_seed=hm, randomize=False, heur_mode=hm
        )
        tot_nodes += stats["nodes"]
        if st == "SAT":
            stats["elapsed"] = time.perf_counter() - t0
            stats["total_nodes"] = tot_nodes
            return st, sol, stats
    # Randomized restarts cycling across all 3 heuristic modes (high-bias, star-low-bias, pure-shuffle)
    for r in range(1, num_restarts + 1):
        rem_t = total_time_limit - (time.perf_counter() - t0)
        if rem_t <= 0.02:
            break
        nlim = nodes_per_restart * (2 if r > num_restarts // 2 else 1)
        st, sol, stats = solve_fishburn_packing(
            n, trees_by_k, exact=False, time_limit=min(0.4, rem_t),
            node_limit=nlim, max_leaf_samples=3 if r % 2 == 1 else 6,
            rng_seed=1000 * r + n * 17, randomize=True, heur_mode=r % 3
        )
        tot_nodes += stats["nodes"]
        if st == "SAT":
            stats["elapsed"] = time.perf_counter() - t0
            stats["total_nodes"] = tot_nodes
            return st, sol, stats
    return "TIMEOUT", None, {"elapsed": time.perf_counter() - t0, "nodes": tot_nodes}


def verify_Hn_packing(n: int, trees_by_k: Dict[int, List[Edge]], embeddings: Dict[int, object]) -> ic.VerificationResult:
    _, hk_edges = ic.fishburn_half_complete(n)
    graphs = {k: (k, es) for k, es in trees_by_k.items()}
    return ic.verify_packing(
        host_n=n,
        host_edges=hk_edges,
        graphs=graphs,
        embeddings=embeddings,
        exact_decomposition=True,
        require_trees=True,
    )


# ---------------------------------------------------------------------------
# 4. Run Test Suites
# ---------------------------------------------------------------------------

def run_suite_1_stacked_triple_stars():
    print("=" * 78)
    print("SUITE 1: Stacked Balanced Triple Stars S(ceil((k-3)/2), 0, floor((k-3)/2)) in H_n")
    print("=" * 78)
    odd_ns = list(range(7, 30, 2))
    even_ns = list(range(8, 29, 2))
    all_ok = True
    for label, ns in [("ODD", odd_ns), ("EVEN", even_ns)]:
        t0 = time.perf_counter()
        passed = 0
        for n in ns:
            trees, embs = construct_stacked_balanced_triple_stars_Hn(n)
            res = verify_Hn_packing(n, trees, embs)
            if not res.ok:
                print(f"  [FAIL] {label} n={n}: {res.errors}")
                all_ok = False
            else:
                passed += 1
        dt = time.perf_counter() - t0
        print(f"  {label} n={ns[0]}..{ns[-1]} ({passed}/{len(ns)} VERIFIED via independent_checker): "
              f"{'ALL PASS' if passed == len(ns) else 'FAIL'} ({dt:.3f}s)")
    return all_ok


def build_adversarial_suites() -> List[Tuple[str, int, Dict[int, List[Edge]], str]]:
    """Construct diverse adversarial same-parity sequences for Fishburn H_n."""
    cases = []

    def add_case(cat: str, n: int, seq_fn):
        trees: Dict[int, List[Edge]] = {}
        names = []
        for k in range(n, 1, -2):
            kk, es, nm = seq_fn(k, n)
            assert kk == k
            trees[k] = es
            names.append(nm)
        desc = " + ".join(names[:4]) + (" + ..." if len(names) > 4 else "")
        cases.append((cat, n, trees, desc))

    # 1. Alternating balanced triple stars + stars (violates Txena h* padding!)
    for n in [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]:
        add_case("AltTriple+Star", n, lambda k, nn: make_star(k) if ((nn - k) // 2) % 2 == 1 and k >= 5 else make_balanced_triple_star(k))

    # 2. Top balanced triple star + (h*-1) stars + balanced triple stars (just below Txena threshold!)
    for n in [11, 13, 15, 17, 19, 21, 23, 25]:
        p = (n - 3) // 2
        e = max(0, p - 1)
        h_star = (e + 1) // 2
        def fn_txena_sub(k, nn, hs=h_star):
            step = (nn - k) // 2
            if step == 0:
                return make_balanced_triple_star(k)
            if 1 <= step <= hs - 1 and k >= 5:
                return make_star(k)
            return make_balanced_triple_star(k)
        add_case("SubTxenaStars", n, fn_txena_sub)

    # 3. Stacked S(p, 1, p) (ZERO deg-2 vertices!) & paired with stars
    for n in [10, 12, 14, 16, 18, 20]:
        add_case("StackedS(p,1,p)", n, lambda k, nn: make_triple_star((k-4)//2, 1, (k-4)//2) if k >= 8 else (make_path(k) if k <= 4 else make_triple_star(1, 1, 1)))
        add_case("S(p,1,p)+Stars", n, lambda k, nn: make_triple_star((k-4)//2, 1, (k-4)//2) if k == nn else make_star(k))

    # 4. Generalized 2-step-failing k=10 cases: balanced 3-spiders (L,L,L) + stars / spiders / paths
    for n in [10, 12, 13, 14, 15, 16, 17, 18, 19, 20]:
        add_case("3Spider+Stars", n, lambda k, nn: make_balanced_3spider(k) if k == nn else make_star(k))
        add_case("Stacked3Spiders", n, lambda k, nn: make_balanced_3spider(k))
        add_case("Alt3Spider+Star", n, lambda k, nn: make_star(k) if ((nn - k) // 2) % 2 == 1 and k >= 5 else make_balanced_3spider(k))

    # 5. Balanced m-way depth-2 trees (m = 3, 4, 5, 6; NO deg-2 vertices when leaves >= 2/hub!)
    for n in [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]:
        def d2_fn(k, nn):
            if k <= 4:
                return make_path(k) if k == 4 else make_star(k)
            if k <= 6:
                return make_balanced_triple_star(k)
            m = min(max(3, (k - 1) // 3), 5)
            while k < 1 + 2 * m:
                m -= 1
            return make_balanced_depth2(k, m)
        add_case("StackedDepth2", n, d2_fn)
        add_case("Depth2+Stars", n, lambda k, nn, f=d2_fn: f(k, nn) if k == nn else make_star(k))
        add_case("AltDepth2+Star", n, lambda k, nn, f=d2_fn: make_star(k) if ((nn - k) // 2) % 2 == 1 and k >= 5 else f(k, nn))

    # 6. Hard caterpillars: (3,0,1,0,1) generalized, dumbbells (p,0,0,r), (2,2,2t+1,2,2)
    for n in [10, 12, 14, 16, 18, 20]:
        def cat_hard(k, nn):
            if k <= 4:
                return make_path(k) if k == 4 else make_star(k)
            if k == 6:
                return make_caterpillar([2, 0, 1])
            if k == 8:
                return make_caterpillar([2, 0, 2, 0])
            # (k-7, 0, 1, 0, 1) — generalizes the k=10 2-step failure (3,0,1,0,1)!
            return make_caterpillar([k - 7, 0, 1, 0, 1])
        add_case("HardCat+Stars", n, lambda k, nn, f=cat_hard: f(k, nn) if k == nn else make_star(k))
        add_case("StackedHardCat", n, cat_hard)
        # Dumbbell (p, 0, 0, r)
        def dumb(k, nn):
            if k <= 4:
                return make_path(k) if k == 4 else make_star(k)
            p = (k - 4) // 2
            r = (k - 4) - p
            return make_caterpillar([p, 0, 0, r]) if p >= 1 else make_balanced_triple_star(k)
        add_case("StackedDumbbell", n, dumb)
        add_case("Dumbbell+Stars", n, lambda k, nn, f=dumb: f(k, nn) if k == nn else make_star(k))

    # 7. Cubic trees (ALL internal vertices degree 3, ZERO deg-2 vertices!) + Stars / Stacked
    for n in [10, 12, 14, 16, 18, 20]:
        add_case("BalCubic+Stars", n, lambda k, nn: make_cubic_tree(k, True) if k == nn else make_star(k))
        add_case("StackedBalCubic", n, lambda k, nn: make_cubic_tree(k, True) if k >= 4 else make_star(k))
        add_case("AltBalCubic+Star", n, lambda k, nn: make_star(k) if ((nn - k) // 2) % 2 == 1 and k >= 6 else (make_cubic_tree(k, True) if k >= 4 else make_star(k)))

    # 8. Prop-2-inspired star sandwiches: hard_n + stars + S(2,0,2) + ...
    for n in [11, 13, 15, 17, 19, 21, 23, 25]:
        def sandwich(k, nn):
            if k == nn:
                return make_balanced_triple_star(k)
            if k == 7:
                return make_triple_star(2, 0, 2)
            return make_star(k)
        add_case("StarSandwich", n, sandwich)

    # 9. Low-alpha / path-like mixtures (combs + stars, paths + balanced triple stars)
    for n in [10, 12, 14, 16, 18, 20]:
        add_case("StackedCombs", n, lambda k, nn: make_comb(k) if k >= 4 else make_star(k))
        add_case("Triple+Paths", n, lambda k, nn: make_balanced_triple_star(k) if k == nn else make_path(k))
        add_case("AltTriple+Path", n, lambda k, nn: make_path(k) if ((nn - k) // 2) % 2 == 1 else make_balanced_triple_star(k))

    return cases


def run_suite_2_adversarial(only_cats: Optional[set] = None):
    print("\n" + "=" * 78)
    print("SUITE 2: Adversarial Same-Parity Stress Test on Fishburn H_n")
    print("=" * 78)
    cases = build_adversarial_suites()
    if only_cats:
        cases = [c for c in cases if c[0] in only_cats]
    by_cat: Dict[str, List[Tuple[int, str, float]]] = {}
    hard_timeouts = []
    unsat_found = []

    for cat, n, trees, desc in cases:
        status, sol, stats = solve_with_restarts(
            n, trees, num_restarts=16, nodes_per_restart=500, total_time_limit=1.5
        )
        if status == "SAT":
            res = verify_Hn_packing(n, trees, sol)
            assert res.ok, f"VERIFIER REJECTED {cat} n={n}: {res.errors}"
        else:
            # Escalate with more restarts
            status, sol, stats = solve_with_restarts(
                n, trees, num_restarts=40, nodes_per_restart=1500, total_time_limit=4.0
            )
            if status == "SAT":
                res = verify_Hn_packing(n, trees, sol)
                assert res.ok, f"VERIFIER REJECTED {cat} n={n}: {res.errors}"
            elif n <= 14:
                status, sol, stats = solve_fishburn_packing(n, trees, exact=True, time_limit=8.0)
                if status == "SAT":
                    res = verify_Hn_packing(n, trees, sol)
                    assert res.ok, f"VERIFIER REJECTED {cat} n={n}: {res.errors}"
        by_cat.setdefault(cat, []).append((n, status, stats["elapsed"]))
        if status == "UNSAT":
            unsat_found.append((cat, n, desc, trees))
            print(f"  !!! EXACT UNSAT FOUND !!! {cat} n={n}: {desc}", flush=True)
        elif status != "SAT":
            hard_timeouts.append((cat, n, desc, stats["elapsed"]))
            print(f"  [TIMEOUT] {cat} n={n} ({stats['elapsed']:.2f}s, nodes={stats['nodes']}): {desc}", flush=True)

    print("\nSummary by adversarial family:")
    for cat, rows in by_cat.items():
        sat_ns = [n for n, st, _ in rows if st == "SAT"]
        to_ns = [n for n, st, _ in rows if st == "TIMEOUT"]
        un_ns = [n for n, st, _ in rows if st == "UNSAT"]
        tot_t = sum(t for _, _, t in rows)
        print(f"  {cat:<18}: {len(sat_ns):2d}/{len(rows):2d} SAT (max n={max(sat_ns) if sat_ns else '-'})"
              f"  TIMEOUT={to_ns}  UNSAT={un_ns}  ({tot_t:.2f}s)")

    return unsat_found, hard_timeouts


if __name__ == "__main__":
    only = None
    if "--only-hard" in sys.argv:
        only = {"3Spider+Stars", "Depth2+Stars", "HardCat+Stars", "BalCubic+Stars", "AltBalCubic+Star"}
    ok1 = run_suite_1_stacked_triple_stars()
    unsats, timeouts = run_suite_2_adversarial(only_cats=only)
    print("\n" + "=" * 78)
    print(f"DONE: Suite 1={'PASS' if ok1 else 'FAIL'}, Suite 2 UNSAT={len(unsats)}, TIMEOUT={len(timeouts)}")
    print("=" * 78)
