"""Rainbow Leaf-Arc & Multi-Degree Vertex-Swap Packing Engine for Erdős Problem #743.

Implements BOTH bottom-up inductive embedding engines from `theory/IDEAS.md` §2.2:
  1. Exact & heuristic Bottom-Up Rainbow Leaf-Arc Embedding in K_{n-1} -> K_n.
  2. Exact & heuristic Bottom-Up Multi-Degree Vertex-Swap Embedding in K_{n-1} -> K_n.
  3. Exact maintenance and verification of the colored leaf-arc digraph L_{n-1}
     (including k=2 where both endpoints are leaves, and exact bundle updates).
  4. Root symmetry breaking, skeleton-first + MRV leaf-child solver, Hall/flow pruning,
     exact failure diagnosis (out-degree, head collision, acyclicity, color conflict),
     and multi-step exact backtracking over reachable states for small n.
  5. Mandatory verification hook into `verify/independent_checker.py`.
"""

from __future__ import annotations

from collections import Counter, deque
from dataclasses import dataclass, field
import os
import random
import sys
from typing import Any, Callable, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

# Ensure repo root is on sys.path so `verify.independent_checker` imports cleanly
_REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if _REPO_ROOT not in sys.path:
    sys.path.insert(0, _REPO_ROOT)

from verify import independent_checker as ic

Edge = Tuple[int, int]


# ---------------------------------------------------------------------------
# 1. Tree Constructors & Class Utilities
# ---------------------------------------------------------------------------


def canonical_edge(u: int, v: int) -> Edge:
    return (u, v) if u < v else (v, u)


def make_star(k: int) -> List[Edge]:
    """Star S_k on 0..k-1 with center 0."""
    return [(0, i) for i in range(1, k)]


def make_path(k: int) -> List[Edge]:
    """Path P_k on 0..k-1."""
    return [(i, i + 1) for i in range(k - 1)]


def make_triple_star(p: int, q: int, r: int) -> List[Edge]:
    """Triple star S(p, q, r): spine 0-1-2 with p leaves on 0, q on 1, r on 2.
    Order is p + q + r + 3.
    """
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
    return edges


def make_balanced_triple_star(k: int) -> List[Edge]:
    """T_k = S(ceil((k-3)/2), 0, floor((k-3)/2)) for k >= 4; S_k for k <= 3."""
    if k <= 3:
        return make_star(k)
    p = (k - 2) // 2  # ceil((k-3)/2)
    r = (k - 3) // 2  # floor((k-3)/2)
    return make_triple_star(p, 0, r)


def make_depth2_tree(branch_leaf_counts: Sequence[int], root_leaves: int = 0) -> List[Edge]:
    """Depth-2 tree with center 0, `root_leaves` direct leaves, and one child hub
    per entry `a` in `branch_leaf_counts`, each having `a` leaves.
    """
    edges: List[Edge] = []
    nxt = 1
    for _ in range(root_leaves):
        edges.append((0, nxt))
        nxt += 1
    for a in branch_leaf_counts:
        hub = nxt
        nxt += 1
        edges.append((0, hub))
        for _ in range(a):
            edges.append((hub, nxt))
            nxt += 1
    return edges


def make_balanced_depth2(k: int, num_branches: int, root_leaves: int = 0) -> List[Edge]:
    """Balanced depth-2 tree of order k with `num_branches` hubs and `root_leaves` direct leaves."""
    if k <= 3:
        return make_star(k)
    rem = k - 1 - root_leaves - num_branches
    if rem < 0:
        # Fallback: reduce branches / root_leaves so order matches k
        if k - 1 <= num_branches:
            return make_star(k)
        root_leaves = max(0, k - 1 - num_branches)
        rem = 0
    base, extra = divmod(rem, num_branches)
    counts = [base + (1 if i < extra else 0) for i in range(num_branches)]
    return make_depth2_tree(counts, root_leaves=root_leaves)


def make_spider(leg_lengths: Sequence[int]) -> List[Edge]:
    """Spider with center 0 and legs of lengths `leg_lengths` (all >= 1)."""
    edges: List[Edge] = []
    nxt = 1
    for L in leg_lengths:
        prev = 0
        for _ in range(L):
            edges.append((prev, nxt))
            prev = nxt
            nxt += 1
    return edges


def make_balanced_spider(k: int, num_legs: int) -> List[Edge]:
    """Spider of order k with `num_legs` legs as equal as possible."""
    if k <= num_legs + 1:
        return make_star(k)
    base, extra = divmod(k - 1, num_legs)
    legs = [base + (1 if i < extra else 0) for i in range(num_legs)]
    return make_spider(legs)


def make_caterpillar(leaf_counts: Sequence[int]) -> List[Edge]:
    """Caterpillar with spine 0-1-..-(L-1) and `leaf_counts[i]` leaves on spine vertex i."""
    L = len(leaf_counts)
    assert L >= 1
    edges: List[Edge] = [(i, i + 1) for i in range(L - 1)]
    nxt = L
    for i, c in enumerate(leaf_counts):
        for _ in range(c):
            edges.append((i, nxt))
            nxt += 1
    return edges


def make_balanced_kary_tree(k: int, arity: int = 2) -> List[Edge]:
    """Complete/balanced arity-ary rooted tree on k vertices (BFS heap layout)."""
    return [((i - 1) // arity, i) for i in range(1, k)]


def make_random_triple_star(k: int, rng: random.Random, zero_mid_prob: float = 0.3) -> List[Edge]:
    if k <= 3:
        return make_star(k)
    rem = k - 3
    if rng.random() < zero_mid_prob:
        q = 0
        p = rng.randint(0, rem)
        r = rem - p
    else:
        a = rng.randint(0, rem)
        b = rng.randint(0, rem)
        if a > b:
            a, b = b, a
        p, q, r = a, b - a, rem - b
    return make_triple_star(p, q, r)


def make_random_depth2(
    k: int,
    rng: random.Random,
    min_root_deg: int = 2,
    max_root_deg: Optional[int] = None,
    zero_root_leaves_prob: float = 0.5,
) -> List[Edge]:
    if k <= 3:
        return make_star(k)
    hi_d = min(k - 1, max_root_deg if max_root_deg is not None else k - 1)
    lo_d = min(min_root_deg, hi_d)
    d = rng.randint(lo_d, hi_d)
    rem = k - 1 - d  # leaves distributed among the d children of root
    if rem == 0:
        return make_star(k)
    # Partition rem into d non-negative buckets
    if rng.random() < zero_root_leaves_prob and rem >= d:
        # Force every child to have >= 1 leaf (0 direct root leaves)
        rem_extra = rem - d
        cuts = sorted(rng.randint(0, rem_extra) for _ in range(d - 1))
        pts = [0] + cuts + [rem_extra]
        counts = [1 + pts[i + 1] - pts[i] for i in range(d)]
        return make_depth2_tree(counts, root_leaves=0)
    cuts = sorted(rng.randint(0, rem) for _ in range(d - 1))
    pts = [0] + cuts + [rem]
    raw = [pts[i + 1] - pts[i] for i in range(d)]
    root_leaves = sum(1 for x in raw if x == 0)
    branches = [x for x in raw if x > 0]
    return make_depth2_tree(branches, root_leaves=root_leaves)


def make_random_caterpillar(k: int, rng: random.Random) -> List[Edge]:
    if k <= 3:
        return make_star(k)
    L = rng.randint(1, max(1, k - 2))
    rem = k - L
    if L == 1:
        return make_star(k)
    # Endpoints of spine have >= 1 leaf so spine is genuine (or arbitrary >= 0)
    cuts = sorted(rng.randint(0, rem) for _ in range(L - 1))
    pts = [0] + cuts + [rem]
    counts = [pts[i + 1] - pts[i] for i in range(L)]
    return make_caterpillar(counts)


def make_random_spider(k: int, rng: random.Random, min_legs: int = 3) -> List[Edge]:
    if k <= 3:
        return make_star(k)
    hi = k - 1
    lo = min(min_legs, hi)
    num_legs = rng.randint(lo, hi)
    rem = k - 1 - num_legs
    cuts = sorted(rng.randint(0, rem) for _ in range(num_legs - 1))
    pts = [0] + cuts + [rem]
    legs = [1 + pts[i + 1] - pts[i] for i in range(num_legs)]
    return make_spider(legs)


def make_random_prufer_tree(k: int, rng: random.Random) -> List[Edge]:
    if k <= 2:
        return make_star(k)
    seq = [rng.randrange(k) for _ in range(k - 2)]
    _, edges = ic.prufer_to_tree(seq)
    return edges


def tree_adj(k: int, edges: Sequence[Edge]) -> List[List[int]]:
    adj: List[List[int]] = [[] for _ in range(k)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return adj


def tree_summary_label(k: int, edges: Sequence[Edge]) -> str:
    inv = ic.tree_invariants(k, edges)
    if inv["is_star"]:
        return f"S_{k}"
    if inv["is_path"]:
        return f"P_{k}"
    return f"T_{k}(d={inv['diameter']},L={inv['num_leaves']},D={inv['max_degree']},ahu={inv['ahu']})"


# ---------------------------------------------------------------------------
# 2. Rooted Forest Representation & Symmetry Breaking
# ---------------------------------------------------------------------------


@dataclass
class RootedForestInfo:
    """Structure of F = T_n - r oriented away from N_{T_n}(r)."""

    n: int
    root: int
    root_deg: int
    num_forest_edges: int
    parent: List[int]  # parent in T_n (-1 for root)
    children: List[List[int]]  # children in T_n
    out_deg: List[int]  # out-degree in F (for x != root)
    subtree_size: List[int]
    depth: List[int]  # depth in T_n (0 for root, 1 for neighbors of root)
    ahu_code: List[str]  # rooted subtree AHU code for each node
    isolated_roots: List[int]  # neighbors of r with 0 children in F (direct leaves of r)
    skeleton: List[int]  # nodes of F with out_deg >= 1, in topological DFS order
    nonleaf_children: Dict[int, List[int]]  # for x in skeleton: children in skeleton
    leaf_children: Dict[int, List[int]]  # for x in skeleton: leaf children of x
    skel_parent: Dict[int, Optional[int]]  # parent in skeleton (None if depth == 1)
    sym_prev_sibling: Dict[int, Optional[int]]  # previous isomorphic skeleton sibling for symmetry breaking
    max_out_deg: int
    max_depth: int


def analyze_rooted_tree(n: int, edges: Sequence[Edge], root: int) -> RootedForestInfo:
    adj = tree_adj(n, edges)
    parent = [-1] * n
    depth = [0] * n
    children: List[List[int]] = [[] for _ in range(n)]
    order: List[int] = []
    q: deque[int] = deque([root])
    visited = [False] * n
    visited[root] = True
    while q:
        u = q.popleft()
        order.append(u)
        for w in adj[u]:
            if not visited[w]:
                visited[w] = True
                parent[w] = u
                depth[w] = depth[u] + 1
                children[u].append(w)
                q.append(w)
    assert len(order) == n

    subtree_size = [1] * n
    ahu_code = [""] * n
    for u in reversed(order):
        for w in children[u]:
            subtree_size[u] += subtree_size[w]
        ch_codes = sorted(ahu_code[w] for w in children[u])
        ahu_code[u] = "(" + "".join(ch_codes) + ")"

    out_deg = [len(children[u]) for u in range(n)]
    isolated_roots = [u for u in children[root] if out_deg[u] == 0]

    # Sort children of each node: largest subtree, highest out_deg, then ahu_code
    for u in range(n):
        children[u].sort(key=lambda w: (-subtree_size[w], -out_deg[w], ahu_code[w], w))

    skeleton: List[int] = []
    nonleaf_children: Dict[int, List[int]] = {}
    leaf_children: Dict[int, List[int]] = {}
    skel_parent: Dict[int, Optional[int]] = {}
    sym_prev_sibling: Dict[int, Optional[int]] = {}

    # Build skeleton in DFS order starting from non-isolated children of root
    root_skel_children = [u for u in children[root] if out_deg[u] >= 1]
    prev_by_code: Dict[str, int] = {}
    for u in root_skel_children:
        code = ahu_code[u]
        sym_prev_sibling[u] = prev_by_code.get(code)
        prev_by_code[code] = u

    def dfs(u: int, sp: Optional[int]) -> None:
        skeleton.append(u)
        skel_parent[u] = sp
        nl = [w for w in children[u] if out_deg[w] >= 1]
        lf = [w for w in children[u] if out_deg[w] == 0]
        nonleaf_children[u] = nl
        leaf_children[u] = lf
        p_code: Dict[str, int] = {}
        for w in nl:
            c = ahu_code[w]
            sym_prev_sibling[w] = p_code.get(c)
            p_code[c] = w
        for w in nl:
            dfs(w, u)

    for u in root_skel_children:
        dfs(u, None)

    max_out = max((out_deg[u] for u in range(n) if u != root), default=0)
    max_d = max(depth)

    return RootedForestInfo(
        n=n,
        root=root,
        root_deg=len(children[root]),
        num_forest_edges=(n - 1) - len(children[root]),
        parent=parent,
        children=children,
        out_deg=out_deg,
        subtree_size=subtree_size,
        depth=depth,
        ahu_code=ahu_code,
        isolated_roots=isolated_roots,
        skeleton=skeleton,
        nonleaf_children=nonleaf_children,
        leaf_children=leaf_children,
        skel_parent=skel_parent,
        sym_prev_sibling=sym_prev_sibling,
        max_out_deg=max_out,
        max_depth=max_d,
    )


def distinct_rootings(n: int, edges: Sequence[Edge]) -> List[RootedForestInfo]:
    """Return one RootedForestInfo per automorphism orbit of roots, ordered smartly:
    fewest forest edges (highest root degree) first, then lowest max out-degree, lowest depth.
    """
    seen_codes: Set[str] = set()
    infos: List[RootedForestInfo] = []
    for r in range(n):
        info = analyze_rooted_tree(n, edges, r)
        code = info.ahu_code[r]
        if code not in seen_codes:
            seen_codes.add(code)
            infos.append(info)
    infos.sort(key=lambda inf: (inf.num_forest_edges, inf.max_out_deg, inf.max_depth, len(inf.skeleton)))
    return infos


# ---------------------------------------------------------------------------
# 3. Exact Packing State & Colored Leaf-Arc Digraph L_m
# ---------------------------------------------------------------------------


@dataclass
class SwapStep:
    """Record of one step K_{n-1} -> K_n."""

    n: int
    mode: str  # "rainbow" or "multidegree"
    root: int
    phi: List[int]  # embedding of T_n: 0..n-1 -> 0..n-1 (with phi[root] == n-1)
    swaps: List[Tuple[int, int, Tuple[int, ...]]]  # list of (color_k, swapped_host_u, nbrs_tuple)
    used_multidegree_bundles: int = 0  # count of swaps with deg >= 2
    max_bundle_deg: int = 1


class PackingState:
    """Exact state of K_m = T_2 (+) ... (+) T_m on vertices 0..m-1,
    maintaining the exact colored leaf-arc digraph L_m and all vertex bundles.
    """

    def __init__(self, m: int, trees: Dict[int, List[Edge]], embeddings: Dict[int, List[int]]):
        self.m: int = m
        self.trees: Dict[int, List[Edge]] = {k: list(es) for k, es in trees.items()}
        self.embeddings: Dict[int, List[int]] = {k: list(emb) for k, emb in embeddings.items()}
        # Exact host adjacency per color: host_adj[k][u] = set of host neighbors of u in T_k
        self.host_adj: Dict[int, Dict[int, Set[int]]] = {}
        # Leaf-arc digraph L_m:
        # leaf_out[u] = list of (head_w, color_k)
        # leaf_in[w]  = list of (tail_u, color_k)
        self.leaf_out: List[List[Tuple[int, int]]] = [[] for _ in range(m)]
        self.leaf_in: List[List[Tuple[int, int]]] = [[] for _ in range(m)]
        # Multi-degree bundles at each host vertex u: list of (color_k, sorted_nbrs_tuple)
        self.bundles: List[List[Tuple[int, Tuple[int, ...]]]] = [[] for _ in range(m)]
        self._rebuild_structures()

    @classmethod
    def initial_k2(cls) -> "PackingState":
        return cls(2, {2: [(0, 1)]}, {2: [0, 1]})

    def copy(self) -> "PackingState":
        return PackingState(self.m, self.trees, self.embeddings)

    def _rebuild_structures(self) -> None:
        m = self.m
        self.host_adj = {}
        self.leaf_out = [[] for _ in range(m)]
        self.leaf_in = [[] for _ in range(m)]
        self.bundles = [[] for _ in range(m)]

        for k in range(2, m + 1):
            emb = self.embeddings[k]
            hadj: Dict[int, Set[int]] = {emb[u]: set() for u in range(k)}
            for a, b in self.trees[k]:
                ha, hb = emb[a], emb[b]
                hadj[ha].add(hb)
                hadj[hb].add(ha)
            self.host_adj[k] = hadj
            for u, nbrs in hadj.items():
                nt = tuple(sorted(nbrs))
                self.bundles[u].append((k, nt))
                if len(nt) == 1:
                    w = nt[0]
                    self.leaf_out[u].append((w, k))
                    self.leaf_in[w].append((u, k))

        for u in range(m):
            self.leaf_out[u].sort()
            self.leaf_in[u].sort()
            self.bundles[u].sort(key=lambda item: (len(item[1]), item[0]))

    def apply_step(self, edges_n: List[Edge], step: SwapStep, *, inplace: bool = False) -> "PackingState":
        """Apply a validated SwapStep to extend K_m -> K_{m+1} (n = m + 1)."""
        n = self.m + 1
        assert step.n == n
        assert step.phi[step.root] == n - 1

        new_trees = self.trees if inplace else {k: list(es) for k, es in self.trees.items()}
        new_embs = self.embeddings if inplace else {k: list(emb) for k, emb in self.embeddings.items()}

        new_host_v = n - 1
        used_colors: Set[int] = set()
        used_heads: Set[int] = set()
        for color_k, swapped_u, nbrs in step.swaps:
            assert color_k not in used_colors, f"Duplicate color {color_k} in swap step!"
            used_colors.add(color_k)
            assert set(nbrs) == self.host_adj[color_k][swapped_u], (
                f"Bundle mismatch for color {color_k} at vertex {swapped_u}"
            )
            for w in nbrs:
                assert w not in used_heads, f"Head collision on {w} in swap step!"
                used_heads.add(w)
            emb_k = new_embs[color_k]
            idx = emb_k.index(swapped_u)
            emb_k[idx] = new_host_v

        new_trees[n] = list(edges_n)
        new_embs[n] = list(step.phi)

        if inplace:
            self.m = n
            self._rebuild_structures()
            return self
        return PackingState(n, new_trees, new_embs)

    def verify(self) -> ic.VerificationResult:
        """Strictly verify this packing against `verify/independent_checker.py`."""
        return ic.verify_erdos743_decomposition(self.m, self.trees, self.embeddings)

    def verify_digraph_invariants(self) -> None:
        """Independently cross-check leaf_out, leaf_in, bundles, and k=2 arcs."""
        m = self.m
        # Check k=2 has exactly 2 opposite arcs
        k2_arcs = [(u, w) for u in range(m) for w, k in self.leaf_out[u] if k == 2]
        assert len(k2_arcs) == 2
        (a, b), (c, d) = k2_arcs
        assert a == d and b == c and a != b
        # Check simple digraph property (no parallel arcs) and in/out match
        out_set: Set[Tuple[int, int, int]] = set()
        in_set: Set[Tuple[int, int, int]] = set()
        seen_pairs: Set[Tuple[int, int]] = set()
        for u in range(m):
            seen_c: Set[int] = set()
            for w, k in self.leaf_out[u]:
                assert u != w
                assert (u, w) not in seen_pairs, f"Parallel arc ({u}->{w}) in L_{m}!"
                seen_pairs.add((u, w))
                assert k not in seen_c, f"Duplicate outgoing color {k} at {u}!"
                seen_c.add(k)
                out_set.add((u, w, k))
        for w in range(m):
            for u, k in self.leaf_in[w]:
                in_set.add((u, w, k))
        assert out_set == in_set
        # Verify sum of bundle degrees at each u equals m - 1
        for u in range(m):
            deg_sum = sum(len(nt) for _, nt in self.bundles[u])
            assert deg_sum == m - 1, f"Host deg sum at {u} is {deg_sum}, expected {m - 1}"

    def diagnostics(self) -> Dict[str, Any]:
        """Compute structural invariants of L_m."""
        m = self.m
        out_degs = [len(self.leaf_out[u]) for u in range(m)]
        in_degs = [len(self.leaf_in[u]) for u in range(m)]
        color_counts: Counter[int] = Counter()
        for u in range(m):
            for _, k in self.leaf_out[u]:
                color_counts[k] += 1
        out_sorted = sorted(out_degs, reverse=True)
        in_sorted = sorted(in_degs, reverse=True)
        bundle_deg_hist: Counter[int] = Counter()
        for u in range(m):
            for _, nt in self.bundles[u]:
                bundle_deg_hist[len(nt)] += 1
        return {
            "m": m,
            "num_colors": m - 1,
            "total_leaf_arcs": sum(out_degs),
            "out_degs_sorted": out_sorted,
            "out_min": out_sorted[-1],
            "out_max": out_sorted[0],
            "out_zeros": sum(1 for d in out_degs if d == 0),
            "in_degs_sorted": in_sorted,
            "in_min": in_sorted[-1],
            "in_max": in_sorted[0],
            "in_zeros": sum(1 for d in in_degs if d == 0),
            "min_color_leaves": min(color_counts.values()) if color_counts else 0,
            "max_color_leaves": max(color_counts.values()) if color_counts else 0,
            "colors_present": len(color_counts),
            "bundle_deg_hist": dict(sorted(bundle_deg_hist.items())),
        }

    def edge_signature(self) -> Tuple[Tuple[int, ...], ...]:
        """Exact unlabeled-color-preserving signature for state deduplication on small m.
        Wait: exact canonicalization of colored graph is costly; for small m <= 7 we can
        hash the sorted tuple of (out_deg, in_deg, sorted color-degrees) per vertex, or
        exact canonical relabeling for m <= 6.
        """
        m = self.m
        # Exact color-edge representation (depends on host labels, used with canonicalizer if needed)
        mat = []
        for u in range(m):
            row = [0] * m
            for k, nt in self.bundles[u]:
                for w in nt:
                    row[w] = k
            mat.append(tuple(row))
        return tuple(mat)


# ---------------------------------------------------------------------------
# 4. Hopcroft-Karp / Capacity Matching for Pruning & Diagnosis
# ---------------------------------------------------------------------------


def _max_capacity_matching(
    demands: Sequence[int],
    adj_right: Sequence[Sequence[int]],
    num_right: int,
) -> int:
    """Maximum total assignments from left nodes i (capacity demands[i])
    to right nodes r in 0..num_right-1 (capacity 1 each).
    Fast augmenting-path DFS (small graphs, n <= 50).
    """
    match_r = [-1] * num_right
    total = 0
    for i, need in enumerate(demands):
        if need <= 0:
            continue
        nbrs = adj_right[i]
        if not nbrs:
            continue
        for _ in range(need):
            visited = [False] * num_right

            def dfs(u: int) -> bool:
                for v in adj_right[u]:
                    if visited[v]:
                        continue
                    visited[v] = True
                    if match_r[v] == -1 or dfs(match_r[v]):
                        match_r[v] = u
                        return True
                return False

            if dfs(i):
                total += 1
            else:
                break
    return total


# ---------------------------------------------------------------------------
# 5. Exact & Heuristic Rainbow Leaf-Arc Step Solver
# ---------------------------------------------------------------------------


@dataclass
class StepSearchResult:
    ok: bool
    step: Optional[SwapStep] = None
    nodes_explored: int = 0
    budget_hit: bool = False
    roots_tried: int = 0


def _solve_leaf_children_mrv(
    skel_nodes: List[int],
    host_of_skel: List[int],
    rem_needs: List[int],
    leaf_out: List[List[Tuple[int, int]]],
    used_v_mask: int,
    used_c_mask: int,
    node_counter: List[int],
    node_limit: int,
    prefer_heuristic: str = "balanced",
    out_degs: Optional[List[int]] = None,
    rng: Optional[random.Random] = None,
) -> Optional[List[List[Tuple[int, int]]]]:
    """Exact MRV subset solver for assigning leaf-children arcs to skeleton vertices.

    Returns list `chosen[i]` of `rem_needs[i]` arcs `(head_w, color_k)` for each `i`,
    all heads distinct & outside `used_v_mask`, all colors distinct & outside `used_c_mask`.
    Uses dynamic MRV + per-vertex `min_idx` to break all `prod(m_i!)` symmetry while remaining 100% exact.
    """
    t = len(skel_nodes)
    active = [i for i in range(t) if rem_needs[i] > 0]
    if not active:
        return [[] for _ in range(t)]

    # Build filtered available arc lists per active skeleton index
    avail: Dict[int, List[Tuple[int, int]]] = {}
    total_need = 0
    all_heads_mask = 0
    all_colors_mask = 0

    for i in active:
        u = host_of_skel[i]
        need = rem_needs[i]
        total_need += need
        arcs = [
            (w, k)
            for (w, k) in leaf_out[u]
            if not (used_v_mask & (1 << w)) and not (used_c_mask & (1 << k))
        ]
        if len(arcs) < need:
            return None
        # Order arcs by heuristic preference
        if rng is not None:
            rng.shuffle(arcs)
        elif out_degs is not None:
            if prefer_heuristic == "min_out_head":
                arcs.sort(key=lambda wk: (out_degs[wk[0]], wk[1]))
            elif prefer_heuristic == "max_out_head":
                arcs.sort(key=lambda wk: (-out_degs[wk[0]], wk[1]))
        avail[i] = arcs
        for w, k in arcs:
            all_heads_mask |= 1 << w
            all_colors_mask |= 1 << k

    if all_heads_mask.bit_count() < total_need:
        return None
    if all_colors_mask.bit_count() < total_need:
        return None

    # Fast path: only 1 active vertex! All outgoing arcs at u have distinct heads AND colors!
    if len(active) == 1:
        i0 = active[0]
        res: List[List[Tuple[int, int]]] = [[] for _ in range(t)]
        res[i0] = avail[i0][: rem_needs[i0]]
        return res

    # Hall / capacity matching pruning on heads alone AND on colors alone
    num_m = len(leaf_out)
    demands = [rem_needs[i] for i in active]
    head_adj = [[w for (w, _) in avail[i]] for i in active]
    if _max_capacity_matching(demands, head_adj, num_m) < total_need:
        return None
    color_adj = [[k for (_, k) in avail[i]] for i in active]
    if _max_capacity_matching(demands, color_adj, num_m + 2) < total_need:
        return None

    chosen: List[List[Tuple[int, int]]] = [[] for _ in range(t)]
    rem = list(rem_needs)
    start_idx = {i: 0 for i in active}

    def bt(v_mask: int, c_mask: int, left_total: int) -> bool:
        node_counter[0] += 1
        if node_counter[0] > node_limit:
            return False
        if left_total == 0:
            return True

        # Pick active i with minimum remaining slack (MRV)
        best_i = -1
        best_slack = 10**9
        best_cands: List[int] = []
        union_v = 0
        union_c = 0

        for i in active:
            r_need = rem[i]
            if r_need == 0:
                continue
            arcs_i = avail[i]
            si = start_idx[i]
            cands: List[int] = []
            for pos in range(si, len(arcs_i)):
                w, k = arcs_i[pos]
                if not (v_mask & (1 << w)) and not (c_mask & (1 << k)):
                    cands.append(pos)
                    union_v |= 1 << w
                    union_c |= 1 << k
            slack = len(cands) - r_need
            if slack < 0:
                return False
            if slack < best_slack:
                best_slack = slack
                best_i = i
                best_cands = cands
                if slack == 0:
                    # Wait: still finish checking for immediate dead-ends on other vertices
                    pass

        if union_v.bit_count() < left_total or union_c.bit_count() < left_total:
            return False

        r_need = rem[best_i]
        arcs_i = avail[best_i]
        old_si = start_idx[best_i]
        # We only need to iterate positions that leave at least r_need - 1 candidates after them
        max_pick = len(best_cands) - r_need + 1
        rem[best_i] = r_need - 1
        for idx_in_cands in range(max_pick):
            pos = best_cands[idx_in_cands]
            w, k = arcs_i[pos]
            chosen[best_i].append((w, k))
            start_idx[best_i] = pos + 1
            if bt(v_mask | (1 << w), c_mask | (1 << k), left_total - 1):
                return True
            chosen[best_i].pop()
        start_idx[best_i] = old_si
        rem[best_i] = r_need
        return False

    if bt(used_v_mask, used_c_mask, total_need):
        return chosen
    return None


def solve_rainbow_for_root(
    state: PackingState,
    info: RootedForestInfo,
    *,
    node_limit: int = 200_000,
    heuristic: str = "balanced",
    rng: Optional[random.Random] = None,
    ignore_colors: bool = False,
) -> StepSearchResult:
    """Exact search for a Rainbow Leaf-Arc Embedding of (T_n, info.root) into `state`.

    When `ignore_colors=True`, checks whether F embeds injectively into the UNCOLORED
    digraph L_{n-1} (used by the failure diagnostician).
    """
    m = state.m  # n - 1
    n = m + 1
    assert info.n == n

    # Trivial case: T_n is a star rooted at its center (0 forest edges!)
    if info.num_forest_edges == 0:
        phi = [-1] * n
        phi[info.root] = m
        for idx, x in enumerate(info.isolated_roots):
            phi[x] = idx
        step = SwapStep(n=n, mode="rainbow", root=info.root, phi=phi, swaps=[])
        return StepSearchResult(ok=True, step=step, nodes_explored=1, roots_tried=1)

    leaf_out = state.leaf_out
    out_degs = [len(leaf_out[u]) for u in range(m)]

    # Fast global out-degree domination check
    skel = info.skeleton
    req_degs = sorted((info.out_deg[x] for x in skel), reverse=True)
    avail_degs = sorted(out_degs, reverse=True)
    if len(req_degs) > m:
        return StepSearchResult(ok=False, nodes_explored=1, roots_tried=1)
    for r_d, a_d in zip(req_degs, avail_degs):
        if a_d < r_d:
            return StepSearchResult(ok=False, nodes_explored=1, roots_tried=1)

    # Map skeleton node -> index 0..len(skel)-1
    skel_len = len(skel)
    skel_idx = {x: i for i, x in enumerate(skel)}
    leaf_needs = [len(info.leaf_children[x]) for x in skel]
    total_edges_needed = info.num_forest_edges

    # Quick check: total leaf arcs in L_{n-1}
    if sum(out_degs) < total_edges_needed:
        return StepSearchResult(ok=False, nodes_explored=1, roots_tried=1)

    host_of_skel = [-1] * skel_len
    skel_arc_color = [-1] * skel_len  # color of arc (parent -> x) if skel_parent[x] is not None
    node_counter = [0]
    found_leaf_arcs: List[Optional[List[List[Tuple[int, int]]]]] = [None]

    # Pre-sort host candidates for root-level skeleton nodes according to heuristic
    all_hosts = list(range(m))
    if rng is not None:
        rng.shuffle(all_hosts)
    elif heuristic == "min_fit":
        all_hosts.sort(key=lambda u: (out_degs[u], len(state.leaf_in[u]), u))
    elif heuristic == "max_out":
        all_hosts.sort(key=lambda u: (-out_degs[u], len(state.leaf_in[u]), u))
    else:  # "balanced": prefer moderate/high out-degree, low in-degree
        all_hosts.sort(key=lambda u: (-out_degs[u], -len(state.leaf_in[u]), u))

    def bt_skel(idx: int, v_mask: int, c_mask: int) -> bool:
        node_counter[0] += 1
        if node_counter[0] > node_limit:
            return False

        if idx == skel_len:
            if ignore_colors:
                # Solve leaf children ignoring colors (all distinct heads only)
                res_lc = _solve_leaf_children_uncolored(
                    skel, host_of_skel, leaf_needs, leaf_out, v_mask
                )
            else:
                res_lc = _solve_leaf_children_mrv(
                    skel,
                    host_of_skel,
                    leaf_needs,
                    leaf_out,
                    v_mask,
                    c_mask,
                    node_counter,
                    node_limit,
                    prefer_heuristic="min_out_head" if heuristic == "balanced" else heuristic,
                    out_degs=out_degs,
                    rng=rng,
                )
            if res_lc is not None:
                found_leaf_arcs[0] = res_lc
                return True
            return False

        x = skel[idx]
        need_d = info.out_deg[x]
        sp = info.skel_parent[x]
        sym_prev = info.sym_prev_sibling[x]
        min_u = host_of_skel[skel_idx[sym_prev]] + 1 if sym_prev is not None else 0

        if sp is None:
            # Root of a component of F* (child of r in T_n)
            cands: List[Tuple[int, int]] = []
            for u in all_hosts:
                if u < min_u or (v_mask & (1 << u)):
                    continue
                if out_degs[u] < need_d:
                    continue
                # Count currently valid outgoing arcs (avoiding used colors and already-placed vertices)
                if not ignore_colors:
                    avail_cnt = 0
                    for w, k in leaf_out[u]:
                        if not (v_mask & (1 << w)) and not (c_mask & (1 << k)):
                            avail_cnt += 1
                    if avail_cnt < need_d:
                        continue
                else:
                    avail_cnt = sum(1 for w, _ in leaf_out[u] if not (v_mask & (1 << w)))
                    if avail_cnt < need_d:
                        continue
                cands.append((u, -1))
            if heuristic == "min_fit" and rng is None:
                cands.sort(key=lambda uk: (out_degs[uk[0]], uk[0]))
            for u, _ in cands:
                host_of_skel[idx] = u
                if bt_skel(idx + 1, v_mask | (1 << u), c_mask):
                    return True
            host_of_skel[idx] = -1
            return False
        else:
            # Child of an already-placed skeleton node `sp`
            up = host_of_skel[skel_idx[sp]]
            cands_arc: List[Tuple[int, int]] = []
            for w, k in leaf_out[up]:
                if w < min_u or (v_mask & (1 << w)):
                    continue
                if not ignore_colors and (c_mask & (1 << k)):
                    continue
                if out_degs[w] < need_d:
                    continue
                new_vm = v_mask | (1 << w)
                new_cm = c_mask if ignore_colors else (c_mask | (1 << k))
                avail_cnt = 0
                for w2, k2 in leaf_out[w]:
                    if not (new_vm & (1 << w2)) and (ignore_colors or not (new_cm & (1 << k2))):
                        avail_cnt += 1
                if avail_cnt < need_d:
                    continue
                cands_arc.append((w, k))

            if rng is not None:
                rng.shuffle(cands_arc)
            elif heuristic == "min_fit":
                cands_arc.sort(key=lambda wk: (out_degs[wk[0]], wk[0]))
            else:
                cands_arc.sort(key=lambda wk: (-out_degs[wk[0]], wk[0]))

            for w, k in cands_arc:
                host_of_skel[idx] = w
                skel_arc_color[idx] = k
                new_cm = c_mask if ignore_colors else (c_mask | (1 << k))
                if bt_skel(idx + 1, v_mask | (1 << w), new_cm):
                    return True
            host_of_skel[idx] = -1
            skel_arc_color[idx] = -1
            return False

    ok = bt_skel(0, 0, 0)
    budget_hit = node_counter[0] > node_limit
    if not ok:
        return StepSearchResult(ok=False, nodes_explored=node_counter[0], budget_hit=budget_hit, roots_tried=1)

    if ignore_colors:
        return StepSearchResult(ok=True, step=None, nodes_explored=node_counter[0], roots_tried=1)

    # Reconstruct full embedding phi and swaps
    leaf_arcs = found_leaf_arcs[0]
    assert leaf_arcs is not None
    phi = [-1] * n
    phi[info.root] = m
    used_hosts: Set[int] = set()
    swaps: List[Tuple[int, int, Tuple[int, ...]]] = []

    for i, x in enumerate(skel):
        u = host_of_skel[i]
        phi[x] = u
        used_hosts.add(u)
        sp = info.skel_parent[x]
        if sp is not None:
            up = host_of_skel[skel_idx[sp]]
            k = skel_arc_color[i]
            swaps.append((k, up, (u,)))

    for i, x in enumerate(skel):
        u = host_of_skel[i]
        l_children = info.leaf_children[x]
        arcs_i = leaf_arcs[i]
        assert len(l_children) == len(arcs_i)
        for child_node, (w, k) in zip(l_children, arcs_i):
            phi[child_node] = w
            used_hosts.add(w)
            swaps.append((k, u, (w,)))

    # Assign isolated roots (direct leaves of root r) to remaining unused hosts
    # Smart choice: prioritize low-out-degree hosts (since they gain +1 leaf-arc in L_n!)
    remaining_hosts = [u for u in range(m) if u not in used_hosts]
    assert len(remaining_hosts) == len(info.isolated_roots)
    for x, u in zip(info.isolated_roots, remaining_hosts):
        phi[x] = u

    step = SwapStep(
        n=n,
        mode="rainbow",
        root=info.root,
        phi=phi,
        swaps=swaps,
        used_multidegree_bundles=0,
        max_bundle_deg=1,
    )
    return StepSearchResult(ok=True, step=step, nodes_explored=node_counter[0], roots_tried=1)


def _solve_leaf_children_uncolored(
    skel: List[int],
    host_of_skel: List[int],
    leaf_needs: List[int],
    leaf_out: List[List[Tuple[int, int]]],
    used_v_mask: int,
) -> Optional[List[List[Tuple[int, int]]]]:
    """Exact polynomial bipartite capacity matching check for uncolored leaf-children."""
    t = len(skel)
    active = [i for i in range(t) if leaf_needs[i] > 0]
    if not active:
        return [[] for _ in range(t)]
    num_m = len(leaf_out)
    demands = [leaf_needs[i] for i in active]
    total_need = sum(demands)
    adj_r = [
        [w for (w, _) in leaf_out[host_of_skel[i]] if not (used_v_mask & (1 << w))]
        for i in active
    ]
    if _max_capacity_matching(demands, adj_r, num_m) == total_need:
        return [[] for _ in range(t)]
    return None


def solve_rainbow_step(
    state: PackingState,
    edges_n: List[Edge],
    *,
    node_limit_per_root: int = 200_000,
    heuristic: str = "balanced",
    rng: Optional[random.Random] = None,
    try_all_roots: bool = True,
) -> StepSearchResult:
    """Find a Rainbow Leaf-Arc Embedding of T_n into `state` across distinct rootings."""
    n = state.m + 1
    rootings = distinct_rootings(n, edges_n)
    if not try_all_roots:
        rootings = rootings[:1]
    total_nodes = 0
    any_budget = False
    for idx, info in enumerate(rootings):
        res = solve_rainbow_for_root(
            state,
            info,
            node_limit=node_limit_per_root,
            heuristic=heuristic,
            rng=rng,
        )
        total_nodes += res.nodes_explored
        any_budget = any_budget or res.budget_hit
        if res.ok:
            res.nodes_explored = total_nodes
            res.roots_tried = idx + 1
            return res
    return StepSearchResult(
        ok=False,
        nodes_explored=total_nodes,
        budget_hit=any_budget,
        roots_tried=len(rootings),
    )


# ---------------------------------------------------------------------------
# 6. Exact & Heuristic Multi-Degree Vertex-Swap Step Solver
# ---------------------------------------------------------------------------


def _iter_bundle_subsets_exact(
    hi_bundles: List[Tuple[int, Tuple[int, ...], int]],  # (k, nbrs, mask)
    max_sum: int,
    min_sum: int,
    used_v_mask: int,
    used_c_mask: int,
    start_idx: int = 0,
) -> Iterable[Tuple[List[Tuple[int, Tuple[int, ...]]], int, int, int]]:
    """Yield `(chosen_bundles, sum_deg, added_v_mask, added_c_mask)` for subsets of
    higher-degree bundles (`deg >= 2`) at a single vertex u whose degree sum lies in
    `[min_sum, max_sum]`.
    (Note: at a single vertex u, bundles of distinct colors are automatically vertex-disjoint!)
    """
    # Filter valid bundles up front
    valid = [
        (k, nt, bmask)
        for (k, nt, bmask) in hi_bundles[start_idx:]
        if not (used_c_mask & (1 << k)) and not (used_v_mask & bmask) and len(nt) <= max_sum
    ]
    # Suffix sum of degrees for pruning against min_sum
    n_v = len(valid)
    suf = [0] * (n_v + 1)
    for i in range(n_v - 1, -1, -1):
        suf[i] = suf[i + 1] + len(valid[i][1])

    acc: List[Tuple[int, Tuple[int, ...]]] = []

    def rec(i: int, cur_sum: int, vm: int, cm: int) -> Iterable[Tuple[List[Tuple[int, Tuple[int, ...]]], int, int, int]]:
        if cur_sum + suf[i] < min_sum:
            return
        if i == n_v:
            if cur_sum >= min_sum:
                yield (list(acc), cur_sum, vm, cm)
            return
        k, nt, bmask = valid[i]
        d = len(nt)
        # Branch 1: include (if fits) — try larger / multi-deg subsets first or skip first?
        # Trying exclude first yields 0-multideg first; include first prioritizes multideg.
        # Since we already run pure rainbow first when desired, include-first explores genuinely new swaps faster!
        if cur_sum + d <= max_sum:
            acc.append((k, nt))
            yield from rec(i + 1, cur_sum + d, vm | bmask, cm | (1 << k))
            acc.pop()
        yield from rec(i + 1, cur_sum, vm, cm)

    yield from rec(0, 0, 0, 0)


def solve_multidegree_for_root(
    state: PackingState,
    info: RootedForestInfo,
    *,
    node_limit: int = 200_000,
    heuristic: str = "balanced",
    rng: Optional[random.Random] = None,
) -> StepSearchResult:
    """Exact search for a Multi-Degree Vertex-Swap Embedding of (T_n, info.root) into `state`.

    At each skeleton vertex x placed at host u:
      - We choose a subset K_x^{>=2} of higher-degree bundles (deg >= 2) at u with sum S <= out_deg(x),
        using unused colors and unused neighbor vertices.
      - Any non-leaf child y of x must be mapped either to a vertex inside W_x^{>=2} (from K_x^{>=2})
        or via a degree-1 leaf-arc out of u!
      - Once all skeleton vertices and all K_x^{>=2} are chosen, every remaining uncovered child is a
        leaf-child needing a degree-1 leaf-arc, solved EXACTLY by `_solve_leaf_children_mrv`!

    Because EVERY valid Multi-Degree Vertex-Swap solution partitions K_x = K_x^{>=2} U K_x^{=1},
    this search is 100% EXACT (within `node_limit`).
    """
    m = state.m
    n = m + 1
    assert info.n == n

    if info.num_forest_edges == 0:
        phi = [-1] * n
        phi[info.root] = m
        for idx, x in enumerate(info.isolated_roots):
            phi[x] = idx
        step = SwapStep(n=n, mode="multidegree", root=info.root, phi=phi, swaps=[])
        return StepSearchResult(ok=True, step=step, nodes_explored=1, roots_tried=1)

    skel = info.skeleton
    skel_len = len(skel)
    skel_idx = {x: i for i, x in enumerate(skel)}
    leaf_out = state.leaf_out
    out_degs = [len(leaf_out[u]) for u in range(m)]

    # Precompute higher-degree bundles (deg >= 2) with bitmasks for each host vertex u
    hi_bundles: List[List[Tuple[int, Tuple[int, ...], int]]] = [[] for _ in range(m)]
    max_total_cap = [0] * m  # total degree in K_{n-1} is m-1 (always >= out_deg(x)!)
    for u in range(m):
        tot = 0
        for k, nt in state.bundles[u]:
            tot += len(nt)
            if len(nt) >= 2:
                bmask = 0
                for w in nt:
                    bmask |= 1 << w
                hi_bundles[u].append((k, nt, bmask))
        # Sort higher-deg bundles largest first
        hi_bundles[u].sort(key=lambda item: (-len(item[1]), item[0]))
        max_total_cap[u] = tot

    # Note: if max out_deg in F is 1 (e.g., paths!), NO deg >= 2 bundle can EVER be used!
    if info.max_out_deg <= 1:
        res = solve_rainbow_for_root(
            state, info, node_limit=node_limit, heuristic=heuristic, rng=rng
        )
        if res.ok and res.step is not None:
            res.step.mode = "multidegree"
        return res

    # State during top-down skeleton + bundle search:
    # We process skeleton nodes in BFS/DFS order `skel[0..skel_len-1]`.
    # When we are at skeleton node `x` (already assigned host `u = host_of_skel[i]`):
    #   1. Choose higher-deg bundle subset `chosen_hi[i]` at `u` (sum S_hi <= out_deg[x]).
    #      Its vertices `W_hi` (size S_hi) are IMMEDIATELY reserved in `v_mask` (except those
    #      assigned to non-leaf children of x, which will be passed down as allowed targets for those children!).
    #   2. Assign each non-leaf child `y in nonleaf_children[x]` to either:
    #      (a) an unused vertex w in `W_hi` (no new arc/color needed, already paid for by `chosen_hi[i]`!), OR
    #      (b) an unused leaf-arc `(w, k)` in `leaf_out[u]` (if `leaf_rem` allows it!).
    #   3. Record `rem_leaf_needs[i] = out_deg[x] - S_hi - (# nonleaf children covered by leaf-arcs)`.
    #      Wait: check the count!
    #      Total children of x = len(nonleaf_children[x]) + len(leaf_children[x]) = out_deg[x].
    #      Suppose `nl_in_hi` non-leaf children are mapped into `W_hi`, and `nl_in_leaf` = len(nonleaf) - nl_in_hi
    #      non-leaf children are mapped via degree-1 leaf-arcs.
    #      Then `S_hi - nl_in_hi` vertices of `W_hi` MUST be mapped to leaf-children of x!
    #      So we MUST have `S_hi - nl_in_hi <= len(leaf_children[x])` (equivalently,
    #      `rem_leaf_needs[i] = len(leaf_children[x]) - (S_hi - nl_in_hi) >= 0`!).
    #      And `rem_leaf_needs[i]` leaf-children remain to be covered by degree-1 leaf-arcs at `u`!
    #      Note: `rem_leaf_needs[i] = out_deg[x] - S_hi - nl_in_leaf` — exact!

    host_of_skel = [-1] * skel_len
    skel_parent_leaf_color = [-1] * skel_len  # color if (parent -> x) used a deg-1 leaf-arc, else -1 (came from hi bundle)
    chosen_hi: List[List[Tuple[int, Tuple[int, ...]]]] = [[] for _ in range(skel_len)]
    hi_leaf_verts: List[List[int]] = [[] for _ in range(skel_len)]  # vertices in W_hi used as leaf-children of x
    rem_leaf_needs = [0] * skel_len
    node_counter = [0]
    found_leaf_arcs: List[Optional[List[List[Tuple[int, int]]]]] = [None]

    all_hosts = list(range(m))
    if rng is not None:
        rng.shuffle(all_hosts)
    else:
        # Prefer hosts with high out_deg or rich higher-deg bundles
        all_hosts.sort(key=lambda u: (-out_degs[u], -len(hi_bundles[u]), u))

    # Build explicit root-component skeleton list for initial placement
    root_skel = [i for i, x in enumerate(skel) if info.skel_parent[x] is None]

    # Wait: to keep recursion clean and exact, we process TWO stages interleaved cleanly:
    # Actually, processing skeleton nodes `i = 0..skel_len-1` in topological order:
    # - If `skel_parent[x] is None`, we pick `host_of_skel[i]`.
    # - Otherwise, `host_of_skel[i]` was ALREADY picked when we processed `x`'s parent!
    # - Then, once `host_of_skel[i]` is known, we immediately choose `chosen_hi[i]` and assign
    #   `host_of_skel[j]` for ALL non-leaf children `j` of `x`!
    # Let's check: because `skel` is in topological order (parent always before child),
    # when we reach index `i`, if `skel_parent[x]` is not None, `host_of_skel[i]` IS ALREADY SET!
    # And if `skel_parent[x]` IS None, we branch on `host_of_skel[i]` right here!
    # Let's double check `v_mask`:
    # - All vertices in `W_hi` are added to `v_mask` immediately when `chosen_hi[i]` is picked
    #   (so no later node can collide with them!).
    # - All `w` assigned to non-leaf children via leaf-arcs are also added to `v_mask` immediately!
    # - No collision possible!

    def bt_node(idx: int, v_mask: int, c_mask: int) -> bool:
        node_counter[0] += 1
        if node_counter[0] > node_limit:
            return False

        if idx == skel_len:
            res_lc = _solve_leaf_children_mrv(
                skel,
                host_of_skel,
                rem_leaf_needs,
                leaf_out,
                v_mask,
                c_mask,
                node_counter,
                node_limit,
                prefer_heuristic="min_out_head" if heuristic == "balanced" else heuristic,
                out_degs=out_degs,
                rng=rng,
            )
            if res_lc is not None:
                found_leaf_arcs[0] = res_lc
                return True
            return False

        x = skel[idx]
        sp = info.skel_parent[x]
        if sp is None:
            # Must choose host u for this root-level skeleton vertex
            sym_prev = info.sym_prev_sibling[x]
            min_u = host_of_skel[skel_idx[sym_prev]] + 1 if sym_prev is not None else 0
            for u in all_hosts:
                if u < min_u or (v_mask & (1 << u)):
                    continue
                host_of_skel[idx] = u
                if expand_node(idx, u, v_mask | (1 << u), c_mask):
                    return True
            host_of_skel[idx] = -1
            return False
        else:
            u = host_of_skel[idx]
            assert u != -1
            return expand_node(idx, u, v_mask, c_mask)

    def expand_node(idx: int, u: int, v_mask: int, c_mask: int) -> bool:
        """Choose higher-deg bundles at host u for skeleton node x = skel[idx],
        and assign all non-leaf children of x, then recurse to idx + 1.
        """
        x = skel[idx]
        need_d = info.out_deg[x]
        nl_ch = info.nonleaf_children[x]
        n_nl = len(nl_ch)
        n_lf = len(info.leaf_children[x])

        # Compute max available deg-1 leaf-arcs out of u right now
        avail_d1 = [
            (w, k)
            for (w, k) in leaf_out[u]
            if not (v_mask & (1 << w)) and not (c_mask & (1 << k))
        ]
        # Minimum degree sum that MUST come from higher-deg bundles
        min_hi_sum = max(0, need_d - len(avail_d1))

        for bundles_sub, hi_sum, add_vm, add_cm in _iter_bundle_subsets_exact(
            hi_bundles[u], need_d, min_hi_sum, v_mask, c_mask
        ):
            if node_counter[0] > node_limit:
                return False
            chosen_hi[idx] = bundles_sub
            new_vm = v_mask | add_vm
            new_cm = c_mask | add_cm

            # Vertices provided by higher-deg bundles
            w_hi_list = [w for _, nt in bundles_sub for w in nt]
            assert len(w_hi_list) == hi_sum

            # Quick check: even if all n_nl non-leaf children go into w_hi_list,
            # remaining w_hi_list vertices become leaf children, so hi_sum - n_nl <= n_lf
            if hi_sum - n_nl > n_lf:
                continue

            if n_nl == 0:
                # All children of x are leaves of F!
                # Check if enough remaining deg-1 leaf-arcs exist after reserving add_vm/add_cm
                need_d1_lf = need_d - hi_sum
                if need_d1_lf > 0:
                    cnt_d1 = 0
                    for w, k in avail_d1:
                        if not (add_vm & (1 << w)) and not (add_cm & (1 << k)):
                            cnt_d1 += 1
                    if cnt_d1 < need_d1_lf:
                        continue
                hi_leaf_verts[idx] = w_hi_list
                rem_leaf_needs[idx] = need_d1_lf
                if bt_node(idx + 1, new_vm, new_cm):
                    return True
            else:
                # Filter remaining deg-1 leaf-arcs not overlapping with add_vm / add_cm
                d1_rem = [
                    (w, k)
                    for (w, k) in avail_d1
                    if not (add_vm & (1 << w)) and not (add_cm & (1 << k))
                ]
                # Assign each non-leaf child nl_ch[0..n_nl-1]
                # Candidates for a non-leaf child are:
                #   - (w, -1) for unused w in w_hi_list
                #   - (w, k) for unused (w, k) in d1_rem
                if assign_nonleaf(
                    idx,
                    nl_ch,
                    0,
                    w_hi_list,
                    0,  # bitmask of used indices in w_hi_list
                    d1_rem,
                    new_vm,
                    new_cm,
                    hi_sum,
                    n_lf,
                    need_d,
                ):
                    return True

        chosen_hi[idx] = []
        hi_leaf_verts[idx] = []
        rem_leaf_needs[idx] = 0
        return False

    def assign_nonleaf(
        parent_idx: int,
        nl_ch: List[int],
        pos: int,
        w_hi_list: List[int],
        used_hi_pos_mask: int,
        d1_rem: List[Tuple[int, int]],
        v_mask: int,
        c_mask: int,
        hi_sum: int,
        n_lf: int,
        need_d: int,
    ) -> bool:
        if node_counter[0] > node_limit:
            return False
        if pos == len(nl_ch):
            # Unused vertices in w_hi_list cover leaf-children of parent
            rem_hi_verts = [
                w_hi_list[j]
                for j in range(len(w_hi_list))
                if not (used_hi_pos_mask & (1 << j))
            ]
            if len(rem_hi_verts) > n_lf:
                return False
            hi_leaf_verts[parent_idx] = rem_hi_verts
            rem_leaf_needs[parent_idx] = n_lf - len(rem_hi_verts)
            # Check enough deg-1 leaf-arcs still available for rem_leaf_needs[parent_idx]
            if rem_leaf_needs[parent_idx] > 0:
                cnt = 0
                for w, k in d1_rem:
                    if not (v_mask & (1 << w)) and not (c_mask & (1 << k)):
                        cnt += 1
                if cnt < rem_leaf_needs[parent_idx]:
                    return False
            return bt_node(parent_idx + 1, v_mask, c_mask)

        y = nl_ch[pos]
        y_idx = skel_idx[y]
        sym_prev = info.sym_prev_sibling[y]
        min_w = host_of_skel[skel_idx[sym_prev]] + 1 if sym_prev is not None else 0

        # Prune: remaining hi vertices that can be absorbed by remaining non-leaf children
        # is at most (len(nl_ch) - pos); leftover hi vertices must be <= n_lf
        unused_hi_cnt = hi_sum - used_hi_pos_mask.bit_count()
        rem_nl_cnt = len(nl_ch) - pos
        if unused_hi_cnt - rem_nl_cnt > n_lf:
            return False

        # Option A: pick w from unused vertices of w_hi_list
        for j, w in enumerate(w_hi_list):
            if (used_hi_pos_mask & (1 << j)) or w < min_w:
                continue
            host_of_skel[y_idx] = w
            skel_parent_leaf_color[y_idx] = -1
            if assign_nonleaf(
                parent_idx,
                nl_ch,
                pos + 1,
                w_hi_list,
                used_hi_pos_mask | (1 << j),
                d1_rem,
                v_mask,
                c_mask,
                hi_sum,
                n_lf,
                need_d,
            ):
                return True

        # Option B: pick (w, k) from d1_rem (only if leftover unused_hi_cnt doesn't exceed n_lf + rem_nl_cnt - 1)
        if unused_hi_cnt - (rem_nl_cnt - 1) <= n_lf:
            for w, k in d1_rem:
                if w < min_w or (v_mask & (1 << w)) or (c_mask & (1 << k)):
                    continue
                host_of_skel[y_idx] = w
                skel_parent_leaf_color[y_idx] = k
                if assign_nonleaf(
                    parent_idx,
                    nl_ch,
                    pos + 1,
                    w_hi_list,
                    used_hi_pos_mask,
                    d1_rem,
                    v_mask | (1 << w),
                    c_mask | (1 << k),
                    hi_sum,
                    n_lf,
                    need_d,
                ):
                    return True

        host_of_skel[y_idx] = -1
        skel_parent_leaf_color[y_idx] = -1
        return False

    ok = bt_node(0, 0, 0)
    budget_hit = node_counter[0] > node_limit
    if not ok:
        return StepSearchResult(ok=False, nodes_explored=node_counter[0], budget_hit=budget_hit, roots_tried=1)

    # Reconstruct full embedding phi and swaps
    leaf_arcs = found_leaf_arcs[0]
    assert leaf_arcs is not None
    phi = [-1] * n
    phi[info.root] = m
    used_hosts: Set[int] = set()
    swaps: List[Tuple[int, int, Tuple[int, ...]]] = []
    hi_bundle_cnt = 0
    max_b_deg = 1

    for i, x in enumerate(skel):
        u = host_of_skel[i]
        phi[x] = u
        used_hosts.add(u)
        # Higher-deg bundles chosen at u
        for k, nt in chosen_hi[i]:
            swaps.append((k, u, nt))
            hi_bundle_cnt += 1
            if len(nt) > max_b_deg:
                max_b_deg = len(nt)
        # If parent -> x used a deg-1 leaf-arc, record it
        sp = info.skel_parent[x]
        if sp is not None and skel_parent_leaf_color[i] != -1:
            up = host_of_skel[skel_idx[sp]]
            swaps.append((skel_parent_leaf_color[i], up, (u,)))

    for i, x in enumerate(skel):
        u = host_of_skel[i]
        l_children = info.leaf_children[x]
        # Leaf children covered by w_hi + leaf_arcs[i]
        assigned_w: List[int] = list(hi_leaf_verts[i])
        for w, k in leaf_arcs[i]:
            assigned_w.append(w)
            swaps.append((k, u, (w,)))
        assert len(assigned_w) == len(l_children)
        for child_node, w in zip(l_children, assigned_w):
            phi[child_node] = w
            used_hosts.add(w)

    remaining_hosts = [u for u in range(m) if u not in used_hosts]
    assert len(remaining_hosts) == len(info.isolated_roots)
    for x, u in zip(info.isolated_roots, remaining_hosts):
        phi[x] = u

    step = SwapStep(
        n=n,
        mode="multidegree",
        root=info.root,
        phi=phi,
        swaps=swaps,
        used_multidegree_bundles=hi_bundle_cnt,
        max_bundle_deg=max_b_deg,
    )
    return StepSearchResult(ok=True, step=step, nodes_explored=node_counter[0], roots_tried=1)


def solve_multidegree_step(
    state: PackingState,
    edges_n: List[Edge],
    *,
    node_limit_per_root: int = 200_000,
    heuristic: str = "balanced",
    rng: Optional[random.Random] = None,
    try_rainbow_first: bool = True,
    try_all_roots: bool = True,
) -> StepSearchResult:
    """Find a Multi-Degree Vertex-Swap Embedding of T_n into `state`."""
    if try_rainbow_first:
        r_res = solve_rainbow_step(
            state,
            edges_n,
            node_limit_per_root=min(50_000, node_limit_per_root),
            heuristic=heuristic,
            rng=rng,
            try_all_roots=try_all_roots,
        )
        if r_res.ok:
            return r_res

    n = state.m + 1
    rootings = distinct_rootings(n, edges_n)
    if not try_all_roots:
        rootings = rootings[:1]
    total_nodes = 0
    any_budget = False
    for idx, info in enumerate(rootings):
        res = solve_multidegree_for_root(
            state,
            info,
            node_limit=node_limit_per_root,
            heuristic=heuristic,
            rng=rng,
        )
        total_nodes += res.nodes_explored
        any_budget = any_budget or res.budget_hit
        if res.ok:
            res.nodes_explored = total_nodes
            res.roots_tried = idx + 1
            return res
    return StepSearchResult(
        ok=False,
        nodes_explored=total_nodes,
        budget_hit=any_budget,
        roots_tried=len(rootings),
    )


# ---------------------------------------------------------------------------
# 7. Failure Diagnosis for Rainbow Leaf-Arc Embedding
# ---------------------------------------------------------------------------


def diagnose_rainbow_failure(
    state: PackingState,
    edges_n: List[Edge],
    *,
    node_limit_per_root: int = 200_000,
) -> Dict[str, Any]:
    """Classify the exact failure cause of Rainbow Leaf-Arc Embedding for every distinct rooting."""
    m = state.m
    n = m + 1
    diag = state.diagnostics()
    out_sorted = diag["out_degs_sorted"]
    total_arcs = diag["total_leaf_arcs"]

    per_root: List[Dict[str, Any]] = []
    for info in distinct_rootings(n, edges_n):
        req_degs = sorted((info.out_deg[x] for x in info.skeleton), reverse=True)
        entry: Dict[str, Any] = {
            "root": info.root,
            "root_deg": info.root_deg,
            "forest_edges": info.num_forest_edges,
            "req_out_degs": req_degs,
        }
        if info.num_forest_edges > total_arcs:
            entry["cause"] = "total_leaf_arc_shortage"
        elif len(req_degs) > m or any(a < r for r, a in zip(req_degs, out_sorted)):
            entry["cause"] = "out_degree_shortage"
        else:
            # Test uncolored digraph embedding (ignoring colors!)
            uncol = solve_rainbow_for_root(
                state, info, node_limit=node_limit_per_root, ignore_colors=True
            )
            if uncol.ok:
                entry["cause"] = "color_conflict"
            elif uncol.budget_hit:
                entry["cause"] = "budget_exceeded_uncolored"
            else:
                # Distinguish head_collision vs skeleton/acyclicity:
                # For depth-2 forests (no skeleton edges!), uncolored failure is purely head_collision!
                has_skel_edges = any(info.skel_parent[x] is not None for x in info.skeleton)
                entry["cause"] = "digraph_structure_or_head_collision" if has_skel_edges else "head_collision"
        per_root.append(entry)

    # Summarize primary cause across all rootings (most permissive root = deepest failure level)
    priority = {
        "color_conflict": 5,
        "budget_exceeded_uncolored": 4,
        "head_collision": 3,
        "digraph_structure_or_head_collision": 2,
        "out_degree_shortage": 1,
        "total_leaf_arc_shortage": 0,
    }
    best_root = max(per_root, key=lambda e: priority.get(e["cause"], -1))
    return {
        "n": n,
        "primary_cause": best_root["cause"],
        "best_root_detail": best_root,
        "all_roots": per_root,
        "L_diag": diag,
    }


# ---------------------------------------------------------------------------
# 8. Full Sequence Packers (Greedy/Restart + Exact Multi-Step Backtracker)
# ---------------------------------------------------------------------------


@dataclass
class SequencePackResult:
    ok: bool
    n: int
    mode: str
    failed_at: Optional[int] = None
    state: Optional[PackingState] = None
    steps: List[SwapStep] = field(default_factory=list)
    diagnostics_by_step: List[Dict[str, Any]] = field(default_factory=list)
    failure_diagnosis: Optional[Dict[str, Any]] = None
    verified: bool = False
    restarts_used: int = 0


def pack_sequence_forward(
    trees_by_k: Mapping[int, List[Edge]],
    *,
    mode: str = "rainbow",  # "rainbow" or "multidegree"
    verify_every_step: bool = False,
    verify_final: bool = True,
    collect_diagnostics: bool = True,
    node_limit_per_root: int = 100_000,
    max_restarts: int = 6,
    seed: int = 20260743,
) -> SequencePackResult:
    """Pack T_2..T_n bottom-up using Rainbow Leaf-Arc or Multi-Degree Vertex-Swap.

    Tries deterministic strategies ("balanced", "min_fit", "max_out") first, then randomized
    restarts if needed. Verifies final packing (and optionally every step) via `independent_checker`.
    """
    n = max(trees_by_k.keys())
    assert set(trees_by_k.keys()) == set(range(2, n + 1))

    strategies: List[Tuple[str, Optional[random.Random]]] = [
        ("balanced", None),
        ("min_fit", None),
        ("max_out", None),
    ]
    base_rng = random.Random(seed)
    for _ in range(max(0, max_restarts - len(strategies))):
        strategies.append(("random", random.Random(base_rng.randrange(10**9))))

    best_fail: Optional[SequencePackResult] = None

    for attempt, (heur, rng) in enumerate(strategies[: max(1, max_restarts)]):
        state = PackingState.initial_k2()
        steps: List[SwapStep] = []
        diags: List[Dict[str, Any]] = []
        if collect_diagnostics:
            diags.append(state.diagnostics())

        failed_k: Optional[int] = None
        for k in range(3, n + 1):
            if mode == "rainbow":
                res = solve_rainbow_step(
                    state,
                    trees_by_k[k],
                    node_limit_per_root=node_limit_per_root,
                    heuristic=heur,
                    rng=rng,
                )
            elif mode == "multidegree":
                res = solve_multidegree_step(
                    state,
                    trees_by_k[k],
                    node_limit_per_root=node_limit_per_root,
                    heuristic=heur,
                    rng=rng,
                    try_rainbow_first=True,
                )
            else:
                raise ValueError(f"Unknown mode {mode!r}")

            if not res.ok or res.step is None:
                failed_k = k
                break

            state = state.apply_step(trees_by_k[k], res.step, inplace=True)
            steps.append(res.step)
            if verify_every_step:
                vres = state.verify()
                assert vres.ok, f"VERIFIER REJECTED step k={k}: {vres.errors}"
                state.verify_digraph_invariants()
            if collect_diagnostics:
                diags.append(state.diagnostics())

        if failed_k is None:
            verified = False
            if verify_final:
                vres = state.verify()
                assert vres.ok, f"VERIFIER REJECTED final packing n={n}: {vres.errors}"
                state.verify_digraph_invariants()
                verified = True
            return SequencePackResult(
                ok=True,
                n=n,
                mode=mode,
                state=state,
                steps=steps,
                diagnostics_by_step=diags,
                verified=verified,
                restarts_used=attempt,
            )

        # Record deepest failure
        if best_fail is None or failed_k > (best_fail.failed_at or 0):
            fdiag = diagnose_rainbow_failure(state, trees_by_k[failed_k]) if mode == "rainbow" else None
            best_fail = SequencePackResult(
                ok=False,
                n=n,
                mode=mode,
                failed_at=failed_k,
                state=state,
                steps=steps,
                diagnostics_by_step=diags,
                failure_diagnosis=fdiag,
                verified=False,
                restarts_used=attempt,
            )

    assert best_fail is not None
    return best_fail


# ---------------------------------------------------------------------------
# 9. Exact Multi-Step Backtracking (for Small n, Proving True Reachability / UNSAT)
# ---------------------------------------------------------------------------


def _enum_all_rainbow_steps_for_root(
    state: PackingState,
    info: RootedForestInfo,
    max_solutions: int = 2000,
) -> List[SwapStep]:
    """Enumerate ALL distinct Rainbow Leaf-Arc SwapSteps (up to `max_solutions`)
    for a single rooting of T_n into `state`. Intended for exact small-n proofs (n <= 8).
    """
    m = state.m
    n = m + 1
    if info.num_forest_edges == 0:
        phi = [-1] * n
        phi[info.root] = m
        for idx, x in enumerate(info.isolated_roots):
            phi[x] = idx
        return [SwapStep(n=n, mode="rainbow", root=info.root, phi=phi, swaps=[])]

    leaf_out = state.leaf_out
    out_degs = [len(leaf_out[u]) for u in range(m)]
    skel = info.skeleton
    skel_len = len(skel)
    skel_idx = {x: i for i, x in enumerate(skel)}
    leaf_needs = [len(info.leaf_children[x]) for x in skel]

    host_of_skel = [-1] * skel_len
    skel_arc_color = [-1] * skel_len
    solutions: List[SwapStep] = []

    def enum_leaves(
        i: int,
        v_mask: int,
        c_mask: int,
        acc: List[List[Tuple[int, int]]],
    ) -> None:
        if len(solutions) >= max_solutions:
            return
        if i == skel_len:
            phi = [-1] * n
            phi[info.root] = m
            used_hosts: Set[int] = set()
            swaps: List[Tuple[int, int, Tuple[int, ...]]] = []
            for j, x in enumerate(skel):
                u = host_of_skel[j]
                phi[x] = u
                used_hosts.add(u)
                sp = info.skel_parent[x]
                if sp is not None:
                    swaps.append((skel_arc_color[j], host_of_skel[skel_idx[sp]], (u,)))
            for j, x in enumerate(skel):
                u = host_of_skel[j]
                for ch, (w, k) in zip(info.leaf_children[x], acc[j]):
                    phi[ch] = w
                    used_hosts.add(w)
                    swaps.append((k, u, (w,)))
            rem_h = [u for u in range(m) if u not in used_hosts]
            for x, u in zip(info.isolated_roots, rem_h):
                phi[x] = u
            solutions.append(SwapStep(n=n, mode="rainbow", root=info.root, phi=phi, swaps=swaps))
            return

        need = leaf_needs[i]
        if need == 0:
            acc[i] = []
            enum_leaves(i + 1, v_mask, c_mask, acc)
            return

        u = host_of_skel[i]
        cands = [
            (w, k)
            for (w, k) in leaf_out[u]
            if not (v_mask & (1 << w)) and not (c_mask & (1 << k))
        ]
        if len(cands) < need:
            return

        picked: List[Tuple[int, int]] = []

        def comb(pos: int, left: int, vm: int, cm: int) -> None:
            if len(solutions) >= max_solutions:
                return
            if left == 0:
                acc[i] = list(picked)
                enum_leaves(i + 1, vm, cm, acc)
                return
            if len(cands) - pos < left:
                return
            for p in range(pos, len(cands) - left + 1):
                w, k = cands[p]
                picked.append((w, k))
                comb(p + 1, left - 1, vm | (1 << w), cm | (1 << k))
                picked.pop()

        comb(0, need, v_mask, c_mask)

    def bt_skel(idx: int, v_mask: int, c_mask: int) -> None:
        if len(solutions) >= max_solutions:
            return
        if idx == skel_len:
            enum_leaves(0, v_mask, c_mask, [[] for _ in range(skel_len)])
            return
        x = skel[idx]
        need_d = info.out_deg[x]
        sp = info.skel_parent[x]
        sym_prev = info.sym_prev_sibling[x]
        min_u = host_of_skel[skel_idx[sym_prev]] + 1 if sym_prev is not None else 0
        if sp is None:
            for u in range(min_u, m):
                if (v_mask & (1 << u)) or out_degs[u] < need_d:
                    continue
                host_of_skel[idx] = u
                bt_skel(idx + 1, v_mask | (1 << u), c_mask)
            host_of_skel[idx] = -1
        else:
            up = host_of_skel[skel_idx[sp]]
            for w, k in leaf_out[up]:
                if w < min_u or (v_mask & (1 << w)) or (c_mask & (1 << k)) or out_degs[w] < need_d:
                    continue
                host_of_skel[idx] = w
                skel_arc_color[idx] = k
                bt_skel(idx + 1, v_mask | (1 << w), c_mask | (1 << k))
            host_of_skel[idx] = -1
            skel_arc_color[idx] = -1

    bt_skel(0, 0, 0)
    return solutions


def canonical_colored_state_key(state: PackingState) -> Tuple[Any, ...]:
    """Fast isomorphism-invariant key for deduplicating PackingStates on small m <= 7.
    Note: for exact completeness, we ONLY deduplicate identical labeled edge colorings
    OR exact vertex-permutation canonical forms for m <= 6!
    """
    m = state.m
    # Build edge-color matrix
    mat = [[0] * m for _ in range(m)]
    for k in range(2, m + 1):
        for u, nbrs in state.host_adj[k].items():
            for w in nbrs:
                mat[u][w] = k
    if m <= 6:
        # Exact canonicalization under S_m (at most 720 perms for m=6, 120 for m=5, 24 for m=4!)
        import itertools
        best: Optional[Tuple[int, ...]] = None
        # Narrow permutations using vertex color-degree signatures!
        sigs = [tuple(sorted(mat[u])) for u in range(m)]
        groups: Dict[Tuple[int, ...], List[int]] = {}
        for u, s in enumerate(sigs):
            groups.setdefault(s, []).append(u)
        ordered_groups = [groups[s] for s in sorted(groups)]
        perm_iters = [list(itertools.permutations(g)) for g in ordered_groups]
        for prod in itertools.product(*perm_iters):
            perm = [u for grp in prod for u in grp]
            flat = tuple(mat[perm[i]][perm[j]] for i in range(m) for j in range(i + 1, m))
            if best is None or flat < best:
                best = flat
        assert best is not None
        return best
    # For m >= 7: exact labeled key (never falsely merges distinct states!)
    return tuple(mat[i][j] for i in range(m) for j in range(i + 1, m))


def exact_multistep_rainbow_search(
    trees_by_k: Mapping[int, List[Edge]],
    *,
    max_states_per_level: int = 5000,
    verify_solution: bool = True,
) -> Tuple[bool, Optional[PackingState], Dict[str, Any]]:
    """EXACT breadth/depth reachability search over ALL Rainbow Leaf-Arc sequences from K_2.

    If `truncated == False` and result is `False`, this PROVES that NO sequence of Rainbow
    Leaf-Arc steps from K_2 can pack `trees_by_k`!
    """
    n = max(trees_by_k.keys())
    states: List[PackingState] = [PackingState.initial_k2()]
    truncated = False
    level_counts: Dict[int, int] = {2: 1}

    for k in range(3, n + 1):
        edges_k = trees_by_k[k]
        rootings = distinct_rootings(k, edges_k)

        # At the final level k == n, we only need ONE valid step!
        if k == n:
            for st in states:
                res = solve_rainbow_step(st, edges_k, node_limit_per_root=500_000)
                if res.ok and res.step is not None:
                    final_st = st.apply_step(edges_k, res.step, inplace=False)
                    if verify_solution:
                        vres = final_st.verify()
                        assert vres.ok, f"VERIFIER REJECTED exact search result: {vres.errors}"
                    return True, final_st, {"level_counts": level_counts, "truncated": truncated}
            # Diagnose failure on the first (or representative) state at level n-1
            diag = diagnose_rainbow_failure(states[0], edges_k) if states else None
            return False, None, {
                "level_counts": level_counts,
                "truncated": truncated,
                "failed_at": n,
                "num_prev_states": len(states),
                "sample_failure_diagnosis": diag,
            }

        next_states: List[PackingState] = []
        seen_keys: Set[Tuple[Any, ...]] = set()
        for st in states:
            for info in rootings:
                steps = _enum_all_rainbow_steps_for_root(st, info, max_solutions=2000)
                if len(steps) >= 2000:
                    truncated = True
                for step in steps:
                    nst = st.apply_step(edges_k, step, inplace=False)
                    key = canonical_colored_state_key(nst)
                    if key not in seen_keys:
                        seen_keys.add(key)
                        next_states.append(nst)
                        if len(next_states) >= max_states_per_level:
                            truncated = True
                            break
                if truncated:
                    break
            if truncated:
                break

        level_counts[k] = len(next_states)
        if not next_states:
            diag = diagnose_rainbow_failure(states[0], edges_k) if states else None
            return False, None, {
                "level_counts": level_counts,
                "truncated": truncated,
                "failed_at": k,
                "num_prev_states": len(states),
                "sample_failure_diagnosis": diag,
            }
        states = next_states

    return True, states[0], {"level_counts": level_counts, "truncated": truncated}


# ---------------------------------------------------------------------------
# 10. Zero-Backtracking Deterministic Solver for Depth-2 / Triple Stars
# ---------------------------------------------------------------------------


def decompose_depth2_tree(n: int, edges: Sequence[Edge]) -> Tuple[int, List[int], List[Tuple[int, List[int]]]]:
    """Decompose a diameter <= 4 (depth-2) tree T_n around its canonical center c.

    Returns `(center_c, direct_leaves_of_c, branches)` where `branches` is a list of
    `(hub_node, leaf_children_of_hub)` sorted by `len(leaf_children_of_hub)` descending.
    Raises ValueError if T_n has diameter > 4.
    """
    adj = tree_adj(n, edges)
    centers = ic.tree_centers(n, set(canonical_edge(u, v) for u, v in edges))
    # For diameter <= 3 (2 centers), pick the higher-degree center
    c = max(centers, key=lambda v: (len(adj[v]), -v))
    direct_leaves: List[int] = []
    branches: List[Tuple[int, List[int]]] = []
    for nb in adj[c]:
        if len(adj[nb]) == 1:
            direct_leaves.append(nb)
        else:
            hub_leaves: List[int] = []
            for w in adj[nb]:
                if w == c:
                    continue
                if len(adj[w]) != 1:
                    raise ValueError(f"Tree is not depth-2 (diameter > 4): node {w} at dist 2 has deg {len(adj[w])}")
                hub_leaves.append(w)
            branches.append((nb, hub_leaves))
    branches.sort(key=lambda item: (-len(item[1]), item[0]))
    return c, direct_leaves, branches


def _assign_star_arcs_zero_backtrack(
    state: PackingState,
    hosts: List[int],
    needs: List[int],
    init_used_v_mask: int,
    init_used_c_mask: int,
    *,
    arc_policy: str = "mrv_low_conflict",
) -> Tuple[Optional[List[List[Tuple[int, int]]]], Dict[str, Any]]:
    """Pure ZERO-BACKTRACKING deterministic arc assignment for stars at `hosts` with `needs`.

    Supported `arc_policy` values:
      - "plain": sequential largest-first, first valid arcs in leaf_out[u]
      - "plentiful_color": sequential largest-first, largest L(T_k) colors first
      - "low_conflict": sequential largest-first, minimize overlap with later centers' heads+colors
      - "mrv_low_conflict": dynamic MRV star order (tightest star first), low-conflict arcs (0 backtracking!)
      - "arc_mrv_low_conflict": dynamic arc-by-arc MRV (1 arc at a time for tightest star, 0 backtracking!)
    """
    m = state.m
    leaf_out = state.leaf_out
    s = len(hosts)
    active = [i for i in range(s) if needs[i] > 0]

    # Precompute color leaf-counts L(T_k) in L_m
    color_L = [0] * (m + 2)
    for u in range(m):
        for _, k in leaf_out[u]:
            color_L[k] += 1

    # Initial available arcs per star (excluding init_used_v_mask & init_used_c_mask)
    init_avail: List[List[Tuple[int, int]]] = [[] for _ in range(s)]
    for i in active:
        u = hosts[i]
        init_avail[i] = [
            (w, k)
            for (w, k) in leaf_out[u]
            if not (init_used_v_mask & (1 << w)) and not (init_used_c_mask & (1 << k))
        ]

    # Compute exact pairwise head-overlap and color-overlap telemetry among active centers
    head_sets = [set(w for w, _ in leaf_out[hosts[i]]) for i in active]
    color_sets = [set(k for _, k in leaf_out[hosts[i]]) for i in active]
    max_pair_h = 0
    max_pair_h_ratio = 0.0
    max_pair_c = 0
    max_pair_c_ratio = 0.0
    for a in range(len(active)):
        la = len(leaf_out[hosts[active[a]]])
        for b in range(a + 1, len(active)):
            lb = len(leaf_out[hosts[active[b]]])
            denom = min(la, lb) if min(la, lb) > 0 else 1
            ho = len(head_sets[a] & head_sets[b])
            co = len(color_sets[a] & color_sets[b])
            if ho > max_pair_h:
                max_pair_h = ho
            if ho / denom > max_pair_h_ratio:
                max_pair_h_ratio = ho / denom
            if co > max_pair_c:
                max_pair_c = co
            if co / denom > max_pair_c_ratio:
                max_pair_c_ratio = co / denom

    center_slacks = [len(init_avail[i]) - needs[i] for i in active]
    min_init_slack = min(center_slacks) if center_slacks else 0

    telemetry: Dict[str, Any] = {
        "num_active_stars": len(active),
        "min_init_slack": min_init_slack,
        "max_pair_head_overlap": max_pair_h,
        "max_pair_head_overlap_ratio": max_pair_h_ratio,
        "max_pair_color_overlap": max_pair_c,
        "max_pair_color_overlap_ratio": max_pair_c_ratio,
        "min_greedy_slack": 10**9,
        "max_blocked_arcs": 0,
        "max_blocked_ratio": 0.0,
    }

    if not active:
        telemetry["min_greedy_slack"] = 0
        return [[] for _ in range(s)], telemetry

    if min_init_slack < 0:
        telemetry["min_greedy_slack"] = min_init_slack
        return None, telemetry

    chosen: List[List[Tuple[int, int]]] = [[] for _ in range(s)]
    v_mask = init_used_v_mask
    c_mask = init_used_c_mask

    if arc_policy == "arc_mrv_low_conflict":
        rem = list(needs)
        # Precompute head/color frequencies across active centers
        h_freq = [0] * m
        c_freq = [0] * (m + 2)
        for i in active:
            for w, k in init_avail[i]:
                h_freq[w] += 1
                c_freq[k] += 1

        total_left = sum(rem[i] for i in active)
        while total_left > 0:
            best_i = -1
            best_slack = 10**9
            best_cands: List[Tuple[int, int]] = []
            for i in active:
                if rem[i] == 0:
                    continue
                cands = [
                    (w, k)
                    for (w, k) in init_avail[i]
                    if not (v_mask & (1 << w)) and not (c_mask & (1 << k))
                ]
                slack = len(cands) - rem[i]
                if slack < telemetry["min_greedy_slack"]:
                    telemetry["min_greedy_slack"] = slack
                blocked = len(init_avail[i]) - len(cands) - len(chosen[i])
                if blocked > telemetry["max_blocked_arcs"]:
                    telemetry["max_blocked_arcs"] = blocked
                if len(init_avail[i]) > 0 and blocked / len(init_avail[i]) > telemetry["max_blocked_ratio"]:
                    telemetry["max_blocked_ratio"] = blocked / len(init_avail[i])
                if slack < 0:
                    return None, telemetry
                if slack < best_slack or (slack == best_slack and rem[i] > rem[best_i]):
                    best_slack = slack
                    best_i = i
                    best_cands = cands

            # Pick single lowest-conflict arc for best_i
            # Recompute dynamic conflict only against STILL-UNFINISHED other stars!
            # (Fast because len(active) <= n/2 <= 20)
            other_h = [0] * m
            other_c = [0] * (m + 2)
            for j in active:
                if j == best_i or rem[j] == 0:
                    continue
                for w, k in init_avail[j]:
                    if not (v_mask & (1 << w)) and not (c_mask & (1 << k)):
                        other_h[w] += 1
                        other_c[k] += 1

            w_pick, k_pick = min(
                best_cands,
                key=lambda wk: (other_h[wk[0]] + other_c[wk[1]], max(other_h[wk[0]], other_c[wk[1]]), -color_L[wk[1]], wk[0]),
            )
            chosen[best_i].append((w_pick, k_pick))
            v_mask |= 1 << w_pick
            c_mask |= 1 << k_pick
            rem[best_i] -= 1
            total_left -= 1

        return chosen, telemetry

    # Star-at-a-time zero-backtracking policies
    done = [needs[i] == 0 for i in range(s)]
    remaining_stars = list(active)

    while remaining_stars:
        # Select next star to fill
        if arc_policy == "mrv_low_conflict":
            best_pos = 0
            best_key = (10**9, 0)
            best_cands_list: List[Tuple[int, int]] = []
            for pos, i in enumerate(remaining_stars):
                cands = [
                    (w, k)
                    for (w, k) in init_avail[i]
                    if not (v_mask & (1 << w)) and not (c_mask & (1 << k))
                ]
                slack = len(cands) - needs[i]
                if slack < telemetry["min_greedy_slack"]:
                    telemetry["min_greedy_slack"] = slack
                blocked = len(init_avail[i]) - len(cands)
                if blocked > telemetry["max_blocked_arcs"]:
                    telemetry["max_blocked_arcs"] = blocked
                if len(init_avail[i]) > 0 and blocked / len(init_avail[i]) > telemetry["max_blocked_ratio"]:
                    telemetry["max_blocked_ratio"] = blocked / len(init_avail[i])
                if slack < 0:
                    return None, telemetry
                key = (slack, -needs[i])
                if key < best_key:
                    best_key = key
                    best_pos = pos
                    best_cands_list = cands
            i = remaining_stars.pop(best_pos)
            cands = best_cands_list
        else:
            i = remaining_stars.pop(0)
            cands = [
                (w, k)
                for (w, k) in init_avail[i]
                if not (v_mask & (1 << w)) and not (c_mask & (1 << k))
            ]
            slack = len(cands) - needs[i]
            if slack < telemetry["min_greedy_slack"]:
                telemetry["min_greedy_slack"] = slack
            blocked = len(init_avail[i]) - len(cands)
            if blocked > telemetry["max_blocked_arcs"]:
                telemetry["max_blocked_arcs"] = blocked
            if len(init_avail[i]) > 0 and blocked / len(init_avail[i]) > telemetry["max_blocked_ratio"]:
                telemetry["max_blocked_ratio"] = blocked / len(init_avail[i])
            if slack < 0:
                return None, telemetry

        need = needs[i]
        if arc_policy == "plain":
            picked = cands[:need]
        elif arc_policy == "plentiful_color":
            cands.sort(key=lambda wk: (-color_L[wk[1]], wk[0]))
            picked = cands[:need]
        elif arc_policy in ("low_conflict", "mrv_low_conflict"):
            other_h = [0] * m
            other_c = [0] * (m + 2)
            for j in remaining_stars:
                for w, k in init_avail[j]:
                    if not (v_mask & (1 << w)) and not (c_mask & (1 << k)):
                        other_h[w] += 1
                        other_c[k] += 1
            cands.sort(
                key=lambda wk: (other_h[wk[0]] + other_c[wk[1]], max(other_h[wk[0]], other_c[wk[1]]), -color_L[wk[1]], wk[0])
            )
            picked = cands[:need]
        else:
            raise ValueError(f"Unknown arc_policy {arc_policy!r}")

        chosen[i] = picked
        for w, k in picked:
            v_mask |= 1 << w
            c_mask |= 1 << k
        done[i] = True

    return chosen, telemetry


def solve_depth2_zero_backtrack(
    state: PackingState,
    edges_n: List[Edge],
    *,
    rooting_policy: str = "max_deg",
    center_policy: str = "max_out",
    arc_policy: str = "arc_mrv_low_conflict",
) -> Tuple[Optional[SwapStep], Dict[str, Any]]:
    """Pure ZERO-BACKTRACKING deterministic Rainbow Leaf-Arc step for ANY diameter <= 4 tree.

    Parameters:
      - rooting_policy: "center", "max_deg", "max_deg_hub_tie", "hybrid_half", "hub_always"
      - center_policy:  "max_out", "min_fit", "recent_first", "oldest_fit", "min_fit_margin"
      - arc_policy:     "plain", "plentiful_color", "low_conflict", "mrv_low_conflict", "arc_mrv_low_conflict"
    """
    m = state.m
    n = m + 1
    c, direct_leaves, branches = decompose_depth2_tree(n, edges_n)
    r0 = len(direct_leaves)
    t = len(branches)
    a_list = [len(lf) for _, lf in branches]  # sorted descending
    out_degs = [len(state.leaf_out[u]) for u in range(m)]
    in_degs = [len(state.leaf_in[u]) for u in range(m)]
    out_sorted = sorted(out_degs, reverse=True)

    # Trivial star S_n
    if t == 0:
        phi = [-1] * n
        phi[c] = m
        for idx, lf in enumerate(direct_leaves):
            phi[lf] = idx
        step = SwapStep(n=n, mode="rainbow", root=c, phi=phi, swaps=[])
        return step, {
            "ok": True,
            "root_is_center": True,
            "req_out_degs": [],
            "out_sorted": out_sorted,
            "min_dom_margin": out_sorted[0] if out_sorted else 0,
            "min_init_slack": m,
            "min_greedy_slack": m,
            "max_pair_head_overlap": 0,
            "max_pair_head_overlap_ratio": 0.0,
            "max_pair_color_overlap": 0,
            "max_pair_color_overlap_ratio": 0.0,
            "max_blocked_arcs": 0,
            "max_blocked_ratio": 0.0,
            "fail_stage": None,
        }

    # Decide rooting (center c vs largest hub s_1)
    d_c = r0 + t
    d_s1 = a_list[0] + 1
    if rooting_policy == "center":
        use_center = True
    elif rooting_policy == "max_deg":
        use_center = d_c >= d_s1
    elif rooting_policy == "max_deg_hub_tie":
        use_center = d_c > d_s1
    elif rooting_policy == "hybrid_half":
        use_center = a_list[0] <= (n - 2) // 2
    elif rooting_policy == "hub_always":
        use_center = False
    else:
        raise ValueError(f"Unknown rooting_policy {rooting_policy!r}")

    def pick_host(cands: List[int], need: int, margin_extra: int = 0) -> Optional[int]:
        elig = [u for u in cands if out_degs[u] >= need]
        if not elig:
            return None
        if center_policy == "max_out":
            return max(elig, key=lambda u: (out_degs[u], -in_degs[u], u))
        if center_policy == "min_fit":
            return min(elig, key=lambda u: (out_degs[u], in_degs[u], u))
        if center_policy == "recent_first":
            return max(elig)
        if center_policy == "oldest_fit":
            return min(elig)
        if center_policy == "min_fit_margin":
            elig_m = [u for u in elig if out_degs[u] >= need + margin_extra]
            if elig_m:
                return min(elig_m, key=lambda u: (out_degs[u], in_degs[u], u))
            return max(elig, key=lambda u: (out_degs[u], -in_degs[u], u))
        raise ValueError(f"Unknown center_policy {center_policy!r}")

    if use_center:
        req_degs = list(a_list)
        dom_margins = [out_sorted[i] - req_degs[i] for i in range(len(req_degs))] if len(req_degs) <= m else [-1]
        min_dom = min(dom_margins)

        # Pick t distinct hosts u_1..u_t for hubs s_1..s_t (ZERO backtracking)
        hosts: List[int] = []
        used_v_mask = 0
        for idx_b, a_i in enumerate(a_list):
            # Effective degree avoiding already-picked centers
            avail_hosts = []
            for u in range(m):
                if used_v_mask & (1 << u):
                    continue
                eff = sum(1 for w, _ in state.leaf_out[u] if not (used_v_mask & (1 << w)))
                if eff >= a_i:
                    avail_hosts.append(u)
            u_pick = pick_host(avail_hosts, a_i, margin_extra=t - 1)
            if u_pick is None:
                return None, {
                    "ok": False,
                    "root_is_center": True,
                    "req_out_degs": req_degs,
                    "out_sorted": out_sorted,
                    "min_dom_margin": min_dom,
                    "fail_stage": "center_selection",
                }
            hosts.append(u_pick)
            used_v_mask |= 1 << u_pick

        chosen, arc_tel = _assign_star_arcs_zero_backtrack(
            state, hosts, a_list, used_v_mask, 0, arc_policy=arc_policy
        )
        if chosen is None:
            arc_tel.update({
                "ok": False,
                "root_is_center": True,
                "req_out_degs": req_degs,
                "out_sorted": out_sorted,
                "min_dom_margin": min_dom,
                "fail_stage": "arc_assignment",
            })
            return None, arc_tel

        phi = [-1] * n
        phi[c] = m
        swaps: List[Tuple[int, int, Tuple[int, ...]]] = []
        final_used: Set[int] = set(hosts)
        for idx_b, (hub_node, hub_leaves) in enumerate(branches):
            u_h = hosts[idx_b]
            phi[hub_node] = u_h
            for lf_node, (w, k) in zip(hub_leaves, chosen[idx_b]):
                phi[lf_node] = w
                final_used.add(w)
                swaps.append((k, u_h, (w,)))
        rem_hosts = [u for u in range(m) if u not in final_used]
        assert len(rem_hosts) == r0
        for lf_node, u in zip(direct_leaves, rem_hosts):
            phi[lf_node] = u

        step = SwapStep(n=n, mode="rainbow", root=c, phi=phi, swaps=swaps)
        arc_tel.update({
            "ok": True,
            "root_is_center": True,
            "req_out_degs": req_degs,
            "out_sorted": out_sorted,
            "min_dom_margin": min_dom,
            "fail_stage": None,
        })
        return step, arc_tel

    # Hub-rooting: root at s_1 = branches[0][0]
    s1_node, s1_leaves = branches[0]
    rem_branches = branches[1:]
    rem_a = a_list[1:]  # sizes for s_2..s_t
    need_c_total = r0 + len(rem_branches)
    req_degs = sorted(([need_c_total] if need_c_total > 0 else []) + rem_a, reverse=True)
    dom_margins = [out_sorted[i] - req_degs[i] for i in range(len(req_degs))] if len(req_degs) <= m else [-1]
    min_dom = min(dom_margins) if dom_margins else 0

    # Trivial case: need_c_total == 0 (impossible since c has deg >= 2 unless n=2)
    if need_c_total == 0:
        phi = [-1] * n
        phi[s1_node] = m
        phi[c] = 0
        for idx, lf in enumerate(s1_leaves):
            phi[lf] = idx + 1
        step = SwapStep(n=n, mode="rainbow", root=s1_node, phi=phi, swaps=[])
        return step, {"ok": True, "root_is_center": False, "req_out_degs": [], "out_sorted": out_sorted, "min_dom_margin": 0, "min_init_slack": m, "min_greedy_slack": m, "max_pair_head_overlap": 0, "max_pair_head_overlap_ratio": 0.0, "max_pair_color_overlap": 0, "max_pair_color_overlap_ratio": 0.0, "max_blocked_arcs": 0, "max_blocked_ratio": 0.0, "fail_stage": None}

    # Find all feasible hosts u_c for center c (can match s_2..s_t in leaf_out[u_c])
    # Zero backtracking: for each candidate u_c, test greedy child hub assignment!
    def try_assign_hub_children(u_c: int) -> Optional[List[Tuple[int, int]]]:
        if out_degs[u_c] < need_c_total:
            return None
        picked_ch: List[Tuple[int, int]] = []
        vm = 1 << u_c
        cm = 0
        for a_i in rem_a:
            elig_arcs = [
                (w, k)
                for (w, k) in state.leaf_out[u_c]
                if not (vm & (1 << w)) and not (cm & (1 << k)) and out_degs[w] >= a_i
            ]
            if not elig_arcs:
                return None
            # Check effective degree avoiding vm
            elig_eff = [
                (w, k)
                for (w, k) in elig_arcs
                if sum(1 for w2, k2 in state.leaf_out[w] if not (vm & (1 << w2)) and not ((cm | (1 << k)) & (1 << k2))) >= a_i
            ]
            pool = elig_eff if elig_eff else elig_arcs
            if center_policy == "max_out":
                wk = max(pool, key=lambda p: (out_degs[p[0]], -in_degs[p[0]], p[0]))
            elif center_policy == "min_fit":
                wk = min(pool, key=lambda p: (out_degs[p[0]], in_degs[p[0]], p[0]))
            elif center_policy == "recent_first":
                wk = max(pool, key=lambda p: p[0])
            elif center_policy == "oldest_fit":
                wk = min(pool, key=lambda p: p[0])
            else:  # min_fit_margin
                pm = [p for p in pool if out_degs[p[0]] >= a_i + len(rem_a)]
                wk = min(pm, key=lambda p: (out_degs[p[0]], in_degs[p[0]], p[0])) if pm else max(pool, key=lambda p: (out_degs[p[0]], -in_degs[p[0]], p[0]))
            picked_ch.append(wk)
            vm |= 1 << wk[0]
            cm |= 1 << wk[1]
        # Verify u_c still has at least r0 remaining arcs for direct leaves
        if r0 > 0:
            rem_c = sum(1 for w, k in state.leaf_out[u_c] if not (vm & (1 << w)) and not (cm & (1 << k)))
            if rem_c < r0:
                return None
        return picked_ch

    feasible_uc: Dict[int, List[Tuple[int, int]]] = {}
    for u in range(m):
        ch_res = try_assign_hub_children(u)
        if ch_res is not None:
            feasible_uc[u] = ch_res

    if not feasible_uc:
        return None, {
            "ok": False,
            "root_is_center": False,
            "req_out_degs": req_degs,
            "out_sorted": out_sorted,
            "min_dom_margin": min_dom,
            "fail_stage": "hub_center_selection",
        }

    # Pick u_c deterministically among feasible_uc using center_policy (preferring u_c that
    # maximizes min slack of its assigned children on ties, or pure center_policy!)
    u_c = pick_host(list(feasible_uc.keys()), need_c_total, margin_extra=len(rem_a))
    assert u_c is not None
    hub_arcs = feasible_uc[u_c]

    hosts = [u_c] + [w for w, _ in hub_arcs]
    needs = [r0] + list(rem_a)
    init_vm = 0
    for h in hosts:
        init_vm |= 1 << h
    init_cm = 0
    for _, k in hub_arcs:
        init_cm |= 1 << k

    chosen, arc_tel = _assign_star_arcs_zero_backtrack(
        state, hosts, needs, init_vm, init_cm, arc_policy=arc_policy
    )
    if chosen is None:
        arc_tel.update({
            "ok": False,
            "root_is_center": False,
            "req_out_degs": req_degs,
            "out_sorted": out_sorted,
            "min_dom_margin": min_dom,
            "fail_stage": "arc_assignment",
        })
        return None, arc_tel

    phi = [-1] * n
    phi[s1_node] = m
    phi[c] = u_c
    swaps = []
    final_used: Set[int] = set(hosts)

    # Skeleton arcs c -> s_2..s_t
    for idx_b, ((hub_node, _), (w_hub, k_hub)) in enumerate(zip(rem_branches, hub_arcs)):
        phi[hub_node] = w_hub
        swaps.append((k_hub, u_c, (w_hub,)))

    # Leaf children of c (direct leaves of c)
    for lf_node, (w, k) in zip(direct_leaves, chosen[0]):
        phi[lf_node] = w
        final_used.add(w)
        swaps.append((k, u_c, (w,)))

    # Leaf children of s_2..s_t
    for idx_b, (hub_node, hub_leaves) in enumerate(rem_branches):
        u_h = hosts[idx_b + 1]
        for lf_node, (w, k) in zip(hub_leaves, chosen[idx_b + 1]):
            phi[lf_node] = w
            final_used.add(w)
            swaps.append((k, u_h, (w,)))

    # Isolated roots (direct leaves of s_1)
    rem_hosts = [u for u in range(m) if u not in final_used]
    assert len(rem_hosts) == len(s1_leaves)
    for lf_node, u in zip(s1_leaves, rem_hosts):
        phi[lf_node] = u

    step = SwapStep(n=n, mode="rainbow", root=s1_node, phi=phi, swaps=swaps)
    arc_tel.update({
        "ok": True,
        "root_is_center": False,
        "req_out_degs": req_degs,
        "out_sorted": out_sorted,
        "min_dom_margin": min_dom,
        "fail_stage": None,
    })
    return step, arc_tel


def pack_depth2_zero_backtrack(
    trees_by_k: Mapping[int, List[Edge]],
    *,
    rooting_policy: str = "max_deg",
    center_policy: str = "max_out",
    arc_policy: str = "arc_mrv_low_conflict",
    verify_final: bool = True,
) -> Tuple[bool, Optional[PackingState], Optional[int], List[Dict[str, Any]]]:
    """Pack an entire sequence T_2..T_n of diameter <= 4 trees with ZERO backtracking."""
    n = max(trees_by_k.keys())
    state = PackingState.initial_k2()
    tels: List[Dict[str, Any]] = []
    for k in range(3, n + 1):
        step, tel = solve_depth2_zero_backtrack(
            state,
            trees_by_k[k],
            rooting_policy=rooting_policy,
            center_policy=center_policy,
            arc_policy=arc_policy,
        )
        tel["k"] = k
        tel["L_diag"] = state.diagnostics()
        tels.append(tel)
        if step is None:
            return False, state, k, tels
        state = state.apply_step(trees_by_k[k], step, inplace=True)
    if verify_final:
        vres = state.verify()
        assert vres.ok, f"ZERO-BACKTRACK PACKING FAILED VERIFIER: {vres.errors}"
    return True, state, None, tels


def solve_two_stars_exact_poly(
    A1: List[Tuple[int, int]],
    a1: int,
    A2: List[Tuple[int, int]],
    a2: int,
) -> Optional[Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]]:
    """Exact polynomial O(|A1| + |A2|) ZERO-BACKTRACKING solver for 2 disjoint stars.

    Because every arc in A1 has distinct heads & distinct colors (and likewise for A2),
    the bipartite head/color conflict graph between A1 and A2 has MAXIMUM DEGREE <= 2
    (disjoint union of isolated vertices, paths, and even cycles). Hence finding an
    independent set of size (a1, a2) is solved EXACTLY in polynomial time via DP over
    path/cycle components with ZERO backtracking.
    """
    if len(A1) < a1 or len(A2) < a2:
        return None
    if a1 == 0:
        return [], A2[:a2]
    if a2 == 0:
        return A1[:a1], []

    n1, n2 = len(A1), len(A2)
    h2 = {w: j for j, (w, _) in enumerate(A2)}
    c2 = {k: j for j, (_, k) in enumerate(A2)}
    adj: List[List[int]] = [[] for _ in range(n1 + n2)]
    for i, (w, k) in enumerate(A1):
        nbrs: Set[int] = set()
        if w in h2:
            nbrs.add(h2[w])
        if k in c2:
            nbrs.add(c2[k])
        for j in nbrs:
            adj[i].append(n1 + j)
            adj[n1 + j].append(i)

    vis = [False] * (n1 + n2)
    comps: List[Dict[int, Tuple[int, List[int]]]] = []
    for v in range(n1 + n2):
        if vis[v]:
            continue
        nodes: List[int] = []
        stack = [v]
        vis[v] = True
        while stack:
            u = stack.pop()
            nodes.append(u)
            for nb in adj[u]:
                if not vis[nb]:
                    vis[nb] = True
                    stack.append(nb)
        deg1 = [u for u in nodes if len(adj[u]) <= 1]
        is_cycle = (len(deg1) == 0 and len(nodes) >= 2)
        start = deg1[0] if deg1 else nodes[0]
        order = [start]
        seen_o = {start}
        cur = start
        while True:
            nxt = [u for u in adj[cur] if u not in seen_o]
            if not nxt:
                break
            cur = nxt[0]
            seen_o.add(cur)
            order.append(cur)

        best: Dict[int, Tuple[int, List[int]]] = {}
        first_opts = [0, 1] if is_cycle else [None]
        for fopt in first_opts:
            is_l0 = order[0] < n1
            dp: Dict[int, Dict[int, Tuple[int, List[int]]]] = {}
            if fopt in (None, 0):
                dp[0] = {0: (0, [])}
            if fopt in (None, 1):
                dp[1] = {1: (0, [order[0]])} if is_l0 else {0: (1, [order[0]])}
            for idx in range(1, len(order)):
                u = order[idx]
                is_l = u < n1
                allow_take = not (is_cycle and fopt == 1 and idx == len(order) - 1)
                ndp: Dict[int, Dict[int, Tuple[int, List[int]]]] = {0: {}, 1: {}}
                for prev_t, mp in dp.items():
                    for x, (y, lst) in mp.items():
                        if x not in ndp[0] or y > ndp[0][x][0]:
                            ndp[0][x] = (y, lst)
                        if prev_t == 0 and allow_take:
                            nx = x + (1 if is_l else 0)
                            ny = y + (0 if is_l else 1)
                            if nx not in ndp[1] or ny > ndp[1][nx][0]:
                                ndp[1][nx] = (ny, lst + [u])
                dp = ndp
            for mp in dp.values():
                for x, (y, lst) in mp.items():
                    if x not in best or y > best[x][0]:
                        best[x] = (y, lst)
        comps.append(best)

    gdp: Dict[int, Tuple[int, List[List[int]]]] = {0: (0, [])}
    for ctab in comps:
        ngdp: Dict[int, Tuple[int, List[List[int]]]] = {}
        for x0, (y0, picks0) in gdp.items():
            for xc, (yc, picksc) in ctab.items():
                nx = x0 + xc
                if nx > a1:
                    continue
                ny = y0 + yc
                if nx not in ngdp or ny > ngdp[nx][0]:
                    ngdp[nx] = (ny, picks0 + [picksc])
        gdp = ngdp

    if a1 not in gdp or gdp[a1][0] < a2:
        return None
    all_nodes = [u for grp in gdp[a1][1] for u in grp]
    c1 = [A1[u] for u in all_nodes if u < n1]
    c2 = [A2[u - n1] for u in all_nodes if u >= n1]
    return c1, c2[:a2]


def solve_triple_star_zero_backtrack(
    state: PackingState,
    edges_n: List[Edge],
    *,
    rooting_mode: str = "max_deg_hub_tie",
) -> Tuple[Optional[SwapStep], Dict[str, Any]]:
    """Exact polynomial ZERO-BACKTRACKING Rainbow Leaf-Arc step for ANY triple star S(p,q,r)
    (any tree with <= 3 internal vertices), using max-degree rooting + exact Delta<=2 2-star DP.
    """
    m = state.m
    n = m + 1
    c, direct_leaves, branches = decompose_depth2_tree(n, edges_n)
    assert len(branches) <= 2, f"Expected <= 2 branches for triple star, got {len(branches)}"
    r0 = len(direct_leaves)
    t = len(branches)
    leaf_out = state.leaf_out
    out_degs = [len(leaf_out[u]) for u in range(m)]
    out_sorted = sorted(out_degs, reverse=True)

    if t == 0:
        phi = [-1] * n
        phi[c] = m
        for i, lf in enumerate(direct_leaves):
            phi[lf] = i
        return SwapStep(n=n, mode="rainbow", root=c, phi=phi, swaps=[]), {
            "ok": True,
            "root_is_center": True,
            "req_out_degs": [],
            "out_sorted": out_sorted,
            "min_dom_margin": out_sorted[0] if out_sorted else 0,
            "min_init_slack": m,
            "head_overlap": 0,
            "head_overlap_ratio": 0.0,
            "color_overlap": 0,
            "color_overlap_ratio": 0.0,
            "pairs_scanned": 0,
        }

    a_list = [len(lf) for _, lf in branches]
    d_c = r0 + t
    d_s1 = a_list[0] + 1

    def _pair_telemetry(u1: int, A1: List[Tuple[int, int]], a1: int, u2: int, A2: List[Tuple[int, int]], a2: int, root_c: bool, req_d: List[int], scanned: int) -> Dict[str, Any]:
        h1 = {w for w, _ in A1}
        h2 = {w for w, _ in A2}
        c1 = {k for _, k in A1}
        c2 = {k for _, k in A2}
        ho = len(h1 & h2)
        co = len(c1 & c2)
        denom = min(len(A1), len(A2)) if min(len(A1), len(A2)) > 0 else 1
        dom_m = min(out_sorted[i] - req_d[i] for i in range(len(req_d))) if len(req_d) <= m else -1
        return {
            "ok": True,
            "root_is_center": root_c,
            "req_out_degs": req_d,
            "out_sorted": out_sorted,
            "min_dom_margin": dom_m,
            "min_init_slack": min(len(A1) - a1, len(A2) - a2),
            "head_overlap": ho,
            "head_overlap_ratio": ho / denom,
            "color_overlap": co,
            "color_overlap_ratio": co / denom,
            "pairs_scanned": scanned,
        }

    def try_center() -> Tuple[Optional[SwapStep], Dict[str, Any]]:
        req_d = list(a_list)
        if t == 1:
            s1, lf1 = branches[0]
            a1 = len(lf1)
            cands = [u for u in range(m) if out_degs[u] >= a1]
            if not cands:
                return None, {"ok": False, "root_is_center": True, "req_out_degs": req_d, "out_sorted": out_sorted}
            u1 = max(cands, key=lambda u: (out_degs[u], u))
            phi = [-1] * n
            phi[c] = m
            phi[s1] = u1
            used = {u1}
            swaps: List[Tuple[int, int, Tuple[int, ...]]] = []
            for lf, (w, k) in zip(lf1, leaf_out[u1][:a1]):
                phi[lf] = w
                used.add(w)
                swaps.append((k, u1, (w,)))
            for lf, u in zip(direct_leaves, [u for u in range(m) if u not in used]):
                phi[lf] = u
            return SwapStep(n=n, mode="rainbow", root=c, phi=phi, swaps=swaps), {
                "ok": True, "root_is_center": True, "req_out_degs": req_d, "out_sorted": out_sorted,
                "min_dom_margin": out_sorted[0] - a1, "min_init_slack": out_degs[u1] - a1,
                "head_overlap": 0, "head_overlap_ratio": 0.0, "color_overlap": 0, "color_overlap_ratio": 0.0, "pairs_scanned": 1,
            }
        (s1, lf1), (s2, lf2) = branches
        a1, a2 = len(lf1), len(lf2)
        cands1 = sorted([u for u in range(m) if out_degs[u] >= a1], key=lambda u: (-out_degs[u], u))
        cands2 = sorted([u for u in range(m) if out_degs[u] >= a2], key=lambda u: (-out_degs[u], u))
        scanned = 0
        for u1 in cands1:
            for u2 in cands2:
                if u1 == u2:
                    continue
                scanned += 1
                A1 = [(w, k) for (w, k) in leaf_out[u1] if w != u2]
                A2 = [(w, k) for (w, k) in leaf_out[u2] if w != u1]
                sol = solve_two_stars_exact_poly(A1, a1, A2, a2)
                if sol is not None:
                    c1_a, c2_a = sol
                    phi = [-1] * n
                    phi[c] = m
                    phi[s1] = u1
                    phi[s2] = u2
                    used = {u1, u2}
                    swaps = []
                    for lf, (w, k) in zip(lf1, c1_a):
                        phi[lf] = w
                        used.add(w)
                        swaps.append((k, u1, (w,)))
                    for lf, (w, k) in zip(lf2, c2_a):
                        phi[lf] = w
                        used.add(w)
                        swaps.append((k, u2, (w,)))
                    for lf, u in zip(direct_leaves, [u for u in range(m) if u not in used]):
                        phi[lf] = u
                    return SwapStep(n=n, mode="rainbow", root=c, phi=phi, swaps=swaps), _pair_telemetry(u1, A1, a1, u2, A2, a2, True, req_d, scanned)
        return None, {"ok": False, "root_is_center": True, "req_out_degs": req_d, "out_sorted": out_sorted}

    def try_hub() -> Tuple[Optional[SwapStep], Dict[str, Any]]:
        s1, lf1 = branches[0]
        if t == 1:
            req_d = [r0] if r0 > 0 else []
            cands = [u for u in range(m) if out_degs[u] >= r0]
            if not cands:
                return None, {"ok": False, "root_is_center": False, "req_out_degs": req_d, "out_sorted": out_sorted}
            uc = max(cands, key=lambda u: (out_degs[u], u))
            phi = [-1] * n
            phi[s1] = m
            phi[c] = uc
            used = {uc}
            swaps = []
            for lf, (w, k) in zip(direct_leaves, leaf_out[uc][:r0]):
                phi[lf] = w
                used.add(w)
                swaps.append((k, uc, (w,)))
            for lf, u in zip(lf1, [u for u in range(m) if u not in used]):
                phi[lf] = u
            return SwapStep(n=n, mode="rainbow", root=s1, phi=phi, swaps=swaps), {
                "ok": True, "root_is_center": False, "req_out_degs": req_d, "out_sorted": out_sorted,
                "min_dom_margin": (out_sorted[0] - r0) if r0 > 0 else m, "min_init_slack": out_degs[uc] - r0,
                "head_overlap": 0, "head_overlap_ratio": 0.0, "color_overlap": 0, "color_overlap_ratio": 0.0, "pairs_scanned": 1,
            }
        s2, lf2 = branches[1]
        a2 = len(lf2)
        req_d = sorted([r0 + 1, a2], reverse=True)
        cands_uc = sorted([u for u in range(m) if out_degs[u] >= r0 + 1], key=lambda u: (-out_degs[u], u))
        scanned = 0
        for uc in cands_uc:
            nbrs = sorted([(u2, k0) for (u2, k0) in leaf_out[uc] if out_degs[u2] >= a2], key=lambda p: (-out_degs[p[0]], p[0]))
            for u2, k0 in nbrs:
                scanned += 1
                A1 = [(w, k) for (w, k) in leaf_out[uc] if w != u2 and k != k0]
                A2 = [(w, k) for (w, k) in leaf_out[u2] if w != uc and k != k0]
                sol = solve_two_stars_exact_poly(A1, r0, A2, a2)
                if sol is not None:
                    c_a, s2_a = sol
                    phi = [-1] * n
                    phi[s1] = m
                    phi[c] = uc
                    phi[s2] = u2
                    used = {uc, u2}
                    swaps = [(k0, uc, (u2,))]
                    for lf, (w, k) in zip(direct_leaves, c_a):
                        phi[lf] = w
                        used.add(w)
                        swaps.append((k, uc, (w,)))
                    for lf, (w, k) in zip(lf2, s2_a):
                        phi[lf] = w
                        used.add(w)
                        swaps.append((k, u2, (w,)))
                    for lf, u in zip(lf1, [u for u in range(m) if u not in used]):
                        phi[lf] = u
                    return SwapStep(n=n, mode="rainbow", root=s1, phi=phi, swaps=swaps), _pair_telemetry(uc, A1, r0, u2, A2, a2, False, req_d, scanned)
        return None, {"ok": False, "root_is_center": False, "req_out_degs": req_d, "out_sorted": out_sorted}

    if rooting_mode == "center":
        return try_center()
    if rooting_mode == "hub":
        return try_hub()
    if rooting_mode == "max_deg":
        return try_center() if d_c >= d_s1 else try_hub()
    if rooting_mode == "max_deg_hub_tie":
        return try_center() if d_c > d_s1 else try_hub()
    if rooting_mode == "max_deg_fallback":
        first, second = (try_center, try_hub) if d_c > d_s1 else (try_hub, try_center)
        res, tel = first()
        if res is not None:
            return res, tel
        return second()
    raise ValueError(f"Unknown rooting_mode {rooting_mode!r}")


def _bfs_augmenting_star_assign(
    state: PackingState,
    hosts: List[int],
    needs: List[int],
    init_vm: int,
    init_cm: int,
    *,
    allow_bundles: bool = True,
) -> Tuple[Optional[List[List[Tuple[int, Tuple[int, ...]]]]], Optional[List[List[Tuple[int, int]]]], Dict[str, Any]]:
    """Strictly polynomial ZERO-BACKTRACKING solver for assigning star arcs (and optional
    deg >= 2 bundles) to `hosts` with demands `needs`.

    Uses:
      1. Optional greedy deg >= 2 bundle swallowing (respecting remaining star degree feasibility).
      2. Dynamic arc-by-arc MRV low-conflict greedy assignment.
      3. Multi-hop BFS augmenting-path relocation (over 1-blocker chains) + 2-blocker 1-hop swap.
    """
    m = state.m
    leaf_out = state.leaf_out
    s = len(hosts)
    v_mask = init_vm
    c_mask = init_cm
    rem = list(needs)
    chosen_bundles: List[List[Tuple[int, Tuple[int, ...]]]] = [[] for _ in range(s)]

    if allow_bundles:
        order = sorted(range(s), key=lambda i: -rem[i])
        for i in order:
            if rem[i] < 2:
                continue
            u = hosts[i]
            cands_b: List[Tuple[int, int, Tuple[int, ...], int]] = []
            for k, nt in state.bundles[u]:
                if 2 <= len(nt) <= rem[i] and not (c_mask & (1 << k)):
                    bm = 0
                    for w in nt:
                        bm |= 1 << w
                    if not (v_mask & bm):
                        cands_b.append((len(nt), k, nt, bm))
            cands_b.sort(key=lambda x: (-x[0], x[1]))
            for d, k, nt, bm in cands_b:
                if d <= rem[i] and not (v_mask & bm) and not (c_mask & (1 << k)):
                    nvm = v_mask | bm
                    ncm = c_mask | (1 << k)
                    ok_all = True
                    for j in range(s):
                        need_j = (rem[j] - d) if j == i else rem[j]
                        if need_j <= 0:
                            continue
                        av_j = sum(
                            1
                            for w2, k2 in leaf_out[hosts[j]]
                            if not (nvm & (1 << w2)) and not (ncm & (1 << k2))
                        )
                        if av_j < need_j:
                            ok_all = False
                            break
                    if ok_all:
                        chosen_bundles[i].append((k, nt))
                        v_mask = nvm
                        c_mask = ncm
                        rem[i] -= d

    active = [i for i in range(s) if rem[i] > 0]
    chosen_arcs: List[List[Tuple[int, int]]] = [[] for _ in range(s)]
    if not active:
        return chosen_bundles, chosen_arcs, {"bundles": sum(len(b) for b in chosen_bundles), "augments": 0}

    avail: Dict[int, List[Tuple[int, int]]] = {}
    for i in active:
        u = hosts[i]
        avail[i] = [
            (w, k)
            for (w, k) in leaf_out[u]
            if not (v_mask & (1 << w)) and not (c_mask & (1 << k))
        ]
        if len(avail[i]) < rem[i]:
            return None, None, {}

    owner_h: List[Optional[Tuple[int, Tuple[int, int]]]] = [None] * m
    owner_c: List[Optional[Tuple[int, Tuple[int, int]]]] = [None] * (m + 2)
    color_L = [0] * (m + 2)
    for u in range(m):
        for _, k in leaf_out[u]:
            color_L[k] += 1

    augments = 0
    total_left = sum(rem[i] for i in active)
    while total_left > 0:
        best_i = -1
        best_sl = 10**9
        best_cands: List[Tuple[int, int]] = []
        for i in active:
            if rem[i] == 0:
                continue
            cands = [
                (w, k)
                for (w, k) in avail[i]
                if not (v_mask & (1 << w)) and not (c_mask & (1 << k))
            ]
            sl = len(cands) - rem[i]
            if sl < best_sl or (sl == best_sl and rem[i] > rem[best_i]):
                best_sl = sl
                best_i = i
                best_cands = cands

        if best_cands:
            other_h = [0] * m
            other_c = [0] * (m + 2)
            for j in active:
                if j == best_i or rem[j] == 0:
                    continue
                for w, k in avail[j]:
                    if not (v_mask & (1 << w)) and not (c_mask & (1 << k)):
                        other_h[w] += 1
                        other_c[k] += 1
            wp, kp = min(
                best_cands,
                key=lambda wk: (
                    other_h[wk[0]] + other_c[wk[1]],
                    max(other_h[wk[0]], other_c[wk[1]]),
                    -color_L[wk[1]],
                    wk[0],
                ),
            )
            chosen_arcs[best_i].append((wp, kp))
            owner_h[wp] = (best_i, (wp, kp))
            owner_c[kp] = (best_i, (wp, kp))
            v_mask |= 1 << wp
            c_mask |= 1 << kp
            rem[best_i] -= 1
            total_left -= 1
            continue

        # Multi-hop BFS augmenting path over 1-blocker relocations (polynomial)
        q: deque[Tuple[int, Tuple[int, int]]] = deque()
        parent: Dict[Tuple[int, Tuple[int, int]], Tuple[Optional[Tuple[int, Tuple[int, int]]], Tuple[int, Tuple[int, int]]]] = {}
        found_path: Optional[Tuple[List[Tuple[int, Tuple[int, int], Tuple[int, int]]], int, Tuple[int, int]]] = None
        for w, k in avail[best_i]:
            bh = owner_h[w]
            bc = owner_c[k]
            bl: List[Tuple[int, Tuple[int, int]]] = []
            if bh is not None:
                bl.append(bh)
            if bc is not None and bc != bh:
                bl.append(bc)
            if len(bl) == 1 and bl[0][0] != best_i:
                nd = bl[0]
                if nd not in parent:
                    parent[nd] = (None, (best_i, (w, k)))
                    q.append(nd)

        while q and found_path is None:
            nd = q.popleft()
            j, (wb, kb) = nd
            for w2, k2 in avail[j]:
                if (w2, k2) == (wb, kb):
                    continue
                bh = owner_h[w2]
                bc = owner_c[k2]
                if bh == nd:
                    bh = None
                if bc == nd:
                    bc = None
                bl = []
                if bh is not None:
                    bl.append(bh)
                if bc is not None and bc != bh:
                    bl.append(bc)
                if len(bl) == 0:
                    chain: List[Tuple[int, Tuple[int, int], Tuple[int, int]]] = [(j, (wb, kb), (w2, k2))]
                    cur = nd
                    while parent[cur][0] is not None:
                        prev_nd, (p_star, p_arc) = parent[cur]
                        assert prev_nd is not None
                        chain.append((p_star, prev_nd[1], p_arc))
                        cur = prev_nd
                    _, (root_star, root_arc) = parent[cur]
                    rem_h = {old[0] for _, old, _ in chain}
                    rem_c = {old[1] for _, old, _ in chain}
                    add_arcs = [(root_star, root_arc)] + [(st_i, new_a) for st_i, _, new_a in chain]
                    add_h = [a[0] for _, a in add_arcs]
                    add_c = [a[1] for _, a in add_arcs]
                    if len(set(add_h)) == len(add_h) and len(set(add_c)) == len(add_c):
                        ok_net = all(not (v_mask & (1 << h)) or (h in rem_h) for h in add_h) and all(
                            not (c_mask & (1 << ck)) or (ck in rem_c) for ck in add_c
                        )
                        if ok_net:
                            found_path = (chain, root_star, root_arc)
                            break
                elif len(bl) == 1 and bl[0][0] != j and bl[0] not in parent:
                    parent[bl[0]] = (nd, (j, (w2, k2)))
                    q.append(bl[0])

        if found_path is not None:
            chain, root_star, root_arc = found_path
            for st_i, old_a, _ in chain:
                chosen_arcs[st_i].remove(old_a)
                owner_h[old_a[0]] = None
                owner_c[old_a[1]] = None
                v_mask ^= 1 << old_a[0]
                c_mask ^= 1 << old_a[1]
            for st_i, new_a in [(root_star, root_arc)] + [(st_i, na) for st_i, _, na in chain]:
                chosen_arcs[st_i].append(new_a)
                owner_h[new_a[0]] = (st_i, new_a)
                owner_c[new_a[1]] = (st_i, new_a)
                v_mask |= 1 << new_a[0]
                c_mask |= 1 << new_a[1]
            rem[best_i] -= 1
            total_left -= 1
            augments += 1
            continue

        # 2-blocker 1-hop simultaneous relocation
        fixed2 = False
        for w, k in avail[best_i]:
            bh = owner_h[w]
            bc = owner_c[k]
            if bh is None or bc is None or bh == bc:
                continue
            j1, (w1, k1) = bh
            j2, (w2, k2) = bc
            if j1 == best_i or j2 == best_i:
                continue
            vm_t = (v_mask ^ (1 << w1) ^ (1 << w2)) | (1 << w)
            cm_t = (c_mask ^ (1 << k1) ^ (1 << k2)) | (1 << k)
            r1s = [(wa, ka) for (wa, ka) in avail[j1] if not (vm_t & (1 << wa)) and not (cm_t & (1 << ka))]
            if not r1s:
                continue
            wa, ka = r1s[0]
            vm_t2 = vm_t | (1 << wa)
            cm_t2 = cm_t | (1 << ka)
            r2s = [(wb, kb) for (wb, kb) in avail[j2] if not (vm_t2 & (1 << wb)) and not (cm_t2 & (1 << kb))]
            if r2s:
                wb, kb = r2s[0]
                chosen_arcs[j1].remove((w1, k1))
                chosen_arcs[j2].remove((w2, k2))
                owner_h[w1] = None
                owner_c[k1] = None
                owner_h[w2] = None
                owner_c[k2] = None
                v_mask = vm_t2 | (1 << wb)
                c_mask = cm_t2 | (1 << kb)
                chosen_arcs[best_i].append((w, k))
                owner_h[w] = (best_i, (w, k))
                owner_c[k] = (best_i, (w, k))
                chosen_arcs[j1].append((wa, ka))
                owner_h[wa] = (j1, (wa, ka))
                owner_c[ka] = (j1, (wa, ka))
                chosen_arcs[j2].append((wb, kb))
                owner_h[wb] = (j2, (wb, kb))
                owner_c[kb] = (j2, (wb, kb))
                rem[best_i] -= 1
                total_left -= 1
                augments += 1
                fixed2 = True
                break
        if not fixed2:
            return None, None, {}

    return chosen_bundles, chosen_arcs, {"bundles": sum(len(b) for b in chosen_bundles), "augments": augments}


def solve_depth2_global_hall_zero_backtrack(
    state: PackingState,
    edges_n: List[Edge],
    *,
    allow_bundles: bool = True,
    fallback_root: bool = True,
    multi_init: bool = True,
) -> Tuple[Optional[SwapStep], Dict[str, Any]]:
    """Polynomial ZERO-BACKTRACKING solver for general diameter <= 4 (depth-2) trees combining:
      1. Global U \\sqcup W Hall-deficit 1-swap repair (driving head & color capacity deficits to 0).
      2. Optional Multi-Degree Vertex-Swap bundle swallowing (deg >= 2 bundles).
      3. Multi-hop BFS augmenting-path arc assignment.
      4. Deterministic 2-root (center c / largest hub s_1) + optional 2-seed initialization
         (max out-in vs min-fit out-in) — zero exponential backtracking!
    """
    m = state.m
    n = m + 1
    c, rl, br = decompose_depth2_tree(n, edges_n)
    r0 = len(rl)
    t = len(br)
    leaf_out = state.leaf_out
    out_degs = [len(leaf_out[u]) for u in range(m)]
    in_degs = [len(state.leaf_in[u]) for u in range(m)]

    if t == 0:
        phi = [-1] * n
        phi[c] = m
        for i, lf in enumerate(rl):
            phi[lf] = i
        return SwapStep(n=n, mode="rainbow", root=c, phi=phi, swaps=[]), {"bundles": 0, "augments": 0}

    a_list = [len(lf) for _, lf in br]
    d_c = r0 + t
    d_s1 = a_list[0] + 1

    def hall_deficit(hosts: List[int], needs: List[int], vm: int, cm: int) -> Tuple[int, int]:
        active = [i for i in range(len(hosts)) if needs[i] > 0]
        if not active:
            return 0, 0
        dem = [needs[i] for i in active]
        tot = sum(dem)
        h_adj: List[List[int]] = []
        c_adj: List[List[int]] = []
        for i in active:
            av = [(w, k) for w, k in leaf_out[hosts[i]] if not (vm & (1 << w)) and not (cm & (1 << k))]
            h_adj.append([w for w, _ in av])
            c_adj.append([k for _, k in av])
        hm = _max_capacity_matching(dem, h_adj, m)
        cm_v = _max_capacity_matching(dem, c_adj, m + 2)
        return tot - hm, tot - cm_v

    def try_center_with_seed(seed_mode: str) -> Tuple[Optional[SwapStep], Dict[str, Any]]:
        hosts: List[int] = []
        vm = 0
        for a_i in a_list:
            elig = [u for u in range(m) if not (vm & (1 << u)) and out_degs[u] >= a_i]
            if not elig:
                if allow_bundles:
                    elig = [u for u in range(m) if not (vm & (1 << u))]
                else:
                    return None, {}
            if seed_mode == "out_minus_in":
                u_p = max(elig, key=lambda u: (out_degs[u] - in_degs[u], out_degs[u], u))
            elif seed_mode == "min_in":
                u_p = max(elig, key=lambda u: (-in_degs[u], out_degs[u], u))
            else:  # max_out
                u_p = max(elig, key=lambda u: (out_degs[u], -in_degs[u], u))
            hosts.append(u_p)
            vm |= 1 << u_p

        # Polynomial 1-swap repair of U driving (head_def, color_def) -> (0, 0)
        for _ in range(3 * m):
            vm = 0
            for h in hosts:
                vm |= 1 << h
            hd, cd = hall_deficit(hosts, a_list, vm, 0)
            if hd == 0 and cd == 0:
                break
            cur_d = hd + cd
            best_sw: Optional[Tuple[int, int]] = None
            for i in range(t):
                old_u = hosts[i]
                vm_wo = vm ^ (1 << old_u)
                for w_cand in range(m):
                    if vm & (1 << w_cand):
                        continue
                    if not allow_bundles and out_degs[w_cand] < a_list[i]:
                        continue
                    hosts[i] = w_cand
                    hd2, cd2 = hall_deficit(hosts, a_list, vm_wo | (1 << w_cand), 0)
                    if hd2 + cd2 < cur_d:
                        cur_d = hd2 + cd2
                        best_sw = (i, w_cand)
                        if cur_d == 0:
                            break
                hosts[i] = old_u
                if best_sw and cur_d == 0:
                    break
            if best_sw is None:
                break
            hosts[best_sw[0]] = best_sw[1]

        vm = 0
        for h in hosts:
            vm |= 1 << h
        b_ch, a_ch, meta = _bfs_augmenting_star_assign(
            state, hosts, a_list, vm, 0, allow_bundles=allow_bundles
        )
        if b_ch is None:
            # Try 1-swap of U directly resolving joint conflict
            for i in range(t):
                old_u = hosts[i]
                vm_wo = vm ^ (1 << old_u)
                for w_cand in range(m):
                    if vm & (1 << w_cand):
                        continue
                    if not allow_bundles and out_degs[w_cand] < a_list[i]:
                        continue
                    hosts[i] = w_cand
                    hd2, cd2 = hall_deficit(hosts, a_list, vm_wo | (1 << w_cand), 0)
                    if hd2 == 0 and cd2 == 0:
                        b_ch, a_ch, meta = _bfs_augmenting_star_assign(
                            state, hosts, a_list, vm_wo | (1 << w_cand), 0, allow_bundles=allow_bundles
                        )
                        if b_ch is not None:
                            vm = vm_wo | (1 << w_cand)
                            break
                if b_ch is not None:
                    break
                hosts[i] = old_u
        if b_ch is None or a_ch is None:
            return None, {}

        phi = [-1] * n
        phi[c] = m
        used = set(hosts)
        swaps: List[Tuple[int, int, Tuple[int, ...]]] = []
        for idx_b, (hub_node, hub_leaves) in enumerate(br):
            u_h = hosts[idx_b]
            phi[hub_node] = u_h
            ws = [w for _, nt in b_ch[idx_b] for w in nt] + [w for w, _ in a_ch[idx_b]]
            for k_b, nt in b_ch[idx_b]:
                swaps.append((k_b, u_h, nt))
            for w, k_a in a_ch[idx_b]:
                swaps.append((k_a, u_h, (w,)))
            for lf, w in zip(hub_leaves, ws):
                phi[lf] = w
                used.add(w)
        for lf, u in zip(rl, [u for u in range(m) if u not in used]):
            phi[lf] = u
        return SwapStep(
            n=n,
            mode="multidegree" if meta["bundles"] else "rainbow",
            root=c,
            phi=phi,
            swaps=swaps,
            used_multidegree_bundles=meta["bundles"],
        ), meta

    def try_center() -> Tuple[Optional[SwapStep], Dict[str, Any]]:
        seeds = ("out_minus_in", "min_in", "max_out") if multi_init else ("out_minus_in",)
        for sm in seeds:
            res, meta = try_center_with_seed(sm)
            if res is not None:
                return res, meta
        return None, {}

    def try_hub() -> Tuple[Optional[SwapStep], Dict[str, Any]]:
        s1, s1_lf = br[0]
        rem_b = br[1:]
        rem_a = a_list[1:]
        need_c = r0 + len(rem_b)
        if need_c == 0:
            phi = [-1] * n
            phi[s1] = m
            phi[c] = 0
            for i, lf in enumerate(s1_lf):
                phi[lf] = i + 1
            return SwapStep(n=n, mode="rainbow", root=s1, phi=phi, swaps=[]), {"bundles": 0, "augments": 0}

        # Allow hub-rooting using either leaf-arcs out of uc OR swallowing a deg >= 2 bundle at uc
        # to cover a subset of {s_2..s_t, direct_leaves}!
        uc_cands = sorted(
            range(m),
            key=lambda u: (out_degs[u] - in_degs[u], out_degs[u], u),
            reverse=True,
        )
        for uc in uc_cands:
            # First try pure leaf-arcs from uc to rem_b
            nbrs_uc = list(leaf_out[uc])
            uc_configs: List[Tuple[List[Tuple[int, Tuple[int, ...]]], List[Tuple[int, int]], int, int]] = []
            if len(nbrs_uc) >= len(rem_b):
                uc_configs.append(([], [], 1 << uc, 0))
            # If allow_bundles and need_c >= 2, also try swallowing 1 deg >= 2 bundle (size <= need_c) at uc!
            if allow_bundles and need_c >= 2:
                for k_b, nt in state.bundles[uc]:
                    if 2 <= len(nt) <= need_c:
                        bm = 0
                        for w in nt:
                            bm |= 1 << w
                        uc_configs.append(([(k_b, nt)], [], (1 << uc) | bm, 1 << k_b))

            for uc_bundles, _, base_vm, base_cm in uc_configs:
                w_from_uc_b = [w for _, nt in uc_bundles for w in nt]
                # Assign rem_a hubs from (w_from_uc_b + remaining leaf_out[uc])
                rem_nbrs_uc = [
                    (w, k)
                    for w, k in nbrs_uc
                    if not (base_vm & (1 << w)) and not (base_cm & (1 << k))
                ]
                # Note: vertices in w_from_uc_b not used as hubs become direct leaves of c,
                # so at most r0 vertices of w_from_uc_b can remain unused as hubs!
                hub_assign: List[Tuple[int, Optional[int]]] = []  # (host_w, color_k_or_None_if_from_bundle)
                vm = base_vm
                cm = base_cm
                used_b_w: Set[int] = set()
                ok_init = True
                for idx_r, a_i in enumerate(rem_a):
                    left_b = [w for w in w_from_uc_b if w not in used_b_w]
                    rem_hubs_after = len(rem_a) - idx_r - 1
                    must_use_b = (len(left_b) - rem_hubs_after > r0)
                    cands_b_h = [
                        (out_degs[w] - in_degs[w], out_degs[w], w, None)
                        for w in left_b
                        if (allow_bundles or out_degs[w] >= a_i)
                    ]
                    cands_l_h: List[Tuple[int, int, int, Optional[int]]] = []
                    if not must_use_b:
                        cands_l_h = [
                            (out_degs[w] - in_degs[w], out_degs[w], w, k)
                            for w, k in rem_nbrs_uc
                            if not (vm & (1 << w)) and not (cm & (1 << k)) and (allow_bundles or out_degs[w] >= a_i)
                        ]
                    pool_h = cands_b_h if (must_use_b or cands_b_h) else cands_l_h
                    if not pool_h:
                        pool_h = cands_l_h
                    if not pool_h:
                        ok_init = False
                        break
                    _, _, w_pick, k_pick = max(pool_h)
                    hub_assign.append((w_pick, k_pick))
                    if k_pick is None:
                        used_b_w.add(w_pick)
                    else:
                        vm |= 1 << w_pick
                        cm |= 1 << k_pick
                if not ok_init:
                    continue

                leftover_b_w = [w for w in w_from_uc_b if w not in used_b_w]
                if len(leftover_b_w) > r0:
                    continue
                rem_r0 = r0 - len(leftover_b_w)
                hosts = [uc] + [w for w, _ in hub_assign]
                needs = [rem_r0] + list(rem_a)

                # Run polynomial 1-swap Hall repair on leaf-arc hub_assign entries (works even with uc_bundles!)
                for _ in range(2 * m):
                    hd, cd = hall_deficit(hosts, needs, vm, cm)
                    if hd == 0 and cd == 0:
                        break
                    cur_d = hd + cd
                    best_sw: Optional[Tuple[int, int, int]] = None
                    for i in range(len(rem_a)):
                        ow, ok_c = hub_assign[i]
                        if ok_c is None:
                            continue
                        vm_wo = vm ^ (1 << ow)
                        cm_wo = cm ^ (1 << ok_c)
                        for nw, nk in rem_nbrs_uc:
                            if (vm_wo & (1 << nw)) or (cm_wo & (1 << nk)):
                                continue
                            if not allow_bundles and out_degs[nw] < rem_a[i]:
                                continue
                            hosts[i + 1] = nw
                            hd2, cd2 = hall_deficit(hosts, needs, vm_wo | (1 << nw), cm_wo | (1 << nk))
                            if hd2 + cd2 < cur_d:
                                cur_d = hd2 + cd2
                                best_sw = (i, nw, nk)
                                if cur_d == 0:
                                    break
                        hosts[i + 1] = ow
                        if best_sw and cur_d == 0:
                            break
                    if best_sw is None:
                        break
                    i_s, nw, nk = best_sw
                    ow, ok_c = hub_assign[i_s]
                    assert ok_c is not None
                    vm = (vm ^ (1 << ow)) | (1 << nw)
                    cm = (cm ^ (1 << ok_c)) | (1 << nk)
                    hub_assign[i_s] = (nw, nk)
                    hosts[i_s + 1] = nw

                # Try 1-swap on hub_assign directly resolving joint color+head conflict if BFS-Aug failed
                b_ch, a_ch, meta = _bfs_augmenting_star_assign(
                    state, hosts, needs, vm, cm, allow_bundles=allow_bundles
                )
                if b_ch is None:
                    for i in range(len(rem_a)):
                        ow, ok_c = hub_assign[i]
                        if ok_c is None:
                            continue
                        vm_wo = vm ^ (1 << ow)
                        cm_wo = cm ^ (1 << ok_c)
                        for nw, nk in rem_nbrs_uc:
                            if (vm_wo & (1 << nw)) or (cm_wo & (1 << nk)):
                                continue
                            if not allow_bundles and out_degs[nw] < rem_a[i]:
                                continue
                            hosts[i + 1] = nw
                            b_ch, a_ch, meta = _bfs_augmenting_star_assign(
                                state, hosts, needs, vm_wo | (1 << nw), cm_wo | (1 << nk), allow_bundles=allow_bundles
                            )
                            if b_ch is not None:
                                vm = vm_wo | (1 << nw)
                                cm = cm_wo | (1 << nk)
                                hub_assign[i] = (nw, nk)
                                break
                        if b_ch is not None:
                            break
                        hosts[i + 1] = ow
                if b_ch is None or a_ch is None:
                    continue

                phi = [-1] * n
                phi[s1] = m
                phi[c] = uc
                used = set(hosts)
                swaps: List[Tuple[int, int, Tuple[int, ...]]] = []
                for k_b, nt in uc_bundles:
                    swaps.append((k_b, uc, nt))
                for (hub_node, _), (w_h, k_h) in zip(rem_b, hub_assign):
                    phi[hub_node] = w_h
                    if k_h is not None:
                        swaps.append((k_h, uc, (w_h,)))
                w0 = list(leftover_b_w) + [w for _, nt in b_ch[0] for w in nt] + [w for w, _ in a_ch[0]]
                for k_b, nt in b_ch[0]:
                    swaps.append((k_b, uc, nt))
                for w, k_a in a_ch[0]:
                    swaps.append((k_a, uc, (w,)))
                for lf, w in zip(rl, w0):
                    phi[lf] = w
                    used.add(w)
                for idx_b, (hub_node, hub_leaves) in enumerate(rem_b):
                    u_h = hosts[idx_b + 1]
                    ws = [w for _, nt in b_ch[idx_b + 1] for w in nt] + [w for w, _ in a_ch[idx_b + 1]]
                    for k_b, nt in b_ch[idx_b + 1]:
                        swaps.append((k_b, u_h, nt))
                    for w, k_a in a_ch[idx_b + 1]:
                        swaps.append((k_a, u_h, (w,)))
                    for lf, w in zip(hub_leaves, ws):
                        phi[lf] = w
                        used.add(w)
                for lf, u in zip(s1_lf, [u for u in range(m) if u not in used]):
                    phi[lf] = u
                tot_b = len(uc_bundles) + meta["bundles"]
                meta["bundles"] = tot_b
                return SwapStep(
                    n=n,
                    mode="multidegree" if tot_b else "rainbow",
                    root=s1,
                    phi=phi,
                    swaps=swaps,
                    used_multidegree_bundles=tot_b,
                ), meta
        return None, {}

    first, second = (try_center, try_hub) if d_c > d_s1 else (try_hub, try_center)
    res, meta = first()
    if res is not None:
        return res, meta
    if fallback_root:
        return second()
    return None, {}


# ---------------------------------------------------------------------------
# 11. Built-in Smoke & Self-Verification Suite
# ---------------------------------------------------------------------------


def run_engine_self_tests() -> None:
    """Verify engine correctness on tricky edge cases (k=2, chained arcs, multi-degree bundles)."""
    # 1. Stacked balanced triple stars n=3..12 (Rainbow + step-by-step independent verification)
    for n in range(3, 13):
        seq = {k: make_balanced_triple_star(k) for k in range(2, n + 1)}
        res = pack_sequence_forward(seq, mode="rainbow", verify_every_step=True, verify_final=True)
        assert res.ok and res.verified, f"Failed balanced triple stars at n={n}: {res.failure_diagnosis}"

    # 2. All paths n=3..9 (succeeds), and n=10 (provably fails iterated Rainbow/Multi-Degree!)
    for n in range(3, 10):
        seq = {k: make_path(k) for k in range(2, n + 1)}
        res = pack_sequence_forward(seq, mode="rainbow", verify_every_step=True, verify_final=True)
        assert res.ok and res.verified, f"Failed all paths at n={n}: {res.failure_diagnosis}"
    seq10 = {k: make_path(k) for k in range(2, 11)}
    res10 = pack_sequence_forward(seq10, mode="rainbow", verify_final=True)
    assert not res10.ok and res10.failed_at == 10
    assert res10.failure_diagnosis is not None
    assert res10.failure_diagnosis["primary_cause"] == "out_degree_shortage"

    # 3. Direct Multi-Degree Vertex-Swap test forcing deg >= 2 bundles (try_rainbow_first=False!)
    # Start with K_5 packed with paths P_2..P_5 (every internal vertex has deg-2 bundles!),
    # then pack S(1, 0, 2) on 6 vertices using solve_multidegree_step(try_rainbow_first=False)
    seq5 = {k: make_path(k) for k in range(2, 6)}
    res5 = pack_sequence_forward(seq5, mode="rainbow", verify_every_step=True)
    assert res5.ok and res5.state is not None
    t6 = make_triple_star(1, 0, 2)
    mres = solve_multidegree_step(res5.state, t6, try_rainbow_first=False)
    assert mres.ok and mres.step is not None
    st6 = res5.state.apply_step(t6, mres.step, inplace=False)
    vres6 = st6.verify()
    assert vres6.ok, f"Multi-degree step failed independent verifier: {vres6.errors}"
    st6.verify_digraph_invariants()

    # 4. Also test a multi-degree swap with a 2-level skeleton + deg>=2 bundle on a larger tree
    t7 = make_balanced_depth2(7, 2)  # S(2,0,2)
    mres7 = solve_multidegree_step(st6, t7, try_rainbow_first=False)
    assert mres7.ok and mres7.step is not None
    st7 = st6.apply_step(t7, mres7.step, inplace=False)
    vres7 = st7.verify()
    assert vres7.ok, f"Multi-degree step n=7 failed independent verifier: {vres7.errors}"
    st7.verify_digraph_invariants()

    # 5. Exact multi-step search on n=5 all tree sequences (1*1*2*3 = 6 sequences)
    trees_by_order = {k: [es for _, es in ic.generate_all_trees(k)] for k in range(2, 6)}
    cnt = 0
    for t4 in trees_by_order[4]:
        for t5 in trees_by_order[5]:
            seq = {2: trees_by_order[2][0], 3: trees_by_order[3][0], 4: t4, 5: t5}
            ok, st, _ = exact_multistep_rainbow_search(seq, verify_solution=True)
            assert ok and st is not None
            cnt += 1
    assert cnt == 6

    print(
        f"RAINBOW ENGINE SELF-TESTS PASSED! "
        f"(triple stars n=3..12, all paths n=3..9 + exact fail n=10, forced multidegree swap deg={mres.step.max_bundle_deg}/{mres7.step.max_bundle_deg}, "
        f"all {cnt} sequences at n=5 verified by independent_checker)"
    )


if __name__ == "__main__":
    run_engine_self_tests()
