"""Independent adversarial verification library for Erdős Problem #743
(Gyárfás's Tree Packing Conjecture, 1976).

Written completely from scratch against `/home/antigravity/mathmining/data/743.lean`
with zero external dependencies (Python standard library only).

Formal statement locked to `743.lean`:
    def IsPacking (n : ℕ) (S : Set ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) : Prop :=
      ∃ f : (k : S) → Fin k → Fin n, (∀ k : S, Function.Injective (f k)) ∧
        ∀ k l : S, (k : ℕ) < (l : ℕ) →
          Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet

    theorem erdos_743 :
        ∀ n : ℕ, ∀ T : (k : ℕ) → SimpleGraph (Fin k),
          (∀ k ∈ Set.Icc 2 n, (T k).IsTree) → IsPacking n (Set.Icc 2 n) T

This module provides:
  - Strict simple-graph & tree validators (rejecting self-loops, multi-edges,
    cycles, disconnected graphs, out-of-range vertices, bool-as-int quirks).
  - Exact iterative AHU canonical encoding AND explicit witness-producing tree
    isomorphism finder (verifying every bijection edge-for-edge).
  - Host graph builders ($K_n$, Fishburn half-complete graph $H_n$, complete
    bipartite $K_{a,b}$, general custom host graphs) and explicit isomorphism
    checker for Fishburn $H_m$.
  - Packing & exact decomposition verifiers (both explicit vertex-injection
    form `IsPacking` and edge-coloring form with isomorphism reconstruction).
  - Independent unlabeled tree generators (Prüfer exhaustive for small $k$ and
    Jordan-centroid generator up to $k=14+$) verified against OEIS A000055.
  - Structural tree invariants and tree-class recognizers.
  - Comprehensive self-test suite with both POSITIVE and NEGATIVE controls.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass, field
import itertools
import random
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

Edge = Tuple[int, int]

# OEIS A000055: number of unlabeled trees on k vertices, k = 1..14
OEIS_A000055: Dict[int, int] = {
    1: 1,
    2: 1,
    3: 1,
    4: 2,
    5: 3,
    6: 6,
    7: 11,
    8: 23,
    9: 47,
    10: 106,
    11: 235,
    12: 551,
    13: 1301,
    14: 3159,
}


@dataclass
class VerificationResult:
    """Structured result returned by every verification function."""

    ok: bool
    errors: List[str] = field(default_factory=list)
    details: Dict[str, Any] = field(default_factory=dict)

    def __bool__(self) -> bool:
        return self.ok


def _is_strict_int(x: Any) -> bool:
    """Return True iff x is an int and NOT a bool."""
    return isinstance(x, int) and not isinstance(x, bool)


def _canonical_edge(u: int, v: int) -> Edge:
    return (u, v) if u < v else (v, u)


# ---------------------------------------------------------------------------
# 1. Strict Simple Graph & Tree Validation
# ---------------------------------------------------------------------------


def validate_simple_graph(
    num_vertices: int,
    edges: Iterable[Any],
    *,
    allow_empty_vertex_set: bool = True,
) -> Tuple[VerificationResult, Set[Edge]]:
    """Validate that `(num_vertices, edges)` is a simple undirected graph on `0..num_vertices-1`.

    Rejects:
      - non-int or bool vertex count / endpoints
      - negative vertex count (or 0 if allow_empty_vertex_set is False)
      - malformed edge entries (not a 2-tuple / 2-list)
      - out-of-range vertex labels
      - self-loops (u == v)
      - duplicate / multi-edges (including reversed (v, u))
    """
    errors: List[str] = []
    edge_set: Set[Edge] = set()

    if not _is_strict_int(num_vertices):
        errors.append(f"num_vertices must be strict int, got {type(num_vertices).__name__}: {num_vertices!r}")
        return VerificationResult(False, errors), edge_set
    if num_vertices < 0 or (num_vertices == 0 and not allow_empty_vertex_set):
        errors.append(f"Invalid num_vertices={num_vertices}")
        return VerificationResult(False, errors), edge_set

    if isinstance(edges, (str, bytes)):
        errors.append("edges must be an iterable of 2-element pairs, not str/bytes")
        return VerificationResult(False, errors), edge_set

    try:
        edge_iter = iter(edges)
    except TypeError:
        errors.append(f"edges is not iterable: {type(edges).__name__}")
        return VerificationResult(False, errors), edge_set

    for idx, raw_e in enumerate(edge_iter):
        if not isinstance(raw_e, (tuple, list)) or len(raw_e) != 2:
            errors.append(f"Edge #{idx} is malformed (expected 2-tuple/list): {raw_e!r}")
            continue
        u, v = raw_e[0], raw_e[1]
        if not _is_strict_int(u) or not _is_strict_int(v):
            errors.append(
                f"Edge #{idx} has non-int/bool endpoint: ({u!r}, {v!r})"
            )
            continue
        if not (0 <= u < num_vertices) or not (0 <= v < num_vertices):
            errors.append(
                f"Edge #{idx} ({u}, {v}) out of range [0, {num_vertices - 1}]"
            )
            continue
        if u == v:
            errors.append(f"Edge #{idx} ({u}, {v}) is a self-loop")
            continue
        e = _canonical_edge(u, v)
        if e in edge_set:
            errors.append(f"Edge #{idx} {raw_e!r} duplicates existing edge {e}")
            continue
        edge_set.add(e)

    return VerificationResult(len(errors) == 0, errors, {"num_vertices": num_vertices, "num_edges": len(edge_set)}), edge_set


def _build_adj(num_vertices: int, edge_set: Iterable[Edge]) -> List[List[int]]:
    adj: List[List[int]] = [[] for _ in range(num_vertices)]
    for u, v in edge_set:
        adj[u].append(v)
        adj[v].append(u)
    return adj


def verify_is_tree(num_vertices: int, edges: Iterable[Any]) -> VerificationResult:
    """Strictly verify that `(num_vertices, edges)` is a tree on `0..num_vertices-1`.

    Checks independently:
      1. Valid simple graph with `num_vertices >= 1`.
      2. Exact edge count `|E| == num_vertices - 1`.
      3. Acyclicity via Union-Find (explicitly catches cycles).
      4. Connectivity via BFS from vertex 0 (explicitly catches disconnected components).
    """
    g_res, edge_set = validate_simple_graph(
        num_vertices, edges, allow_empty_vertex_set=False
    )
    if not g_res.ok:
        return g_res

    errors: List[str] = []

    if len(edge_set) != num_vertices - 1:
        errors.append(
            f"Tree on {num_vertices} vertices must have {num_vertices - 1} edges, got {len(edge_set)}"
        )

    # Independent acyclicity check via Union-Find
    parent = list(range(num_vertices))
    rank = [0] * num_vertices

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    cycle_edges: List[Edge] = []
    for u, v in sorted(edge_set):
        ru, rv = find(u), find(v)
        if ru == rv:
            cycle_edges.append((u, v))
        else:
            if rank[ru] < rank[rv]:
                ru, rv = rv, ru
            parent[rv] = ru
            if rank[ru] == rank[rv]:
                rank[ru] += 1
    if cycle_edges:
        errors.append(f"Graph contains cycle(s), e.g. closing edge {cycle_edges[0]}")

    # Independent connectivity check via BFS
    adj = _build_adj(num_vertices, edge_set)
    visited = [False] * num_vertices
    q: deque[int] = deque([0])
    visited[0] = True
    reached = 0
    while q:
        curr = q.popleft()
        reached += 1
        for nxt in adj[curr]:
            if not visited[nxt]:
                visited[nxt] = True
                q.append(nxt)
    if reached != num_vertices:
        unreached = [v for v in range(num_vertices) if not visited[v]]
        errors.append(
            f"Graph is disconnected: reached {reached}/{num_vertices} vertices from 0 "
            f"(unreached sample: {unreached[:5]})"
        )

    return VerificationResult(
        len(errors) == 0,
        errors,
        {"num_vertices": num_vertices, "num_edges": len(edge_set)},
    )


# ---------------------------------------------------------------------------
# 2. Exact AHU Canonical Encoding & Explicit Witness Tree Isomorphism
# ---------------------------------------------------------------------------


def tree_centers(num_vertices: int, edge_set: Set[Edge]) -> List[int]:
    """Return the 1 or 2 center vertices of a validated tree via iterative leaf-peeling."""
    if num_vertices == 1:
        return [0]
    if num_vertices == 2:
        return [0, 1]

    adj = _build_adj(num_vertices, edge_set)
    deg = [len(adj[v]) for v in range(num_vertices)]
    alive = [True] * num_vertices
    remaining = num_vertices
    leaves = [v for v in range(num_vertices) if deg[v] == 1]

    while remaining > 2:
        if not leaves:
            raise ValueError("Leaf-peeling stalled; input is not a tree")
        remaining -= len(leaves)
        next_leaves: List[int] = []
        for u in leaves:
            alive[u] = False
            deg[u] = 0
        for u in leaves:
            for w in adj[u]:
                if alive[w]:
                    deg[w] -= 1
                    if deg[w] == 1:
                        next_leaves.append(w)
        leaves = next_leaves

    centers = [v for v in range(num_vertices) if alive[v]]
    if len(centers) not in (1, 2):
        raise RuntimeError(f"Expected 1 or 2 tree centers, got {centers}")
    if len(centers) == 2 and _canonical_edge(centers[0], centers[1]) not in edge_set:
        raise RuntimeError(f"Two centers {centers} are not adjacent")
    return centers


def _rooted_ahu_tables(
    num_vertices: int, adj: List[List[int]], root: int
) -> Tuple[str, List[str], List[int]]:
    """Compute iterative rooted AHU codes for every node, plus parent pointers."""
    parent = [-1] * num_vertices
    order: List[int] = []
    stack: List[int] = [root]
    visited = [False] * num_vertices
    visited[root] = True

    while stack:
        u = stack.pop()
        order.append(u)
        for w in adj[u]:
            if not visited[w]:
                visited[w] = True
                parent[w] = u
                stack.append(w)

    if len(order) != num_vertices:
        raise ValueError("Disconnected graph passed to _rooted_ahu_tables")

    codes = [""] * num_vertices
    for u in reversed(order):
        child_codes = sorted(codes[w] for w in adj[u] if w != parent[u])
        codes[u] = "(" + "".join(child_codes) + ")"
    return codes[root], codes, parent


def canonical_tree_encoding(num_vertices: int, edges: Iterable[Any]) -> str:
    """Return the exact canonical unrooted AHU string for a tree.

    Raises ValueError if the input is not a valid tree.
    """
    res = verify_is_tree(num_vertices, edges)
    if not res.ok:
        raise ValueError(f"Input is not a valid tree: {res.errors}")
    _, edge_set = validate_simple_graph(num_vertices, edges, allow_empty_vertex_set=False)
    adj = _build_adj(num_vertices, edge_set)
    centers = tree_centers(num_vertices, edge_set)
    rooted_codes = [_rooted_ahu_tables(num_vertices, adj, c)[0] for c in centers]
    return min(rooted_codes)


def verify_graph_isomorphism_map(
    n: int,
    edges1: Set[Edge],
    edges2: Set[Edge],
    mapping: Mapping[int, int],
) -> bool:
    """Independently verify that `mapping` is a graph isomorphism from (n, edges1) to (n, edges2)."""
    if len(mapping) != n:
        return False
    if set(mapping.keys()) != set(range(n)):
        return False
    vals = list(mapping.values())
    if not all(_is_strict_int(v) and 0 <= v < n for v in vals):
        return False
    if len(set(vals)) != n:
        return False
    mapped_edges = {_canonical_edge(mapping[u], mapping[v]) for u, v in edges1}
    return mapped_edges == edges2


def find_tree_isomorphism(
    n1: int, edges1: Iterable[Any], n2: int, edges2: Iterable[Any]
) -> Optional[Dict[int, int]]:
    """Find and independently verify an explicit isomorphism `phi: V(T1) -> V(T2)`.

    Returns `dict[int, int]` if T1 ≅ T2, else `None`.
    Raises ValueError if either input is not a valid tree.
    """
    r1 = verify_is_tree(n1, edges1)
    if not r1.ok:
        raise ValueError(f"First graph is not a valid tree: {r1.errors}")
    r2 = verify_is_tree(n2, edges2)
    if not r2.ok:
        raise ValueError(f"Second graph is not a valid tree: {r2.errors}")

    if n1 != n2:
        return None
    _, es1 = validate_simple_graph(n1, edges1, allow_empty_vertex_set=False)
    _, es2 = validate_simple_graph(n2, edges2, allow_empty_vertex_set=False)

    if n1 == 1:
        return {0: 0}

    adj1 = _build_adj(n1, es1)
    adj2 = _build_adj(n2, es2)
    c1 = tree_centers(n1, es1)
    c2 = tree_centers(n2, es2)
    if len(c1) != len(c2):
        return None

    r_root1 = c1[0]
    root_code1, codes1, parent1 = _rooted_ahu_tables(n1, adj1, r_root1)

    for r_root2 in c2:
        root_code2, codes2, parent2 = _rooted_ahu_tables(n2, adj2, r_root2)
        if root_code1 != root_code2:
            continue
        # Construct explicit bijection top-down
        mapping: Dict[int, int] = {r_root1: r_root2}
        q: deque[Tuple[int, int]] = deque([(r_root1, r_root2)])
        consistent = True
        while q:
            u1, u2 = q.popleft()
            ch1 = sorted(
                (w for w in adj1[u1] if w != parent1[u1]),
                key=lambda w: codes1[w],
            )
            ch2 = sorted(
                (w for w in adj2[u2] if w != parent2[u2]),
                key=lambda w: codes2[w],
            )
            if len(ch1) != len(ch2):
                consistent = False
                break
            for w1, w2 in zip(ch1, ch2):
                if codes1[w1] != codes2[w2]:
                    consistent = False
                    break
                mapping[w1] = w2
                q.append((w1, w2))
            if not consistent:
                break

        if consistent and verify_graph_isomorphism_map(n1, es1, es2, mapping):
            return mapping
        raise RuntimeError(
            "Internal error: AHU codes matched but constructed bijection failed edge check!"
        )

    return None


def are_trees_isomorphic(
    n1: int, edges1: Iterable[Any], n2: int, edges2: Iterable[Any]
) -> bool:
    """Return True iff T1 and T2 are isomorphic trees (cross-checking AHU and explicit witness)."""
    mapping = find_tree_isomorphism(n1, edges1, n2, edges2)
    code_match = (n1 == n2) and (
        canonical_tree_encoding(n1, edges1) == canonical_tree_encoding(n2, edges2)
    )
    if (mapping is not None) != code_match:
        raise RuntimeError("Mismatch between AHU code equality and explicit isomorphism witness!")
    return mapping is not None


# ---------------------------------------------------------------------------
# 3. Host Graph Constructors & Fishburn H_n Isomorphism Checker
# ---------------------------------------------------------------------------


def complete_graph(n: int) -> Tuple[int, List[Edge]]:
    """Return K_n on vertices 0..n-1."""
    if not _is_strict_int(n) or n < 0:
        raise ValueError(f"Invalid n={n}")
    return n, [(i, j) for i in range(n) for j in range(i + 1, n)]


def fishburn_half_complete(n: int) -> Tuple[int, List[Edge]]:
    """Return Fishburn's half-complete (antiregular) graph H_n on 0..n-1.

    Edge {i, j} (0 <= i < j <= n-1) is present iff i + j >= n - 1.

    Key identities (verified in self-tests):
      - |E(H_n)| = floor(n/2) * ceil(n/2)
      - |E(H_n)| - |E(H_{n-2})| = n - 1  for all n >= 2
      - Complement(H_n) is isomorphic to H_{n-1} ∪ K_1 for all n >= 1
      - Degree sequence is (1, 2, ..., floor(n/2), floor(n/2), ..., n-1) for n >= 2.
    """
    if not _is_strict_int(n) or n < 0:
        raise ValueError(f"Invalid n={n}")
    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if i + j >= n - 1]
    return n, edges


def complete_bipartite_graph(a: int, b: int) -> Tuple[int, List[Edge]]:
    """Return K_{a,b} on vertices 0..a+b-1 (parts {0..a-1} and {a..a+b-1})."""
    if not _is_strict_int(a) or not _is_strict_int(b) or a < 0 or b < 0:
        raise ValueError(f"Invalid bipartition ({a}, {b})")
    edges = [(i, a + j) for i in range(a) for j in range(b)]
    return a + b, edges


def find_isomorphism_to_fishburn_Hn(
    num_vertices: int,
    edges: Iterable[Any],
    target_m: int,
    *,
    allow_isolated_vertices: bool = True,
) -> Optional[Dict[int, int]]:
    """Check if `(num_vertices, edges)` (after discarding isolated vertices if allowed)
    is isomorphic to Fishburn's half-complete graph $H_m$.

    Returns an explicit verified bijection `phi: active_vertices -> {0..m-1}` if isomorphic
    (for m <= 1, returns `{}` when the graph has 0 edges), else `None`.
    """
    g_res, edge_set = validate_simple_graph(num_vertices, edges)
    if not g_res.ok:
        raise ValueError(f"Invalid graph: {g_res.errors}")
    if not _is_strict_int(target_m) or target_m < 0:
        raise ValueError(f"Invalid target_m={target_m}")

    if target_m <= 1:
        if len(edge_set) != 0:
            return None
        if not allow_isolated_vertices and num_vertices != target_m:
            return None
        return {} if target_m == 0 else ({0: 0} if num_vertices >= 1 else None)

    deg = [0] * num_vertices
    for u, v in edge_set:
        deg[u] += 1
        deg[v] += 1

    active = [v for v in range(num_vertices) if deg[v] > 0]
    if not allow_isolated_vertices and len(active) != num_vertices:
        return None
    if len(active) != target_m:
        return None

    # Expected degree sequence of H_m: 1..m-1 with floor(m/2) duplicated
    expected_degs = sorted(list(range(1, target_m)) + [target_m // 2])
    active_sorted = sorted(active, key=lambda v: deg[v])
    if [deg[v] for v in active_sorted] != expected_degs:
        return None

    # In H_m, the two vertices of degree floor(m/2) are twins (true twins for even m,
    # false twins for odd m), so sorting active vertices by degree gives an exact
    # isomorphism up to that automorphism. Still, we verify EVERY edge explicitly!
    _, target_edges_list = fishburn_half_complete(target_m)
    target_edges = set(target_edges_list)

    mapping = {v: idx for idx, v in enumerate(active_sorted)}
    mapped_edges = {_canonical_edge(mapping[u], mapping[v]) for u, v in edge_set}
    if mapped_edges != target_edges:
        return None
    return mapping


# ---------------------------------------------------------------------------
# 4. Packing & Exact Decomposition Verifiers
# ---------------------------------------------------------------------------


def _normalize_embedding(
    k: int,
    host_n: int,
    raw_f: Any,
    label: Any,
) -> Tuple[List[str], Optional[Dict[int, int]]]:
    """Validate and normalize an embedding f: {0..k-1} -> {0..host_n-1}."""
    errors: List[str] = []
    f: Dict[int, int] = {}

    if isinstance(raw_f, Mapping):
        keys = set(raw_f.keys())
        if not all(_is_strict_int(x) for x in keys):
            errors.append(f"[{label}] Embedding domain contains non-int/bool keys")
            return errors, None
        expected_keys = set(range(k))
        if keys != expected_keys:
            errors.append(
                f"[{label}] Embedding domain {sorted(keys)} != expected 0..{k - 1}"
            )
            return errors, None
        for u in range(k):
            v = raw_f[u]
            if not _is_strict_int(v):
                errors.append(f"[{label}] f({u}) is non-int/bool: {v!r}")
                continue
            if not (0 <= v < host_n):
                errors.append(f"[{label}] f({u})={v} out of host range [0, {host_n - 1}]")
                continue
            f[u] = v
    elif isinstance(raw_f, (list, tuple)):
        if len(raw_f) != k:
            errors.append(f"[{label}] Embedding sequence length {len(raw_f)} != k={k}")
            return errors, None
        for u, v in enumerate(raw_f):
            if not _is_strict_int(v):
                errors.append(f"[{label}] f({u}) is non-int/bool: {v!r}")
                continue
            if not (0 <= v < host_n):
                errors.append(f"[{label}] f({u})={v} out of host range [0, {host_n - 1}]")
                continue
            f[u] = v
    else:
        errors.append(
            f"[{label}] Embedding must be dict or list/tuple, got {type(raw_f).__name__}"
        )
        return errors, None

    if errors:
        return errors, None

    # Strict injectivity check
    seen: Dict[int, int] = {}
    for u in range(k):
        img = f[u]
        if img in seen:
            errors.append(
                f"[{label}] Embedding is NOT injective: f({seen[img]}) == f({u}) == {img}"
            )
        else:
            seen[img] = u

    if errors:
        return errors, None
    return [], f


def verify_packing(
    host_n: int,
    host_edges: Iterable[Any],
    graphs: Mapping[Any, Tuple[int, Iterable[Any]]],
    embeddings: Mapping[Any, Any],
    *,
    exact_decomposition: bool = True,
    require_trees: bool = True,
) -> VerificationResult:
    """Strictly verify a packing (or exact edge decomposition) of graphs into a host graph H.

    Parameters:
      - host_n, host_edges: host graph H on {0..host_n-1}.
      - graphs: mapping `label -> (k, edges_of_graph)`.
      - embeddings: mapping `label -> f`, where `f` is a dict `{0..k-1} -> {0..host_n-1}`
        or a list/tuple of length `k`.
      - exact_decomposition: if True, mapped edges must cover ALL of `host_edges`.
      - require_trees: if True, every guest graph must pass `verify_is_tree`.
    """
    errors: List[str] = []

    h_res, host_edge_set = validate_simple_graph(host_n, host_edges)
    if not h_res.ok:
        return VerificationResult(
            False, [f"Invalid host graph: {e}" for e in h_res.errors]
        )

    g_keys = set(graphs.keys())
    e_keys = set(embeddings.keys())
    if g_keys != e_keys:
        missing = g_keys - e_keys
        extra = e_keys - g_keys
        if missing:
            errors.append(f"Missing embeddings for labels: {sorted(missing, key=str)}")
        if extra:
            errors.append(f"Extra embeddings without graphs for labels: {sorted(extra, key=str)}")
        return VerificationResult(False, errors)

    edge_owner: Dict[Edge, Any] = {}
    used_edges_by_label: Dict[Any, Set[Edge]] = {}

    for label in graphs:
        spec = graphs[label]
        if not isinstance(spec, (tuple, list)) or len(spec) != 2:
            errors.append(f"[{label}] Graph spec must be (k, edges), got {spec!r}")
            continue
        k, raw_edges = spec
        if require_trees:
            t_res = verify_is_tree(k, raw_edges)
            if not t_res.ok:
                errors.extend(f"[{label}] Invalid tree: {e}" for e in t_res.errors)
                continue
            _, t_edges = validate_simple_graph(k, raw_edges, allow_empty_vertex_set=False)
        else:
            t_res, t_edges = validate_simple_graph(k, raw_edges)
            if not t_res.ok:
                errors.extend(f"[{label}] Invalid guest graph: {e}" for e in t_res.errors)
                continue

        f_errs, f = _normalize_embedding(k, host_n, embeddings[label], label)
        if f_errs or f is None:
            errors.extend(f_errs)
            continue

        mapped_set: Set[Edge] = set()
        for u, v in t_edges:
            fu, fv = f[u], f[v]
            if fu == fv:
                errors.append(f"[{label}] Mapped edge ({u},{v}) collapsed to loop ({fu},{fv})")
                continue
            he = _canonical_edge(fu, fv)
            if he not in host_edge_set:
                errors.append(
                    f"[{label}] Mapped edge ({u},{v}) -> {he} is NOT in host graph"
                )
                continue
            if he in edge_owner:
                errors.append(
                    f"[{label}] Edge collision on {he}: already used by [{edge_owner[he]}]"
                )
                continue
            edge_owner[he] = label
            mapped_set.add(he)
        used_edges_by_label[label] = mapped_set

    uncovered = host_edge_set - set(edge_owner.keys())
    if exact_decomposition and uncovered:
        sample = sorted(uncovered)[:10]
        errors.append(
            f"Exact decomposition failed: {len(uncovered)} host edge(s) uncovered "
            f"(sample: {sample})"
        )

    return VerificationResult(
        len(errors) == 0,
        errors,
        {
            "host_vertices": host_n,
            "host_edges": len(host_edge_set),
            "covered_edges": len(edge_owner),
            "uncovered_edges": len(uncovered),
            "num_guest_graphs": len(graphs),
        },
    )


def verify_erdos743_decomposition(
    n: int,
    trees_by_k: Mapping[int, Iterable[Any]],
    embeddings_by_k: Mapping[int, Any],
) -> VerificationResult:
    """Verify the exact formal statement of Erdős #743 from `743.lean`.

    `trees_by_k[k]` is the edge list of `T_k` on vertex set `{0..k-1}` for each `k` in `2..n`.
    `embeddings_by_k[k]` is the injective map `f_k: {0..k-1} -> {0..n-1}`.
    """
    if not _is_strict_int(n) or n < 0:
        return VerificationResult(False, [f"Invalid n={n!r}"])

    expected_keys = set(range(2, n + 1))
    actual_keys = set(trees_by_k.keys())
    if not all(_is_strict_int(k) for k in actual_keys):
        return VerificationResult(False, ["trees_by_k contains non-int/bool keys"])
    if actual_keys != expected_keys:
        return VerificationResult(
            False,
            [
                f"Expected tree orders {sorted(expected_keys)}, "
                f"got {sorted(actual_keys)}"
            ],
        )

    _, kn_edges = complete_graph(n)
    graphs = {k: (k, trees_by_k[k]) for k in range(2, n + 1)}
    return verify_packing(
        host_n=n,
        host_edges=kn_edges,
        graphs=graphs,
        embeddings=embeddings_by_k,
        exact_decomposition=True,
        require_trees=True,
    )


def verify_edge_coloring_packing(
    host_n: int,
    host_edges: Iterable[Any],
    target_trees: Mapping[Any, Tuple[int, Iterable[Any]]],
    colored_edge_sets: Mapping[Any, Iterable[Any]],
    *,
    exact_decomposition: bool = True,
) -> VerificationResult:
    """Verify a tree packing given as edge sets in the host graph rather than explicit maps.

    Independently:
      1. Validates host graph and every target tree.
      2. Validates each color class is a valid edge-disjoint subgraph of H inducing a tree
         of the exact target order `k`.
      3. Constructs an EXPLICIT verified isomorphism `f_label: V(T_label) -> V(H)` from
         each target tree to its assigned subgraph in H.
      4. Passes those reconstructed embeddings through `verify_packing` to verify the
         exact `IsPacking` witness.
    """
    h_res, host_edge_set = validate_simple_graph(host_n, host_edges)
    if not h_res.ok:
        return VerificationResult(
            False, [f"Invalid host graph: {e}" for e in h_res.errors]
        )

    if set(target_trees.keys()) != set(colored_edge_sets.keys()):
        return VerificationResult(
            False,
            [
                f"Label mismatch: targets={sorted(target_trees.keys(), key=str)}, "
                f"colored={sorted(colored_edge_sets.keys(), key=str)}"
            ],
        )

    errors: List[str] = []
    reconstructed_embeddings: Dict[Any, Dict[int, int]] = {}
    validated_targets: Dict[Any, Tuple[int, Set[Edge]]] = {}

    for label, (k, t_raw_edges) in target_trees.items():
        t_res = verify_is_tree(k, t_raw_edges)
        if not t_res.ok:
            errors.extend(f"[{label}] Invalid target tree: {e}" for e in t_res.errors)
            continue
        _, t_edges = validate_simple_graph(k, t_raw_edges, allow_empty_vertex_set=False)
        validated_targets[label] = (k, t_edges)

        c_res, c_edges = validate_simple_graph(host_n, colored_edge_sets[label])
        if not c_res.ok:
            errors.extend(f"[{label}] Invalid colored edges: {e}" for e in c_res.errors)
            continue

        # Check all edges belong to host
        bad_host = c_edges - host_edge_set
        if bad_host:
            errors.append(
                f"[{label}] Colored edge(s) not in host graph: {sorted(bad_host)[:5]}"
            )
            continue

        if k == 1:
            if len(c_edges) != 0:
                errors.append(f"[{label}] Target T_1 expects 0 edges, got {len(c_edges)}")
            elif host_n < 1:
                errors.append(f"[{label}] Cannot embed T_1 into empty host")
            else:
                reconstructed_embeddings[label] = {0: 0}
            continue

        active_verts = sorted({v for e in c_edges for v in e})
        if len(active_verts) != k:
            errors.append(
                f"[{label}] Colored subgraph spans {len(active_verts)} vertices, expected k={k}"
            )
            continue

        # Relabel active_verts -> 0..k-1
        v_to_local = {v: i for i, v in enumerate(active_verts)}
        local_edges = [
            _canonical_edge(v_to_local[u], v_to_local[v]) for u, v in c_edges
        ]
        sub_tree_res = verify_is_tree(k, local_edges)
        if not sub_tree_res.ok:
            errors.extend(
                f"[{label}] Colored subgraph is NOT a tree: {e}" for e in sub_tree_res.errors
            )
            continue

        iso = find_tree_isomorphism(k, t_edges, k, local_edges)
        if iso is None:
            errors.append(
                f"[{label}] Colored subgraph is a tree on {k} vertices, "
                f"but NOT isomorphic to target tree "
                f"(target AHU={canonical_tree_encoding(k, t_edges)}, "
                f"actual AHU={canonical_tree_encoding(k, local_edges)})"
            )
            continue

        # Compose target vertex -> local vertex -> host vertex
        reconstructed_embeddings[label] = {u: active_verts[iso[u]] for u in range(k)}

    if errors:
        return VerificationResult(False, errors)

    res = verify_packing(
        host_n=host_n,
        host_edges=host_edge_set,
        graphs={lbl: (k, es) for lbl, (k, es) in validated_targets.items()},
        embeddings=reconstructed_embeddings,
        exact_decomposition=exact_decomposition,
        require_trees=True,
    )
    res.details["reconstructed_embeddings"] = reconstructed_embeddings
    return res


def verify_fishburn_reduction(
    k: int,
    trees: Mapping[int, Iterable[Any]],
    embeddings: Mapping[int, Any],
) -> VerificationResult:
    """Verify a 1-step or multi-step Fishburn reduction:

    Packs trees of orders `k, k-2, ..., k - 2*(s-1)` into `H_k` and verifies that the
    remaining graph `H_k \\ union f_i(T_i)` is STRICTLY isomorphic to `H_{k - 2*s}`
    (plus isolated vertices), constructing and checking an explicit isomorphism witness.
    """
    if not _is_strict_int(k) or k < 2:
        return VerificationResult(False, [f"Invalid k={k!r}"])
    if not trees:
        return VerificationResult(False, ["Must supply at least one tree for Fishburn reduction"])

    s = len(trees)
    expected_orders = {k - 2 * i for i in range(s)}
    if min(expected_orders) < 2:
        return VerificationResult(
            False, [f"Too many steps s={s} for k={k}: orders {sorted(expected_orders)}"]
        )
    if set(trees.keys()) != expected_orders:
        return VerificationResult(
            False,
            [f"Expected tree orders {sorted(expected_orders)}, got {sorted(trees.keys())}"],
        )

    _, hk_edges = fishburn_half_complete(k)
    pack_res = verify_packing(
        host_n=k,
        host_edges=hk_edges,
        graphs={m: (m, trees[m]) for m in expected_orders},
        embeddings=embeddings,
        exact_decomposition=False,
        require_trees=True,
    )
    if not pack_res.ok:
        return pack_res

    # Recompute used edges independently
    used_edges: Set[Edge] = set()
    for m in expected_orders:
        _, f = _normalize_embedding(m, k, embeddings[m], m)
        assert f is not None
        _, es = validate_simple_graph(m, trees[m], allow_empty_vertex_set=False)
        for u, v in es:
            used_edges.add(_canonical_edge(f[u], f[v]))

    remaining_edges = set(hk_edges) - used_edges
    target_m = k - 2 * s
    iso = find_isomorphism_to_fishburn_Hn(
        k, remaining_edges, target_m, allow_isolated_vertices=True
    )
    if iso is None:
        return VerificationResult(
            False,
            [
                f"Remaining graph after removing orders {sorted(expected_orders)} from H_{k} "
                f"({len(remaining_edges)} edges) is NOT isomorphic to H_{target_m}"
            ],
            {"remaining_edges": sorted(remaining_edges), "target_m": target_m},
        )

    return VerificationResult(
        True,
        [],
        {
            "k": k,
            "steps": s,
            "target_m": target_m,
            "remaining_edge_count": len(remaining_edges),
            "remaining_iso_to_Hm": iso,
        },
    )


# ---------------------------------------------------------------------------
# 5. Tree Structural Invariants & Class Recognizers
# ---------------------------------------------------------------------------


def tree_invariants(num_vertices: int, edges: Iterable[Any]) -> Dict[str, Any]:
    """Compute exact structural invariants of a validated tree."""
    res = verify_is_tree(num_vertices, edges)
    if not res.ok:
        raise ValueError(f"Not a valid tree: {res.errors}")
    _, edge_set = validate_simple_graph(num_vertices, edges, allow_empty_vertex_set=False)
    adj = _build_adj(num_vertices, edge_set)

    degs = [len(adj[v]) for v in range(num_vertices)]
    deg_seq = tuple(sorted(degs, reverse=True))
    max_deg = deg_seq[0]
    leaves = sum(1 for d in degs if d == 1) if num_vertices > 1 else 1
    non_leaves = num_vertices - leaves if num_vertices > 1 else 0

    # Diameter via two BFS passes
    def bfs_dist(start: int) -> Tuple[List[int], int]:
        dist = [-1] * num_vertices
        dist[start] = 0
        q: deque[int] = deque([start])
        far = start
        while q:
            u = q.popleft()
            far = u
            for w in adj[u]:
                if dist[w] == -1:
                    dist[w] = dist[u] + 1
                    q.append(w)
        return dist, far

    _, u_far = bfs_dist(0)
    dist_from_u, v_far = bfs_dist(u_far)
    diameter = dist_from_u[v_far]

    # Bipartition sizes (a <= b)
    c0 = sum(1 for d in dist_from_u if d % 2 == 0)
    c1 = num_vertices - c0
    bipartition = (min(c0, c1), max(c0, c1))

    # Caterpillar test: deleting all leaves leaves a path (every remaining vertex has deg <= 2)
    if num_vertices <= 2:
        is_caterpillar = True
    else:
        spine = {v for v in range(num_vertices) if degs[v] >= 2}
        is_caterpillar = all(
            sum(1 for w in adj[v] if w in spine) <= 2 for v in spine
        )

    # Spider test: at most one vertex of degree >= 3
    branch_verts = [v for v in range(num_vertices) if degs[v] >= 3]
    is_spider = len(branch_verts) <= 1

    # 2-spider test (tree with a vertex c such that every vertex is at distance <= 2 from c,
    # AND all vertices != c have degree <= 2; equivalently a subdivided star with leg lengths in {1,2})
    # Note: every star is a 2-spider; paths up to P_5 are 2-spiders; diameter <= 4 & spider.
    if num_vertices <= 3:
        is_2_spider = True
    elif len(branch_verts) == 1:
        c = branch_verts[0]
        dist_c, _ = bfs_dist(c)
        is_2_spider = max(dist_c) <= 2
    elif len(branch_verts) == 0:
        # Path: 2-spider iff length <= 4 (num_vertices <= 5)
        is_2_spider = num_vertices <= 5
    else:
        is_2_spider = False

    return {
        "order": num_vertices,
        "degree_sequence": deg_seq,
        "max_degree": max_deg,
        "num_leaves": leaves,
        "num_non_leaves": non_leaves,
        "diameter": diameter,
        "bipartition": bipartition,
        "centers": tree_centers(num_vertices, edge_set),
        "is_star": (num_vertices <= 2) or (max_deg == num_vertices - 1),
        "is_path": (num_vertices <= 2) or (max_deg == 2),
        "is_double_star": diameter <= 3,
        "is_caterpillar": is_caterpillar,
        "is_spider": is_spider,
        "is_2_spider": is_2_spider,
        "ahu": canonical_tree_encoding(num_vertices, edge_set),
    }


# ---------------------------------------------------------------------------
# 6. Independent Unlabeled Tree Generators (Prüfer + Jordan Centroid)
# ---------------------------------------------------------------------------


def prufer_to_tree(seq: Sequence[int]) -> Tuple[int, List[Edge]]:
    """Decode a Prüfer sequence of length k-2 into a labeled tree on 0..k-1."""
    k = len(seq) + 2
    deg = [1] * k
    for x in seq:
        deg[x] += 1
    edges: List[Edge] = []
    for x in seq:
        for leaf in range(k):
            if deg[leaf] == 1:
                edges.append(_canonical_edge(leaf, x))
                deg[leaf] -= 1
                deg[x] -= 1
                break
    rem = [v for v in range(k) if deg[v] == 1]
    assert len(rem) == 2
    edges.append(_canonical_edge(rem[0], rem[1]))
    return k, sorted(edges)


def generate_all_trees_prufer(k: int) -> List[Tuple[int, List[Edge]]]:
    """Exhaustively generate all non-isomorphic trees of order k via Prüfer codes.

    Intended for independent cross-checking on small k (k <= 7).
    """
    if k == 1:
        return [(1, [])]
    if k == 2:
        return [(2, [(0, 1)])]
    seen: Dict[str, List[Edge]] = {}
    for seq in itertools.product(range(k), repeat=k - 2):
        _, edges = prufer_to_tree(seq)
        code = canonical_tree_encoding(k, edges)
        if code not in seen:
            seen[code] = edges
    return [(k, seen[code]) for code in sorted(seen)]


def _rooted_tuple_to_edges(rt: Tuple[Any, ...]) -> Tuple[int, List[Edge]]:
    """Convert nested canonical rooted-tree tuple into `(k, edges)`."""
    edges: List[Edge] = []
    next_id = 0

    def dfs(node: Tuple[Any, ...]) -> int:
        nonlocal next_id
        u = next_id
        next_id += 1
        for child in node:
            v = dfs(child)
            edges.append((u, v))
        return u

    dfs(rt)
    return next_id, sorted(edges)


def generate_all_rooted_trees_up_to(max_m: int) -> Dict[int, List[Tuple[Any, ...]]]:
    """Generate all non-isomorphic rooted trees of orders 1..max_m as canonical tuples."""
    rooted: Dict[int, List[Tuple[Any, ...]]] = {1: [()]}
    for m in range(2, max_m + 1):
        result: List[Tuple[Any, ...]] = []

        def backtrack(rem: int, max_size: int, max_idx: int, acc: List[Tuple[Any, ...]]) -> None:
            if rem == 0:
                result.append(tuple(acc))
                return
            hi_size = min(rem, max_size)
            for s in range(hi_size, 0, -1):
                trees_s = rooted[s]
                hi_idx = min(len(trees_s) - 1, max_idx if s == max_size else len(trees_s) - 1)
                for idx in range(hi_idx, -1, -1):
                    acc.append(trees_s[idx])
                    backtrack(rem - s, s, idx, acc)
                    acc.pop()

        backtrack(m - 1, m - 1, 10**9, [])
        rooted[m] = result
    return rooted


def generate_all_trees(k: int) -> List[Tuple[int, List[Edge]]]:
    """Generate all non-isomorphic unrooted trees on k vertices via Jordan's centroid theorem.

    Independently validated with `canonical_tree_encoding` and `verify_is_tree`.
    """
    if not _is_strict_int(k) or k < 1:
        raise ValueError(f"Invalid tree order k={k}")
    if k == 1:
        return [(1, [])]
    if k == 2:
        return [(2, [(0, 1)])]

    half = k // 2
    rooted = generate_all_rooted_trees_up_to(half)

    trees_by_ahu: Dict[str, List[Edge]] = {}

    # Case 1: Unique centroid (all subtrees have size <= (k-1)//2)
    max_sub = (k - 1) // 2

    def build_single_centroid(
        rem: int, max_size: int, max_idx: int, acc: List[Tuple[Any, ...]]
    ) -> None:
        if rem == 0:
            rt = tuple(acc)
            n_out, edges = _rooted_tuple_to_edges(rt)
            assert n_out == k
            code = canonical_tree_encoding(k, edges)
            assert code not in trees_by_ahu, "Centroid generator produced duplicate tree!"
            trees_by_ahu[code] = edges
            return
        hi_size = min(rem, max_size)
        for s in range(hi_size, 0, -1):
            trees_s = rooted[s]
            hi_idx = min(len(trees_s) - 1, max_idx if s == max_size else len(trees_s) - 1)
            for idx in range(hi_idx, -1, -1):
                acc.append(trees_s[idx])
                build_single_centroid(rem - s, s, idx, acc)
                acc.pop()

    build_single_centroid(k - 1, max_sub, 10**9, [])

    # Case 2: Bicentroid (only for even k: unordered pair of rooted trees of size k//2)
    if k % 2 == 0:
        trees_h = rooted[half]
        for i in range(len(trees_h)):
            n1, e1 = _rooted_tuple_to_edges(trees_h[i])
            for j in range(i, len(trees_h)):
                n2, e2 = _rooted_tuple_to_edges(trees_h[j])
                assert n1 == half and n2 == half
                edges = list(e1) + [(u + half, v + half) for u, v in e2] + [(0, half)]
                edges.sort()
                code = canonical_tree_encoding(k, edges)
                assert code not in trees_by_ahu, "Bicentroid generator produced duplicate tree!"
                trees_by_ahu[code] = edges

    return [(k, trees_by_ahu[code]) for code in sorted(trees_by_ahu)]


# ---------------------------------------------------------------------------
# 7. Reference Tree Builders & Classic Packings (for Self-Tests)
# ---------------------------------------------------------------------------


def star_tree(k: int) -> Tuple[int, List[Edge]]:
    """Star S_k on 0..k-1 with center 0."""
    return k, [(0, i) for i in range(1, k)]


def path_tree(k: int) -> Tuple[int, List[Edge]]:
    """Path P_k on 0..k-1: 0-1-2-...-(k-1)."""
    return k, [(i, i + 1) for i in range(k - 1)]


def _zigzag_path_embedding_in_Hk(k: int) -> List[int]:
    """Explicit vertex order of P_k inside H_k using edges with i+j in {k-1, k}.

    Sequence: 0, k-1, 1, k-2, 2, k-3, ...
    Leaves H_{k-2} on vertices {2, 3, ..., k-1}.
    """
    seq: List[int] = []
    lo, hi = 0, k - 1
    while lo <= hi:
        seq.append(lo)
        if lo != hi:
            seq.append(hi)
        lo += 1
        hi -= 1
    return seq


def _gyarfas_lehel_fishburn_packing(
    n: int, choices: Mapping[int, str]
) -> Tuple[Dict[int, List[Edge]], Dict[int, List[int]]]:
    """Construct exact Erdős #743 packing of K_n for arbitrary star/path choices
    via Fishburn's decomposition K_n = H_n ⊕ (H_{n-1} ∪ K_1).
    """
    trees: Dict[int, List[Edge]] = {}
    embeddings: Dict[int, List[int]] = {}

    def pack_into_H(verts: List[int]) -> None:
        # `verts` is ordered v_0, ..., v_{m-1} so induced graph has edge (v_i, v_j) iff i+j >= m-1
        m = len(verts)
        if m < 2:
            return
        kind = choices[m]
        if kind == "star":
            _, t_edges = star_tree(m)
            # Center 0 -> verts[m-1], leaves 1..m-1 -> verts[0..m-2]
            emb = [verts[m - 1]] + verts[: m - 1]
            # Remaining edges are on verts[1..m-2] (which form H_{m-2})
            next_verts = verts[1 : m - 1]
        elif kind == "path":
            _, t_edges = path_tree(m)
            zig = _zigzag_path_embedding_in_Hk(m)
            emb = [verts[idx] for idx in zig]
            # Remaining edges are on verts[2..m-1] (which form H_{m-2})
            next_verts = verts[2:]
        else:
            raise ValueError(f"Unknown kind {kind}")
        trees[m] = t_edges
        embeddings[m] = emb
        pack_into_H(next_verts)

    if n >= 2:
        # H_n on [0, 1, ..., n-1] handles orders n, n-2, ...
        pack_into_H(list(range(n)))
        # Complement of H_n is H_{n-1} on [n-2, n-3, ..., 0] (isolated vertex n-1)!
        # Check: in complement, {i,j} (0<=i<j<=n-2) is an edge iff i+j <= n-2.
        # Under v_a = (n-2) - a, v_a + v_b <= n-2 iff (n-2-a)+(n-2-b) <= n-2 iff a+b >= n-2 = (n-1)-1!
        pack_into_H(list(range(n - 2, -1, -1)))

    return trees, embeddings


# ---------------------------------------------------------------------------
# 8. Positive & Negative Control Self-Test Suite
# ---------------------------------------------------------------------------


def _brute_force_trees_isomorphic(n: int, edges1: Set[Edge], edges2: Set[Edge]) -> bool:
    """Naive O(n!) brute-force graph isomorphism check for small-n oracle testing."""
    for perm in itertools.permutations(range(n)):
        mapped = {_canonical_edge(perm[u], perm[v]) for u, v in edges1}
        if mapped == edges2:
            return True
    return False


def run_self_tests() -> None:
    """Execute exhaustive POSITIVE and NEGATIVE controls. Raises AssertionError on any failure."""
    rng = random.Random(20260743)
    checks_passed = 0

    def must_pass(res: VerificationResult, name: str) -> None:
        nonlocal checks_passed
        assert res.ok, f"POSITIVE CONTROL FAILED [{name}]: {res.errors}"
        checks_passed += 1

    def must_fail(res: VerificationResult, name: str, expected_substr: str) -> None:
        nonlocal checks_passed
        assert not res.ok, f"NEGATIVE CONTROL FALSELY PASSED [{name}]!"
        joined = " | ".join(res.errors).lower()
        assert expected_substr.lower() in joined, (
            f"NEGATIVE CONTROL [{name}] failed for wrong reason: "
            f"expected substring {expected_substr!r}, got {res.errors}"
        )
        checks_passed += 1

    # --- A. Positive controls: Trees & AHU & OEIS A000055 ---
    # A1. Prüfer vs Centroid vs OEIS A000055 vs O(k!) brute-force isomorphism
    for k in range(1, 13):
        centroid_trees = generate_all_trees(k)
        assert len(centroid_trees) == OEIS_A000055[k], (
            f"OEIS A000055 mismatch at k={k}: {len(centroid_trees)} != {OEIS_A000055[k]}"
        )
        for _, es in centroid_trees:
            must_pass(verify_is_tree(k, es), f"centroid tree k={k}")
        if k <= 7:
            prufer_trees = generate_all_trees_prufer(k)
            assert len(prufer_trees) == len(centroid_trees)
            c_codes = {canonical_tree_encoding(k, es) for _, es in centroid_trees}
            p_codes = {canonical_tree_encoding(k, es) for _, es in prufer_trees}
            assert c_codes == p_codes, f"Prüfer vs Centroid mismatch at k={k}"
            checks_passed += 1
        if k <= 6:
            # Brute-force O(k!) oracle check on ALL pairs + random relabelings
            for i in range(len(centroid_trees)):
                _, ei = centroid_trees[i]
                si = set(ei)
                # Random relabeling must be isomorphic
                perm = list(range(k))
                rng.shuffle(perm)
                relabeled = [_canonical_edge(perm[u], perm[v]) for u, v in ei]
                assert are_trees_isomorphic(k, ei, k, relabeled)
                assert _brute_force_trees_isomorphic(k, si, set(relabeled))
                # Distinct canonical trees must NOT be isomorphic
                for j in range(i + 1, len(centroid_trees)):
                    _, ej = centroid_trees[j]
                    assert not are_trees_isomorphic(k, ei, k, ej)
                    assert not _brute_force_trees_isomorphic(k, si, set(ej))
            checks_passed += 1

    # A2. Larger asymmetric 1-center and 2-center tree relabeling isomorphism checks
    # Asymmetric 2-center tree on 16 vertices: backbone 0-1-2-3-4-5-6-7 (diameter 7, centers 3,4)
    asym_2c_edges = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7),
        (1, 8), (2, 9), (2, 10), (3, 11), (5, 12), (6, 13), (5, 14), (4, 15),
    ]
    must_pass(verify_is_tree(16, asym_2c_edges), "asym 2-center tree")
    inv16 = tree_invariants(16, asym_2c_edges)
    assert inv16["diameter"] == 7 and len(inv16["centers"]) == 2
    for _ in range(10):
        perm = list(range(16))
        rng.shuffle(perm)
        rel = [_canonical_edge(perm[u], perm[v]) for u, v in asym_2c_edges]
        assert are_trees_isomorphic(16, asym_2c_edges, 16, rel)
    checks_passed += 1

    # Asymmetric 1-center tree on 17 vertices (diameter 8, unique center 4)
    asym_1c_edges = asym_2c_edges + [(7, 16)]
    must_pass(verify_is_tree(17, asym_1c_edges), "asym 1-center tree")
    inv17 = tree_invariants(17, asym_1c_edges)
    assert inv17["diameter"] == 8 and len(inv17["centers"]) == 1
    for _ in range(10):
        perm = list(range(17))
        rng.shuffle(perm)
        rel = [_canonical_edge(perm[u], perm[v]) for u, v in asym_1c_edges]
        assert are_trees_isomorphic(17, asym_1c_edges, 17, rel)
    checks_passed += 1

    # --- B. Positive controls: Fishburn H_n identities & decompositions ---
    for n in range(1, 16):
        _, hn_edges = fishburn_half_complete(n)
        assert len(hn_edges) == (n // 2) * ((n + 1) // 2)
        if n >= 2:
            _, hn2_edges = fishburn_half_complete(n - 2)
            assert len(hn_edges) - len(hn2_edges) == n - 1
        # Complement of H_n must be isomorphic to H_{n-1} (plus isolated vertex)
        _, kn_edges = complete_graph(n)
        comp_edges = set(kn_edges) - set(hn_edges)
        iso = find_isomorphism_to_fishburn_Hn(n, comp_edges, n - 1, allow_isolated_vertices=True)
        assert iso is not None, f"Complement of H_{n} failed H_{n-1} isomorphism check!"
        checks_passed += 1

    # Positive 1-step & 2-step Fishburn reductions (stars and paths)
    for k in range(2, 11):
        # Star step
        _, sk = star_tree(k)
        emb_s = [k - 1] + list(range(k - 1))
        must_pass(verify_fishburn_reduction(k, {k: sk}, {k: emb_s}), f"Fishburn star step k={k}")
        # Path step
        _, pk = path_tree(k)
        emb_p = _zigzag_path_embedding_in_Hk(k)
        must_pass(verify_fishburn_reduction(k, {k: pk}, {k: emb_p}), f"Fishburn path step k={k}")
        # 2-step mixed (path k, star k-2)
        if k >= 4:
            _, sk2 = star_tree(k - 2)
            # Remaining H_{k-2} lives on {2, 3, ..., k-1}
            emb_s2 = [k - 1] + list(range(2, k - 1))
            must_pass(
                verify_fishburn_reduction(k, {k: pk, k - 2: sk2}, {k: emb_p, k - 2: emb_s2}),
                f"Fishburn 2-step (P_{k}, S_{k-2})",
            )

    # --- C. Positive controls: Full Erdős #743 packings of K_n ---
    # C1. Edge cases n=0, 1, 2 and canonical star packing up to n=20
    for n in [0, 1, 2, 3, 4, 5, 6, 10, 20]:
        trees_s = {k: star_tree(k)[1] for k in range(2, n + 1)}
        # Center of S_k maps to k-1, leaves 1..k-1 map to 0..k-2
        embs_s = {k: [k - 1] + list(range(k - 1)) for k in range(2, n + 1)}
        must_pass(verify_erdos743_decomposition(n, trees_s, embs_s), f"canonical stars n={n}")

    # C2. All-paths & random star/path mixtures via Gyárfás-Lehel / Fishburn
    for n in [2, 3, 4, 5, 6, 7, 8, 9, 12]:
        all_paths = {k: "path" for k in range(2, n + 1)}
        t_p, e_p = _gyarfas_lehel_fishburn_packing(n, all_paths)
        must_pass(verify_erdos743_decomposition(n, t_p, e_p), f"all paths n={n}")

        mixed = {k: rng.choice(["star", "path"]) for k in range(2, n + 1)}
        t_m, e_m = _gyarfas_lehel_fishburn_packing(n, mixed)
        must_pass(verify_erdos743_decomposition(n, t_m, e_m), f"mixed star/path n={n}")

    # C3. Non-star, non-path explicit packing of K_5 with the fork tree Y_5 (edges 0-1, 0-2, 0-3, 3-4)
    # T_2 = K_2, T_3 = P_3, T_4 = P_4, T_5 = Y_5 (neither star nor path!)
    # Check edges of K_5 (10 edges):
    #   Y_5 (4 edges): 0-1, 0-2, 0-3, 3-4   (center 0 deg 3 to 1,2,3; leaf 4 attached to 3)
    #   P_4 (3 edges): 1-2, 2-4, 4-0        (path 1-2-4-0)
    #   P_3 (2 edges): 1-3, 3-2             (path 1-3-2)
    #   K_2 (1 edge):  1-4                  (edge 1-4)
    # Let's check union: {01,02,03,34, 12,24,04, 13,23, 14} -> all 10 edges of K_5!
    y5_edges = [(0, 1), (0, 2), (0, 3), (3, 4)]
    assert not tree_invariants(5, y5_edges)["is_star"]
    assert not tree_invariants(5, y5_edges)["is_path"]
    trees_k5_y5 = {
        2: [(0, 1)],
        3: [(0, 1), (1, 2)],
        4: [(0, 1), (1, 2), (2, 3)],
        5: y5_edges,
    }
    embs_k5_y5 = {
        2: [1, 4],
        3: [1, 3, 2],
        4: [1, 2, 4, 0],
        5: [0, 1, 2, 3, 4],
    }
    must_pass(verify_erdos743_decomposition(5, trees_k5_y5, embs_k5_y5), "explicit K_5 with Y_5")

    # C4. Positive control for edge-coloring verifier (using the same K_5 packing with permuted targets)
    _, k5_edges = complete_graph(5)
    target_k5 = {k: (k, trees_k5_y5[k]) for k in range(2, 6)}
    colored_k5 = {
        2: [(1, 4)],
        3: [(1, 3), (3, 2)],
        4: [(1, 2), (2, 4), (4, 0)],
        5: [(0, 1), (0, 2), (0, 3), (3, 4)],
    }
    must_pass(
        verify_edge_coloring_packing(5, k5_edges, target_k5, colored_k5, exact_decomposition=True),
        "edge-coloring K_5 with Y_5",
    )

    # --- D. NEGATIVE CONTROLS (EVERY ONE MUST BE REJECTED!) ---

    # D1. Tree validator negative controls
    must_fail(verify_is_tree(0, []), "empty graph not tree", "invalid num_vertices")
    must_fail(verify_is_tree(4, [(0, 1), (1, 2), (2, 0)]), "C_3 + isolated vertex (k-1 edges!)", "cycle")
    must_fail(verify_is_tree(4, [(0, 1), (1, 2), (2, 3), (3, 0)]), "C_4 cycle", "4 vertices must have 3 edges")
    must_fail(verify_is_tree(4, [(0, 1), (2, 3)]), "disconnected forest", "disconnected")
    must_fail(verify_is_tree(3, [(0, 0), (0, 1)]), "self-loop in tree", "self-loop")
    must_fail(verify_is_tree(3, [(0, 1), (1, 0)]), "reversed duplicate edge", "duplicate")
    must_fail(verify_is_tree(3, [(0, 1), (1, 3)]), "out of range vertex", "out of range")
    must_fail(verify_is_tree(3, [(False, 1), (1, 2)]), "bool used as vertex", "non-int/bool")

    # D2. Edge collision in packing (mutate embs_k5_y5 so T_2 uses (0,1), colliding with Y_5)
    bad_collision = dict(embs_k5_y5)
    bad_collision[2] = [0, 1]
    must_fail(
        verify_erdos743_decomposition(5, trees_k5_y5, bad_collision),
        "edge collision",
        "collision",
    )

    # D3. Missing edge in exact decomposition (omit T_2 from K_5 packing)
    must_fail(
        verify_packing(
            5,
            k5_edges,
            {k: (k, trees_k5_y5[k]) for k in (3, 4, 5)},
            {k: embs_k5_y5[k] for k in (3, 4, 5)},
            exact_decomposition=True,
        ),
        "missing edge in exact decomposition",
        "uncovered",
    )

    # D4. Out-of-host edge (try packing edge (0,1) into H_4, where 0+1=1 < 3)
    _, h4_edges = fishburn_half_complete(4)
    must_fail(
        verify_packing(
            4,
            h4_edges,
            {2: (2, [(0, 1)])},
            {2: [0, 1]},
            exact_decomposition=False,
        ),
        "edge outside host H_4",
        "not in host graph",
    )

    # D5. Non-injective vertex map (collapse two non-adjacent leaves of P_4!)
    bad_noninj = dict(embs_k5_y5)
    bad_noninj[4] = [1, 2, 4, 1]  # u=0 and u=3 both map to 1 (non-adjacent in P_4!)
    must_fail(
        verify_erdos743_decomposition(5, trees_k5_y5, bad_noninj),
        "non-injective map collapsing non-adjacent leaves",
        "not injective",
    )

    # D6. Out-of-range vertex / bool vertex in embedding
    bad_oor = dict(embs_k5_y5)
    bad_oor[2] = [1, 5]
    must_fail(
        verify_erdos743_decomposition(5, trees_k5_y5, bad_oor),
        "out-of-range embedding vertex",
        "out of host range",
    )
    bad_bool = dict(embs_k5_y5)
    bad_bool[2] = [True, 4]
    must_fail(
        verify_erdos743_decomposition(5, trees_k5_y5, bad_bool),
        "bool embedding vertex",
        "non-int/bool",
    )

    # D7. Cycle / disconnected "tree" passed as guest tree in Erdős #743
    bad_cycle_tree = dict(trees_k5_y5)
    bad_cycle_tree[4] = [(0, 1), (1, 2), (2, 0)]  # C_3 + isolated vertex 3
    must_fail(
        verify_erdos743_decomposition(5, bad_cycle_tree, embs_k5_y5),
        "guest tree has cycle+isolated",
        "cycle",
    )

    # D8. Wrong tree isomorphism class in edge-coloring verifier:
    # Request S_4 instead of P_4 for color 4 in the valid K_5 packing
    wrong_target_k5 = dict(target_k5)
    wrong_target_k5[4] = star_tree(4)  # target is S_4, but colored_k5[4] is P_4!
    must_fail(
        verify_edge_coloring_packing(5, k5_edges, wrong_target_k5, colored_k5, exact_decomposition=True),
        "wrong tree iso class (S_4 vs P_4)",
        "not isomorphic",
    )

    # D9. Subtle wrong isomorphism class: two non-isomorphic trees on 7 vertices
    # with IDENTICAL degree sequence (3, 2, 2, 2, 1, 1, 1)!
    # Spider (2,2,2): center 0, legs 0-1-2, 0-3-4, 0-5-6
    spider_222 = [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)]
    # Spider (3,2,1): center 0, legs 0-1-2-3, 0-4-5, 0-6
    spider_321 = [(0, 1), (1, 2), (2, 3), (0, 4), (4, 5), (0, 6)]
    assert tree_invariants(7, spider_222)["degree_sequence"] == tree_invariants(7, spider_321)["degree_sequence"]
    assert not are_trees_isomorphic(7, spider_222, 7, spider_321)
    _, k7_edges = complete_graph(7)
    must_fail(
        verify_edge_coloring_packing(
            7, k7_edges, {"t": (7, spider_222)}, {"t": spider_321}, exact_decomposition=False
        ),
        "wrong tree iso class with identical degree sequence",
        "not isomorphic",
    )

    # D10. Even subtler: two non-isomorphic trees on 8 vertices with SAME degree sequence
    # AND SAME diameter AND SAME bipartition sizes!
    # Find one directly from our generated trees of order 8 and assert our checker distinguishes them.
    trees_8 = generate_all_trees(8)
    by_sig: Dict[Tuple[Any, ...], List[List[Edge]]] = {}
    for _, es in trees_8:
        inv = tree_invariants(8, es)
        sig = (inv["degree_sequence"], inv["diameter"], inv["bipartition"])
        by_sig.setdefault(sig, []).append(es)
    subtle_pairs = [grp for grp in by_sig.values() if len(grp) >= 2]
    assert subtle_pairs, "Expected at least one pair of same-(degseq,diam,bipart) trees at k=8"
    t8_a, t8_b = subtle_pairs[0][0], subtle_pairs[0][1]
    assert not are_trees_isomorphic(8, t8_a, 8, t8_b)
    _, k8_edges = complete_graph(8)
    must_fail(
        verify_edge_coloring_packing(
            8, k8_edges, {"t": (8, t8_a)}, {"t": t8_b}, exact_decomposition=False
        ),
        "wrong iso class with identical (degseq, diam, bipartition) on k=8",
        "not isomorphic",
    )

    # D11. Wrong index set for Erdős #743 (missing k=2)
    missing_k2_trees = {k: trees_k5_y5[k] for k in (3, 4, 5)}
    missing_k2_embs = {k: embs_k5_y5[k] for k in (3, 4, 5)}
    must_fail(
        verify_erdos743_decomposition(5, missing_k2_trees, missing_k2_embs),
        "missing k=2 in erdos743",
        "expected tree orders",
    )

    # D12. Invalid Fishburn reduction: remove a valid T_5 from H_5 whose complement is NOT H_3!
    # H_5 edges (6 edges): (0,4),(1,3),(1,4),(2,3),(2,4),(3,4).
    # Embed P_5 as 0-4-1-3-2? Wait: edges (0,4),(1,4),(1,3),(2,3) -> remaining edges {(2,4),(3,4)} = P_3 = H_3 (VALID!).
    # What if we embed S_5 centered at 3? Neighbors of 3 in H_5 are {1,2,4} (only 3, not 4).
    # Embed T_5 = P_5 as 2-4-0, wait no: use edges (0,4), (2,4), (2,3), (1,3) -> path 0-4-2-3-1!
    # Remaining edges in H_5: {(1,4), (3,4)} -> still P_3 (H_3)!
    # How to leave 2 DISJOINT edges (2K_2, NOT H_3 = P_3!) in H_5?
    # Target remaining edges: {(1,3), (2,4)} (2 disjoint edges = 2K_2, NOT P_3!).
    # Used edges: {(0,4), (1,4), (3,4), (2,3)} -> vertices 0,1,2,3,4: 4 is adj to 0,1,3; 3 is adj to 2!
    # That's a valid tree (Y_5)! And remaining edges {(1,3), (2,4)} have size 2 = |E(H_3)|,
    # yet form 2K_2 instead of H_3 = P_3!
    bad_fb_tree = [(0, 1), (0, 2), (0, 3), (3, 4)]  # Y_5
    bad_fb_emb = [4, 0, 1, 3, 2]  # maps edges to (4,0), (4,1), (4,3), (3,2)
    must_fail(
        verify_fishburn_reduction(5, {5: bad_fb_tree}, {5: bad_fb_emb}),
        "Fishburn step leaving 2K_2 instead of H_3",
        "not isomorphic to h_3",
    )

    print(
        f"ALL INDEPENDENT VERIFIER SELF-TESTS PASSED! "
        f"({checks_passed} positive & negative control assertions verified; "
        f"OEIS A000055 verified for k=1..12; Prüfer & O(k!) cross-checked)"
    )


if __name__ == "__main__":
    run_self_tests()
