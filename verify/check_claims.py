"""Adversarial verification suite for mathematical claims in theory/IDEAS.md (§2.1–§2.2).

Independently stress-tests:
  1. General Vertex-Swap Lemma (§2.1) — exhaustive positive & negative controls.
  2. Rainbow Leaf-Arc Embedding Theorem (§2.2) — exhaustive small-n tests including
     k=2, chained arcs, leaf roots (d(r)=1), stars, paths, balanced triple stars.
  3. Exact Update Law & Leaf-Count Dynamics of L_{n-1} -> L_n (§2.2) — catches
     explicit counterexamples to the published formula when d_{T_n}(r) = 1, and
     verifies the corrected update law against full from-scratch recomputation.
  4. Multi-Degree Vertex-Swap Generalization (§2.2) — exhaustive positive tests
     (including repeated vertices v_i = v_j for k_i != k_j, chained v_i in C_j)
     and explicit adversarial counterexamples when any condition is omitted
     (non-distinct colors, cycles, partial neighborhoods, leaf-arc update law).

Uses verify/independent_checker.py as the golden baseline oracle.
"""

from __future__ import annotations

from collections import deque
import itertools
import os
import random
import sys
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

# Ensure repository root is on sys.path when invoked from anywhere
REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if REPO_ROOT not in sys.path:
    sys.path.insert(0, REPO_ROOT)

from verify import independent_checker as ic

Edge = Tuple[int, int]
Arc = Tuple[int, int, int]  # (tail, head, color)


def canon_edge(u: int, v: int) -> Edge:
    return (u, v) if u < v else (v, u)


def adj_from_edges(n: int, edges: Iterable[Edge]) -> Dict[int, Set[int]]:
    adj: Dict[int, Set[int]] = {v: set() for v in range(n)}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def build_leaf_arc_digraph(
    n_verts: int, tree_edges_by_k: Dict[int, Set[Edge]]
) -> Set[Arc]:
    """Compute L_{n_verts} completely from scratch from a packing of K_{n_verts}."""
    arcs: Set[Arc] = set()
    for k, edges in tree_edges_by_k.items():
        deg: Dict[int, List[int]] = {}
        for u, v in edges:
            deg.setdefault(u, []).append(v)
            deg.setdefault(v, []).append(u)
        for u, nbrs in deg.items():
            if len(nbrs) == 1:
                arcs.add((u, nbrs[0], k))
    return arcs


def out_degrees_from_L(n_verts: int, L: Set[Arc]) -> List[int]:
    ell = [0] * n_verts
    for u, _w, _k in L:
        ell[u] += 1
    return ell


def is_digraph_acyclic(n_verts: int, arcs: Iterable[Tuple[int, int]]) -> bool:
    """Check acyclicity via Kahn's topological sort (works on multigraphs too)."""
    adj: List[List[int]] = [[] for _ in range(n_verts)]
    indeg = [0] * n_verts
    for u, v in arcs:
        adj[u].append(v)
        indeg[v] += 1
    q = deque(v for v in range(n_verts) if indeg[v] == 0)
    visited = 0
    while q:
        u = q.popleft()
        visited += 1
        for w in adj[u]:
            indeg[w] -= 1
            if indeg[w] == 0:
                q.append(w)
    return visited == n_verts


def verify_packing_by_colors(
    n: int,
    target_shapes: Dict[int, List[Edge]],
    colored_edges: Dict[int, Set[Edge]],
) -> ic.VerificationResult:
    """Verify exact Erdős #743 decomposition of K_n using independent_checker."""
    _, kn_edges = ic.complete_graph(n)
    targets = {k: (k, target_shapes[k]) for k in range(2, n + 1)}
    return ic.verify_edge_coloring_packing(
        host_n=n,
        host_edges=kn_edges,
        target_trees=targets,
        colored_edge_sets={k: sorted(colored_edges[k]) for k in range(2, n + 1)},
        exact_decomposition=True,
    )


# ---------------------------------------------------------------------------
# 1. Audit of §2.1: General Vertex-Swap Lemma
# ---------------------------------------------------------------------------


def audit_section_2_1() -> Dict[str, int]:
    """Exhaustively test §2.1 on all trees T of K_5 and random decompositions of K_6."""
    rng = random.Random(74301)
    pos_cases = 0
    neg_cases_cond2 = 0

    def test_G_H_T(n: int, H_verts: Set[int], H_edges: Set[Edge], T_edges: Set[Edge]) -> None:
        nonlocal pos_cases, neg_cases_cond2
        assert H_edges.isdisjoint(T_edges)
        assert ic.verify_is_tree(n, sorted(T_edges)).ok
        adj_H = adj_from_edges(n, H_edges)
        adj_T = adj_from_edges(n, T_edges)

        for x in range(n):
            if x in H_verts:
                continue
            # Root T at x: compute parent pointers and strict ancestors
            parent = {x: -1}
            q = deque([x])
            while q:
                u = q.popleft()
                for w in adj_T[u]:
                    if w not in parent:
                        parent[w] = u
                        q.append(w)

            for y in H_verts:
                nh_y = adj_H[y]
                if not nh_y.issubset(adj_T[x]):
                    continue  # Condition 1 fails

                # Strict ancestors of y in (T, x)
                anc: Set[int] = set()
                cur = parent[y]
                while cur != -1:
                    anc.add(cur)
                    cur = parent[cur]

                cond2 = nh_y.isdisjoint(anc)

                # Perform swap x <-> y in H
                e_rem = {canon_edge(y, w) for w in nh_y}
                e_add = {canon_edge(x, w) for w in nh_y}
                H_prime = (H_edges - e_rem) | e_add
                T_prime = (T_edges - e_add) | e_rem

                # Verify G = H' ⊕ T'
                assert H_prime.isdisjoint(T_prime)
                assert H_prime | T_prime == H_edges | T_edges

                # Verify H' ≅ H via explicit transposition (x <-> y)
                swap_map = {v: v for v in range(n)}
                swap_map[x], swap_map[y] = y, x
                assert {canon_edge(swap_map[u], swap_map[v]) for u, v in H_edges} == H_prime

                t_res = ic.verify_is_tree(n, sorted(T_prime))
                if cond2:
                    assert t_res.ok, f"§2.1 FAILED when cond1 & cond2 hold! x={x}, y={y}"
                    pos_cases += 1
                else:
                    # Condition 2 failed -> T' MUST NOT be a tree!
                    assert not t_res.ok, (
                        f"Expected T' to fail tree check when cond2 fails! x={x}, y={y}"
                    )
                    neg_cases_cond2 += 1

    # Exhaustive over ALL labeled spanning trees T of K_5 (125 trees) and random subsets H of K_5 \ T
    _, k5_edges = ic.complete_graph(5)
    k5_set = set(k5_edges)
    for seq in itertools.product(range(5), repeat=3):
        _, t_list = ic.prufer_to_tree(seq)
        t_set = set(t_list)
        rem = sorted(k5_set - t_set)
        # Test H on every proper subset U of size 2, 3, 4 (all edges of rem induced by U)
        for sz in (2, 3, 4):
            for U_tup in itertools.combinations(range(5), sz):
                U = set(U_tup)
                h_full = {e for e in rem if e[0] in U and e[1] in U}
                test_G_H_T(5, U, h_full, t_set)
                # Also a random subgraph of h_full
                if h_full:
                    h_sub = {e for e in h_full if rng.random() < 0.6}
                    test_G_H_T(5, U, h_sub, t_set)

    # Also test K_6 random spanning trees
    _, k6_edges = ic.complete_graph(6)
    k6_set = set(k6_edges)
    for _ in range(100):
        seq = [rng.randrange(6) for _ in range(4)]
        _, t_list = ic.prufer_to_tree(seq)
        t_set = set(t_list)
        rem = sorted(k6_set - t_set)
        U = set(rng.sample(range(6), rng.choice([3, 4, 5])))
        h_edges = {e for e in rem if e[0] in U and e[1] in U and rng.random() < 0.7}
        test_G_H_T(6, U, h_edges, t_set)

    return {"pos_cases": pos_cases, "neg_cases_cond2": neg_cases_cond2}


# ---------------------------------------------------------------------------
# 2 & 3. Audit of §2.2: Rainbow Leaf-Arc Embedding & Exact Update Law
# ---------------------------------------------------------------------------


def oriented_out_forest(n: int, edges: List[Edge], root: int) -> Tuple[List[Tuple[int, int]], Dict[int, int], List[int]]:
    """Root T_n at `root`, return arcs of F = T_n - root oriented away from N(root),
    parent map in T_n, and unique-neighbor map for leaves."""
    adj = adj_from_edges(n, edges)
    parent = {root: -1}
    q = deque([root])
    f_arcs: List[Tuple[int, int]] = []
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in parent:
                parent[w] = u
                if u != root:
                    f_arcs.append((u, w))
                q.append(w)
    leaves = [v for v in range(n) if len(adj[v]) == 1]
    return f_arcs, parent, leaves


def apply_rainbow_leaf_arc_step(
    n: int,
    prev_colored: Dict[int, Set[Edge]],
    T_n_edges: List[Edge],
    root: int,
    phi: Dict[int, int],
    arc_colors: Dict[Tuple[int, int], int],
) -> Tuple[Dict[int, Set[Edge]], Set[Arc], Set[Arc], List[int], List[int]]:
    """Apply Rainbow Leaf-Arc step from K_{n-1} to K_n and compare:
      - L_actual (recomputed from scratch)
      - L_corrected (corrected update law)
      - ell_ideas (formula from theory/IDEAS.md §2.2)
      - ell_corrected (corrected formula)
    """
    new_v = n - 1  # 0-indexed equivalent of vertex n
    prev_L = build_leaf_arc_digraph(n - 1, prev_colored)
    prev_ell = out_degrees_from_L(n - 1, prev_L)

    f_arcs, parent, leaves_Tn = oriented_out_forest(n, T_n_edges, root)
    adj_Tn = adj_from_edges(n, T_n_edges)

    # Validate preconditions of Rainbow Leaf-Arc Theorem
    assert set(phi.keys()) == set(range(n)) - {root}
    assert set(phi.values()) == set(range(n - 1))
    assert set(arc_colors.keys()) == set(f_arcs)
    used_colors = list(arc_colors.values())
    assert len(used_colors) == len(set(used_colors)), "Colors not distinct!"
    for x, y in f_arcs:
        k = arc_colors[(x, y)]
        assert (phi[x], phi[y], k) in prev_L, f"Arc ({phi[x]}->{phi[y]}, c={k}) not in L!"

    # Execute actual graph transformation
    new_colored: Dict[int, Set[Edge]] = {k: set(es) for k, es in prev_colored.items()}
    used_heads: Set[int] = set()
    tn_img_edges: Set[Edge] = set()

    for x, y in f_arcs:
        u, w = phi[x], phi[y]
        k = arc_colors[(x, y)]
        used_heads.add(w)
        e_old = canon_edge(u, w)
        e_new = canon_edge(new_v, w)
        assert e_old in new_colored[k]
        new_colored[k].remove(e_old)
        new_colored[k].add(e_new)
        tn_img_edges.add(e_old)

    # Remaining edges of S_n
    for v in range(n - 1):
        if v not in used_heads:
            tn_img_edges.add(canon_edge(new_v, v))
    new_colored[n] = tn_img_edges

    # Compute L_actual from scratch
    L_actual = build_leaf_arc_digraph(n, new_colored)

    # Compute L_corrected via corrected update law
    L_corrected = set(prev_L)
    for x, y in f_arcs:
        u, w = phi[x], phi[y]
        k = arc_colors[(x, y)]
        L_corrected.remove((u, w, k))
        L_corrected.add((new_v, w, k))
        if k == 2:
            L_corrected.remove((w, u, 2))
            L_corrected.add((w, new_v, 2))
    full_phi = dict(phi)
    full_phi[root] = new_v
    for z in leaves_Tn:
        q_z = next(iter(adj_Tn[z]))  # unique neighbor (works even when z == root!)
        L_corrected.add((full_phi[z], full_phi[q_z], n))

    # Leaf-count dynamics: IDEAS.md formula vs corrected formula
    d_plus_F = {x: 0 for x in range(n) if x != root}
    for x, _y in f_arcs:
        d_plus_F[x] += 1
    inv_phi = {v: x for x, v in phi.items()}
    leaf_set_Tn = set(leaves_Tn)

    ell_ideas = [0] * n
    ell_corrected = [0] * n
    for v in range(n - 1):
        x = inv_phi[v]
        val = prev_ell[v] - d_plus_F[x] + (1 if x in leaf_set_Tn else 0)
        ell_ideas[v] = val
        ell_corrected[v] = val

    ell_ideas[new_v] = len(f_arcs)
    ell_corrected[new_v] = len(f_arcs) + (1 if root in leaf_set_Tn else 0)

    return new_colored, L_actual, L_corrected, ell_ideas, ell_corrected


def find_rainbow_embeddings(
    n: int,
    prev_L: Set[Arc],
    T_n_edges: List[Edge],
    root: int,
    limit: int = 50,
) -> List[Tuple[Dict[int, int], Dict[Tuple[int, int], int]]]:
    """Find up to `limit` valid Rainbow Leaf-Arc embeddings of (T_n, root) into prev_L."""
    f_arcs, _parent, _leaves = oriented_out_forest(n, T_n_edges, root)
    f_verts = [v for v in range(n) if v != root]
    # Order vertices involved in arcs first
    arc_verts = sorted({v for e in f_arcs for v in e})
    iso_verts = [v for v in f_verts if v not in arc_verts]

    # Index arcs in prev_L by tail
    out_arcs: Dict[int, List[Tuple[int, int]]] = {v: [] for v in range(n - 1)}
    for u, w, k in prev_L:
        out_arcs[u].append((w, k))

    # Build adjacency of F (directed)
    children: Dict[int, List[int]] = {v: [] for v in f_verts}
    indeg: Dict[int, int] = {v: 0 for v in f_verts}
    for x, y in f_arcs:
        children[x].append(y)
        indeg[y] += 1

    # Order arcs in BFS order from roots of F that have children
    ordered_arcs: List[Tuple[int, int]] = []
    q = deque(v for v in f_verts if indeg[v] == 0)
    while q:
        u = q.popleft()
        for w in children[u]:
            ordered_arcs.append((u, w))
            q.append(w)

    results: List[Tuple[Dict[int, int], Dict[Tuple[int, int], int]]] = []
    phi: Dict[int, int] = {}
    used_host: Set[int] = set()
    used_colors: Set[int] = set()
    arc_colors: Dict[Tuple[int, int], int] = {}

    def backtrack(idx: int) -> None:
        if len(results) >= limit:
            return
        if idx == len(ordered_arcs):
            # Assign remaining unmapped vertices (isolated vertices of F) arbitrarily
            unmapped = [v for v in f_verts if v not in phi]
            free_hosts = [h for h in range(n - 1) if h not in used_host]
            full_phi = dict(phi)
            for v, h in zip(unmapped, free_hosts):
                full_phi[v] = h
            results.append((full_phi, dict(arc_colors)))
            return

        x, y = ordered_arcs[idx]
        cand_u = [phi[x]] if x in phi else [h for h in range(n - 1) if h not in used_host]
        for u in cand_u:
            added_x = x not in phi
            if added_x:
                phi[x] = u
                used_host.add(u)
            for w, k in out_arcs[u]:
                if k in used_colors:
                    continue
                if y in phi:
                    if phi[y] != w:
                        continue
                    added_y = False
                else:
                    if w in used_host:
                        continue
                    phi[y] = w
                    used_host.add(w)
                    added_y = True
                used_colors.add(k)
                arc_colors[(x, y)] = k
                backtrack(idx + 1)
                del arc_colors[(x, y)]
                used_colors.remove(k)
                if added_y:
                    del phi[y]
                    used_host.remove(w)
                if len(results) >= limit:
                    break
            if added_x:
                del phi[x]
                used_host.remove(u)
            if len(results) >= limit:
                break

    backtrack(0)
    return results


def audit_section_2_2_rainbow() -> Dict[str, int]:
    """Stress-test Rainbow Leaf-Arc Theorem, Update Law, and expose leaf-root bug."""
    steps_verified = 0
    leaf_root_bug_hits = 0
    k2_used_hits = 0
    chained_arc_hits = 0
    chained_k2_hits = 0

    # --- Explicit minimal counterexample at n=2, 3, 4 for IDEAS.md's ell_n(n) bug ---
    # Step n=2: K_1 -> K_2, T_2 = K_2 rooted at leaf 0
    colored_2, L2_act, L2_corr, ell2_ideas, ell2_corr = apply_rainbow_leaf_arc_step(
        n=2,
        prev_colored={},
        T_n_edges=[(0, 1)],
        root=0,
        phi={1: 0},
        arc_colors={},
    )
    assert L2_act == L2_corr
    assert out_degrees_from_L(2, L2_act) == ell2_corr == [1, 1]
    assert ell2_ideas == [1, 0] != ell2_corr, "Expected IDEAS.md ell_2(2) bug!"
    leaf_root_bug_hits += 1
    steps_verified += 1

    # Step n=3: K_2 -> K_3, T_3 = P_3 (0-1-2) rooted at leaf 0 (uses k=2!)
    colored_3, L3_act, L3_corr, ell3_ideas, ell3_corr = apply_rainbow_leaf_arc_step(
        n=3,
        prev_colored=colored_2,
        T_n_edges=[(0, 1), (1, 2)],
        root=0,
        phi={1: 0, 2: 1},
        arc_colors={(1, 2): 2},
    )
    res3 = verify_packing_by_colors(3, {2: [(0, 1)], 3: [(0, 1), (1, 2)]}, colored_3)
    assert res3.ok, res3.errors
    assert L3_act == L3_corr
    assert out_degrees_from_L(3, L3_act) == ell3_corr == [0, 2, 2]
    assert ell3_ideas == [0, 2, 1] != ell3_corr, "Expected IDEAS.md ell_3(3) bug!"
    leaf_root_bug_hits += 1
    k2_used_hits += 1
    steps_verified += 1

    # Step n=4: K_3 -> K_4, T_4 = P_4 (0-1-2-3) rooted at leaf 0 (chained arcs with k=2!)
    # Check L3_act: 2->1 (c=2), 1->2 (c=2), 2->0 (c=3), 1->0 (c=3) -> chain 2 -2-> 1 -3-> 0!
    colored_4, L4_act, L4_corr, ell4_ideas, ell4_corr = apply_rainbow_leaf_arc_step(
        n=4,
        prev_colored=colored_3,
        T_n_edges=[(0, 1), (1, 2), (2, 3)],
        root=0,
        phi={1: 2, 2: 1, 3: 0},
        arc_colors={(1, 2): 2, (2, 3): 3},
    )
    res4 = verify_packing_by_colors(
        4,
        {2: [(0, 1)], 3: [(0, 1), (1, 2)], 4: [(0, 1), (1, 2), (2, 3)]},
        colored_4,
    )
    assert res4.ok, res4.errors
    assert L4_act == L4_corr
    assert out_degrees_from_L(4, L4_act) == ell4_corr
    assert ell4_ideas[3] == 2 and ell4_corr[3] == 3, "Expected IDEAS.md ell_4(4) bug!"
    leaf_root_bug_hits += 1
    k2_used_hits += 1
    chained_arc_hits += 1
    chained_k2_hits += 1
    steps_verified += 1

    # --- Exhaustive / broad stress test across all trees for n = 4..7 ---
    rng = random.Random(74302)
    # Build several base packings up to n=6 (stars, paths, mixed, balanced)
    base_packings: List[Tuple[int, Dict[int, List[Edge]], Dict[int, Set[Edge]]]] = []
    for n_base in (4, 5, 6):
        # All stars
        ts = {k: ic.star_tree(k)[1] for k in range(2, n_base + 1)}
        cs = {k: {canon_edge(k - 1, i) for i in range(k - 1)} for k in range(2, n_base + 1)}
        base_packings.append((n_base, ts, cs))
        # All paths (via independent_checker's Fishburn construction)
        tp, ep = ic._gyarfas_lehel_fishburn_packing(n_base, {k: "path" for k in range(2, n_base + 1)})
        cp = {k: {canon_edge(ep[k][u], ep[k][v]) for u, v in tp[k]} for k in range(2, n_base + 1)}
        base_packings.append((n_base, tp, cp))
        # Mixed star/path
        tm, em = ic._gyarfas_lehel_fishburn_packing(
            n_base, {k: ("star" if k % 2 == 0 else "path") for k in range(2, n_base + 1)}
        )
        cm = {k: {canon_edge(em[k][u], em[k][v]) for u, v in tm[k]} for k in range(2, n_base + 1)}
        base_packings.append((n_base, tm, cm))

    # Also include K_5 with Y_5 from independent_checker
    y5_shapes = {2: [(0, 1)], 3: [(0, 1), (1, 2)], 4: [(0, 1), (1, 2), (2, 3)], 5: [(0, 1), (0, 2), (0, 3), (3, 4)]}
    y5_cols = {
        2: {(1, 4)},
        3: {(1, 3), (2, 3)},
        4: {(1, 2), (2, 4), (0, 4)},
        5: {(0, 1), (0, 2), (0, 3), (3, 4)},
    }
    base_packings.append((5, y5_shapes, y5_cols))

    for n_prev, prev_shapes, prev_cols in base_packings:
        n = n_prev + 1
        prev_L = build_leaf_arc_digraph(n_prev, prev_cols)
        all_Tn = ic.generate_all_trees(n)
        for _, Tn_edges in all_Tn:
            # Test EVERY root choice of T_n (both leaf roots and internal roots!)
            adj_Tn = adj_from_edges(n, Tn_edges)
            for root in range(n):
                embs = find_rainbow_embeddings(n, prev_L, Tn_edges, root, limit=3)
                for phi, arc_cols in embs:
                    new_cols, L_act, L_corr, ell_ideas, ell_corr = apply_rainbow_leaf_arc_step(
                        n, prev_cols, Tn_edges, root, phi, arc_cols
                    )
                    shapes = dict(prev_shapes)
                    shapes[n] = Tn_edges
                    vres = verify_packing_by_colors(n, shapes, new_cols)
                    assert vres.ok, f"Rainbow embedding failed independent check at n={n}: {vres.errors}"
                    assert L_act == L_corr, f"Corrected update law mismatch at n={n}!"
                    act_ell = out_degrees_from_L(n, L_act)
                    assert act_ell == ell_corr, f"Corrected ell mismatch at n={n}!"

                    is_leaf_root = len(adj_Tn[root]) == 1
                    if is_leaf_root:
                        assert ell_ideas[n - 1] != act_ell[n - 1], "Expected ell_ideas off by 1 for leaf root!"
                        leaf_root_bug_hits += 1
                    else:
                        assert ell_ideas == act_ell

                    if 2 in arc_cols.values():
                        k2_used_hits += 1
                    f_arcs = list(arc_cols.keys())
                    heads = {y for _x, y in f_arcs}
                    tails = {x for x, _y in f_arcs}
                    if heads & tails:
                        chained_arc_hits += 1
                        if 2 in arc_cols.values():
                            chained_k2_hits += 1
                    steps_verified += 1

    return {
        "steps_verified": steps_verified,
        "leaf_root_bug_hits": leaf_root_bug_hits,
        "k2_used_hits": k2_used_hits,
        "chained_arc_hits": chained_arc_hits,
        "chained_k2_hits": chained_k2_hits,
    }


# ---------------------------------------------------------------------------
# 4. Audit of §2.2: Multi-Degree Vertex-Swap Generalization
# ---------------------------------------------------------------------------


def apply_multidegree_swap(
    n: int,
    prev_colored: Dict[int, Set[Edge]],
    swaps: Sequence[Tuple[int, int]],  # list of (color k, vertex v in V(T_k))
) -> Tuple[Dict[int, Set[Edge]], Set[Arc], Set[Arc], List[int]]:
    """Apply Multi-Degree Vertex-Swap from K_{n-1} to K_n and check general update law."""
    new_v = n - 1
    prev_L = build_leaf_arc_digraph(n - 1, prev_colored)
    prev_ell = out_degrees_from_L(n - 1, prev_L)

    # Precompute adjacencies per color
    adj_by_k = {k: adj_from_edges(n - 1, es) for k, es in prev_colored.items()}

    new_colored: Dict[int, Set[Edge]] = {k: set(es) for k, es in prev_colored.items()}
    used_heads: Set[int] = set()
    tn_edges: Set[Edge] = set()

    # Exact general update law for L_{n-1} -> L_n:
    # For each swapped (k, v), every color-k arc in L_{n-1} replaces v -> new_v in BOTH tail & head.
    L_predicted = set(prev_L)
    d1_swaps_at_v: Dict[int, int] = {}
    total_d1_swaps = 0

    for k, v in swaps:
        C_k = adj_by_k[k][v]
        assert len(C_k) >= 1, f"Vertex {v} not in V(T_{k})!"
        for w in C_k:
            e_old = canon_edge(v, w)
            e_new = canon_edge(new_v, w)
            new_colored[k].remove(e_old)
            new_colored[k].add(e_new)
            tn_edges.add(e_old)
            used_heads.add(w)
        if len(C_k) == 1:
            d1_swaps_at_v[v] = d1_swaps_at_v.get(v, 0) + 1
            total_d1_swaps += 1
        # Update color-k arcs in L_predicted
        to_remove = [a for a in L_predicted if a[2] == k and (a[0] == v or a[1] == v)]
        for a in to_remove:
            L_predicted.remove(a)
            nu = new_v if a[0] == v else a[0]
            nw = new_v if a[1] == v else a[1]
            L_predicted.add((nu, nw, k))

    for u in range(n - 1):
        if u not in used_heads:
            tn_edges.add(canon_edge(new_v, u))
    new_colored[n] = tn_edges

    # Add color-n leaf arcs to L_predicted
    adj_tn = adj_from_edges(n, tn_edges)
    tn_leaves = {u for u in range(n) if len(adj_tn[u]) == 1}
    for z in tn_leaves:
        q_z = next(iter(adj_tn[z]))
        L_predicted.add((z, q_z, n))

    ell_predicted = [0] * n
    for u in range(n - 1):
        ell_predicted[u] = prev_ell[u] - d1_swaps_at_v.get(u, 0) + (1 if u in tn_leaves else 0)
    ell_predicted[new_v] = total_d1_swaps + (1 if new_v in tn_leaves else 0)

    L_actual = build_leaf_arc_digraph(n, new_colored)
    return new_colored, L_actual, L_predicted, ell_predicted


def audit_section_2_2_multidegree() -> Dict[str, int]:
    """Exhaustively test Multi-Degree Vertex-Swap positive cases & negative counterexamples."""
    valid_checked = 0
    repeated_v_checked = 0
    chained_v_in_C_checked = 0
    high_deg_checked = 0
    cycle_rejects = 0

    # --- Exhaustive test on K_4 (all paths/stars) and K_5 (Y_5 packing) ---
    base_cases = [
        (
            4,
            {2: [(0, 1)], 3: [(0, 1), (1, 2)], 4: [(0, 1), (1, 2), (2, 3)]},
            {2: {(0, 2)}, 3: {(0, 3), (1, 3)}, 4: {(0, 1), (1, 2), (2, 3)}},
        ),
        (
            5,
            {
                2: [(0, 1)],
                3: [(0, 1), (1, 2)],
                4: [(0, 1), (1, 2), (2, 3)],
                5: [(0, 1), (0, 2), (0, 3), (3, 4)],
            },
            {
                2: {(1, 4)},
                3: {(1, 3), (2, 3)},
                4: {(1, 2), (2, 4), (0, 4)},
                5: {(0, 1), (0, 2), (0, 3), (3, 4)},
            },
        ),
    ]

    for n_prev, prev_shapes, prev_cols in base_cases:
        n = n_prev + 1
        adj_by_k = {k: adj_from_edges(n_prev, es) for k, es in prev_cols.items()}
        verts_by_k = {k: sorted(v for v in range(n_prev) if adj_by_k[k][v]) for k in prev_cols}
        colors = sorted(prev_cols.keys())

        # Enumerate ALL choices of at most one vertex v_k per color k (None = color unused)
        choices_per_k = [[None] + verts_by_k[k] for k in colors]
        for combo in itertools.product(*choices_per_k):
            swaps = [(k, v) for k, v in zip(colors, combo) if v is not None]
            # Check disjointness of C_j
            used_C: Set[int] = set()
            disjoint = True
            arcs: List[Tuple[int, int]] = []
            for k, v in swaps:
                C_k = adj_by_k[k][v]
                if used_C & C_k:
                    disjoint = False
                    break
                used_C |= C_k
                for w in C_k:
                    arcs.append((v, w))
            if not disjoint:
                continue

            # Add remaining S_n arcs
            for u in range(n_prev):
                if u not in used_C:
                    arcs.append((n_prev, u))

            acyclic = is_digraph_acyclic(n, arcs)
            new_cols, L_act, L_pred, ell_pred = apply_multidegree_swap(n, prev_cols, swaps)

            if not acyclic:
                # Must NOT produce a valid tree T'_n!
                t_res = ic.verify_is_tree(n, sorted(new_cols[n]))
                assert not t_res.ok, f"Cyclic digraph {arcs} unexpectedly gave a tree!"
                cycle_rejects += 1
                continue

            # Must produce a valid Erdős #743 decomposition with T'_k ≅ T_k!
            t_res = ic.verify_is_tree(n, sorted(new_cols[n]))
            assert t_res.ok, f"Valid multi-degree swap {swaps} gave non-tree T'_n: {t_res.errors}"
            shapes = dict(prev_shapes)
            shapes[n] = sorted(new_cols[n])
            vres = verify_packing_by_colors(n, shapes, new_cols)
            assert vres.ok, f"Valid multi-degree swap {swaps} failed independent_checker: {vres.errors}"
            assert L_act == L_pred, f"General update law mismatch on {swaps}!"
            assert out_degrees_from_L(n, L_act) == ell_pred

            valid_checked += 1
            vs = [v for _k, v in swaps]
            if len(vs) != len(set(vs)):
                repeated_v_checked += 1
            if any(v in used_C for v in vs):
                chained_v_in_C_checked += 1
            if any(len(adj_by_k[k][v]) >= 2 for k, v in swaps):
                high_deg_checked += 1

    # --- ADVERSARIAL NEGATIVE CONTROL 1: Non-distinct colors (same k used twice) ---
    # K_4 packing where T_4 = P_4: 0-1-2-3.
    # Choose (k=4, v=0) -> C_1 = {1} and (k=4, v=3) -> C_2 = {2}.
    # C_1 ∩ C_2 = ∅, digraph (0->1, 3->2, 4->0, 4->3) is ACYCLIC,
    # YET T'_4 becomes {(4,1), (1,2), (2,4)} = TRIANGLE C_3!
    p4_edges = {(0, 1), (1, 2), (2, 3)}
    # Swap BOTH 0 and 3 with new_v=4 in T_4:
    t4_prime = (p4_edges - {(0, 1), (2, 3)}) | {(4, 1), (4, 2)}
    t4_prime_canonical = {canon_edge(u, v) for u, v in t4_prime}
    assert t4_prime_canonical == {(1, 2), (1, 4), (2, 4)}  # Triangle on {1,2,4}!
    # Relabel {1,2,4} -> {0,1,2} and verify independent_checker rejects it as cycle!
    assert not ic.verify_is_tree(4, [(0, 1), (1, 2), (0, 2)]).ok
    # Meanwhile digraph IS acyclic!
    assert is_digraph_acyclic(5, [(0, 1), (3, 2), (4, 0), (4, 3)])

    # --- ADVERSARIAL NEGATIVE CONTROL 2: Explicit 3-cycle with disjoint C_j & distinct colors ---
    # K_5 with Y_5:
    #   (k=2, v=4): C_1 = {1}
    #   (k=3, v=1): C_2 = {3}
    #   (k=5, v=3): C_3 = {0, 4}
    # C_1, C_2, C_3 pairwise disjoint; colors 2, 3, 5 pairwise distinct;
    # YET T'_6 has triangle 4-1-3-4 and isolated edge (5, 2)!
    y5_cols = base_cases[1][2]
    bad_cols, _, _, _ = apply_multidegree_swap(6, y5_cols, [(2, 4), (3, 1), (5, 3)])
    bad_tn_res = ic.verify_is_tree(6, sorted(bad_cols[6]))
    assert not bad_tn_res.ok and "cycle" in " ".join(bad_tn_res.errors).lower()

    # --- ADVERSARIAL NEGATIVE CONTROL 3: Partial neighborhood transfer (d >= 2) ---
    # In T_5 = Y_5 (0-1, 0-2, 0-3, 3-4), vertex 0 has deg 3 (neighbors {1,2,3}).
    # Transfer only {1, 2} (not 3) to new_v=5: T'_5 = {(5,1),(5,2),(0,3),(3,4)} spans 6 vertices, disconnected!
    partial_t5 = (y5_cols[5] - {(0, 1), (0, 2)}) | {(1, 5), (2, 5)}
    assert not ic.verify_is_tree(6, sorted(partial_t5)).ok

    # --- ADVERSARIAL NEGATIVE CONTROL 4: Leaf-Arc update law fails for Multi-Degree swap ---
    # In K_5 with Y_5, swap (k=5, v=0) of degree 3 (C={1,2,3}):
    # Leaves 1, 2 of T_5 had arcs 1->0 and 2->0 in L_5; after swap they become 1->5 and 2->5!
    # And vertex 5 has 0 outgoing color-5 arcs (deg_T'_5(5) = 3), NOT 3!
    md_cols, md_L_act, md_L_pred, md_ell_pred = apply_multidegree_swap(6, y5_cols, [(5, 0)])
    assert md_L_act == md_L_pred
    assert (1, 5, 5) in md_L_act and (2, 5, 5) in md_L_act
    assert (1, 0, 5) not in md_L_act and (2, 0, 5) not in md_L_act
    assert all(not (u == 5 and c == 5) for u, _w, c in md_L_act)
    # Vertex 5 is adjacent only to {4} in T'_6 (since used_heads={1,2,3}, wait: 0 and 4 are NOT in {1,2,3}!),
    # so d_{T'_6}(5) = 2 (not a leaf), and total_d1_swaps = 0, so ell_6(5) == 0!
    assert out_degrees_from_L(6, md_L_act)[5] == 0 == md_ell_pred[5]
    # Whereas Rainbow Leaf-Arc formula |E(F)| would claim ell_6(5) = 3!

    return {
        "valid_checked": valid_checked,
        "repeated_v_checked": repeated_v_checked,
        "chained_v_in_C_checked": chained_v_in_C_checked,
        "high_deg_checked": high_deg_checked,
        "cycle_rejects": cycle_rejects,
    }


def audit_rainbow_exp_report() -> Dict[str, object]:
    """Independent adversarial audit of rainbow-exp's #8 report (`code/rainbow_engine.py`).

    Checks:
      1. Mathematical & computational audit of the n=10 all-paths (P_2..P_10)
         impossibility proof for iterated Rainbow & Multi-Degree Vertex-Swap
         (including exhaustive reachable state check up to n=7, Fishburn K_9
         single-step comparison, and exact invariant verification at n=9).
      2. Independent replay & verification of hardest pass packings through
         `verify/independent_checker.py` + independent tree-shape checks:
           - Stacked balanced triple stars n=3..40 (all 3 heuristics)
           - Stacked balanced m-way depth-2 trees (0 root leaves) n=4..30
           - 2-spider torture prefixes + hard final depth-2 trees (n=15,20,25,30)
           - Multi-Degree rescues: balanced_binary_trees (n=25),
             alt_3way_d2_and_path (n=13), balanced_5spiders (n=21),
             4-leaf caterpillar [2,0..0,2] (n=16)
           - Exhaustive ALL trees replay at n=6 (36 seqs) and n=7 (396 seqs)
    """
    import math
    import time

    code_dir = os.path.join(REPO_ROOT, "code")
    if code_dir not in sys.path:
        sys.path.insert(0, code_dir)
    import rainbow_engine as re_eng

    summary: Dict[str, object] = {}

    # ------------------------------------------------------------------
    # PART 1: Audit n=10 all-paths (P_2..P_10) impossibility proof
    # ------------------------------------------------------------------
    # 1a. Verify for EVERY k in 3..10 and EVERY root r in 0..k-1 of P_k:
    #     - max_x d^+_F(x) <= 1 (so Multi-Degree cannot use any d>=2 bundle)
    #     - # vertices with d^+_F(x) == 1 is k-3 (internal root) or k-2 (leaf root)
    #     - initial ell_k(v_k) is k-3 (internal root) or k-1 (leaf root), always >= k-3
    for k in range(3, 11):
        pk = ic.path_tree(k)[1]
        adj_pk = adj_from_edges(k, pk)
        for r in range(k):
            f_arcs, _par, leaves_pk = oriented_out_forest(k, pk, r)
            out_d = {v: 0 for v in range(k) if v != r}
            for x, _y in f_arcs:
                out_d[x] += 1
            assert max(out_d.values(), default=0) <= 1
            nz = sum(1 for d in out_d.values() if d >= 1)
            is_leaf = len(adj_pk[r]) == 1
            assert nz == (k - 2 if is_leaf else k - 3)
            init_ell = len(f_arcs) + (1 if is_leaf else 0)
            assert init_ell == (k - 1 if is_leaf else k - 3)
            assert init_ell >= k - 3

    # 1b. Verify exact pile-up & parity invariants on 50 randomized all-paths runs to n=9
    rng = random.Random(20260910)
    p_seq_9 = {k: ic.path_tree(k)[1] for k in range(2, 10)}
    p9_runs_checked = 0
    for trial in range(50):
        st = re_eng.PackingState.initial_k2()
        for k in range(3, 10):
            # Force random root choice (including leaf-rooted paths!) half the time
            roots = re_eng.distinct_rootings(k, p_seq_9[k])
            if trial % 2 == 1:
                rng.shuffle(roots)
            step = None
            for inf in roots:
                sr = re_eng.solve_rainbow_for_root(st, inf, node_limit=30_000, rng=rng)
                if sr.ok and sr.step is not None:
                    step = sr.step
                    break
            if step is None:
                break
            st = st.apply_step(p_seq_9[k], step, inplace=True)
            # Check exact invariants at every step m = k:
            # ell_m(v) == m-1 (mod 2) for all v, and ell_m(j-1) >= 2j - m - 3
            m = st.m
            ells = [len(st.leaf_out[v]) for v in range(m)]
            assert sum(ells) == 2 * (m - 1)
            for v in range(m):
                assert ells[v] % 2 == (m - 1) % 2
            for j in range(3, m + 1):
                assert ells[j - 1] >= 2 * j - m - 3
        if st.m == 9:
            assert st.verify().ok
            ells9 = [len(st.leaf_out[v]) for v in range(9)]
            assert ells9[8] >= 6 and ells9[7] >= 4 and ells9[6] >= 2
            assert all(x % 2 == 0 for x in ells9)
            nz9 = sum(1 for x in ells9 if x > 0)
            assert nz9 <= 5, f"Violated <=5 nonzero bound: {ells9}"
            # Also confirm neither Rainbow nor Multi-Degree can extend this state to P_10
            p10 = ic.path_tree(10)[1]
            assert not re_eng.solve_rainbow_step(st, p10).ok
            assert not re_eng.solve_multidegree_step(st, p10).ok
            p9_runs_checked += 1

    # 1c. Sanity check: does Fishburn's (NON-iterated-Rainbow) packing of K_9 = P_2..P_9
    #     avoid the pile-up and allow a single Rainbow step to P_10?
    fb_trees9, fb_embs9 = ic._gyarfas_lehel_fishburn_packing(9, {k: "path" for k in range(2, 10)})
    fb_st9 = re_eng.PackingState(9, fb_trees9, fb_embs9)
    assert fb_st9.verify().ok
    fb_ells9 = sorted([len(fb_st9.leaf_out[v]) for v in range(9)], reverse=True)
    fb_p10_res = re_eng.solve_rainbow_step(fb_st9, ic.path_tree(10)[1])
    if fb_p10_res.ok and fb_p10_res.step is not None:
        fb_st10 = fb_st9.apply_step(ic.path_tree(10)[1], fb_p10_res.step, inplace=False)
        assert fb_st10.verify().ok
    summary["all_paths_audit"] = {
        "p9_random_runs_verified": p9_runs_checked,
        "fishburn_K9_ells": fb_ells9,
        "fishburn_K9_extends_to_P10_via_1_rainbow_step": fb_p10_res.ok,
    }

    # ------------------------------------------------------------------
    # PART 2: Independent replay of hardest pass packings
    # ------------------------------------------------------------------
    replays: Dict[str, object] = {}

    # 2a. Stacked balanced triple stars n=3..40 (all 3 heuristics)
    t0 = time.perf_counter()
    seq_ts40 = {k: re_eng.make_balanced_triple_star(k) for k in range(2, 41)}
    # Independently verify every tree IS a balanced triple star S(ceil((k-3)/2), 0, floor((k-3)/2))!
    for k in range(4, 41):
        inv = ic.tree_invariants(k, seq_ts40[k])
        assert inv["num_non_leaves"] <= 3, f"k={k} has >3 internal vertices!"
        p, r = (k - 2) // 2, (k - 3) // 2
        expected_degs = tuple(sorted([p + 1, 2, r + 1] + [1] * (p + r), reverse=True))
        if k >= 5:
            assert inv["degree_sequence"] == expected_degs, (
                f"Balanced TS deg seq mismatch at k={k}: {inv['degree_sequence']} != {expected_degs}"
            )
    ts_res = {}
    for heur in ("balanced", "min_fit", "max_out"):
        st = re_eng.PackingState.initial_k2()
        for k in range(3, 41):
            sr = re_eng.solve_rainbow_step(st, seq_ts40[k], heuristic=heur)
            assert sr.ok and sr.step is not None, f"TS40 [{heur}] failed at k={k}"
            st = st.apply_step(seq_ts40[k], sr.step, inplace=True)
            if k in (10, 20, 30, 40):
                vres = ic.verify_erdos743_decomposition(k, {j: seq_ts40[j] for j in range(2, k + 1)}, st.embeddings)
                assert vres.ok, f"Independent checker rejected TS[{heur}] k={k}: {vres.errors}"
                st.verify_digraph_invariants()
        diag40 = st.diagnostics()
        ts_res[heur] = {"top3_ell_40": diag40["out_degs_sorted"][:3], "min_ell_40": diag40["out_min"]}
    replays["stacked_balanced_ts_n40"] = {"heuristics": ts_res, "elapsed_s": round(time.perf_counter() - t0, 2)}

    # 2b. Stacked balanced m-way depth-2 trees (0 root leaves) n=4..30
    t0 = time.perf_counter()
    d2_specs = {
        "3way": lambda k: re_eng.make_balanced_depth2(k, 3, 0),
        "4way": lambda k: re_eng.make_balanced_depth2(k, 4, 0),
        "5way": lambda k: re_eng.make_balanced_depth2(k, 5, 0),
        "sqrt_way": lambda k: re_eng.make_balanced_depth2(k, max(2, math.isqrt(k)), 0),
        "third_way": lambda k: re_eng.make_balanced_depth2(k, max(2, k // 3), 0),
        "half_way": lambda k: re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0),
    }
    d2_out = {}
    for name, fn in d2_specs.items():
        seq = {k: fn(k) for k in range(2, 31)}
        # Independently check every tree has diameter <= 4 and (for k>=7) 0 direct root leaves at center 0
        for k in range(4, 31):
            inv = ic.tree_invariants(k, seq[k])
            assert inv["diameter"] <= 4, f"{name} k={k} has diam {inv['diameter']} > 4!"
            if k >= 2 * 5 + 1 and name in ("3way", "4way", "5way"):
                adj0 = adj_from_edges(k, seq[k])
                assert all(len(adj0[nbr]) >= 2 for nbr in adj0[0]), f"{name} k={k} has direct root leaf!"
        r = re_eng.pack_sequence_forward(seq, mode="rainbow", verify_final=False, max_restarts=4)
        assert r.ok and r.state is not None, f"Depth-2 {name} failed at {r.failed_at}"
        vres = ic.verify_erdos743_decomposition(30, seq, r.state.embeddings)
        assert vres.ok, f"Independent checker rejected {name}: {vres.errors}"
        r.state.verify_digraph_invariants()
        d30 = r.state.diagnostics()
        d2_out[name] = {"restarts": r.restarts_used, "top3_ell_30": d30["out_degs_sorted"][:3], "min_ell_30": d30["out_min"]}
    replays["stacked_depth2_n30"] = {"families": d2_out, "elapsed_s": round(time.perf_counter() - t0, 2)}

    # 2c. 2-spider torture prefixes (STRICT 2-spiders k=2..n-1!) + hard final depth-2 tree at n=15,20,25,30
    # Note: explicitly test BOTH rainbow-exp's half_way prefix AND strict 2-spiders (1-leg + (k-2)//2 2-legs for even k)!
    def strict_min_leaf_2spider(k: int) -> List[Edge]:
        if k <= 3:
            return ic.star_tree(k)[1]
        if k % 2 == 1:
            return re_eng.make_spider([2] * ((k - 1) // 2))
        return re_eng.make_spider([1] + [2] * ((k - 2) // 2))

    t0 = time.perf_counter()
    torture_passed = 0
    for n in (15, 20, 25, 30):
        for final_name, final_fn in [
            ("bal_ts", re_eng.make_balanced_triple_star),
            ("3way", lambda k: re_eng.make_balanced_depth2(k, 3, 0)),
            ("sqrt", lambda k: re_eng.make_balanced_depth2(k, max(2, math.isqrt(k)), 0)),
        ]:
            seq = {k: (strict_min_leaf_2spider(k) if k < n else final_fn(k)) for k in range(2, n + 1)}
            for k in range(2, n):
                assert ic.tree_invariants(k, seq[k])["is_2_spider"], f"Not strict 2-spider at k={k}"
            r = re_eng.pack_sequence_forward(seq, mode="rainbow", verify_final=False, max_restarts=6)
            assert r.ok and r.state is not None, f"Strict 2-spider torture failed n={n}, {final_name}"
            vres = ic.verify_erdos743_decomposition(n, seq, r.state.embeddings)
            assert vres.ok, f"Independent checker rejected torture n={n},{final_name}: {vres.errors}"
            torture_passed += 1
    replays["strict_2spider_torture"] = {"passed": torture_passed, "total": 12, "elapsed_s": round(time.perf_counter() - t0, 2)}

    # 2d. Multi-Degree rescues: balanced_binary_trees (n=25), alt_3way_d2_and_path (n=13),
    #     balanced_5spiders (n=21), 4-leaf caterpillar [2,0..0,2] (n=16)
    t0 = time.perf_counter()
    md_cases = [
        ("balanced_binary_n25", 25, lambda k: re_eng.make_balanced_kary_tree(k, 2)),
        ("alt_3way_d2_and_path_n13", 13, lambda k: re_eng.make_balanced_depth2(k, 3, 0) if k % 2 == 1 else re_eng.make_path(k)),
        ("balanced_5spiders_n21", 21, lambda k: re_eng.make_balanced_spider(k, 5)),
        ("cat_4leaf_2_0_2_n16", 16, lambda k: re_eng.make_caterpillar([2] + [0] * (k - 6) + [2]) if k >= 6 else re_eng.make_path(k)),
    ]
    md_out = {}
    for name, n, fn in md_cases:
        seq = {k: fn(k) for k in range(2, n + 1)}
        r_md = re_eng.pack_sequence_forward(seq, mode="multidegree", verify_final=False, max_restarts=10, node_limit_per_root=100_000)
        assert r_md.ok and r_md.state is not None, f"MultiDeg rescue {name} FAILED at {r_md.failed_at}!"
        vres = ic.verify_erdos743_decomposition(n, seq, r_md.state.embeddings)
        assert vres.ok, f"Independent checker rejected MultiDeg {name}: {vres.errors}"
        r_md.state.verify_digraph_invariants()
        total_hi_bundles = sum(s.used_multidegree_bundles for s in r_md.steps)
        max_bdeg = max((s.max_bundle_deg for s in r_md.steps), default=1)
        md_out[name] = {
            "ok": True,
            "restarts": r_md.restarts_used,
            "total_hi_bundles": total_hi_bundles,
            "max_bundle_deg": max_bdeg,
        }
    replays["multidegree_rescues"] = {"cases": md_out, "elapsed_s": round(time.perf_counter() - t0, 2)}

    # 2e. Exhaustive ALL trees replay for n=6 (36 seqs) and n=7 (396 seqs)
    t0 = time.perf_counter()
    all_t = {k: [es for _, es in ic.generate_all_trees(k)] for k in range(2, 8)}
    prefixes: List[Tuple[Tuple[int, ...], re_eng.PackingState]] = [((0,), re_eng.PackingState.initial_k2())]
    exh_counts = {}
    for k in range(3, 8):
        nxt = []
        for sidx, st in prefixes:
            for tidx, es in enumerate(all_t[k]):
                sr = re_eng.solve_rainbow_step(st, es, node_limit_per_root=50_000)
                if sr.ok and sr.step is not None:
                    nst = st.apply_step(es, sr.step, inplace=False)
                else:
                    fidx = sidx + (tidx,)
                    fseq = {m: all_t[m][fidx[m - 2]] for m in range(2, k + 1)}
                    rr = re_eng.pack_sequence_forward(fseq, mode="rainbow", verify_final=False, max_restarts=10)
                    assert rr.ok and rr.state is not None, f"Exhaustive replay failed k={k}, idx={fidx}"
                    nst = rr.state
                fidx = sidx + (tidx,)
                fseq = {m: all_t[m][fidx[m - 2]] for m in range(2, k + 1)}
                vres = ic.verify_erdos743_decomposition(k, fseq, nst.embeddings)
                assert vres.ok, f"Independent checker rejected exhaustive k={k}, idx={fidx}: {vres.errors}"
                nxt.append((fidx, nst))
        exh_counts[k] = len(nxt)
        prefixes = nxt
    replays["exhaustive_n3_to_n7"] = {"verified_counts": exh_counts, "elapsed_s": round(time.perf_counter() - t0, 2)}

    summary["replays"] = replays
    return summary


def audit_fishburn_exp_report() -> Dict[str, object]:
    """Independent adversarial audit of fishburn-exp's #11 claims
    (`code/fishburn_stress.py`, `code/fishburn_relaxed.py`).

    Audits:
      1. Closed-form all-n construction for stacked balanced triple stars in H_n
         (tested n = 3..40 through `verify/independent_checker.py`).
      2. Exact triple-star embedding formula S(p,q,r) in H_k (k = 5..20):
         - Verifies ALL e >= 1 and e = 0 boundary (p = q + 1).
         - Exposes DEFECT 1: formula fails (vertex collision / out of bounds)
           on EVERY e = 0 triple star with q >= p (starting at S(1,1,1) k=6,
           S(1,2,1) k=7), which `run_exp9` skipped via `if ex == 0: continue`.
         - Exposes DEFECT 2: when e = 1 and q >= 1 (starting at S(3,1,3) k=10),
           the detached edge is (p-1, k-3) = (p-1, m-1), NOT (p-1, r+1)
           (for S(3,1,3), (2,4) is not even an edge of H_8!).
      3. 3-Line Leaf-Detachment Substitution Lemma & Exact Star Closure Formula
         across ALL subsets F of E(H_m) for m = 3..6 and random F for m = 7..12.
    """
    code_dir = os.path.join(REPO_ROOT, "code")
    if code_dir not in sys.path:
        sys.path.insert(0, code_dir)
    import fishburn_stress as fs
    import fishburn_relaxed as fr

    summary: Dict[str, object] = {}

    # ------------------------------------------------------------------
    # 1. Audit closed-form stacked balanced triple stars in H_n (n=3..40)
    # ------------------------------------------------------------------
    for n in range(3, 41):
        trees, embs = fs.construct_stacked_balanced_triple_stars_Hn(n)
        expected_orders = set(range(n, 1, -2))
        assert set(trees.keys()) == expected_orders, f"Wrong orders at n={n}"
        # Verify exact tree shapes
        for k in expected_orders:
            inv = ic.tree_invariants(k, trees[k])
            if k >= 5:
                p, r = (k - 3) // 2, (k - 3) - (k - 3) // 2
                exp_deg = tuple(sorted([r + 1, 2, p + 1] + [1] * (p + r), reverse=True))
                assert inv["num_non_leaves"] == 3 and inv["degree_sequence"] == exp_deg
        _, hn_edges = ic.fishburn_half_complete(n)
        vres = ic.verify_packing(
            host_n=n,
            host_edges=hn_edges,
            graphs={k: (k, trees[k]) for k in expected_orders},
            embeddings=embs,
            exact_decomposition=True,
            require_trees=True,
        )
        assert vres.ok, f"Stacked balanced TS in H_{n} REJECTED: {vres.errors}"
    summary["stacked_bal_ts_Hn"] = {"verified_range": "n=3..40", "count": 38}

    # ------------------------------------------------------------------
    # 2. Audit exact S(p,q,r) embedding formula in H_k (k = 5..20)
    # ------------------------------------------------------------------
    e_pos_verified = 0
    e0_boundary_verified = 0
    e0_formula_broken = 0
    e1_qpos_verified_corrected = 0
    e1_qpos_formula_wrong_edge = 0

    for k in range(5, 21):
        m = k - 2
        _, hk_edges = ic.fishburn_half_complete(k)
        _, hm_edges = ic.fishburn_half_complete(m)
        hm_edge_set = set(hm_edges)
        H_adj = fr.build_Hn_adj(k)

        for nm, p, q, r, ex, edges_T in fr.gen_triple_stars(k):
            u, m1, v = k - 1, p, q + r + 2
            L_u = list(range(0, p))
            L_m = list(range(v + 1, v + 1 + q))
            used = {u, m1, v} | set(L_u) | set(L_m)
            L_v = [w for w in range(p + 1, k - 1) if w not in used]

            if q >= p:
                # DEFECT 1: L_m overflows >= k-1 (collides with u=k-1 or out-of-range >= k)
                assert ex == 0
                assert (v + q) >= k - 1, f"Expected overflow at {nm} k={k}"
                e0_formula_broken += 1
                continue

            # Otherwise p >= q + 1 (either e >= 1 or boundary e == 0 with p == q + 1)
            assert len(L_u) == p and len(L_m) == q and len(L_v) == r
            emb = [u, m1, v] + L_u + L_m + L_v
            vres = ic.verify_packing(k, hk_edges, {k: (k, edges_T)}, {k: emb}, exact_decomposition=False)
            assert vres.ok, f"Embedding failed for valid case {nm} k={k}: {vres.errors}"

            # Compute residual R = H_k \ T
            R = H_adj[:]
            for a_t, b_t in edges_T:
                ah, bh = emb[a_t], emb[b_t]
                R[ah] ^= 1 << bh
                R[bh] ^= 1 << ah
            assert R[0] == 0

            if ex == 0:
                # Boundary p == q + 1: m1 also becomes isolated -> exact H_{k-2} + 2K_1!
                assert p == q + 1 and R[m1] == 0
                rem_edges = [(i, j) for i in range(k) for j in range(i + 1, k) if (R[i] >> j) & 1]
                iso = ic.find_isomorphism_to_fishburn_Hn(k, rem_edges, m, allow_isolated_vertices=True)
                assert iso is not None, f"Boundary e=0 (p=q+1) failed H_{m} check at {nm} k={k}"
                e0_boundary_verified += 1
            else:
                # e >= 1: verify exact 1-vertex-split V_{k-2}(z=p-1; degs e, q+1) + max_deg == m-1
                assert not ((R[m1] >> v) & 1) and (R[m1] & R[v]) == 0
                assert R[m1].bit_count() == ex and R[v].bit_count() == q + 1
                assert R[k - 2].bit_count() == m - 1  # universal-degree vertex of H_{k-2} preserved
                e_pos_verified += 1

                # Check special case e == 1 and q >= 1 (DEFECT 2!)
                if ex == 1 and q >= 1:
                    # Claimed detached edge (p-1, r+1): check if it matches actual residual!
                    # Actual leaf is m1=p, unique neighbor in R is k-2 (which maps to m-1 = k-3)!
                    assert R[m1] == (1 << (k - 2))
                    # Check isomorphism to H_m^detach((p-1, m-1)) via explicit map:
                    # {1..k-1} \ {m1} -> {0..m-1} (with v -> p-1, k-1 -> v-1) and m1 -> leaf m!
                    phi = {}
                    for w in range(1, p):
                        phi[w] = w - 1
                    phi[v] = p - 1
                    for w in range(p + 1, v):
                        phi[w] = w - 1
                    phi[k - 1] = v - 1
                    for w in range(v + 1, k - 1):
                        phi[w] = w - 1
                    phi[m1] = m
                    act_verts = list(range(1, k))
                    assert set(phi.keys()) == set(act_verts) and set(phi.values()) == set(range(m + 1))
                    mapped = {
                        canon_edge(phi[i], phi[j])
                        for i in act_verts
                        for j in act_verts
                        if i < j and ((R[i] >> j) & 1)
                    }
                    corr_G = fr.build_edge_detached_Hm(m, [(p - 1, m - 1)])
                    corr_edges = {(i, j) for i in range(m + 1) for j in range(i + 1, m + 1) if (corr_G[i] >> j) & 1}
                    assert mapped == corr_edges, f"Corrected (p-1, m-1) mismatch at {nm} k={k}"
                    e1_qpos_verified_corrected += 1

                    # Confirm claimed (p-1, r+1) is WRONG (either non-edge of H_m or non-isomorphic)!
                    claimed_pair = (p - 1, r + 1)
                    if claimed_pair not in hm_edge_set:
                        e1_qpos_formula_wrong_edge += 1
                    else:
                        wrong_G = fr.build_edge_detached_Hm(m, [claimed_pair])
                        # Compare degree sequences: in corr_G, deg(m-1) == m-1 (unchanged), deg(r+1) == deg_Hm(r+1),
                        # while in wrong_G if r+1 != m-1, check exact deg(m-1) or sorted deg seq / neighbor deg of leaf!
                        leaf_nbr_deg_corr = corr_G[m - 1].bit_count()  # m - 1
                        leaf_nbr_deg_wrong = wrong_G[r + 1].bit_count()
                        if leaf_nbr_deg_wrong != leaf_nbr_deg_corr:
                            e1_qpos_formula_wrong_edge += 1

    summary["triple_star_formula_audit"] = {
        "e_pos_verified_k5_20": e_pos_verified,
        "e0_boundary_p_eq_q1_verified": e0_boundary_verified,
        "e0_q_ge_p_broken_cases": e0_formula_broken,
        "e1_qpos_corrected_to_p1_m1": e1_qpos_verified_corrected,
        "e1_qpos_claimed_p1_r1_wrong": e1_qpos_formula_wrong_edge,
    }

    # ------------------------------------------------------------------
    # 3. Audit Leaf-Detachment Substitution Lemma & Exact Star Closure
    # ------------------------------------------------------------------
    star_closure_checked = 0
    sub_lemma_checked = 0
    rng = random.Random(74311)

    for m in range(3, 13):
        _, hm_edges = ic.fishburn_half_complete(m)
        all_det_cands = [(x, y) for x, y in hm_edges if x < y]
        if m <= 6:
            # Exhaustive over ALL subsets F of E(H_m) (m=6 has |E|=9 -> 512 subsets!)
            subsets = [
                list(combo)
                for sz in range(len(all_det_cands) + 1)
                for combo in itertools.combinations(all_det_cands, sz)
            ]
        else:
            subsets = [rng.sample(all_det_cands, rng.randint(0, min(6, len(all_det_cands)))) for _ in range(40)]

        for F in subsets:
            G_adj = fr.build_edge_detached_Hm(m, F)
            n_G = len(G_adj)
            G_edges = {(i, j) for i in range(n_G) for j in range(i + 1, n_G) if (G_adj[i] >> j) & 1}

            # Apply exact star S_m embedding using Leaf-Detachment Substitution Lemma:
            # Center m-1, leaves: for each x in 0..m-2, if (x, m-1) is F[idx], substitute x -> m + idx!
            f_to_leaf = {pair: m + idx for idx, pair in enumerate(F)}
            star_leaves = [f_to_leaf.get((x, m - 1), x) for x in range(m - 1)]
            star_edges_host = {canon_edge(m - 1, lv) for lv in star_leaves}
            assert len(set(star_leaves)) == m - 1 and (m - 1) not in star_leaves
            assert star_edges_host.issubset(G_edges), f"Star S_{m} failed in H_{m}^det({F})"

            rem_edges = G_edges - star_edges_host
            # Predicted remaining detached edges in H_{m-2}:
            # shift (x-1, y-1) for (x, y) in F with y < m-1 and x != 1!
            pred_F = [(x - 1, y - 1) for (x, y) in F if y < m - 1 and x != 1]
            # Build exact predicted graph (ignoring isolated vertices) by mapping:
            #   1..m-2 -> 0..m-3 (except if (1, m-2) in F, leaf m+idx takes role of 0!)
            #   remaining leaves for (x, y) in F with y < m-1 and x != 1 -> fresh leaves m-2 + j!
            if m <= 3:
                assert len(rem_edges) == 0
            else:
                pred_G = fr.build_edge_detached_Hm(m - 2, pred_F)
                pred_n = len(pred_G)
                pred_edges = {(i, j) for i in range(pred_n) for j in range(i + 1, pred_n) if (pred_G[i] >> j) & 1}
                # Construct explicit bijection from active vertices of rem_edges to active vertices of pred_edges!
                vmap: Dict[int, int] = {}
                for w in range(1, m - 1):
                    vmap[w] = w - 1
                next_leaf = m - 2
                for idx, (x, y) in enumerate(F):
                    if y == m - 1:
                        continue  # leaf m+idx isolated
                    if x == 1:
                        # (1, m-2) detached onto m+idx: vertex 1 is isolated in rem_edges, m+idx takes slot 0!
                        vmap[m + idx] = 0
                    else:
                        vmap[m + idx] = next_leaf
                        next_leaf += 1
                mapped_rem = {canon_edge(vmap[u], vmap[w]) for u, w in rem_edges}
                assert mapped_rem == pred_edges, f"Star closure mismatch at m={m}, F={F}!"
            star_closure_checked += 1

        # Also test Leaf-Detachment Substitution Lemma on a path P_m in H_m for random F!
        zig = ic._zigzag_path_embedding_in_Hk(m)
        # Leaf edges of P_m are (zig[0], zig[1]) and (zig[-1], zig[-2]); in H_m, zig[0]=0, zig[1]=m-1
        p_edges = {canon_edge(zig[i], zig[i + 1]) for i in range(m - 1)}
        leaf_endpoints = {zig[0]: zig[1], zig[-1]: zig[-2]}
        for _ in range(15):
            # Pick random F where every edge in F ∩ p_edges is a leaf-edge at x_i!
            good_cands = [
                (x, y)
                for (x, y) in all_det_cands
                if ((x, y) not in p_edges) or (x in leaf_endpoints and leaf_endpoints[x] == y)
            ]
            F = rng.sample(good_cands, rng.randint(0, min(4, len(good_cands))))
            G_adj = fr.build_edge_detached_Hm(m, F)
            n_G = len(G_adj)
            G_edges = {(i, j) for i in range(n_G) for j in range(i + 1, n_G) if (G_adj[i] >> j) & 1}
            sub_map = {v: v for v in range(m)}
            for idx, (x, y) in enumerate(F):
                if (x, y) in p_edges:
                    sub_map[x] = m + idx
            p_prime_emb = [sub_map[v] for v in zig]
            vres_p = ic.verify_packing(
                n_G, sorted(G_edges), {m: ic.path_tree(m)}, {m: p_prime_emb}, exact_decomposition=False
            )
            assert vres_p.ok, f"Substitution lemma failed for P_{m}, F={F}: {vres_p.errors}"
            # Verify exact edge equality of G \ phi'(P_m) with (H_m \ phi(P_m))^detach(F \ p_edges)
            p_prime_edges = {canon_edge(p_prime_emb[i], p_prime_emb[i + 1]) for i in range(m - 1)}
            rem_actual = G_edges - p_prime_edges
            F2 = [(idx, x, y) for idx, (x, y) in enumerate(F) if (x, y) not in p_edges]
            rem_expected = (set(hm_edges) - p_edges - {(x, y) for _, x, y in F2}) | {
                canon_edge(m + idx, y) for idx, _x, y in F2
            }
            assert rem_actual == rem_expected
            sub_lemma_checked += 1

    summary["leaf_detachment_and_star_closure"] = {
        "star_closure_checked": star_closure_checked,
        "path_sub_lemma_checked": sub_lemma_checked,
    }
    return summary


# ---------------------------------------------------------------------------
# 6. Independent From-Scratch Implementation & Stress Test of Theorem 1 (C_0)
# ---------------------------------------------------------------------------


def _c0_tree_edges(k: int, spec: Tuple[str, int, int]) -> List[Edge]:
    """Build canonical edges of T_k in C_0 on 0..k-1:
      - ('S', 0, 0): star S_k
      - ('D', a, b): double star D(a, b), a >= b >= 1, a+b = k-2
      - ('T', p, r): zero-middle triple star S(p, 0, r), p >= r >= 1, p+r = k-3
    """
    kind, x, y = spec
    if kind == "S":
        return [(0, i) for i in range(1, k)]
    if kind == "D":
        assert x >= y >= 1 and x + y == k - 2
        edges = [(0, 1)]
        nxt = 2
        for _ in range(x):
            edges.append((0, nxt))
            nxt += 1
        for _ in range(y):
            edges.append((1, nxt))
            nxt += 1
        return edges
    if kind == "T":
        assert x >= y >= 1 and x + y == k - 3
        edges = [(0, 1), (1, 2)]
        nxt = 3
        for _ in range(x):
            edges.append((0, nxt))
            nxt += 1
        for _ in range(y):
            edges.append((2, nxt))
            nxt += 1
        return edges
    raise ValueError(f"Unknown C_0 spec: {spec}")


def _all_c0_specs(k: int) -> List[Tuple[str, int, int]]:
    """Return all non-isomorphic C_0 tree specs of order k >= 2."""
    specs: List[Tuple[str, int, int]] = [("S", 0, 0)]
    if k >= 4:
        for b in range(1, (k - 2) // 2 + 1):
            specs.append(("D", k - 2 - b, b))
    if k >= 5:
        for r in range(1, (k - 3) // 2 + 1):
            specs.append(("T", k - 3 - r, r))
    return specs


def run_c0_algorithm_from_scratch(
    specs_by_k: Dict[int, Tuple[str, int, int]],
    *,
    check_every_invariant: bool = True,
    verify_final_with_ic: bool = True,
    subcase_hits: Optional[Dict[str, int]] = None,
) -> Dict[int, Set[Edge]]:
    """Completely independent from-scratch implementation of Section 5 of
    `theory/PROOF_C0_TRIPLE_STARS.md` (1-indexed vertices 1..m internally to
    match the paper verbatim, converted to 0-indexed for `independent_checker`).
    """
    n = max(specs_by_k.keys())
    assert set(specs_by_k.keys()) == set(range(2, n + 1))

    # Helper to compute adjacency per color on 1..m
    # tree_adj[c][v] = set of neighbors of v in T_c (for v in V(T_c))
    tree_adj: Dict[int, Dict[int, Set[int]]] = {}

    def set_tree_from_edges(c: int, edges_1idx: Iterable[Edge]) -> None:
        ad: Dict[int, Set[int]] = {}
        for u, v in edges_1idx:
            ad.setdefault(u, set()).add(v)
            ad.setdefault(v, set()).add(u)
        tree_adj[c] = ad

    def deg_in(c: int, v: int) -> int:
        return len(tree_adj[c].get(v, ()))

    def compute_stats(m: int, P: Set[int], pi: Dict[int, int]):
        ell = {v: 0 for v in range(1, m + 1)}
        t2 = {v: 0 for v in range(1, m + 1)}
        dt = {v: 0 for v in range(1, m + 1)}
        for c in range(2, m + 1):
            for v, nbrs in tree_adj[c].items():
                d = len(nbrs)
                if d == 1:
                    ell[v] += 1
                elif d == 2:
                    t2[v] += 1
                elif d >= 3:
                    dt[v] += d
        rho = {v: (1 if (v in P and deg_in(pi[v], v) == 2) else 0) for v in range(1, m + 1)}
        dhat = {v: dt[v] + 2 * rho[v] for v in P}
        psi = {v: dt[v] + t2[v] + rho[v] for v in range(1, m + 1)}
        S = sum(psi.values())
        Z = {v for v in P if ell[v] == 0}
        return ell, t2, dt, rho, dhat, psi, S, Z

    def assert_invariants(m: int, P: Set[int], pi: Dict[int, int], fresh: bool) -> int:
        ell, t2, dt, rho, dhat, psi, S, Z = compute_stats(m, P, pi)
        # Identity (1)
        for v in range(1, m + 1):
            assert ell[v] + 2 * t2[v] + dt[v] == m - 1, f"Id(1) fail at m={m}, v={v}"
        # (I1) Reserved Support Invariant
        for v in P:
            c = pi[v]
            assert 3 <= c <= m
            assert deg_in(c, v) >= 2, f"(I1) deg<2 at m={m}, v={v}, c={c}"
            assert any(deg_in(c, w) == 1 for w in tree_adj[c][v]), f"(I1) no leaf nbr at m={m}, v={v}, c={c}"
        # (I2) Coverage of P_m
        assert set(range(3, m + 1)).issubset(P), f"(I2) missing >=3 at m={m}: P={P}"
        if not fresh:
            assert len(P) >= m - 1, f"(I2) |P|<m-1 when fresh=False at m={m}"
        # (I3) & strengthened (I3'): fresh => 2 not in P, T_2={1,2}, non-members are all-leaves
        if fresh:
            assert 2 not in P, f"(I3') 2 in P while fresh=True at m={m}"
            assert tree_adj[2] == {1: {2}, 2: {1}}, f"(I3) T_2 touched while fresh=True at m={m}"
            for v in set(range(1, m + 1)) - P:
                assert ell[v] == m - 1 and t2[v] == 0 and dt[v] == 0, f"(I3) fail at m={m}, v={v}"
        # (I4) Non-member low degree
        for v0 in set(range(1, m + 1)) - P:
            assert dt[v0] == 0, f"(I4) fail at m={m}, v0={v0}"
        # (I5) Potential budget
        if m >= 5:
            assert S <= (m * m + m - 8) // 2, f"(I5)(3a) fail at m={m}: S={S}"
            if len(P) == m - 1:
                assert S <= (m * m + m - 10) // 2, f"(I5)(3b) fail at m={m}: S={S}"
        # (I6) Zero-leaf bound
        if m >= 4:
            assert len(Z) <= 2, f"(I6) z_m={len(Z)}>2 at m={m}: Z={Z}"
        return S

    def apply_swaps_lemma1(k: int, swaps: List[Tuple[int, int]]) -> None:
        """Apply Lemma 1 swaps [(c_i, v_i)] from K_{k-1} to K_k."""
        used_c = set()
        used_heads = set()
        tk_edges: List[Edge] = []
        for c, v in swaps:
            assert c not in used_c, f"Duplicate color {c} at k={k}"
            used_c.add(c)
            nbrs = list(tree_adj[c][v])
            assert len(nbrs) >= 1
            for w in nbrs:
                assert w not in used_heads, f"Head collision {w} at k={k}"
                used_heads.add(w)
                # Remove (v, w) from T_c and add (k, w) to T_c
                tree_adj[c][w].remove(v)
                tree_adj[c][w].add(k)
                tk_edges.append((v, w))
            del tree_adj[c][v]
            tree_adj[c][k] = set(nbrs)
        for u in range(1, k):
            if u not in used_heads:
                tk_edges.append((k, u))
        set_tree_from_edges(k, tk_edges)

    def pick_subset_sum_colors(k: int, u2: int, target: int, forbidden: Set[int]) -> List[Tuple[int, int]]:
        """Lemma 2: pick a2 deg-2 colors and a1 deg-1 colors of u2 avoiding `forbidden`."""
        c1 = []
        c2 = []
        for c in range(2, k):
            if c in forbidden:
                continue
            d = deg_in(c, u2)
            if d == 1:
                c1.append(c)
            elif d == 2:
                c2.append(c)
        assert len(c1) + 2 * len(c2) >= target, f"Lemma 2 sum fail at k={k}, u2={u2}"
        assert len(c1) >= 1 or target % 2 == 0, f"Lemma 2 parity fail at k={k}, u2={u2}"
        a2 = min(len(c2), target // 2)
        a1 = target - 2 * a2
        assert 0 <= a1 <= len(c1)
        return [(c, u2) for c in c2[:a2]] + [(c, u2) for c in c1[:a1]]

    def hit(tag: str) -> None:
        if subcase_hits is not None:
            subcase_hits[tag] = subcase_hits.get(tag, 0) + 1

    # --- Base case m = 2 ---
    set_tree_from_edges(2, [(1, 2)])
    if n == 2:
        res_0 = {2: {(0, 1)}}
        if verify_final_with_ic:
            vr = verify_packing_by_colors(2, {2: _c0_tree_edges(2, specs_by_k[2])}, res_0)
            assert vr.ok, vr.errors
        return res_0

    # --- Base case m = 3 ---
    set_tree_from_edges(3, [(3, 1), (3, 2)])
    P: Set[int] = {3}
    pi: Dict[int, int] = {3: 3}
    fresh: bool = True
    if check_every_invariant:
        S_prev = assert_invariants(3, P, pi, fresh)
        assert S_prev == 2

    if n >= 4:
        kind4, a4, b4 = specs_by_k[4]
        if kind4 == "S":
            hit("base4_S")
            set_tree_from_edges(4, [(4, 1), (4, 2), (4, 3)])
            P = {3, 4}
            pi[4] = 4
            fresh = True
        else:
            assert kind4 == "D" and a4 == 1 and b4 == 1
            hit("base4_P4")
            apply_swaps_lemma1(4, [(3, 1)])
            P = {1, 3, 4}
            pi[1] = 4
            pi[4] = 4
            fresh = True
        if check_every_invariant:
            S_prev = assert_invariants(4, P, pi, fresh)
            assert S_prev == (5 if kind4 == "S" else 6)

    # --- Inductive step k = 5..n ---
    for k in range(5, n + 1):
        kind, x_param, y_param = specs_by_k[k]
        ell, t2, dt, rho, dhat, psi, S_before, Z = compute_stats(k - 1, P, pi)
        non_P = sorted(set(range(1, k)) - P)

        if kind == "S":
            hit("CaseA")
            apply_swaps_lemma1(k, [])
            P.add(k)
            pi[k] = k
        elif kind == "D":
            a, b = x_param, y_param
            if fresh and non_P:
                if non_P == [1, 2]:
                    hit("CaseB1_12")
                    u2 = 1
                    swaps = pick_subset_sum_colors(k, u2, b, {2})
                    # Force A_2 = empty (all leaf-arcs by (I3))
                    assert all(deg_in(c, u2) == 1 for c, _ in swaps)
                    apply_swaps_lemma1(k, swaps)
                    P.add(1)
                    P.add(k)
                    pi[1] = k
                    pi[k] = k
                    fresh = True
                else:
                    assert non_P == [2]
                    hit("CaseB1_2")
                    u2 = 2
                    swaps = pick_subset_sum_colors(k, u2, b, set())
                    assert all(deg_in(c, u2) == 1 for c, _ in swaps)
                    apply_swaps_lemma1(k, swaps)
                    P.add(2)
                    P.add(k)
                    pi[2] = k
                    pi[k] = k
                    fresh = False
            elif (not fresh) and len(non_P) == 1:
                v0 = non_P[0]
                if ell[v0] >= 1 or b % 2 == 0:
                    hit("CaseB2a")
                    u2 = v0
                    swaps = pick_subset_sum_colors(k, u2, b, set())
                    apply_swaps_lemma1(k, swaps)
                    P.add(v0)
                    P.add(k)
                    pi[v0] = k
                    pi[k] = k
                    fresh = False
                else:
                    hit("CaseB2b")
                    assert len(Z) <= 1, f"B2b z_{{k-1}}={len(Z)} > 1 at k={k}!"
                    Q = sorted(P - Z)
                    cands = [v for v in Q if 2 * dhat[v] < k]
                    assert cands, f"B2b pigeonhole failed at k={k}!"
                    u2 = min(cands, key=lambda v: dhat[v])
                    swaps = pick_subset_sum_colors(k, u2, b, {pi[u2]})
                    apply_swaps_lemma1(k, swaps)
                    P.add(k)
                    pi[k] = k
                    fresh = False
            else:
                assert len(non_P) == 0
                hit("CaseB3")
                Q = sorted(P - Z)
                cands = [v for v in Q if 2 * dhat[v] < k]
                assert cands, f"B3 pigeonhole failed at k={k}!"
                u2 = min(cands, key=lambda v: dhat[v])
                swaps = pick_subset_sum_colors(k, u2, b, {pi[u2]})
                apply_swaps_lemma1(k, swaps)
                P.add(k)
                pi[k] = k
                fresh = False
        elif kind == "T":
            p, r = x_param, y_param
            if fresh and (2 not in P):
                hit("CaseC1")
                u1, u2, k0 = 1, 2, 2
                swaps = [(k0, u1)] + pick_subset_sum_colors(k, u2, r, {2})
                apply_swaps_lemma1(k, swaps)
                P.add(2)
                P.add(k)
                pi[2] = k
                pi[k] = k
                fresh = False
            elif len(non_P) == 0:
                hit("CaseC2")
                Q = sorted(P - Z)
                cands = [v for v in Q if 2 * dhat[v] < k]
                assert cands, f"C2 pigeonhole failed at k={k}!"
                u2 = min(cands, key=lambda v: dhat[v])
                k0 = pi[u2]
                leaf_nbrs = [w for w in tree_adj[k0][u2] if deg_in(k0, w) == 1]
                assert leaf_nbrs, f"C2 no leaf nbr at k={k}, u2={u2}, k0={k0}"
                u1 = leaf_nbrs[0]
                swaps = [(k0, u1)] + pick_subset_sum_colors(k, u2, r, {k0})
                apply_swaps_lemma1(k, swaps)
                P.add(k)
                pi[k] = k
                fresh = False
            else:
                assert (not fresh) and len(non_P) == 1
                hit("CaseC3")
                if len(Z) == 2:
                    hit("CaseC3_z2_tight")
                Q = sorted(P - Z)
                cands = [v for v in Q if 2 * dhat[v] < k + 1]
                assert cands, f"C3 pigeonhole failed at k={k}!"
                u2 = min(cands, key=lambda v: dhat[v])
                k0 = pi[u2]
                leaf_nbrs = [w for w in tree_adj[k0][u2] if deg_in(k0, w) == 1]
                assert leaf_nbrs, f"C3 no leaf nbr at k={k}, u2={u2}, k0={k0}"
                u1 = leaf_nbrs[0]
                swaps = [(k0, u1)] + pick_subset_sum_colors(k, u2, r, {k0})
                apply_swaps_lemma1(k, swaps)
                P.add(k)
                pi[k] = k
                fresh = False
        else:
            raise ValueError(kind)

        if check_every_invariant:
            S_after = assert_invariants(k, P, pi, fresh)
            if k >= 6:
                assert S_after - S_before <= k, f"Lemma 5 delta S > k at k={k}: {S_after - S_before}"

    # Convert to 0-indexed edge sets
    colored_0: Dict[int, Set[Edge]] = {}
    for c in range(2, n + 1):
        es: Set[Edge] = set()
        for u, nbrs in tree_adj[c].items():
            for w in nbrs:
                if u < w:
                    es.add((u - 1, w - 1))
        colored_0[c] = es

    if verify_final_with_ic:
        targets = {k: _c0_tree_edges(k, specs_by_k[k]) for k in range(2, n + 1)}
        vres = verify_packing_by_colors(n, targets, colored_0)
        assert vres.ok, f"independent_checker REJECTED C_0 packing n={n}: {vres.errors}"

    return colored_0


def audit_c0_proof() -> Dict[str, object]:
    """Exhaustive small-n (n=2..9) + targeted subcase torture + large-n (up to n=100)
    independent audit of `theory/PROOF_C0_TRIPLE_STARS.md`.
    """
    import time

    t0 = time.perf_counter()
    hits: Dict[str, int] = {}

    # 1. Exhaustive ALL C_0 sequences for n = 2..9 (5,914 total!)
    # Check EVERY invariant at EVERY step AND verify EVERY final packing via independent_checker!
    exh_counts: Dict[int, int] = {}
    for n in range(2, 10):
        all_specs_per_k = [_all_c0_specs(k) for k in range(2, n + 1)]
        cnt = 0
        for combo in itertools.product(*all_specs_per_k):
            seq = {k: combo[k - 2] for k in range(2, n + 1)}
            run_c0_algorithm_from_scratch(
                seq, check_every_invariant=True, verify_final_with_ic=True, subcase_hits=hits
            )
            cnt += 1
        exh_counts[n] = cnt
    assert sum(exh_counts.values()) == 5914

    # 2. Targeted adversarial sequences up to n = 100 (including forcing B2b & C3_z2_tight!)
    adv_passed = 0
    adv_seqs: List[Tuple[str, Dict[int, Tuple[str, int, int]]]] = []

    # (a) Stacked balanced triple stars S(ceil((k-3)/2), 0, floor((k-3)/2)) up to n=80
    adv_seqs.append((
        "stacked_bal_TS_n80",
        {
            k: (("S", 0, 0) if k <= 3 else ("D", 1, 1) if k == 4 else ("T", (k - 2) // 2, (k - 3) // 2))
            for k in range(2, 81)
        },
    ))
    # (b) Stars up to k0, then S(p,0,p), then odd-b D(a,b) (explicitly triggers B2b & C3!)
    for k0 in (4, 5, 6, 7, 8, 12, 20):
        seq = {}
        for k in range(2, 41):
            if k <= k0:
                seq[k] = ("S", 0, 0)
            elif k == k0 + 1:
                seq[k] = ("T", (k - 2) // 2, (k - 3) // 2)
            elif k % 2 == 0:
                b = ((k - 2) // 2) | 1  # largest odd <= (k-2)/2? Wait: ensure b <= (k-2)//2
                b = (k - 2) // 2
                if b % 2 == 0:
                    b -= 1
                seq[k] = ("D", k - 2 - b, max(1, b))
            else:
                seq[k] = ("T", (k - 2) // 2, (k - 3) // 2)
        adv_seqs.append((f"stars_k0={k0}_then_TS_oddD", seq))

    # (c) All balanced double stars n=60, all S(k-4,0,1) n=60, all D(k-3,1) n=60
    adv_seqs.append((
        "all_bal_D_n60",
        {k: (("S", 0, 0) if k <= 3 else ("D", (k - 1) // 2, (k - 2) // 2)) for k in range(2, 61)},
    ))
    adv_seqs.append((
        "all_unbal_TS_r1_n60",
        {k: (("S", 0, 0) if k <= 3 else ("D", 1, 1) if k == 4 else ("T", k - 4, 1)) for k in range(2, 61)},
    ))
    adv_seqs.append((
        "all_unbal_D_b1_n60",
        {k: (("S", 0, 0) if k <= 3 else ("D", k - 3, 1)) for k in range(2, 61)},
    ))
    # (d) Alternating stars and balanced triple stars n=70 (both parities)
    for par in (0, 1):
        adv_seqs.append((
            f"alt_S_balTS_par{par}_n70",
            {
                k: (
                    ("S", 0, 0)
                    if (k <= 4 or k % 2 == par)
                    else ("T", (k - 2) // 2, (k - 3) // 2)
                )
                for k in range(2, 71)
            },
        ))

    for name, seq in adv_seqs:
        run_c0_algorithm_from_scratch(
            seq, check_every_invariant=True, verify_final_with_ic=True, subcase_hits=hits
        )
        adv_passed += 1

    # 3. Random C_0 stress tests (n=25 x 50, n=50 x 30, n=80 x 10)
    rng = random.Random(20260743)
    rand_passed = 0
    for n_r, trials in [(25, 50), (50, 30), (80, 10)]:
        for _ in range(trials):
            seq = {k: rng.choice(_all_c0_specs(k)) for k in range(2, n_r + 1)}
            run_c0_algorithm_from_scratch(
                seq, check_every_invariant=True, verify_final_with_ic=True, subcase_hits=hits
            )
            rand_passed += 1

    return {
        "exhaustive_n2_to_n9": exh_counts,
        "exhaustive_total": sum(exh_counts.values()),
        "adversarial_passed": adv_passed,
        "random_passed": rand_passed,
        "subcase_hits": dict(sorted(hits.items())),
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


def main() -> None:
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--audit-rainbow", action="store_true", help="Run Phase-2 audit of rainbow-exp #8")
    parser.add_argument("--audit-fishburn", action="store_true", help="Run Phase-2 audit of fishburn-exp #11")
    parser.add_argument("--audit-c0", action="store_true", help="Run hostile audit of PROOF_C0_TRIPLE_STARS.md")
    parser.add_argument("--all", action="store_true", help="Run all audits")
    args = parser.parse_args()

    run_p1 = args.all or (not args.audit_rainbow and not args.audit_fishburn and not args.audit_c0)
    if run_p1:
        print("Running hostile mathematical audit of theory/IDEAS.md §2.1–§2.2...")
        r21 = audit_section_2_1()
        print(f"[PASS] §2.1 General Vertex-Swap Lemma: {r21}")

        r22_r = audit_section_2_2_rainbow()
        print(f"[PASS] §2.2 Rainbow Leaf-Arc Theorem + Corrected Update Law + Bug Exposure: {r22_r}")

        r22_m = audit_section_2_2_multidegree()
        print(f"[PASS] §2.2 Multi-Degree Vertex-Swap + Exhaustive & Negative Controls: {r22_m}")

    if args.audit_rainbow or args.all:
        print("\nRunning independent adversarial audit of rainbow-exp #8...")
        rr = audit_rainbow_exp_report()
        print(f"[PASS] All-paths n=10 audit: {rr['all_paths_audit']}")
        for k, v in rr["replays"].items():
            print(f"[PASS] Replay {k}: {v}")

    if args.audit_fishburn or args.all:
        print("\nRunning independent adversarial audit of fishburn-exp #11...")
        rf = audit_fishburn_exp_report()
        for k, v in rf.items():
            print(f"[PASS] Fishburn audit {k}: {v}")

    if args.audit_c0 or args.all:
        print("\nRunning independent from-scratch audit of PROOF_C0_TRIPLE_STARS.md...")
        rc0 = audit_c0_proof()
        for k, v in rc0.items():
            print(f"[PASS] C_0 audit {k}: {v}")

    print("\nALL AUDIT CHECKS AND ADVERSARIAL COUNTEREXAMPLES VERIFIED!")


if __name__ == "__main__":
    main()
