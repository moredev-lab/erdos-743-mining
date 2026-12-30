#!/usr/bin/env python3
"""Standalone Zero-Dependency Verifier for Zero-Gap Theorem D, Corollary A', and Theorems A & B
(Erdos Problem #743 — Gyarfas's Tree Packing Conjecture for ALL <= 3-Internal Trees T_3).

This script uses Python 3 standard library ONLY (zero external dependencies) and exact
rational arithmetic (`fractions.Fraction`) to independently verify every computational,
algebraic, and algorithmic component of `submission_t3/PAPER.md`:

  1. Negative-control mutation tests (6/6 defective packings rejected with exact error reasons).
  2. Exact `fractions.Fraction` threshold & polynomial verifications:
       - Theorem A: exact m_0(alpha) = ceil((6.5 - 4*alpha)/(0.5 - alpha))
         (m_0(0.35) = 34, m_0(0.40) = 49, plus exact Lemma 7 Choice 1/2 bounds).
       - Theorem B: exact polynomial (m^2 - 324*m + 235)/80 > 0 for all m >= 324
         plus direct check at m = 323 (+2.5 > 0) and exact star-prefix compliance.
       - Zero-Gap Theorem D: exact surplus polynomial (1/80)*M^2 - (2383/80)*M - (941/20),
         confirming h^2 - 13*h + 14 > 4*M holds at M_0 = 11,024, fails at M = 11,023,
         and has 0 floor-dips across M in [11,024, 15,000] (plus exact monotonicity check).
  3. Corollary A', Theorem A, and Theorem B constructive verifications:
       - All 43 finite Corollary A' bases n = 2..44 (spine degeneracy <= 2, L(T_k) >= k - 3).
       - Verbatim Theorem A (alpha = 0.35, exact integer L_{0.35}(m) = (7*(m-1))//20 + 2,
         pure Lemma 6): K_42 -> K_120 and K_43 -> K_119 (both spine degeneracy <= 2).
       - Verbatim Theorem A (alpha = 0.40, L_{0.40}(m) = (2*(m-1))//5 + 2): K_50 -> K_66.
       - Verbatim Theorem B (alpha = 0.50, L_{1/2}(m) = (m+3)//2): K_324 -> K_332 from star prefix
         (including extreme q=0, q=floor((k-3)/2), and balanced pairs + young-vertex invariant).
  4. Zero-Gap Theorem D building-block verifications (every slack s in {0..4}):
       - Lemma 9 (Class D x D, both Case 1 and Case 2, exact birth cap <= floor(m'/2)).
       - Lemma 12 (Class Q x Q, Case Q1 and Case Q2, both r_1 <= p_2 and r_1 > p_2 subcases).
       - Lemma 13a (Class P_Q x P_Q, Case P1 and Case P2, both subcases).
       - Lemma 13b (Class P_R x P_R, Cases R1 (PP-A2), R2 (PP-B2 explicitly hitting c_0 = c_1
         Type-2 non-adjacent swap AND c_0 != c_1), and R3 (p_1 = p'_2)).
       - Lemma 14(1)-(2): systematic parity-safe -2 & final -1 reductions across all 5 classes
         + Class B Case 1 split-peel (explicitly including the adversarial m'=30, s=3 case
         T_1 = S(14,13,1), T''_2 = S(16,0,16)!) + Case 2 single-hub peels.
  5. End-to-End Simultaneous 5-Buffer Skip-Over + Universal Reservoir {1, 2} Replay:
       - 10 deterministic/adversarial & reproducible random zero-gap T_3 trials (K_42 -> K_75,
         seed 20261230) hitting ALL 5 classes {D, B, Q, P_Q, P_R} + Stars, simultaneous r = 5
         active buffers, ALL insertion ranks s = 0, 1, 2, 3, 4, Case R2 with c_0 = c_1,
         Class B Case 1 split-peel, and final reservoir {1, 2} spend — verified from scratch
         at EVERY intermediate step!

Every built decomposition is checked by a completely independent built-in verifier (exact
K_n edge partition, BFS tree connectivity, exact unrooted AHU canonical tree isomorphism,
and spine-graph bounds). With `--cross-check`, 100% (N/N, zero skips) of all verified
decompositions are additionally cross-checked against `verify/independent_checker.py`.

Usage:
  python submission_t3/verify_theorem_d.py                 # Full default referee suite (< 10s)
  python submission_t3/verify_theorem_d.py --cross-check   # Also 100% cross-check independent_checker.py
  python submission_t3/verify_theorem_d.py --seed 20261230
"""

from __future__ import annotations

import argparse
from collections import Counter, deque
from dataclasses import dataclass
from fractions import Fraction
import math
import os
import random
import sys
import time
from typing import Any, Callable, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

Edge = Tuple[int, int]  # canonical undirected edge (u, v) with u < v (0-based in state, 1-based on display)


def _edge(u: int, v: int) -> Edge:
    return (u, v) if u < v else (v, u)


# ---------------------------------------------------------------------------
# 1. Exact Specification & 5-Class Partition of All <= 3-Internal Trees (T_3)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class T3Tree:
    """Canonical specification of any tree T_k in T_3 (order k >= 2, <= 3 internal vertices).

    kind == "S": Star S_k (p = k - 1, q = 0, r = 0).
    kind == "D": Double star D(a, b) with a >= b >= 1, a + b = k - 2 (p = a, q = b, r = 0).
    kind == "T": Triple star S(p, q, r) with p >= r >= 1, q >= 0, p + q + r = k - 3 (k >= 5).
    """

    k: int
    kind: str  # "S", "D", "T"
    p: int
    q: int = 0
    r: int = 0

    def __post_init__(self) -> None:
        if self.kind == "S":
            assert self.k >= 2 and self.p == self.k - 1 and self.q == 0 and self.r == 0
        elif self.kind == "D":
            assert self.k >= 4 and self.p >= self.q >= 1 and self.r == 0 and self.p + self.q == self.k - 2
        elif self.kind == "T":
            assert self.k >= 5 and self.p >= self.r >= 1 and self.q >= 0 and self.p + self.q + self.r == self.k - 3
        else:
            raise ValueError(f"Unknown T_3 kind: {self.kind!r}")

    def label(self) -> str:
        if self.kind == "S":
            return f"S_{self.k}"
        if self.kind == "D":
            return f"D({self.p},{self.q})"
        return f"S({self.p},{self.q},{self.r})"

    def t3_class(self) -> str:
        """Exact disjoint partition of T_3 into {'S', 'D', 'B', 'Q', 'PQ', 'PR'}."""
        if self.kind == "S":
            return "S"
        if self.kind == "D":
            return "D"
        half = (self.k - 3) // 2
        if max(self.p, self.q, self.r) <= half:
            return "B"
        if self.q > half:
            return "Q"
        assert self.p > half
        return "PQ" if self.q >= self.r else "PR"

    def canonical_0based_edges(self) -> List[Edge]:
        if self.kind == "S":
            return [(0, i) for i in range(1, self.k)]
        if self.kind == "D":
            es = [(0, 1)]
            nxt = 2
            for _ in range(self.p):
                es.append((0, nxt))
                nxt += 1
            for _ in range(self.q):
                es.append((1, nxt))
                nxt += 1
            return es
        # Triple star: spine 0 - 1 - 2 (p on 0, q on 1, r on 2)
        es = [(0, 1), (1, 2)]
        nxt = 3
        for _ in range(self.p):
            es.append((0, nxt))
            nxt += 1
        for _ in range(self.q):
            es.append((1, nxt))
            nxt += 1
        for _ in range(self.r):
            es.append((2, nxt))
            nxt += 1
        return es


def all_t3_trees(k: int) -> List[T3Tree]:
    out = [T3Tree(k, "S", k - 1)]
    if k >= 4:
        for b in range(1, (k - 2) // 2 + 1):
            out.append(T3Tree(k, "D", (k - 2) - b, b))
    if k >= 5:
        for q in range(0, k - 4):
            rem = (k - 3) - q
            for r in range(1, rem // 2 + 1):
                out.append(T3Tree(k, "T", rem - r, q, r))
    return out


def stacked_cor_a_prime_tree(k: int) -> T3Tree:
    """Corollary A' sequence: S(floor((k-1)/3), floor((k-2)/3), floor((k-3)/3)) for k >= 6;
    K_2, S_3, P_4 = D(1,1), P_5 = S(1,0,1) for k <= 5.
    """
    if k <= 3:
        return T3Tree(k, "S", k - 1)
    if k == 4:
        return T3Tree(4, "D", 1, 1)
    if k == 5:
        return T3Tree(5, "T", 1, 0, 1)
    return T3Tree(k, "T", (k - 1) // 3, (k - 2) // 3, (k - 3) // 3)


# ---------------------------------------------------------------------------
# 2. Completely Independent From-Scratch Verifier + Spine Degeneracy Oracle
# ---------------------------------------------------------------------------


def _canonical_ahu_code(num_vertices: int, edges: Sequence[Edge]) -> str:
    """Exact unrooted AHU canonical tree code (canonicalizes over 1 or 2 tree centers)."""
    if num_vertices == 1:
        return "()"
    adj: List[List[int]] = [[] for _ in range(num_vertices)]
    deg = [0] * num_vertices
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
        deg[u] += 1
        deg[v] += 1

    # Peel leaves layer-by-layer to find the 1 or 2 centers
    rem = num_vertices
    q: deque[int] = deque(i for i in range(num_vertices) if deg[i] <= 1)
    alive = [True] * num_vertices
    while rem > 2:
        layer = len(q)
        rem -= layer
        for _ in range(layer):
            u = q.popleft()
            alive[u] = False
            for w in adj[u]:
                if alive[w]:
                    deg[w] -= 1
                    if deg[w] == 1:
                        q.append(w)
    centers = [i for i in range(num_vertices) if alive[i]]

    def rooted_code(root: int) -> str:
        par = [-1] * num_vertices
        order: List[int] = []
        stack = [root]
        vis = [False] * num_vertices
        vis[root] = True
        while stack:
            u = stack.pop()
            order.append(u)
            for w in adj[u]:
                if not vis[w]:
                    vis[w] = True
                    par[w] = u
                    stack.append(w)
        codes = [""] * num_vertices
        for u in reversed(order):
            codes[u] = "(" + "".join(sorted(codes[w] for w in adj[u] if w != par[u])) + ")"
        return codes[root]

    return min(rooted_code(c) for c in centers)


def verify_decomposition_from_scratch(
    n: int,
    trees_by_k: Mapping[int, T3Tree],
    edges_by_k: Mapping[int, Iterable[Edge]],
) -> Tuple[bool, List[str]]:
    """Independent verifier of K_n = T_2 (+) ... (+) T_n (0-based vertex labels 0..n-1).

    Checks:
      1. Exact key set {2..n} in both mappings.
      2. Every edge is a valid simple edge (u, v) with 0 <= u != v < n, zero collisions,
         zero duplicates, and exact coverage of all n*(n-1)/2 edges of K_n.
      3. Each color k has k - 1 edges on k active vertices, is connected & acyclic (BFS),
         and matches the exact unrooted AHU canonical encoding of T_k.
    """
    errors: List[str] = []
    expected_keys = set(range(2, n + 1))
    if set(trees_by_k.keys()) != expected_keys:
        return False, [f"trees_by_k keys mismatch: expected 2..{n}"]
    if set(edges_by_k.keys()) != expected_keys:
        return False, [f"edges_by_k keys mismatch: expected 2..{n}"]

    owner: Dict[Edge, int] = {}
    for k in range(2, n + 1):
        tk = trees_by_k[k]
        raw_edges = list(edges_by_k[k])
        color_edges: Set[Edge] = set()
        verts: Set[int] = set()
        for raw in raw_edges:
            if not isinstance(raw, (tuple, list)) or len(raw) != 2:
                errors.append(f"[T_{k}] malformed edge {raw!r}")
                continue
            u, v = raw
            if not (isinstance(u, int) and not isinstance(u, bool) and isinstance(v, int) and not isinstance(v, bool)):
                errors.append(f"[T_{k}] non-int endpoint {raw!r}")
                continue
            if not (0 <= u < n and 0 <= v < n) or u == v:
                errors.append(f"[T_{k}] invalid/loop edge ({u},{v})")
                continue
            e = _edge(u, v)
            if e in color_edges:
                errors.append(f"[T_{k}] duplicate edge {e} inside color {k}")
                continue
            if e in owner:
                errors.append(f"[T_{k}] edge collision on {e} (already owned by T_{owner[e]})")
                continue
            color_edges.add(e)
            owner[e] = k
            verts.add(u)
            verts.add(v)

        if len(color_edges) != k - 1:
            errors.append(f"[T_{k}] expected {k - 1} edges, got {len(color_edges)}")
            continue
        if len(verts) != k:
            errors.append(f"[T_{k}] expected {k} active vertices, got {len(verts)}")
            continue

        v_sorted = sorted(verts)
        v_idx = {v: i for i, v in enumerate(v_sorted)}
        local_edges = [_edge(v_idx[u], v_idx[v]) for u, v in color_edges]
        adj: List[List[int]] = [[] for _ in range(k)]
        for a, b in local_edges:
            adj[a].append(b)
            adj[b].append(a)
        vis = [False] * k
        q: deque[int] = deque([0])
        vis[0] = True
        reached = 0
        while q:
            u = q.popleft()
            reached += 1
            for w in adj[u]:
                if not vis[w]:
                    vis[w] = True
                    q.append(w)
        if reached != k:
            errors.append(f"[T_{k}] subgraph is disconnected (reached {reached}/{k}, hence has cycle/components)")
            continue

        actual_ahu = _canonical_ahu_code(k, local_edges)
        target_ahu = _canonical_ahu_code(k, tk.canonical_0based_edges())
        if actual_ahu != target_ahu:
            errors.append(f"[T_{k}] wrong tree isomorphism class: target={tk.label()} ({target_ahu}) != actual ({actual_ahu})")

    expected_total = n * (n - 1) // 2
    if len(owner) != expected_total:
        errors.append(f"Incomplete K_{n} coverage: {len(owner)}/{expected_total} edges covered")

    return len(errors) == 0, errors


def compute_spine_degeneracy(n: int, edges_by_k: Mapping[int, Iterable[Edge]]) -> Tuple[int, int]:
    """Return `(degeneracy, num_spine_edges)` of the spine graph G_sp(n)."""
    spine_edges: Set[Edge] = set()
    for es in edges_by_k.values():
        es_list = list(es)
        deg: Dict[int, int] = {}
        for u, v in es_list:
            deg[u] = deg.get(u, 0) + 1
            deg[v] = deg.get(v, 0) + 1
        for u, v in es_list:
            if deg[u] >= 2 and deg[v] >= 2:
                spine_edges.add(_edge(u, v))
    sadj: List[Set[int]] = [set() for _ in range(n)]
    for u, v in spine_edges:
        sadj[u].add(v)
        sadj[v].add(u)
    alive = set(range(n))
    max_min_d = 0
    while alive:
        u = min(alive, key=lambda x: len(sadj[x]))
        d = len(sadj[u])
        if d > max_min_d:
            max_min_d = d
        alive.remove(u)
        for nb in sadj[u]:
            sadj[nb].remove(u)
    return max_min_d, len(spine_edges)


_GOLDEN_IC: Any = None


def _get_golden_ic() -> Any:
    global _GOLDEN_IC
    if _GOLDEN_IC is None:
        repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        if repo_root not in sys.path:
            sys.path.insert(0, repo_root)
        from verify import independent_checker as ic  # type: ignore

        _GOLDEN_IC = ic
    return _GOLDEN_IC


def check_packing_both(
    n: int,
    trees_by_k: Mapping[int, T3Tree],
    edges_by_k: Mapping[int, Iterable[Edge]],
    *,
    cross_check: bool,
    stats: Dict[str, int],
    ctx: str = "",
) -> None:
    """Verify decomposition from scratch AND (if `--cross-check`) against `verify/independent_checker.py`."""
    ok, errs = verify_decomposition_from_scratch(n, trees_by_k, edges_by_k)
    assert ok, f"Standalone verifier rejected [{ctx}] n={n}: {errs}"
    stats["verified"] += 1
    if cross_check:
        ic = _get_golden_ic()
        _, kn_edges = ic.complete_graph(n)
        targets = {k: (k, trees_by_k[k].canonical_0based_edges()) for k in range(2, n + 1)}
        colored = {k: sorted(edges_by_k[k]) for k in range(2, n + 1)}
        res = ic.verify_edge_coloring_packing(n, kn_edges, targets, colored, exact_decomposition=True)
        assert res.ok, f"Golden verifier rejected [{ctx}] n={n}: {res.errors}"
        stats["cross_checked"] += 1


# ---------------------------------------------------------------------------
# 3. Packing State & Exact O(m) Constructive Lemma 6 (Two-Matching Rainbow Selector)
# ---------------------------------------------------------------------------


class PackingState:
    """Exact decomposition K_m = T_2 (+) ... (+) T_m on vertices 0..m-1 with exact leaf-arcs L_m."""

    def __init__(self, m: int, trees: Mapping[int, T3Tree], color_edges: Mapping[int, Iterable[Edge]]) -> None:
        self.m = m
        self.trees: Dict[int, T3Tree] = dict(trees)
        self.color_edges: Dict[int, Set[Edge]] = {k: set(es) for k, es in color_edges.items()}
        self.adj: Dict[int, Dict[int, Set[int]]] = {}
        self.leaf_out: List[List[Tuple[int, int]]] = [[] for _ in range(m)]
        self._rebuild()

    @classmethod
    def star_prefix(cls, m: int) -> "PackingState":
        """Canonical star decomposition K_m = S_2 (+) ... (+) S_m (center of S_k at k-1)."""
        trees = {k: T3Tree(k, "S", k - 1) for k in range(2, m + 1)}
        edges = {k: {(j, k - 1) for j in range(k - 1)} for k in range(2, m + 1)}
        return cls(m, trees, edges)

    def copy(self) -> "PackingState":
        return PackingState(self.m, self.trees, self.color_edges)

    def _rebuild(self) -> None:
        self.adj = {}
        self.leaf_out = [[] for _ in range(self.m)]
        for k, es in self.color_edges.items():
            hadj: Dict[int, Set[int]] = {}
            for u, v in es:
                hadj.setdefault(u, set()).add(v)
                hadj.setdefault(v, set()).add(u)
            self.adj[k] = hadj
            for u, nbrs in hadj.items():
                if len(nbrs) == 1:
                    self.leaf_out[u].append((next(iter(nbrs)), k))

    def ell(self) -> List[int]:
        return [len(self.leaf_out[v]) for v in range(self.m)]

    def apply_1step(self, new_key: int, tk: T3Tree, swaps: Sequence[Tuple[int, int]], new_edges: Iterable[Edge]) -> None:
        a = self.m
        for c, v in swaps:
            self.color_edges[c] = {
                _edge(a if x == v else x, a if y == v else y) for x, y in self.color_edges[c]
            }
        self.trees[new_key] = tk
        self.color_edges[new_key] = set(new_edges)
        self.m += 1
        self._rebuild()

    def apply_2step(
        self,
        key1: int,
        t1: T3Tree,
        key2: int,
        t2: T3Tree,
        a_swaps: Sequence[Tuple[int, int]],
        b_swaps: Sequence[Tuple[int, int]],
        edges_t1: Iterable[Edge],
        edges_t2: Iterable[Edge],
    ) -> None:
        """Apply Lemma 1' 2-Vertex Multi-Degree Split-Swap (supporting Type 1a, 1b, and Type 2-nonadj)."""
        a, b = self.m, self.m + 1
        by_c: Dict[int, Dict[str, int]] = {}
        for c, v in a_swaps:
            assert "a" not in by_c.get(c, {}), f"Duplicate a-swap in color {c}"
            by_c.setdefault(c, {})["a"] = v
        for c, v in b_swaps:
            assert "b" not in by_c.get(c, {}), f"Duplicate b-swap in color {c}"
            assert by_c.get(c, {}).get("a") != v, f"Same vertex {v} swapped to both a and b in color {c}"
            by_c.setdefault(c, {})["b"] = v
        for c, mp in by_c.items():
            va = mp.get("a", -1)
            vb = mp.get("b", -1)
            if va != -1 and vb != -1:
                assert vb not in self.adj[c][va], f"Illegal adjacent pair ({va},{vb}) in color {c}"
            self.color_edges[c] = {
                _edge(a if x == va else (b if x == vb else x), a if y == va else (b if y == vb else y))
                for x, y in self.color_edges[c]
            }
        self.trees[key1] = t1
        self.trees[key2] = t2
        self.color_edges[key1] = set(edges_t1)
        self.color_edges[key2] = set(edges_t2)
        self.m += 2
        self._rebuild()


def lemma6_two_matching(
    M1: Sequence[Tuple[int, int]],
    d1: int,
    M2: Sequence[Tuple[int, int]],
    d2: int,
    *,
    require_pure_hypothesis: bool = True,
) -> Optional[Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]]:
    """Constructive O(m) proof of Lemma 6 (Exact Two-Matching Rainbow Lemma, zero backtracking).

    Given two matchings M1, M2 of pairs (head w, color c) with pairwise distinct heads and
    colors within each matching, selects A1 subset M1 (|A1| = d1) and A2 subset M2 (|A2| = d2)
    such that A1 U A2 is a matching (pairwise distinct heads AND colors).
    """
    if d1 < 0 or d2 < 0 or len(M1) < d1 or len(M2) < d2:
        return None
    if d1 == 0:
        return [], list(M2[:d2])
    if d2 == 0:
        return list(M1[:d1]), []
    if require_pure_hypothesis and d1 + d2 > min(len(M1), len(M2)) - 1:
        return None

    # Build bipartite multigraph M1 U M2 on nodes ("w", head) and ("c", color)
    adj: Dict[Tuple[str, int], List[Tuple[Tuple[str, int], int, int]]] = {}
    all_edges: List[Tuple[int, Tuple[int, int]]] = []  # (side 1/2, (w, c))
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
    # Decompose into alternating paths & even cycles (Delta <= 2)
    comps: List[Tuple[int, List[int], List[int], bool, List[int]]] = []
    # (group 1/2/3, m1_eids, m2_eids, is_cycle, ordered_eids)
    for node in list(adj.keys()):
        if node in vis_v:
            continue
        # BFS to find all vertices of this component
        q = deque([node])
        vis_v.add(node)
        c_nodes: List[Tuple[str, int]] = []
        while q:
            u = q.popleft()
            c_nodes.append(u)
            for v, _, _ in adj[u]:
                if v not in vis_v:
                    vis_v.add(v)
                    q.append(v)
        # Check if path (has degree-1 endpoint) or cycle (all degree 2)
        ends = [u for u in c_nodes if len(adj[u]) == 1]
        is_cycle = (len(ends) == 0)
        start = ends[0] if ends else c_nodes[0]
        ordered: List[int] = []
        cur = start
        while True:
            nxt_step = None
            for v, _, eid in adj[cur]:
                if eid not in vis_e:
                    nxt_step = (v, eid)
                    break
            if nxt_step is None:
                break
            v, eid = nxt_step
            vis_e.add(eid)
            ordered.append(eid)
            cur = v
        e1 = [eid for eid in ordered if all_edges[eid][0] == 1]
        e2 = [eid for eid in ordered if all_edges[eid][0] == 2]
        if len(e2) > len(e1):
            grp = 1
        elif len(e2) == len(e1):
            grp = 2
        else:
            grp = 3
        comps.append((grp, e1, e2, is_cycle, ordered))

    # Order Group 1 (|M2| = |M1| + 1), then Group 2 (|M2| = |M1|), then Group 3 (|M1| = |M2| + 1)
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
            # Split this component: take `y = rem2` consecutive M2-edges along the path/cycle
            # and all non-adjacent M1-edges!
            y = rem2
            if not is_cycle:
                # Start from an end that begins with M2 if possible (Group 1/2), else either end
                if all_edges[ordered[0]][0] == 1 and all_edges[ordered[-1]][0] == 2:
                    ordered = list(reversed(ordered))
                # First M2-edge at index 0 (or 1), take first y M2-edges -> last taken at pos idx_last
                taken2 = 0
                idx_last = -1
                for idx, eid in enumerate(ordered):
                    if all_edges[eid][0] == 2:
                        A2_ids.append(eid)
                        taken2 += 1
                        idx_last = idx
                        if taken2 == y:
                            break
                # Skip the single M1-edge adjacent to ordered[idx_last] (at idx_last + 1), take all remaining M1-edges
                for idx in range(idx_last + 2, len(ordered)):
                    if all_edges[ordered[idx]][0] == 1:
                        A1_ids.append(ordered[idx])
            else:
                # Even cycle: rotate so index 0 is an M2-edge (length 2L), take indices 0, 2, ..., 2(y-1)
                if all_edges[ordered[0]][0] == 1:
                    ordered = ordered[1:] + ordered[:1]
                for i in range(y):
                    A2_ids.append(ordered[2 * i])
                # Non-adjacent M1-edges are at odd indices 2*y + 1, 2*y + 3, ..., len(ordered) - 3
                for idx in range(2 * y + 1, len(ordered) - 1, 2):
                    A1_ids.append(ordered[idx])
            rem2 = 0

    if rem2 != 0 or len(A1_ids) < d1:
        return None
    A1 = [all_edges[eid][1] for eid in A1_ids[:d1]]
    A2 = [all_edges[eid][1] for eid in A2_ids]
    # Sanity check: A1 U A2 is a matching
    all_w = [w for w, _ in A1] + [w for w, _ in A2]
    all_c = [c for _, c in A1] + [c for _, c in A2]
    assert len(set(all_w)) == d1 + d2 and len(set(all_c)) == d1 + d2
    return A1, A2


# ---------------------------------------------------------------------------
# 4. Constructive Pair Lemmas: Lemma 7 (Class B), Lemma 9 (Class D),
#    Lemma 12 (Class Q), Lemma 13a (Class P_Q), Lemma 13b (Class P_R)
# ---------------------------------------------------------------------------


def _filtered_arcs(
    state: PackingState,
    v: int,
    forbid_verts: Set[int],
    forbid_colors: Set[int],
) -> List[Tuple[int, int]]:
    return [(w, c) for (w, c) in state.leaf_out[v] if w not in forbid_verts and c not in forbid_colors]


def execute_lemma7_pair(
    state: PackingState,
    t1: T3Tree,  # order m' + 1
    t2: T3Tree,  # order m' + 2 (may be pre-peeled T'_2 with relaxed balance!)
    u2: int,
    vc: int,
    mode: str,  # "CASE1_C1", "CASE1_C2", "CASE2_C1", "CASE2_C2", "CASE2_SW_C1", "CASE2_SW_C2"
    c0_arc: Optional[int],
    *,
    omit_verts: Set[int] = frozenset(),
    forbid_colors: Set[int] = frozenset(),
    require_pure_lemma6: bool = True,
) -> Optional[Tuple[List[Tuple[int, int]], List[Tuple[int, int]], Set[Edge], Set[Edge], Dict[str, Any]]]:
    """Exact Lemma 7 (Mode ADJ + Mode NS) on V_eff = V_m \\ omit_verts (size m'), zero backtracking.

    Supports both standard Theorem A/B (`omit_verts = empty`) and Theorem D Lemma 14(2)
    with relaxed balance (including swapping p''_2 <-> r_2 onto b <-> u_2 in Case 2 via CASE2_SW_*).
    """
    m_tot = state.m
    a, b = m_tot, m_tot + 1
    V_eff = [v for v in range(m_tot) if v not in omit_verts]
    mp = len(V_eff)
    assert t1.k == mp + 1 and t2.k == mp + 2 and u2 != vc and u2 not in omit_verts and vc not in omit_verts

    p1, q1, r1 = t1.p, t1.q, t1.r
    p2, q2, r2 = t2.p, t2.q, t2.r

    extra_b_swaps: List[Tuple[int, int]] = []
    forbid_c = set(forbid_colors)
    t2_hub_map: Dict[str, int] = {}

    if mode in ("CASE1_C1", "CASE1_C2"):
        base_e1 = {_edge(a, b), _edge(a, u2)}
        base_e2 = {_edge(a, vc), _edge(b, vc), _edge(b, u2)}
        x1a, x1b, d1 = q1, p1, r1
        if mode == "CASE1_C1":
            x2a, x2b, d2 = p2, r2 - 1, q2
            t2_hub_map = {"p": a, "q": vc, "r": b}
        else:
            x2a, x2b, d2 = r2, p2 - 1, q2
            t2_hub_map = {"p": b, "q": vc, "r": a}
        if x2b < 0 or d1 < 0 or d2 < 0:
            return None
        hub_d1, hub_d2 = u2, vc
    else:
        if c0_arc is None or c0_arc in forbid_c:
            return None
        extra_b_swaps = [(c0_arc, vc)]
        forbid_c.add(c0_arc)
        base_e2 = {_edge(a, b), _edge(a, u2), _edge(vc, u2)}
        base_e1 = {_edge(a, vc), _edge(b, vc)}
        if mode in ("CASE2_SW_C1", "CASE2_SW_C2"):
            # Swapped outer hubs on T'_2: r2 on b, p2 on u2 (used in Lemma 14(2) if p''_2 + r1 > m' - 2)
            x2a, x2b, d2 = q2, r2, p2 - 1
            t2_hub_map = {"p": u2, "q": a, "r": b}
        else:
            x2a, x2b, d2 = q2, p2, r2 - 1
            t2_hub_map = {"p": b, "q": a, "r": u2}
        if mode in ("CASE2_C1", "CASE2_SW_C1"):
            x1a, x1b, d1 = p1, r1, q1
        else:
            x1a, x1b, d1 = r1, p1, q1
        if d2 < 0 or d1 < 0:
            return None
        hub_d1, hub_d2 = vc, u2

    assert x1a + x1b + d1 == mp - 2 and x2a + x2b + d2 == mp - 2
    s_a = (mp - 2) - x1a - x2a
    s_b = (mp - 2) - x1b - x2b
    if s_a < 0 or s_b < 0:
        return None
    assert s_a + s_b == d1 + d2

    forbid_v = set(omit_verts) | {u2, vc}
    M1 = _filtered_arcs(state, hub_d1, forbid_v, forbid_c)
    M2 = _filtered_arcs(state, hub_d2, forbid_v, forbid_c)

    if d1 <= s_a:
        d1a, d1b = d1, 0
        d2a, d2b = s_a - d1, s_b
        sol_a = lemma6_two_matching(M1, d1a, M2, d2a, require_pure_hypothesis=require_pure_lemma6)
        if sol_a is None:
            return None
        C1a_arcs, C2a_arcs = sol_a
        used_c2a = {c for _, c in C2a_arcs}
        used_h2a = {w for w, _ in C2a_arcs}
        rem_M2 = [(w, c) for (w, c) in M2 if c not in used_c2a and w not in used_h2a]
        if len(rem_M2) < d2b:
            return None
        C2b_arcs = rem_M2[:d2b]
        C1b_arcs: List[Tuple[int, int]] = []
    else:
        d2a, d2b = 0, d2
        d1a, d1b = s_a, s_b - d2
        sol_b = lemma6_two_matching(M1, d1b, M2, d2b, require_pure_hypothesis=require_pure_lemma6)
        if sol_b is None:
            return None
        C1b_arcs, C2b_arcs = sol_b
        used_c1b = {c for _, c in C1b_arcs}
        used_h1b = {w for w, _ in C1b_arcs}
        rem_M1 = [(w, c) for (w, c) in M1 if c not in used_c1b and w not in used_h1b]
        if len(rem_M1) < d1a:
            return None
        C1a_arcs = rem_M1[:d1a]
        C2a_arcs = []

    h1a, h1b = {w for w, _ in C1a_arcs}, {w for w, _ in C1b_arcs}
    h2a, h2b = {w for w, _ in C2a_arcs}, {w for w, _ in C2b_arcs}
    Ca, Cb = h1a | h2a, h1b | h2b
    U_list = [w for w in V_eff if w != u2 and w != vc]

    L1a: List[int] = []
    L1b: List[int] = []
    L2a: List[int] = []
    L2b: List[int] = []
    W0: List[int] = []
    for w in U_list:
        in_a, in_b = (w in Ca), (w in Cb)
        if in_a and in_b:
            pass
        elif in_a:
            (L2b if w in h1a else L1b).append(w)
        elif in_b:
            (L2a if w in h1b else L1a).append(w)
        else:
            W0.append(w)

    need_wab = x1a - len(L1a)
    need_wba = x1b - len(L1b)
    if need_wab < 0 or need_wba < 0 or need_wab + need_wba != len(W0):
        return None
    if need_wab != x2b - len(L2b) or need_wba != x2a - len(L2a):
        return None
    for w in W0[:need_wab]:
        L1a.append(w)
        L2b.append(w)
    for w in W0[need_wab:]:
        L1b.append(w)
        L2a.append(w)

    a_swaps = [(c, hub_d1) for _, c in C1a_arcs] + [(c, hub_d2) for _, c in C2a_arcs]
    b_swaps = list(extra_b_swaps) + [(c, hub_d1) for _, c in C1b_arcs] + [(c, hub_d2) for _, c in C2b_arcs]
    e_t1 = (
        set(base_e1)
        | {_edge(a, w) for w in L1a}
        | {_edge(b, w) for w in L1b}
        | {_edge(hub_d1, w) for w in h1a | h1b}
    )
    e_t2 = (
        set(base_e2)
        | {_edge(a, w) for w in L2a}
        | {_edge(b, w) for w in L2b}
        | {_edge(hub_d2, w) for w in h2a | h2b}
    )
    return a_swaps, b_swaps, e_t1, e_t2, {"mode": mode, "s_a": s_a, "s_b": s_b, "t2_hubs": t2_hub_map}


def execute_lemma9_double_star_pair(
    state: PackingState,
    d1: T3Tree,  # D(a1, b1), order m' + 1
    d2: T3Tree,  # D(a'2, b2), order m' + 2 (may have a'2 < b2 after s-peeling from a''_2!)
    u2: int,
    *,
    a2_eff: Optional[int] = None,
    b2_eff: Optional[int] = None,
    omit_verts: Set[int] = frozenset(),
    forbid_colors: Set[int] = frozenset(),
) -> Optional[Tuple[List[Tuple[int, int]], List[Tuple[int, int]], Set[Edge], Set[Edge], Dict[str, Any]]]:
    """Exact Lemma 9 (Universal Double-Star Pair Lemma, single hub u2, zero Two-Matching).

    Supports both standard D(a_2, b_2) and s-peeled D(a''_2 - s, b_2) where hub `a'_2` ALWAYS
    lands on vertex `b`! (Note: if a''_2 - s < b_2, we still treat a'_2 = a2_eff as the hub
    landing on `b` so s peeled leaves attach cleanly to `b` to restore a''_2.)
    """
    m_tot = state.m
    a, b = m_tot, m_tot + 1
    V_eff = [v for v in range(m_tot) if v not in omit_verts]
    mp = len(V_eff)
    assert d1.kind == "D" and d1.k == mp + 1 and u2 not in omit_verts

    a1, b1 = d1.p, d1.q
    a2 = d2.p if a2_eff is None else a2_eff
    b2 = d2.q if b2_eff is None else b2_eff
    assert a1 + b1 == mp - 1 and a2 + b2 == mp

    M = _filtered_arcs(state, u2, set(omit_verts) | {u2}, set(forbid_colors))
    U_list = [w for w in V_eff if w != u2]

    if a1 >= a2:
        # Case 1: b2 - 1 swaps at u2; D_1 omits u2 (spine a-b, a: a1, b: b1); D_2 spine b-u2 (b: a2, u2: b2 incl a)
        need = b2 - 1
        if len(M) < need or need < 0 or b1 < 0 or (a1 - a2) < 0:
            return None
        A_arcs = M[:b1]
        B_arcs = M[b1 : b1 + (a1 - a2)]
        Ca = {w for w, _ in A_arcs}
        Cb = {w for w, _ in B_arcs}
        U_rem = [w for w in U_list if w not in Ca and w not in Cb]
        assert len(U_rem) == a2
        a_swaps = [(c, u2) for _, c in A_arcs]
        b_swaps = [(c, u2) for _, c in B_arcs]
        e1 = {_edge(a, b)} | {_edge(a, w) for w in list(Cb) + U_rem} | {_edge(b, w) for w in Ca}
        e2 = {_edge(b, u2), _edge(a, u2)} | {_edge(b, w) for w in U_rem} | {_edge(u2, w) for w in Ca | Cb}
        return a_swaps, b_swaps, e1, e2, {"case": "D_C1", "t2_hubs": {"a": b, "b": u2}, "s_a": len(A_arcs), "s_b": len(B_arcs)}
    else:
        # Case 2 (a2 > a1 => b1 >= b2): b1 swaps at u2; D_1 omits b (spine a-u2); D_2 spine a-b (a: b2, b: a2 incl u2)
        if len(M) < b1 or b1 < b2:
            return None
        A_arcs = M[: b1 - b2]
        B_arcs = M[b1 - b2 : b1]
        Ca = {w for w, _ in A_arcs}
        Cb = {w for w, _ in B_arcs}
        U_rem = [w for w in U_list if w not in Ca and w not in Cb]
        assert len(U_rem) == a1
        a_swaps = [(c, u2) for _, c in A_arcs]
        b_swaps = [(c, u2) for _, c in B_arcs]
        e1 = {_edge(a, u2)} | {_edge(a, w) for w in U_rem} | {_edge(u2, w) for w in Ca | Cb}
        e2 = {_edge(a, b), _edge(b, u2)} | {_edge(a, w) for w in Cb} | {_edge(b, w) for w in list(Ca) + U_rem}
        return a_swaps, b_swaps, e1, e2, {"case": "D_C2", "t2_hubs": {"a": b, "b": a}, "s_a": len(A_arcs), "s_b": len(B_arcs)}


def execute_lemma12_q_pair(
    state: PackingState,
    t1: T3Tree,  # order m' + 1, in Q
    t2_p: int,
    t2_q: int,  # q'_2 = q''_2 - s
    t2_r: int,
    v1: int,
    v2: int,
    *,
    omit_verts: Set[int] = frozenset(),
    forbid_colors: Set[int] = frozenset(),
    require_pure_lemma6: bool = True,
) -> Optional[Tuple[List[Tuple[int, int]], List[Tuple[int, int]], Set[Edge], Set[Edge], Dict[str, Any]]]:
    """Exact Lemma 12 (Universal q-Heavy Pair, Cases Q1 & Q2, hub q'_2 ALWAYS on b)."""
    m_tot = state.m
    a, b = m_tot, m_tot + 1
    V_eff = [v for v in range(m_tot) if v not in omit_verts]
    mp = len(V_eff)
    p1, q1, r1 = t1.p, t1.q, t1.r
    p2, q2, r2 = t2_p, t2_q, t2_r
    assert p1 + q1 + r1 == mp - 2 and p2 + q2 + r2 == mp - 1 and v1 != v2

    forbid_v = set(omit_verts) | {v1, v2}
    forbid_c = set(forbid_colors)
    M1 = _filtered_arcs(state, v1, forbid_v, forbid_c)
    M2 = _filtered_arcs(state, v2, forbid_v, forbid_c)
    U_list = [w for w in V_eff if w != v1 and w != v2]

    if q1 + p2 <= mp - 3:
        # Case Q1
        s_a = (mp - 2) - q1 - p2
        s_b = p2 + r2
        if r1 <= p2:
            sol = lemma6_two_matching(M1, p2 - r1, M2, r1 + r2, require_pure_hypothesis=require_pure_lemma6)
            if sol is None:
                return None
            B1, B2_all = sol
            B2, B2p = B2_all[:r1], B2_all[r1:]
            used_c, used_h, fb_h = {c for _, c in B1}, {w for w, _ in B1}, {w for w, _ in B2}
            rem_M1 = [(w, c) for (w, c) in M1 if c not in used_c and w not in used_h and w not in fb_h]
            if len(rem_M1) < s_a:
                return None
            A1, A2 = rem_M1[:s_a], []
        else:
            sol = lemma6_two_matching(M1, p1, M2, r1, require_pure_hypothesis=require_pure_lemma6)
            if sol is None:
                return None
            A1, F21 = sol
            B2, A2 = F21[:p2], F21[p2:]
            B1 = []
            used_c, used_h = {c for _, c in F21}, {w for w, _ in F21}
            rem_M2 = [(w, c) for (w, c) in M2 if c not in used_c and w not in used_h]
            if len(rem_M2) < r2:
                return None
            B2p = rem_M2[:r2]

        a_swaps = [(c, v1) for _, c in A1] + [(c, v2) for _, c in A2]
        b_swaps = [(c, v1) for _, c in B1] + [(c, v2) for _, c in B2] + [(c, v2) for _, c in B2p]
        hA1, hA2 = {w for w, _ in A1}, {w for w, _ in A2}
        hB1, hB2, hB2p = {w for w, _ in B1}, {w for w, _ in B2}, {w for w, _ in B2p}
        L1a = [w for w in U_list if w not in (hA1 | hA2 | hB1 | hB2)]
        L2a = list(hB1 | hB2)
        L2b = [w for w in U_list if w not in (hB1 | hB2 | hB2p)]
        e1 = (
            {_edge(a, v1), _edge(a, v2)}
            | {_edge(v1, w) for w in hA1 | hB1}
            | {_edge(v2, w) for w in hA2 | hB2}
            | {_edge(a, w) for w in L1a}
        )
        e2 = (
            {_edge(a, b), _edge(b, v2), _edge(b, v1)}
            | {_edge(v2, w) for w in hB2p}
            | {_edge(a, w) for w in L2a}
            | {_edge(b, w) for w in L2b}
        )
        return a_swaps, b_swaps, e1, e2, {"case": "Q1", "t2_hubs": {"p": a, "q": b, "r": v2}, "s_a": s_a, "s_b": s_b}

    elif p1 + q2 <= mp - 3:
        # Case Q2
        s_a = p1 + r1
        s_b = (mp - 2) - p1 - q2
        if r2 <= p1:
            sol = lemma6_two_matching(M1, p1 - r2, M2, r1 + r2, require_pure_hypothesis=require_pure_lemma6)
            if sol is None:
                return None
            A1, A2_all = sol
            A2, A2p = A2_all[:r2], A2_all[r2:]
            used_c, used_h, fb_h = {c for _, c in A1}, {w for w, _ in A1}, {w for w, _ in A2}
            rem_M1 = [(w, c) for (w, c) in M1 if c not in used_c and w not in used_h and w not in fb_h]
            if len(rem_M1) < s_b:
                return None
            B1, B2 = rem_M1[:s_b], []
        else:
            sol = lemma6_two_matching(M1, p2 - 1, M2, r2, require_pure_hypothesis=require_pure_lemma6)
            if sol is None:
                return None
            B1, F22 = sol
            A2, B2 = F22[:p1], F22[p1:]
            A1 = []
            used_c, used_h = {c for _, c in F22}, {w for w, _ in F22}
            rem_M2 = [(w, c) for (w, c) in M2 if c not in used_c and w not in used_h]
            if len(rem_M2) < r1:
                return None
            A2p = rem_M2[:r1]

        a_swaps = [(c, v1) for _, c in A1] + [(c, v2) for _, c in A2] + [(c, v2) for _, c in A2p]
        b_swaps = [(c, v1) for _, c in B1] + [(c, v2) for _, c in B2]
        hA1, hA2, hA2p = {w for w, _ in A1}, {w for w, _ in A2}, {w for w, _ in A2p}
        hB1, hB2 = {w for w, _ in B1}, {w for w, _ in B2}
        L2b = [w for w in U_list if w not in (hA1 | hA2 | hB1 | hB2)]
        L1b = list(hA1 | hA2)
        L1a = [w for w in U_list if w not in (hA1 | hA2 | hA2p)]
        e1 = (
            {_edge(a, b), _edge(a, v2)}
            | {_edge(v2, w) for w in hA2p}
            | {_edge(a, w) for w in L1a}
            | {_edge(b, w) for w in L1b}
        )
        e2 = (
            {_edge(b, v1), _edge(b, v2), _edge(a, v1)}
            | {_edge(v1, w) for w in hA1 | hB1}
            | {_edge(v2, w) for w in hA2 | hB2}
            | {_edge(b, w) for w in L2b}
        )
        return a_swaps, b_swaps, e1, e2, {"case": "Q2", "t2_hubs": {"p": v1, "q": b, "r": v2}, "s_a": s_a, "s_b": s_b}
    return None


def execute_lemma13a_pq_pair(
    state: PackingState,
    t1: T3Tree,  # order m' + 1, in P_Q
    t2_p: int,  # p'_2 = p''_2 - s
    t2_q: int,
    t2_r: int,
    v1: int,
    v2: int,
    c0: int,  # color of leaf-arc v1 -> v2
    *,
    omit_verts: Set[int] = frozenset(),
    forbid_colors: Set[int] = frozenset(),
    require_pure_lemma6: bool = True,
) -> Optional[Tuple[List[Tuple[int, int]], List[Tuple[int, int]], Set[Edge], Set[Edge], Dict[str, Any]]]:
    """Exact Lemma 13a (Class P_Q x P_Q, Cases P1 & P2, hub p'_2 ALWAYS on b)."""
    m_tot = state.m
    a, b = m_tot, m_tot + 1
    V_eff = [v for v in range(m_tot) if v not in omit_verts]
    mp = len(V_eff)
    p1, q1, r1 = t1.p, t1.q, t1.r
    p2, q2, r2 = t2_p, t2_q, t2_r
    assert p1 + q1 + r1 == mp - 2 and p2 + q2 + r2 == mp - 1 and c0 not in forbid_colors

    forbid_v = set(omit_verts) | {v1, v2}
    forbid_c = set(forbid_colors) | {c0}
    M1 = _filtered_arcs(state, v1, forbid_v, forbid_c)
    M2 = _filtered_arcs(state, v2, forbid_v, forbid_c)
    U_list = [w for w in V_eff if w != v1 and w != v2]

    if p1 + q2 <= mp - 3:
        # Case P1
        s_a = (mp - 2) - p1 - q2
        s_b = q2 + r2
        if r1 <= q2:
            sol = lemma6_two_matching(M1, q2 - r1, M2, r1 + r2, require_pure_hypothesis=require_pure_lemma6)
            if sol is None:
                return None
            B1, B2_all = sol
            B2, B2p = B2_all[:r1], B2_all[r1:]
            used_c, used_h, fb_h = {c for _, c in B1}, {w for w, _ in B1}, {w for w, _ in B2}
            rem_M1 = [(w, c) for (w, c) in M1 if c not in used_c and w not in used_h and w not in fb_h]
            if len(rem_M1) < s_a:
                return None
            A1, A2 = rem_M1[:s_a], []
        else:
            sol = lemma6_two_matching(M1, q1, M2, r1, require_pure_hypothesis=require_pure_lemma6)
            if sol is None:
                return None
            A1, F21 = sol
            B2, A2 = F21[:q2], F21[q2:]
            B1 = []
            used_c, used_h = {c for _, c in F21}, {w for w, _ in F21}
            rem_M2 = [(w, c) for (w, c) in M2 if c not in used_c and w not in used_h]
            if len(rem_M2) < r2:
                return None
            B2p = rem_M2[:r2]

        a_swaps = [(c, v1) for _, c in A1] + [(c, v2) for _, c in A2]
        b_swaps = [(c0, v1)] + [(c, v1) for _, c in B1] + [(c, v2) for _, c in B2] + [(c, v2) for _, c in B2p]
        hA1, hA2 = {w for w, _ in A1}, {w for w, _ in A2}
        hB1, hB2, hB2p = {w for w, _ in B1}, {w for w, _ in B2}, {w for w, _ in B2p}
        L1a = [w for w in U_list if w not in (hA1 | hA2 | hB1 | hB2)]
        L2a = list(hB1 | hB2)
        L2b = [w for w in U_list if w not in (hB1 | hB2 | hB2p)]
        e1 = (
            {_edge(a, v1), _edge(v1, v2)}
            | {_edge(v1, w) for w in hA1 | hB1}
            | {_edge(v2, w) for w in hA2 | hB2}
            | {_edge(a, w) for w in L1a}
        )
        e2 = (
            {_edge(a, b), _edge(a, v2), _edge(b, v1)}
            | {_edge(v2, w) for w in hB2p}
            | {_edge(a, w) for w in L2a}
            | {_edge(b, w) for w in L2b}
        )
        return a_swaps, b_swaps, e1, e2, {"case": "P1", "t2_hubs": {"p": b, "q": a, "r": v2}, "s_a": s_a, "s_b": s_b + 1}

    elif q1 + p2 <= mp - 3:
        # Case P2
        s_a = q1 + r1
        s_b = (mp - 2) - q1 - p2
        if r2 <= q1:
            sol = lemma6_two_matching(M1, q1 - r2, M2, r1 + r2, require_pure_hypothesis=require_pure_lemma6)
            if sol is None:
                return None
            A1, A2_all = sol
            A2, A2p = A2_all[:r2], A2_all[r2:]
            used_c, used_h, fb_h = {c for _, c in A1}, {w for w, _ in A1}, {w for w, _ in A2}
            rem_M1 = [(w, c) for (w, c) in M1 if c not in used_c and w not in used_h and w not in fb_h]
            if len(rem_M1) < s_b:
                return None
            B1, B2 = rem_M1[:s_b], []
        else:
            sol = lemma6_two_matching(M1, q2 - 1, M2, r2, require_pure_hypothesis=require_pure_lemma6)
            if sol is None:
                return None
            B1, F22 = sol
            A2, B2 = F22[:q1], F22[q1:]
            A1 = []
            used_c, used_h = {c for _, c in F22}, {w for w, _ in F22}
            rem_M2 = [(w, c) for (w, c) in M2 if c not in used_c and w not in used_h]
            if len(rem_M2) < r1:
                return None
            A2p = rem_M2[:r1]

        a_swaps = [(c0, v1)] + [(c, v1) for _, c in A1] + [(c, v2) for _, c in A2] + [(c, v2) for _, c in A2p]
        b_swaps = [(c, v1) for _, c in B1] + [(c, v2) for _, c in B2]
        hA1, hA2, hA2p = {w for w, _ in A1}, {w for w, _ in A2}, {w for w, _ in A2p}
        hB1, hB2 = {w for w, _ in B1}, {w for w, _ in B2}
        L2b = [w for w in U_list if w not in (hA1 | hA2 | hB1 | hB2)]
        L1b = list(hA1 | hA2)
        L1a = [w for w in U_list if w not in (hA1 | hA2 | hA2p)]
        e1 = (
            {_edge(a, b), _edge(b, v2)}
            | {_edge(v2, w) for w in hA2p}
            | {_edge(a, w) for w in L1a}
            | {_edge(b, w) for w in L1b}
        )
        e2 = (
            {_edge(b, v1), _edge(v1, v2), _edge(a, v1)}
            | {_edge(v1, w) for w in hA1 | hB1}
            | {_edge(v2, w) for w in hA2 | hB2}
            | {_edge(b, w) for w in L2b}
        )
        return a_swaps, b_swaps, e1, e2, {"case": "P2", "t2_hubs": {"p": b, "q": v1, "r": v2}, "s_a": s_a + 1, "s_b": s_b}
    return None


def execute_lemma13b_pr_pair(
    state: PackingState,
    t1: T3Tree,  # order m' + 1, in P_R
    t2_p: int,  # p'_2 = p''_2 - s
    t2_q: int,
    t2_r: int,
    u1: int,
    u2: int,
    v1: int,
    c0: int,  # leaf-arc u1 -> u2
    c1: int,  # leaf-arc v1 -> u2 (may equal c0 -> Type-2 non-adjacent swap!)
    *,
    omit_verts: Set[int] = frozenset(),
    forbid_colors: Set[int] = frozenset(),
    require_pure_lemma6: bool = True,
) -> Optional[Tuple[List[Tuple[int, int]], List[Tuple[int, int]], Set[Edge], Set[Edge], Dict[str, Any]]]:
    """Exact Lemma 13b (Class P_R x P_R, Cases R1 [PP-A2], R2 [PP-B2, handling c0==c1], and R3 [p1==p'2])."""
    m_tot = state.m
    a, b = m_tot, m_tot + 1
    V_eff = [v for v in range(m_tot) if v not in omit_verts]
    mp = len(V_eff)
    p1, q1, r1 = t1.p, t1.q, t1.r
    p2, q2, r2 = t2_p, t2_q, t2_r
    assert p1 + q1 + r1 == mp - 2 and p2 + q2 + r2 == mp - 1
    assert len({u1, u2, v1}) == 3 and c0 not in forbid_colors and c1 not in forbid_colors

    if p1 == p2:
        # Case R3: pure Lemma 7 Choice 1 using leaf-arc u1 -c0-> u2 (vc = u1, u2 = u2)
        t2_obj = T3Tree(mp + 2, "T", max(p2, r2), q2, min(p2, r2))
        if q1 >= q2:
            mode = "CASE1_C1" if p2 >= r2 else "CASE1_C2"
            res = execute_lemma7_pair(
                state, t1, t2_obj, u2, u1, mode, None,
                omit_verts=omit_verts, forbid_colors=forbid_colors, require_pure_lemma6=require_pure_lemma6
            )
            if res is None:
                return None
            # Hub carrying p'_2 is ALWAYS on `a` (C1) or `b` (C2); normalize t2_hubs["p"]!
            hub_p = a if p2 >= r2 else b
            hub_r = b if p2 >= r2 else a
            res[4]["case"] = "R3_C1"
            res[4]["t2_hubs"] = {"p": hub_p, "q": u1, "r": hub_r}
            res[4]["c0_eq_c1"] = False
            return res
        else:
            mode = "CASE2_C1" if p2 >= r2 else "CASE2_SW_C1"
            res = execute_lemma7_pair(
                state, t1, t2_obj, u2, u1, mode, c0,
                omit_verts=omit_verts, forbid_colors=forbid_colors, require_pure_lemma6=require_pure_lemma6
            )
            if res is None:
                return None
            hub_p = b if p2 >= r2 else u2  # note when p2 == p1 > (m'-2)/2 >= r2, p2 >= r2 ALWAYS holds!
            assert p2 >= r2, "Expected p'_2 >= r_2 when p_1 == p'_2"
            res[4]["case"] = "R3_C2"
            res[4]["t2_hubs"] = {"p": b, "q": a, "r": u2}
            res[4]["c0_eq_c1"] = False
            return res

    forbid_v = set(omit_verts) | {u1, u2, v1}
    forbid_c = set(forbid_colors) | {c0, c1}
    Mu1 = _filtered_arcs(state, u1, forbid_v, forbid_c)
    Mu2 = _filtered_arcs(state, u2, forbid_v, forbid_c)
    Mv1 = _filtered_arcs(state, v1, forbid_v, forbid_c)
    U_list = [w for w in V_eff if w not in {u1, u2, v1}]

    if p2 >= p1 + 1:
        # Case R1 (PP-A2): hub p'_2 sits on b!
        sol1 = lemma6_two_matching(Mu1, q1, Mu2, r1, require_pure_hypothesis=require_pure_lemma6)
        if sol1 is None:
            return None
        Fu1, Fu2 = sol1
        F1 = Fu1 + Fu2  # matching of size f1 = q1 + r1
        owner_F1: Dict[Tuple[int, int], int] = {arc: u1 for arc in Fu1}
        owner_F1.update({arc: u2 for arc in Fu2})

        sol2 = lemma6_two_matching(F1, r2 - 1, Mv1, q2, require_pure_hypothesis=require_pure_lemma6)
        if sol2 is None:
            return None
        B1, B2 = sol2
        B1_set = set(B1)
        A1 = [arc for arc in F1 if arc not in B1_set]

        a_swaps = [(c, owner_F1[(w, c)]) for (w, c) in A1]
        b_swaps = [(c0, u1)] + [(c, owner_F1[(w, c)]) for (w, c) in B1] + [(c, v1) for (_, c) in B2]
        hA1, hB1, hB2 = {w for w, _ in A1}, {w for w, _ in B1}, {w for w, _ in B2}
        L2a = list(hB1)
        L1a = [w for w in U_list if w not in hA1 and w not in hB1]
        L2b = [w for w in U_list if w not in hB1 and w not in hB2]
        assert len(L2a) == r2 - 1 and len(L1a) == p1 - 1 and len(L2b) == p2 - 1

        e1 = (
            {_edge(a, u1), _edge(a, b), _edge(u1, u2)}
            | {_edge(u1, w) for w, _ in Fu1}
            | {_edge(u2, w) for w, _ in Fu2}
            | {_edge(a, w) for w in L1a}
        )
        e2 = (
            {_edge(b, v1), _edge(a, v1), _edge(b, u1), _edge(a, u2)}
            | {_edge(v1, w) for w in hB2}
            | {_edge(a, w) for w in L2a}
            | {_edge(b, w) for w in L2b}
        )
        return a_swaps, b_swaps, e1, e2, {"case": "R1", "t2_hubs": {"p": b, "q": v1, "r": a}, "c0_eq_c1": False}

    else:
        # Case R2 (PP-B2, p1 >= p'_2 + 1): hub p'_2 sits on a! (Explicitly supports c0 == c1!)
        sol1 = lemma6_two_matching(Mu1, q2, Mu2, r2 - 1, require_pure_hypothesis=require_pure_lemma6)
        if sol1 is None:
            return None
        Fu1, Fu2 = sol1
        F2 = Fu1 + Fu2  # matching of size f2 = q2 + r2 - 1
        owner_F2: Dict[Tuple[int, int], int] = {arc: u1 for arc in Fu1}
        owner_F2.update({arc: u2 for arc in Fu2})

        sol2 = lemma6_two_matching(F2, r1, Mv1, q1, require_pure_hypothesis=require_pure_lemma6)
        if sol2 is None:
            return None
        B1, B2 = sol2
        B1_set = set(B1)
        A1 = [arc for arc in F2 if arc not in B1_set]

        a_swaps = [(c0, u1)] + [(c, owner_F2[(w, c)]) for (w, c) in A1]
        b_swaps = [(c1, v1)] + [(c, owner_F2[(w, c)]) for (w, c) in B1] + [(c, v1) for (_, c) in B2]
        hA1, hB1, hB2 = {w for w, _ in A1}, {w for w, _ in B1}, {w for w, _ in B2}
        L1a = list(hB1)
        L2a = [w for w in U_list if w not in hA1 and w not in hB1]
        L1b = [w for w in U_list if w not in hB1 and w not in hB2]
        assert len(L1a) == r1 and len(L2a) == p2 - 1 and len(L1b) == p1 - 1

        e1 = (
            {_edge(b, v1), _edge(a, v1), _edge(b, u1)}
            | {_edge(v1, w) for w in hB2}
            | {_edge(a, w) for w in L1a}
            | {_edge(b, w) for w in L1b}
        )
        e2 = (
            {_edge(a, u1), _edge(a, b), _edge(u1, u2), _edge(v1, u2)}
            | {_edge(u1, w) for w, _ in Fu1}
            | {_edge(u2, w) for w, _ in Fu2}
            | {_edge(a, w) for w in L2a}
        )
        return a_swaps, b_swaps, e1, e2, {"case": "R2", "t2_hubs": {"p": a, "q": u1, "r": u2}, "c0_eq_c1": (c0 == c1)}


# ---------------------------------------------------------------------------
# 5. Lemma 14(1)-(3): Parity-Safe Reduction, Class B Split-Peel, & 5-Buffer Engine
# ---------------------------------------------------------------------------


def parity_safe_reduce(tgt: T3Tree, k_prime: int) -> Tuple[str, Dict[str, int], Dict[str, int]]:
    """Exact Lemma 14(1) parity-safe -2 & final -1 reduction from order `tgt.k` to `k_prime`.

    Returns `(cls, red_params, deficits)` where:
      - for cls == 'D': keys {'a', 'b'} (with red['a'] >= red['b'] >= 1)
      - for cls in {'B', 'Q', 'PQ', 'PR'}: keys {'p', 'q', 'r'} (relabeled so p >= r in B and Q,
        preserving each hub's original deficit!).
    Guarantees at most ONE odd deficit entry and exact invariants (i)-(iii) for Class B.
    """
    cls = tgt.t3_class()
    assert cls != "S" and 12 <= k_prime <= tgt.k
    diff = tgt.k - k_prime

    if cls == "D":
        a, b = tgt.p, tgt.q
        da, db = 0, 0
        while diff >= 2:
            if a - 2 >= b:
                a -= 2
                da += 2
            else:
                b -= 2
                db += 2
            diff -= 2
        if diff == 1:
            if a > b:
                a -= 1
                da += 1
            else:
                b -= 1
                db += 1
        assert a >= b >= 1 and a + b == k_prime - 2
        assert sum(x % 2 for x in (da, db)) <= 1
        return cls, {"a": a, "b": b}, {"a": da, "b": db}

    # Triple star classes: track original hub roles (p, q, r) without permuting during steps
    p, q, r = tgt.p, tgt.q, tgt.r
    dp = dq = dr = 0
    S = p + q + r

    while diff >= 2:
        if cls == "B":
            # Decrement largest of (p, q, r) by 2, breaking ties in favor of q!
            mx = max(p, q, r)
            if q == mx:
                q -= 2
                dq += 2
            elif p == mx:
                p -= 2
                dp += 2
            else:
                r -= 2
                dr += 2
        elif cls == "Q":
            if q >= S // 2 + 2:
                q -= 2
                dq += 2
            elif p >= r:
                p -= 2
                dp += 2
            else:
                r -= 2
                dr += 2
        elif cls == "PQ":
            if p >= S // 2 + 2:
                p -= 2
                dp += 2
            elif q >= r + 2:
                q -= 2
                dq += 2
            else:
                r -= 2
                dr += 2
        else:  # cls == "PR"
            if p >= S // 2 + 2:
                p -= 2
                dp += 2
            elif r - 2 > q:
                r -= 2
                dr += 2
            else:
                q -= 2
                dq += 2
        S -= 2
        diff -= 2

    if diff == 1:
        if cls == "B":
            mx = max(p, q, r)
            if q == mx:
                q -= 1
                dq += 1
            elif p == mx:
                p -= 1
                dp += 1
            else:
                r -= 1
                dr += 1
        elif cls == "Q":
            if q - 1 > (S - 1) // 2:
                q -= 1
                dq += 1
            elif p >= r:
                p -= 1
                dp += 1
            else:
                r -= 1
                dr += 1
        elif cls == "PQ":
            if p - 1 > (S - 1) // 2:
                p -= 1
                dp += 1
            elif q > r:
                q -= 1
                dq += 1
            else:
                r -= 1
                dr += 1
        else:  # PR
            if p - 1 > (S - 1) // 2:
                p -= 1
                dp += 1
            elif r - 1 > q:
                r -= 1
                dr += 1
            else:
                q -= 1
                dq += 1
        S -= 1

    # Relabel larger outer hub as p'' >= r'' in Q and B (retaining original deficits!)
    if cls in ("B", "Q") and r > p:
        p, r = r, p
        dp, dr = dr, dp

    assert p >= r >= 1 and q >= 0 and p + q + r == k_prime - 3
    assert sum(x % 2 for x in (dp, dq, dr)) <= 1
    if cls == "B":
        # Verify exact invariants (i)-(iii) from Lemma 14(1)
        assert q <= S // 2 and p <= S // 2 + 1
        if S % 2 == 0 and p == S // 2 + 1:
            assert q == 0, f"Invariant (iii) violated: ({p},{q},{r}) from {tgt.label()}"
    else:
        assert T3Tree(k_prime, "T", p, q, r).t3_class() == cls
    return cls, {"p": p, "q": q, "r": r}, {"p": dp, "q": dq, "r": dr}


def solve_relaxed_class_b_with_slack(
    state: PackingState,
    t1: T3Tree,  # order m' + 1, in B
    p2_pp: int,
    q2_pp: int,
    r2_pp: int,  # reduced T''_2 of order m' + s + 2 satisfying Lemma 14(1) (i)-(iii)
    s: int,
    H_pool: Sequence[int],
    *,
    omit_verts: Set[int] = frozenset(),
    forbid_colors: Set[int] = frozenset(),
    require_pure_lemma6: bool = True,
) -> Optional[Tuple[List[Tuple[int, int]], List[Tuple[int, int]], Set[Edge], Set[Edge], Dict[str, Any]]]:
    """Exact Lemma 14(2) Class B with s in {0..4} slack, including Case 1 split-peel across (p''_2, r_2)!

    Returns `(a_swaps, b_swaps, e1, e2, meta)` where `meta['peel_hubs']` is a list of `s`
    vertex IDs in `{a, b}` (one per peeled leaf, ready for Case C attachment `{x_i, z_i}`)!
    """
    m_tot = state.m
    a, b = m_tot, m_tot + 1
    mp = m_tot - len(omit_verts)
    assert t1.k == mp + 1 and p2_pp + q2_pp + r2_pp == mp + s - 1 and 0 <= s <= 4

    q1 = t1.q
    arc_lookup: Dict[Tuple[int, int], int] = {}
    H_set = set(H_pool)
    for vc in H_pool:
        for u2, c0 in state.leaf_out[vc]:
            if u2 in H_set and c0 not in forbid_colors:
                arc_lookup[(vc, u2)] = c0

    if q2_pp <= q1:
        # Case 1: SPLIT-PEEL s = s_p + s_r across BOTH outer hubs (p''_2, r_2) residing on {a, b}!
        p_cur, r_cur = p2_pp, r2_pp
        sp = sr = 0
        for _ in range(s):
            if p_cur >= r_cur:
                p_cur -= 1
                sp += 1
            else:
                r_cur -= 1
                sr += 1
        assert p_cur >= 1 and r_cur >= 1
        # Keep track of whether outer hubs swapped order when constructing T3Tree
        swapped_outer = (r_cur > p_cur)
        t2_red = T3Tree(mp + 2, "T", max(p_cur, r_cur), q2_pp, min(p_cur, r_cur))
        # Try whichever Choice 1 / Choice 2 gives s_a, s_b >= 0!
        u2, vc = H_pool[0], H_pool[1]
        for mode in ("CASE1_C1", "CASE1_C2"):
            res = execute_lemma7_pair(
                state, t1, t2_red, u2, vc, mode, None,
                omit_verts=omit_verts, forbid_colors=forbid_colors, require_pure_lemma6=require_pure_lemma6
            )
            if res is not None:
                hm = res[4]["t2_hubs"]
                # Map original (p''_2, r_2) to {a, b}
                hub_p = hm["r"] if swapped_outer else hm["p"]
                hub_r = hm["p"] if swapped_outer else hm["r"]
                peel_hubs = [hub_p] * sp + [hub_r] * sr
                res[4]["t2_hubs_orig"] = {"p": hub_p, "q": hm["q"], "r": hub_r}
                res[4]["peel_hubs"] = peel_hubs
                res[4]["b_branch"] = "B_Case1_split_peel"
                return res
        return None

    elif q2_pp - s > q1:
        # Case 2 (q''_2 - s > q_1): single-hub peel s from q''_2 (hub q'_2 sits on `a`!)
        q_red = q2_pp - s
        t2_red = T3Tree(mp + 2, "T", p2_pp, q_red, r2_pp)
        modes = ["CASE2_C1", "CASE2_C2", "CASE2_SW_C1", "CASE2_SW_C2"]
        for (vc, u2), c0 in arc_lookup.items():
            for mode in modes:
                res = execute_lemma7_pair(
                    state, t1, t2_red, u2, vc, mode, c0,
                    omit_verts=omit_verts, forbid_colors=forbid_colors, require_pure_lemma6=require_pure_lemma6
                )
                if res is not None:
                    hm = res[4]["t2_hubs"]
                    res[4]["t2_hubs_orig"] = {"p": hm["p"], "q": hm["q"], "r": hm["r"]}
                    res[4]["peel_hubs"] = [hm["q"]] * s  # always `a`!
                    res[4]["b_branch"] = "B_Case2_q_peel"
                    return res
        return None

    else:
        # Case 2 (q_1 < q''_2 <= q_1 + s): single-hub peel s from p''_2 (hub p'_2 sits on `b`!)
        p_red = p2_pp - s
        assert p_red >= 1
        swapped_outer = (r2_pp > p_red)
        t2_red = T3Tree(mp + 2, "T", max(p_red, r2_pp), q2_pp, min(p_red, r2_pp))
        # When swapped_outer, original p''_2 is now `r` of t2_red -> use CASE2_SW_* so `r` sits on `b`!
        modes = ["CASE2_SW_C1", "CASE2_SW_C2"] if swapped_outer else ["CASE2_C1", "CASE2_C2"]
        for (vc, u2), c0 in arc_lookup.items():
            for mode in modes:
                res = execute_lemma7_pair(
                    state, t1, t2_red, u2, vc, mode, c0,
                    omit_verts=omit_verts, forbid_colors=forbid_colors, require_pure_lemma6=require_pure_lemma6
                )
                if res is not None:
                    hm = res[4]["t2_hubs"]
                    hub_p = hm["r"] if swapped_outer else hm["p"]
                    hub_r = hm["p"] if swapped_outer else hm["r"]
                    assert hub_p == b
                    res[4]["t2_hubs_orig"] = {"p": hub_p, "q": hm["q"], "r": hub_r}
                    res[4]["peel_hubs"] = [b] * s
                    res[4]["b_branch"] = "B_Case2_p_peel"
                    return res
        return None


def _pack_1step_on_veff(
    state: PackingState,
    tk: T3Tree,
    H_pool: Sequence[int],
    *,
    omit_verts: Set[int],
    forbid_colors: Set[int],
    use_reservoir: Optional[Tuple[int, int]] = None,
) -> Optional[Tuple[List[Tuple[int, int]], Set[Edge], str]]:
    """Exact 1-step embedding of `tk` (order m' + 1) onto V_eff U {c} (omitting `omit_verts`, forbidding `forbid_colors`)."""
    c_new = state.m
    V_eff = [v for v in range(state.m) if v not in omit_verts]
    mp = len(V_eff)
    assert tk.k == mp + 1
    cls = tk.t3_class()

    if cls == "S":
        return [], {_edge(c_new, w) for w in V_eff}, "1step_S"

    if cls == "D":
        for u in H_pool:
            M = _filtered_arcs(state, u, set(omit_verts) | {u}, set(forbid_colors))
            if len(M) >= tk.q:
                picked = M[: tk.q]
                uh = {w for w, _ in picked}
                es = (
                    {_edge(c_new, u)}
                    | {_edge(u, w) for w in uh}
                    | {_edge(c_new, w) for w in V_eff if w != u and w not in uh}
                )
                return [(col, u) for _, col in picked], es, "1step_D"
        return None

    # Triple star (unpaired Q, PQ, PR, or reservoir B!)
    if use_reservoir is not None:
        v1, v2 = use_reservoir
        assert v1 not in omit_verts and v2 not in omit_verts
        M1 = _filtered_arcs(state, v1, set(omit_verts) | {v1, v2}, set(forbid_colors))
        M2 = _filtered_arcs(state, v2, set(omit_verts) | {v1, v2}, set(forbid_colors))
        if tk.q >= (tk.k - 3) // 3:
            # Center-rooted at c_new
            sol = lemma6_two_matching(M1, tk.p, M2, tk.r, require_pure_hypothesis=True)
            assert sol is not None, f"Reservoir center-root failed for {tk.label()}"
            c1, c2 = sol
            h1, h2 = {w for w, _ in c1}, {w for w, _ in c2}
            es = (
                {_edge(c_new, v1), _edge(c_new, v2)}
                | {_edge(v1, w) for w in h1}
                | {_edge(v2, w) for w in h2}
                | {_edge(c_new, w) for w in V_eff if w != v1 and w != v2 and w not in h1 and w not in h2}
            )
            return [(col, v1) for _, col in c1] + [(col, v2) for _, col in c2], es, "reservoir_B_center"
        else:
            # Hub-rooted at s_1 = c_new using untouched T_2 = {v1, v2} (color 2)!
            assert 2 not in forbid_colors and _edge(v1, v2) in state.color_edges[2]
            M1_2 = [(w, col) for (w, col) in M1 if col != 2]
            M2_2 = [(w, col) for (w, col) in M2 if col != 2]
            sol = lemma6_two_matching(M1_2, tk.q, M2_2, tk.r, require_pure_hypothesis=True)
            assert sol is not None, f"Reservoir hub-root failed for {tk.label()}"
            c1, c2 = sol
            h1, h2 = {w for w, _ in c1}, {w for w, _ in c2}
            es = (
                {_edge(c_new, v1), _edge(v1, v2)}
                | {_edge(v1, w) for w in h1}
                | {_edge(v2, w) for w in h2}
                | {_edge(c_new, w) for w in V_eff if w != v1 and w != v2 and w not in h1 and w not in h2}
            )
            return [(2, v1)] + [(col, v1) for _, col in c1] + [(col, v2) for _, col in c2], es, "reservoir_B_hub"

    if cls == "Q":
        u1, u2 = H_pool[0], H_pool[1]
        M1 = _filtered_arcs(state, u1, set(omit_verts) | {u1, u2}, set(forbid_colors))
        M2 = _filtered_arcs(state, u2, set(omit_verts) | {u1, u2}, set(forbid_colors))
        sol = lemma6_two_matching(M1, tk.p, M2, tk.r, require_pure_hypothesis=True)
        if sol is None:
            return None
        c1, c2 = sol
        h1, h2 = {w for w, _ in c1}, {w for w, _ in c2}
        es = (
            {_edge(c_new, u1), _edge(c_new, u2)}
            | {_edge(u1, w) for w in h1}
            | {_edge(u2, w) for w in h2}
            | {_edge(c_new, w) for w in V_eff if w != u1 and w != u2 and w not in h1 and w not in h2}
        )
        return [(col, u1) for _, col in c1] + [(col, u2) for _, col in c2], es, "1step_Q"

    # Unpaired PQ or PR: hub-rooted at s_1 = c_new using a leaf-arc uc -c0-> u2 inside H_pool!
    H_set = set(H_pool)
    for uc in H_pool:
        for u2, c0 in state.leaf_out[uc]:
            if u2 not in H_set or c0 in forbid_colors:
                continue
            M1 = _filtered_arcs(state, uc, set(omit_verts) | {uc, u2}, set(forbid_colors) | {c0})
            M2 = _filtered_arcs(state, u2, set(omit_verts) | {uc, u2}, set(forbid_colors) | {c0})
            sol = lemma6_two_matching(M1, tk.q, M2, tk.r, require_pure_hypothesis=True)
            if sol is not None:
                c1, c2 = sol
                h1, h2 = {w for w, _ in c1}, {w for w, _ in c2}
                es = (
                    {_edge(c_new, uc), _edge(uc, u2)}
                    | {_edge(uc, w) for w in h1}
                    | {_edge(u2, w) for w in h2}
                    | {_edge(c_new, w) for w in V_eff if w != uc and w != u2 and w not in h1 and w not in h2}
                )
                return [(c0, uc)] + [(col, uc) for _, col in c1] + [(col, u2) for _, col in c2], es, f"1step_{cls}"
    return None


@dataclass
class ActiveBuffer:
    target_k: int
    target_tree: T3Tree
    cls: str
    hubs: Dict[str, int]  # hub name -> vertex ID in state
    cur_params: Dict[str, int]  # current leaf counts
    deficits: Dict[str, int]  # remaining leaf counts to reach target_tree

    def current_order(self) -> int:
        if self.cls == "D":
            return 2 + self.cur_params["a"] + self.cur_params["b"]
        return 3 + self.cur_params["p"] + self.cur_params["q"] + self.cur_params["r"]

    def current_tree(self) -> T3Tree:
        k_cur = self.current_order()
        if self.cls == "D":
            a, b = self.cur_params["a"], self.cur_params["b"]
            return T3Tree(k_cur, "D", max(a, b), min(a, b))
        p, q, r = self.cur_params["p"], self.cur_params["q"], self.cur_params["r"]
        return T3Tree(k_cur, "T", max(p, r), q, min(p, r))

    def total_deficit(self) -> int:
        return sum(self.deficits.values())

    def odd_count(self) -> int:
        return sum(v % 2 for v in self.deficits.values())

    def pick_hub_for_plus1(self) -> Tuple[str, int]:
        """Lemma 14(3): pick unique odd-deficit hub if present, else any positive-deficit hub."""
        for h, d in self.deficits.items():
            if d % 2 == 1:
                return h, self.hubs[h]
        for h, d in self.deficits.items():
            if d > 0:
                return h, self.hubs[h]
        raise AssertionError(f"No positive deficit on active buffer k={self.target_k}")

    def pick_hub_for_plus2(self) -> Tuple[str, int]:
        """Lemma 14(3): pick any hub with deficit >= 2 (guaranteed by <= 1 odd deficit & total >= 2!)."""
        for h, d in self.deficits.items():
            if d >= 2:
                return h, self.hubs[h]
        raise AssertionError(f"Parity invariant violated on buffer k={self.target_k}: deficits={self.deficits}")


def run_simultaneous_5buffer_engine(
    base_state: PackingState,
    future_trees: Mapping[int, T3Tree],
    *,
    cross_check: bool = False,
    stats: Optional[Dict[str, int]] = None,
    verify_every_step: bool = True,
) -> Tuple[PackingState, Dict[str, Any]]:
    """Exact Lemma 14(3) Simultaneous 5-Buffer Skip-Over Engine + Universal Reservoir {0, 1}!

    Pre-pairs every class in {'D', 'B', 'Q', 'PQ', 'PR'} sequentially left-to-right, and advances
    `base_state` (order m) to `n = max(future_trees)` verifying every intermediate K_M decomposition.
    """
    st = base_state.copy()
    m0 = st.m
    n = max(future_trees.keys())
    reservoir = (0, 1)  # 0-based indices for {1, 2} (T_2 = {(0, 1)})
    assert _edge(0, 1) in st.color_edges[2]

    # Pre-pair each class in {'D', 'B', 'Q', 'PQ', 'PR'} left-to-right
    partner_of: Dict[int, int] = {}
    is_second_in_pair: Set[int] = set()
    open_by_cls: Dict[str, Optional[int]] = {c: None for c in ("D", "B", "Q", "PQ", "PR")}
    for k in range(m0 + 1, n + 1):
        cls = future_trees[k].t3_class()
        if cls == "S":
            continue
        if open_by_cls[cls] is None:
            open_by_cls[cls] = k
        else:
            k1 = open_by_cls[cls]
            assert k1 is not None
            partner_of[k1] = k
            is_second_in_pair.add(k)
            open_by_cls[cls] = None

    buffers: List[ActiveBuffer] = []  # kept sorted by target_k!
    tel: Dict[str, Any] = {
        "max_r": 0,
        "ranks_hit": set(),
        "classes_paired": set(),
        "r2_c0_eq_c1": False,
        "b_split_peel": False,
        "reservoir_used": False,
        "steps_verified": 0,
    }

    def verify_current_state(tag: str) -> None:
        if not verify_every_step:
            return
        # Map active buffer keys (target_k) to their current intermediate order keys {M-r+1..M}!
        M = st.m
        r = len(buffers)
        assert M - r >= 2
        trees_ord: Dict[int, T3Tree] = {}
        edges_ord: Dict[int, Set[Edge]] = {}
        for k in range(2, M - r + 1):
            trees_ord[k] = st.trees[k]
            edges_ord[k] = st.color_edges[k]
        for idx, buf in enumerate(buffers):
            ord_k = M - r + 1 + idx
            assert buf.current_order() == ord_k, f"Order mismatch on buffer {buf.target_k}: {buf.current_order()} != {ord_k}"
            assert buf.odd_count() <= 1, f"Odd deficit > 1 on buffer {buf.target_k}: {buf.deficits}"
            trees_ord[ord_k] = buf.current_tree()
            edges_ord[ord_k] = st.color_edges[buf.target_k]
        if stats is not None:
            check_packing_both(M, trees_ord, edges_ord, cross_check=cross_check, stats=stats, ctx=tag)
        else:
            ok, errs = verify_decomposition_from_scratch(M, trees_ord, edges_ord)
            assert ok, f"Intermediate verify failed [{tag}] M={M}: {errs}"
        tel["steps_verified"] += 1

    def find_2_in_star(H_pool: Sequence[int], forbid_c: Set[int], prefer_same_color: bool = False) -> Tuple[int, int, int, int, int]:
        """Find a 2-in-star u1 -c0-> u2 <-c1- v1 inside H_pool (high-ell vertices ONLY!) avoiding `forbid_c`."""
        # Restrict strictly to high-ell vertices (top half of H_pool, ell >= M//2 + 1) so Lemma 6 always succeeds!
        M_cur = st.m
        ell_cur = st.ell()
        top_H = [v for v in H_pool if ell_cur[v] >= M_cur // 2 + 2]
        if len(top_H) < 4:
            top_H = list(H_pool[: max(6, len(H_pool) // 2)])
        H_set = set(top_H)
        in_arcs: Dict[int, List[Tuple[int, int]]] = {}
        for u in top_H:
            for w, col in st.leaf_out[u]:
                if w in H_set and col not in forbid_c:
                    in_arcs.setdefault(w, []).append((u, col))
        # Prefer u2 with highest ell so M(u2) is largest!
        best_any = None
        for u2 in sorted(in_arcs.keys(), key=lambda v: (-ell_cur[v], v)):
            srcs = sorted(in_arcs[u2], key=lambda uc: (-ell_cur[uc[0]], uc[0]))
            if len(srcs) >= 2:
                if prefer_same_color:
                    by_col: Dict[int, List[int]] = {}
                    for u, col in srcs:
                        by_col.setdefault(col, []).append(u)
                    for col, us in by_col.items():
                        if len(us) >= 2:
                            return us[0], u2, us[1], col, col
                if best_any is None:
                    (u1, c0), (v1, c1) = srcs[0], srcs[1]
                    best_any = (u1, u2, v1, c0, c1)
        assert best_any is not None, f"No 2-in-star found in top_H (size {len(top_H)})!"
        return best_any

    next_k = m0 + 1
    while next_k <= n:
        r = len(buffers)
        tel["max_r"] = max(tel["max_r"], r)
        assert r <= 5
        # Verify disjointness of active buffer hubs & reservoir {0, 1}
        all_buf_hubs: Set[int] = set()
        for buf in buffers:
            hs = set(buf.hubs.values())
            assert not (hs & set(reservoir)), f"Buffer hub collided with reservoir!"
            assert not (hs & all_buf_hubs), f"Buffer hubs overlapped across buffers!"
            all_buf_hubs |= hs

        # CASE A: next_k == buffers[0].target_k -> retire finished buffer!
        if buffers and next_k == buffers[0].target_k:
            done_buf = buffers.pop(0)
            assert done_buf.total_deficit() == 0 and done_buf.current_order() == next_k
            st.trees[next_k] = done_buf.target_tree
            next_k += 1
            continue

        assert next_k not in is_second_in_pair
        tk = future_trees[next_k]
        cls = tk.t3_class()

        # Build H' excluding reservoir {0, 1} and all active buffer hubs
        ell = st.ell()
        excluded = set(reservoir) | all_buf_hubs
        H_pool = sorted([v for v in range(st.m) if v not in excluded], key=lambda v: (-ell[v], v))
        forbid_c = {buf.target_k for buf in buffers}

        # CASE B: Star OR final unpaired tree!
        if cls == "S" or next_k not in partner_of:
            c_new = st.m
            chosen_z: List[Tuple[ActiveBuffer, str, int]] = []
            for buf in buffers:
                h_nm, z_v = buf.pick_hub_for_plus1()
                chosen_z.append((buf, h_nm, z_v))
            omit_v = {z_v for _, _, z_v in chosen_z}
            use_res = reservoir if cls == "B" else None
            r1 = _pack_1step_on_veff(st, tk, H_pool, omit_verts=omit_v, forbid_colors=forbid_c, use_reservoir=use_res)
            assert r1 is not None, f"Case B 1-step failed at next_k={next_k} ({tk.label()})"
            swaps, es, tag = r1
            if use_res is not None:
                tel["reservoir_used"] = True
            # Apply 1-step swaps & add tk, plus grow every active buffer by {c_new, z_v}
            st.apply_1step(next_k, tk, swaps, es)
            for buf, h_nm, z_v in chosen_z:
                st.color_edges[buf.target_k].add(_edge(c_new, z_v))
                buf.cur_params[h_nm] += 1
                buf.deficits[h_nm] -= 1
                st.trees[buf.target_k] = buf.current_tree()
            st._rebuild()
            next_k += 1
            verify_current_state(f"CaseB_{tag}_M{st.m}")
            continue

        # CASE C: Open new pair (T_{next_k}, T_{k_new}) in class `cls`!
        assert r <= 4, f"Class {cls} already active when opening new pair!"
        k_new = partner_of[next_k]
        t_tgt = future_trees[k_new]
        # Insertion rank s in {0..r}
        s = sum(1 for buf in buffers if buf.target_k < k_new)
        assert 0 <= s <= r <= 4
        tel["ranks_hit"].add(s)
        tel["classes_paired"].add(cls)

        M = st.m
        a_new, b_new = M, M + 1
        # Choose z_i for each existing buffer: i < s gets +1 (unique odd hub if any), i >= s gets +2 (hub with deficit >= 2)
        chosen_before: List[Tuple[ActiveBuffer, str, int]] = []
        chosen_after: List[Tuple[ActiveBuffer, str, int]] = []
        for idx, buf in enumerate(buffers):
            if idx < s:
                h_nm, z_v = buf.pick_hub_for_plus1()
                chosen_before.append((buf, h_nm, z_v))
            else:
                h_nm, z_v = buf.pick_hub_for_plus2()
                chosen_after.append((buf, h_nm, z_v))
        omit_v = {z_v for _, _, z_v in chosen_before} | {z_v for _, _, z_v in chosen_after}
        mp = M - r
        assert tk.k == mp + 1

        # Parity-safe reduce T_{k_new} to order mp + s + 2!
        _, red_params, deficits = parity_safe_reduce(t_tgt, mp + s + 2)

        # Invoke the class-specific 2-step lemma on V_eff = V_M \ omit_v!
        if cls == "D":
            a_pp, b_pp = red_params["a"], red_params["b"]
            a_red = a_pp - s
            d2_dummy = T3Tree(mp + 2, "D", max(a_red, b_pp), min(a_red, b_pp))
            res = execute_lemma9_double_star_pair(
                st, tk, d2_dummy, H_pool[0], a2_eff=a_red, b2_eff=b_pp, omit_verts=omit_v, forbid_colors=forbid_c
            )
            assert res is not None, f"Case C Lemma 9 failed at next_k={next_k}"
            a_sw, b_sw, e1, e2, meta = res
            peel_hubs = [b_new] * s
            t2_hubs = meta["t2_hubs"]
            cur_p_after = {"a": a_pp, "b": b_pp}
        elif cls == "B":
            res = solve_relaxed_class_b_with_slack(
                st, tk, red_params["p"], red_params["q"], red_params["r"], s, H_pool,
                omit_verts=omit_v, forbid_colors=forbid_c, require_pure_lemma6=True
            )
            assert res is not None, f"Case C Class B failed at next_k={next_k}"
            a_sw, b_sw, e1, e2, meta = res
            peel_hubs = meta["peel_hubs"]
            t2_hubs = meta["t2_hubs_orig"]
            if meta.get("b_branch") == "B_Case1_split_peel" and s >= 2:
                tel["b_split_peel"] = True
            cur_p_after = dict(red_params)
        elif cls == "Q":
            res = execute_lemma12_q_pair(
                st, tk, red_params["p"], red_params["q"] - s, red_params["r"], H_pool[0], H_pool[1],
                omit_verts=omit_v, forbid_colors=forbid_c, require_pure_lemma6=True
            )
            assert res is not None, f"Case C Lemma 12 failed at next_k={next_k}"
            a_sw, b_sw, e1, e2, meta = res
            peel_hubs = [b_new] * s
            t2_hubs = meta["t2_hubs"]
            cur_p_after = dict(red_params)
        elif cls == "PQ":
            u1, u2, _, c0, _ = find_2_in_star(H_pool, forbid_c)
            res = execute_lemma13a_pq_pair(
                st, tk, red_params["p"] - s, red_params["q"], red_params["r"], u1, u2, c0,
                omit_verts=omit_v, forbid_colors=forbid_c, require_pure_lemma6=True
            )
            assert res is not None, f"Case C Lemma 13a failed at next_k={next_k}"
            a_sw, b_sw, e1, e2, meta = res
            peel_hubs = [b_new] * s
            t2_hubs = meta["t2_hubs"]
            cur_p_after = dict(red_params)
        else:  # cls == "PR"
            # Prefer c0 == c1 when p1 >= p'_2 + 1 to actively exercise Type-2 non-adjacent swap!
            prefer_same = (tk.p >= (red_params["p"] - s) + 1)
            u1, u2, v1, c0, c1 = find_2_in_star(H_pool, forbid_c, prefer_same_color=prefer_same)
            res = execute_lemma13b_pr_pair(
                st, tk, red_params["p"] - s, red_params["q"], red_params["r"], u1, u2, v1, c0, c1,
                omit_verts=omit_v, forbid_colors=forbid_c, require_pure_lemma6=True
            )
            assert res is not None, f"Case C Lemma 13b failed at next_k={next_k}"
            a_sw, b_sw, e1, e2, meta = res
            if meta.get("c0_eq_c1"):
                tel["r2_c0_eq_c1"] = True
            t2_hubs = meta["t2_hubs"]
            peel_hubs = [t2_hubs["p"]] * s
            cur_p_after = dict(red_params)

        # Attach s peeled leaves {x_i, z_i} to T' and {y_i, z_i} to T*_i (for i < s),
        # and both {a_new, z_i}, {b_new, z_i} to T*_i (for i >= s)!
        assert len(peel_hubs) == s == len(chosen_before)
        e2_full = set(e2)
        for (buf, h_nm, z_v), x_v in zip(chosen_before, peel_hubs):
            y_v = b_new if x_v == a_new else a_new
            e2_full.add(_edge(x_v, z_v))
            st.color_edges[buf.target_k].add(_edge(y_v, z_v))
            buf.cur_params[h_nm] += 1
            buf.deficits[h_nm] -= 1
            st.trees[buf.target_k] = buf.current_tree()
        for buf, h_nm, z_v in chosen_after:
            st.color_edges[buf.target_k].add(_edge(a_new, z_v))
            st.color_edges[buf.target_k].add(_edge(b_new, z_v))
            buf.cur_params[h_nm] += 2
            buf.deficits[h_nm] -= 2
            st.trees[buf.target_k] = buf.current_tree()

        new_buf = ActiveBuffer(
            target_k=k_new,
            target_tree=t_tgt,
            cls=cls,
            hubs=dict(t2_hubs),
            cur_params=cur_p_after,
            deficits=dict(deficits),
        )
        st.apply_2step(next_k, tk, k_new, new_buf.current_tree(), a_sw, b_sw, e1, e2_full)
        buffers.insert(s, new_buf)
        next_k += 1
        verify_current_state(f"CaseC_{cls}_s{s}_M{st.m}")

    assert not buffers, f"Unretired buffers remaining at end: {buffers}"
    return st, tel


# ---------------------------------------------------------------------------
# 6. Mandatory Verification Suites (1 through 5)
# ---------------------------------------------------------------------------


def suite1_negative_controls() -> int:
    """Suite 1: 6 adversarial negative-control mutations on a valid n=7 decomposition."""
    # Construct valid K_7 = S_2 (+) ... (+) S_6 (+) S(2,0,2)? Even simpler: canonical star K_7!
    st7 = PackingState.star_prefix(7)
    seq7 = dict(st7.trees)
    edges7 = {k: sorted(es) for k, es in st7.color_edges.items()}
    ok, errs = verify_decomposition_from_scratch(7, seq7, edges7)
    assert ok, f"Baseline n=7 failed: {errs}"

    checks = 0

    def must_reject(mut_t: Mapping[int, T3Tree], mut_e: Mapping[int, List[Edge]], substr: str, desc: str) -> None:
        nonlocal checks
        ok_m, errs_m = verify_decomposition_from_scratch(7, mut_t, mut_e)
        assert not ok_m, f"NEGATIVE CONTROL FALSELY PASSED: {desc}"
        joined = " | ".join(errs_m).lower()
        assert substr.lower() in joined, f"NEGATIVE CONTROL [{desc}] wrong reason: expected {substr!r}, got {errs_m}"
        checks += 1

    # 1. Edge collision between T_2 and T_3
    m1 = {k: list(es) for k, es in edges7.items()}
    m1[3][0] = m1[2][0]
    must_reject(seq7, m1, "collision", "edge collision between T_2 and T_3")

    # 2. Cross-tree edge swap between T_5 and T_7
    m2 = {k: list(es) for k, es in edges7.items()}
    m2[5][0], m2[7][0] = m2[7][0], m2[5][0]
    ok_m2, errs_m2 = verify_decomposition_from_scratch(7, seq7, m2)
    assert not ok_m2
    j2 = " | ".join(errs_m2).lower()
    assert any(kw in j2 for kw in ("disconnected", "wrong tree isomorphism class", "active vertices")), errs_m2
    checks += 1

    # 3. Wrong target shape: request S(2, 1, 1) instead of S_7
    t3 = dict(seq7)
    t3[7] = T3Tree(7, "T", 2, 1, 1)
    must_reject(t3, edges7, "wrong tree isomorphism class", "shape mismatch S_7 vs S(2,1,1)")

    # 4. Missing edge in T_7
    m4 = {k: list(es) for k, es in edges7.items()}
    m4[7].pop()
    must_reject(seq7, m4, "expected 6 edges", "missing edge in T_7")

    # 5. Cycle C_3 in T_4 (3 disjoint edges forming a triangle on 3 vertices {0, 3, 4}, avoiding T_2, T_3!)
    m5 = {k: list(es) for k, es in edges7.items()}
    # Swap out {0,4},{3,4} from T_5 (which owns {(0,4),(1,4),(2,4),(3,4)}) so T_4's triangle has ZERO collision with T_2, T_3!
    m5[4] = [(0, 3), (3, 4), (0, 4)]
    m5[5] = [(1, 4), (2, 4), (1, 3), (2, 3)]
    must_reject(seq7, m5, "expected 4 active vertices", "triangle C_3 in T_4")

    # 6. Self-loop in T_2
    m6 = {k: list(es) for k, es in edges7.items()}
    m6[2] = [(0, 0)]
    must_reject(seq7, m6, "invalid/loop edge", "self-loop in T_2")

    return checks


def suite2_exact_fraction_thresholds() -> Dict[str, Any]:
    """Suite 2: Exact `fractions.Fraction` proofs of all polynomial & integer thresholds
    for Theorem A, Theorem B, and Zero-Gap Theorem D (zero floating-point arithmetic!).
    """
    # 2a. Theorem A: exact m_0(alpha) = ceil((6.5 - 4*alpha)/(0.5 - alpha))
    def m0_thm_a(alpha: Fraction) -> int:
        num = Fraction(13, 2) - 4 * alpha
        den = Fraction(1, 2) - alpha
        val = num / den
        return (val.numerator + val.denominator - 1) // val.denominator

    m0_035 = m0_thm_a(Fraction(7, 20))
    m0_040 = m0_thm_a(Fraction(2, 5))
    assert m0_035 == 34, f"Expected m_0(0.35)=34, got {m0_035}"
    assert m0_040 == 49, f"Expected m_0(0.40)=49, got {m0_040}"
    # Verify exact Corollary A' threshold: max(p_k, q_k, r_k) <= (7/20)*(k - 3) for all k >= 41 (and (k-1)/3 <= (7/20)*(k-3) for k >= 43)
    for k in range(41, 500):
        tk = stacked_cor_a_prime_tree(k)
        assert Fraction(max(tk.p, tk.q, tk.r)) <= Fraction(7, 20) * (k - 3)
    for k in range(43, 500):
        assert Fraction(k - 1, 3) <= Fraction(7, 20) * (k - 3)

    # 2b. Theorem B: exact polynomial (m^2 - 324*m + 235)/80 > 0 for all m >= 324 + direct m = 323 (+2.5 > 0)
    def f_thm_b(m: int, t: int) -> Fraction:
        return Fraction(1, 4) * m * t - Fraction(5, 4) * t * t - 3 * m + Fraction(9, 2) * t + 8

    for m in range(324, 1500):
        poly_b = Fraction(m * m - 324 * m + 235, 80)
        assert poly_b > 0
        assert f_thm_b(m, m // 10) - Fraction(3, 2) * m >= poly_b > 0
    assert f_thm_b(323, 32) - Fraction(3, 2) * 323 == Fraction(5, 2) > 0
    assert f_thm_b(322, 32) - Fraction(3, 2) * 322 == Fraction(-1, 1) < 0

    # 2c. Zero-Gap Theorem D: exact polynomial (1/80)*M^2 - (2383/80)*M - (941/20) and h^2 - 13h + 14 > 4M
    def rhs_thm_d_exact_W(M: int) -> Fraction:
        W = M // 5
        return Fraction(1, 8) * M * W - Fraction(5, 16) * W * W + Fraction(277, 16) * W - Fraction(133, 4) * M - 33

    def poly_thm_d(M: int) -> Fraction:
        return Fraction(1, 80) * M * M - Fraction(2383, 80) * M - Fraction(941, 20)

    def min_h_from_poly(M: int) -> int:
        g_M = poly_thm_d(M) / Fraction(M, 2)  # exact rational g(M) = (1/40)M - 2383/40 - 941/(10M)
        return (g_M.numerator // g_M.denominator) + 1  # floor(g(M)) + 1

    # Confirm exact boundary: M = 11,023 fails; M = 11,024 passes; 0 floor-dips across [11,024, 15,000]!
    h_11023 = min_h_from_poly(11023)
    assert h_11023 * h_11023 - 13 * h_11023 + 14 <= 4 * 11023, f"Expected 11023 to fail: h={h_11023}"
    h_11024 = min_h_from_poly(11024)
    assert h_11024 == 217 and h_11024 * h_11024 - 13 * h_11024 + 14 == 44282 > 4 * 11024

    for M in range(11024, 15001):
        assert rhs_thm_d_exact_W(M) >= poly_thm_d(M)
        h = min_h_from_poly(M)
        assert h * h - 13 * h + 14 > 4 * M, f"Floor-dip failure at M={M}: h={h}"

    # Confirm asymptotic crossing at M = 11,070: g(11070) > (13 + sqrt(16*11070 + 113))/2
    g_11070 = poly_thm_d(11070) / Fraction(11070, 2)
    # Exact rational check without sqrt: (2*g(11070) - 13)^2 > 16*11070 + 113
    assert (2 * g_11070 - 13) ** 2 > 16 * 11070 + 113

    return {
        "m0_035": m0_035,
        "m0_040": m0_040,
        "thm_b_m0": 324,
        "thm_d_m0": 11024,
        "thm_d_h_at_m0": h_11024,
        "thm_d_checked_range": (11024, 15000),
    }


def _build_cor_a_prime_base(n_base: int) -> PackingState:
    """Build exact 2-degenerate decomposition of K_{n_base} for Corollary A' (pure Lemma 7 + Lemma 6)."""
    st = PackingState.star_prefix(3)
    seq = {k: stacked_cor_a_prime_tree(k) for k in range(2, n_base + 1)}
    # Base steps up to m=4 (even n_base) or m=5 (odd n_base)
    start_m = 4 if n_base % 2 == 0 else 5
    while st.m < start_m:
        m = st.m
        tk = seq[m + 1]
        ell = st.ell()
        verts = sorted(range(m), key=lambda v: (-ell[v], v))
        if tk.kind == "D":
            u = verts[0]
            w, c = st.leaf_out[u][0]
            es = {_edge(m, u), _edge(u, w)} | {_edge(m, x) for x in range(m) if x != u and x != w}
            st.apply_1step(m + 1, tk, [(c, u)], es)
        else:
            # P_5 = S(1,0,1) at m=4: hub-rooted using leaf-arc uc -> u2 and 1 leaf at u2
            done = False
            for uc in verts:
                for u2, c0 in st.leaf_out[uc]:
                    M2 = [(w, c) for (w, c) in st.leaf_out[u2] if w != uc and c != c0]
                    if M2:
                        w2, c2 = M2[0]
                        es = {_edge(m, uc), _edge(uc, u2), _edge(u2, w2)} | {
                            _edge(m, x) for x in range(m) if x not in {uc, u2, w2}
                        }
                        st.apply_1step(m + 1, tk, [(c0, uc), (c2, u2)], es)
                        done = True
                        break
                if done:
                    break
            assert done

    while st.m < n_base:
        m = st.m
        t1, t2 = seq[m + 1], seq[m + 2]
        ell = st.ell()
        verts = sorted(range(m), key=lambda v: (-ell[v], v))
        arc_lookup = {(vc, u2): c0 for vc in verts for (u2, c0) in st.leaf_out[vc]}
        mode = (
            ("CASE1_C1" if t1.p >= t1.q else "CASE1_C2")
            if t1.q >= t2.q
            else ("CASE2_C1" if t2.p >= t2.q else "CASE2_C2")
        )
        # Try preferred Lemma 7 mode first, then alternate mode/choice for tiny m (e.g. m=5: S(1,1,1)+S(2,1,1))
        mode_order = [mode] + [
            cand for cand in ("CASE1_C1", "CASE1_C2", "CASE2_C1", "CASE2_C2") if cand != mode
        ]
        found = None
        for cur_mode in mode_order:
            if cur_mode.startswith("CASE1"):
                for i in range(len(verts)):
                    for j in range(len(verts)):
                        if i == j:
                            continue
                        found = execute_lemma7_pair(
                            st, t1, t2, verts[i], verts[j], cur_mode, None, require_pure_lemma6=(m >= 6)
                        )
                        if found is not None:
                            break
                    if found is not None:
                        break
            else:
                for vc in verts:
                    for u2 in verts:
                        if vc != u2 and (vc, u2) in arc_lookup:
                            found = execute_lemma7_pair(
                                st, t1, t2, u2, vc, cur_mode, arc_lookup[(vc, u2)], require_pure_lemma6=(m >= 6)
                            )
                            if found is not None:
                                break
                    if found is not None:
                        break
            if found is not None:
                break
        assert found is not None, f"Cor A' base build failed at m={m}"
        st.apply_2step(m + 1, t1, m + 2, t2, found[0], found[1], found[2], found[3])
    return st


def suite3_cor_a_prime_thm_a_thm_b(*, cross_check: bool, stats: Dict[str, int]) -> Dict[str, Any]:
    """Suite 3: All 43 finite Corollary A' bases (n = 2..44) + Verbatim Theorem A (0.35 & 0.40) + Theorem B (K_324->K_332)."""
    # 3a. Build & verify all 43 finite bases n = 2..44 (spine degeneracy <= 2!)
    max_deg_bases = 0
    bases: Dict[int, PackingState] = {}
    for n_b in range(2, 45):
        if n_b <= 3:
            st = PackingState.star_prefix(n_b)
        else:
            st = _build_cor_a_prime_base(n_b)
        check_packing_both(n_b, st.trees, st.color_edges, cross_check=cross_check, stats=stats, ctx=f"CorA_base_K{n_b}")
        deg, _ = compute_spine_degeneracy(n_b, st.color_edges)
        assert deg <= 2, f"Base K_{n_b} spine degeneracy {deg} > 2!"
        max_deg_bases = max(max_deg_bases, deg)
        if n_b in (42, 43):
            bases[n_b] = st

    # 3b. Verbatim Theorem A (alpha = 0.35, EXACT integer L_{0.35}(m) = (7*(m-1))//20 + 2, PURE Lemma 6):
    #     K_42 -> K_120 AND K_43 -> K_119!
    cor_a_min_h: Dict[str, int] = {}
    for n_b, n_t in [(42, 120), (43, 119)]:
        st = bases[n_b].copy()
        min_h = 999
        while st.m < n_t:
            m = st.m
            L_m = (7 * (m - 1)) // 20 + 2
            ell = st.ell()
            H_m = sorted([v for v in range(m) if ell[v] >= L_m], key=lambda v: (-ell[v], v))
            min_h = min(min_h, len(H_m))
            assert len(H_m) >= 4
            t1, t2 = stacked_cor_a_prime_tree(m + 1), stacked_cor_a_prime_tree(m + 2)
            mode = (
                ("CASE1_C1" if t1.p >= t1.q else "CASE1_C2")
                if t1.q >= t2.q
                else ("CASE2_C1" if t2.p >= t2.q else "CASE2_C2")
            )
            found = None
            if mode.startswith("CASE1"):
                found = execute_lemma7_pair(st, t1, t2, H_m[0], H_m[1], mode, None, require_pure_lemma6=True)
            else:
                H_set = set(H_m)
                for vc in H_m:
                    for u2, c0 in st.leaf_out[vc]:
                        if u2 in H_set:
                            found = execute_lemma7_pair(st, t1, t2, u2, vc, mode, c0, require_pure_lemma6=True)
                            if found is not None:
                                break
                    if found is not None:
                        break
            assert found is not None, f"Verbatim Theorem A (0.35) failed at m={m}"
            st.apply_2step(m + 1, t1, m + 2, t2, found[0], found[1], found[2], found[3])
        check_packing_both(n_t, st.trees, st.color_edges, cross_check=cross_check, stats=stats, ctx=f"ThmA_0.35_K{n_b}_K{n_t}")
        deg, _ = compute_spine_degeneracy(n_t, st.color_edges)
        assert deg <= 2
        cor_a_min_h[f"K_{n_b}->K_{n_t}"] = min_h

    # 3c. Verbatim Theorem A (alpha = 0.40, L_{0.40}(m) = (2*(m-1))//5 + 2): K_50 -> K_66 (from star base!)
    st50 = PackingState.star_prefix(50)
    rng_a = random.Random(202612301)
    while st50.m < 66:
        m = st50.m
        L_m = (2 * (m - 1)) // 5 + 2
        ell = st50.ell()
        H_m = sorted([v for v in range(m) if ell[v] >= L_m], key=lambda v: (-ell[v], v))
        assert len(H_m) >= 4
        c1 = [t for t in all_t3_trees(m + 1) if t.kind == "T" and 5 * max(t.p, t.q, t.r) <= 2 * (m - 2)]
        c2 = [t for t in all_t3_trees(m + 2) if t.kind == "T" and 5 * max(t.p, t.q, t.r) <= 2 * (m - 1)]
        t1, t2 = rng_a.choice(c1), rng_a.choice(c2)
        mode = (
            ("CASE1_C1" if t1.p >= t1.q else "CASE1_C2")
            if t1.q >= t2.q
            else ("CASE2_C1" if t2.p >= t2.q else "CASE2_C2")
        )
        found = None
        if mode.startswith("CASE1"):
            found = execute_lemma7_pair(st50, t1, t2, H_m[0], H_m[1], mode, None, require_pure_lemma6=True)
        else:
            H_set = set(H_m)
            for vc in H_m:
                for u2, c0 in st50.leaf_out[vc]:
                    if u2 in H_set:
                        found = execute_lemma7_pair(st50, t1, t2, u2, vc, mode, c0, require_pure_lemma6=True)
                        if found is not None:
                            break
                if found is not None:
                    break
        assert found is not None
        st50.apply_2step(m + 1, t1, m + 2, t2, found[0], found[1], found[2], found[3])
    check_packing_both(66, st50.trees, st50.color_edges, cross_check=cross_check, stats=stats, ctx="ThmA_0.40_K50_K66")
    deg66, _ = compute_spine_degeneracy(66, st50.color_edges)
    assert deg66 <= 2

    # 3d. Verbatim Theorem B (alpha = 0.50, L_{1/2}(m) = (m+3)//2): K_324 -> K_332 from star base!
    #     Tests extreme q=0, q=floor((k-3)/2), and balanced pairs + verifies exact young-vertex invariant!
    st324 = PackingState.star_prefix(324)
    thm_b_pairs = [
        # (q=0, q=0) -> Case 1 Choice 1
        (T3Tree(325, "T", 161, 0, 161), T3Tree(326, "T", 162, 0, 161)),
        # (q=0, q=half) -> Case 2 Choice 1
        (T3Tree(327, "T", 162, 0, 162), T3Tree(328, "T", 82, 162, 81)),
        # (q=half, q=0) -> Case 1 Choice 2
        (T3Tree(329, "T", 82, 163, 81), T3Tree(330, "T", 164, 0, 163)),
        # (balanced, q=half) -> Case 2 Choice 2
        (T3Tree(331, "T", 110, 109, 109), T3Tree(332, "T", 83, 164, 82)),
    ]
    for t1, t2 in thm_b_pairs:
        m = st324.m
        L_m = (m + 3) // 2
        ell = st324.ell()
        # Verify exact Theorem B youngest-vertex invariant for all 0 <= i <= m // 10!
        for i in range(m // 10 + 1):
            va, vb = m - 1 - 2 * i, m - 2 - 2 * i
            assert Fraction(ell[va] + ell[vb]) <= Fraction(3, 4) * m + Fraction(5, 2) * i - Fraction(9, 4)
        H_m = sorted([v for v in range(m) if ell[v] >= L_m], key=lambda v: (-ell[v], v))
        assert len(H_m) >= 4
        mode = (
            ("CASE1_C1" if t1.p >= t1.q else "CASE1_C2")
            if t1.q >= t2.q
            else ("CASE2_C1" if t2.p >= t2.q else "CASE2_C2")
        )
        found = None
        if mode.startswith("CASE1"):
            found = execute_lemma7_pair(st324, t1, t2, H_m[0], H_m[1], mode, None, require_pure_lemma6=True)
        else:
            H_set = set(H_m)
            for vc in H_m:
                for u2, c0 in st324.leaf_out[vc]:
                    if u2 in H_set:
                        found = execute_lemma7_pair(st324, t1, t2, u2, vc, mode, c0, require_pure_lemma6=True)
                        if found is not None:
                            break
                if found is not None:
                    break
        assert found is not None, f"Theorem B step failed at m={m}"
        st324.apply_2step(m + 1, t1, m + 2, t2, found[0], found[1], found[2], found[3])
    check_packing_both(332, st324.trees, st324.color_edges, cross_check=cross_check, stats=stats, ctx="ThmB_K324_K332")

    return {"bases_verified": 43, "max_base_degen": max_deg_bases, "cor_a_min_h": cor_a_min_h}


def suite4_theorem_d_building_blocks(*, cross_check: bool, stats: Dict[str, int]) -> Dict[str, Any]:
    """Suite 4: Systematic verification of Lemmas 9, 12, 13a, 13b, and 14(1)-(2)."""
    counts: Dict[str, int] = Counter()

    # 4a. Lemma 9 (Class D x D, exhaustive at m = 12, plus s = 0..4 slack check at m = 24)
    st12 = PackingState.star_prefix(12)
    d1s = [t for t in all_t3_trees(13) if t.kind == "D"]
    d2s = [t for t in all_t3_trees(14) if t.kind == "D"]
    for t1 in d1s:
        for t2 in d2s:
            res = execute_lemma9_double_star_pair(st12, t1, t2, 0)
            assert res is not None
            st_cp = st12.copy()
            st_cp.apply_2step(13, t1, 14, t2, res[0], res[1], res[2], res[3])
            el = st_cp.ell()
            assert el[12] + el[13] <= 12 // 2
            check_packing_both(14, st_cp.trees, st_cp.color_edges, cross_check=cross_check, stats=stats, ctx=f"L9_{t1.label()}_{t2.label()}")
            counts["L9_" + res[4]["case"]] += 1

    # 4b. Lemma 12 (Class Q x Q, exhaustive at m = 16, hitting Q1 & Q2 and both subcases)
    st16 = PackingState.star_prefix(16)
    q1s = [t for t in all_t3_trees(17) if t.t3_class() == "Q"]
    q2s = [t for t in all_t3_trees(18) if t.t3_class() == "Q"]
    for t1 in q1s:
        for t2 in q2s:
            res = execute_lemma12_q_pair(st16, t1, t2.p, t2.q, t2.r, 0, 1, require_pure_lemma6=True)
            assert res is not None
            st_cp = st16.copy()
            st_cp.apply_2step(17, t1, 18, t2, res[0], res[1], res[2], res[3])
            el = st_cp.ell()
            assert Fraction(el[16] + el[17]) <= Fraction(3, 4) * 16 + Fraction(1, 4)
            check_packing_both(18, st_cp.trees, st_cp.color_edges, cross_check=cross_check, stats=stats, ctx=f"L12_{t1.label()}_{t2.label()}")
            counts["L12_" + res[4]["case"]] += 1

    # 4c. Lemma 13a (Class P_Q x P_Q, exhaustive at m = 16, hitting P1 & P2)
    pq1s = [t for t in all_t3_trees(17) if t.t3_class() == "PQ"]
    pq2s = [t for t in all_t3_trees(18) if t.t3_class() == "PQ"]
    # Leaf-arc 0 -> 1 in star prefix (color 2)
    for t1 in pq1s:
        for t2 in pq2s:
            res = execute_lemma13a_pq_pair(st16, t1, t2.p, t2.q, t2.r, 0, 1, 2, require_pure_lemma6=True)
            assert res is not None
            st_cp = st16.copy()
            st_cp.apply_2step(17, t1, 18, t2, res[0], res[1], res[2], res[3])
            el = st_cp.ell()
            assert Fraction(el[16] + el[17]) <= Fraction(3, 4) * 16 + Fraction(5, 4)
            check_packing_both(18, st_cp.trees, st_cp.color_edges, cross_check=cross_check, stats=stats, ctx=f"L13a_{t1.label()}_{t2.label()}")
            counts["L13a_" + res[4]["case"]] += 1

    # 4d. Lemma 13b (Class P_R x P_R at m = 24, hitting R1, R2 with c_0 == c_1 AND c_0 != c_1, and R3!)
    st24 = PackingState.star_prefix(24)
    # In star prefix K_24:
    #   - Same color c_0 = c_1 = 24: 0 -> 23 <- 1? Wait: vertex 23 has ell = 0!
    #     Use u2 = 10 (ell = 13): vertices 0 and 1 are BOTH leaves of S_11 centered at 10 (color 11)!
    #     So 0 -11-> 10 <-11- 1 has c_0 == c_1 == 11, AND ell(0)=23, ell(1)=23, ell(10)=13 (>= 12)!
    #   - Distinct colors c_0 != c_1: 0 -3-> 2 <-4- 3? Wait: 0 -> 2 (color 3), 1 -> 2 (color 3), 2 -> 3 (color 4)!
    #     For u2 = 3 (ell = 20): 0 -4-> 3 <-4- 1 (same color 4). To get c_0 != c_1, take a K_24 with 1 Lemma-7 step
    #     or use u1=0, u2=2, v1=3? In star prefix, edge {3, 2} is color 4 with 2 a leaf of 3, NOT 3 a leaf of 2.
    #     Use Cor A' base K_24 (rich leaf-arcs!) for c_0 != c_1, and star prefix K_24 for c_0 == c_1!
    st24_bal = _build_cor_a_prime_base(24)
    # Find a distinct-color 2-in-star on high-ell vertices of st24_bal
    ell_b = st24_bal.ell()
    H_b = sorted(range(24), key=lambda v: (-ell_b[v], v))[:12]
    H_b_set = set(H_b)
    diff_star = None
    in_b: Dict[int, List[Tuple[int, int]]] = {}
    for u in H_b:
        for w, col in st24_bal.leaf_out[u]:
            if w in H_b_set:
                in_b.setdefault(w, []).append((u, col))
    for u2, srcs in in_b.items():
        for i in range(len(srcs)):
            for j in range(i + 1, len(srcs)):
                if srcs[i][1] != srcs[j][1]:
                    diff_star = (srcs[i][0], u2, srcs[j][0], srcs[i][1], srcs[j][1])
                    break
            if diff_star:
                break
        if diff_star:
            break
    assert diff_star is not None

    pr_test_pairs = [
        # R1 (p'_2 >= p_1 + 1)
        (T3Tree(25, "T", 12, 2, 8), T3Tree(26, "T", 14, 1, 8)),
        (T3Tree(25, "T", 12, 0, 10), T3Tree(26, "T", 16, 0, 7)),
        # R2 (p_1 >= p'_2 + 1) -> tested on BOTH c_0 == c_1 (star prefix) AND c_0 != c_1 (bal base)!
        (T3Tree(25, "T", 15, 2, 5), T3Tree(26, "T", 13, 4, 6)),
        (T3Tree(25, "T", 14, 0, 8), T3Tree(26, "T", 12, 0, 11)),
        # R3 (p_1 == p'_2, both q_1 >= q_2 and q_2 > q_1)
        (T3Tree(25, "T", 13, 4, 5), T3Tree(26, "T", 13, 2, 8)),
        (T3Tree(25, "T", 13, 2, 7), T3Tree(26, "T", 13, 4, 6)),
    ]
    for t1, t2 in pr_test_pairs:
        # Star prefix with u1=0, u2=6, v1=1, c0=c1=7 (ell(0)=23, ell(1)=23, ell(6)=17!)
        res_same = execute_lemma13b_pr_pair(st24, t1, t2.p, t2.q, t2.r, 0, 6, 1, 7, 7, require_pure_lemma6=True)
        assert res_same is not None
        st_cp = st24.copy()
        st_cp.apply_2step(25, t1, 26, t2, res_same[0], res_same[1], res_same[2], res_same[3])
        check_packing_both(26, st_cp.trees, st_cp.color_edges, cross_check=cross_check, stats=stats, ctx=f"L13b_same_{t1.label()}_{t2.label()}")
        tag_c = res_same[4]["case"] + ("_c0eqc1" if res_same[4]["c0_eq_c1"] else "")
        counts["L13b_" + tag_c] += 1

        # Bal base with distinct-color 2-in-star (c_0 != c_1)
        u1, u2, v1, c0, c1 = diff_star
        res_diff = execute_lemma13b_pr_pair(st24_bal, t1, t2.p, t2.q, t2.r, u1, u2, v1, c0, c1, require_pure_lemma6=True)
        assert res_diff is not None
        st_cp2 = st24_bal.copy()
        st_cp2.apply_2step(25, t1, 26, t2, res_diff[0], res_diff[1], res_diff[2], res_diff[3])
        check_packing_both(26, st_cp2.trees, st_cp2.color_edges, cross_check=cross_check, stats=stats, ctx=f"L13b_diff_{t1.label()}_{t2.label()}")
        counts["L13b_" + res_diff[4]["case"] + "_diff"] += 1

    # 4e. Lemma 14(1)-(2): systematic parity-safe reductions + adversarial Class B Case 1 split-peel (m'=30, s=3)!
    red_cnt = 0
    for k_tgt in range(20, 41, 2):
        for tk in all_t3_trees(k_tgt):
            if tk.kind == "S":
                continue
            for kp in range(17, k_tgt + 1):
                parity_safe_reduce(tk, kp)
                red_cnt += 1
    counts["L14_reductions"] = red_cnt

    # Adversarial Class B Case 1 split-peel test from verifier audit #86:
    # m' = 30, s = 3, T_1 = S(14, 13, 1), T''_2 = S(16, 0, 16) (order 35), with 3 omitted vertices z_1, z_2, z_3!
    st33 = PackingState.star_prefix(33)
    t1_adv = T3Tree(31, "T", 14, 13, 1)
    omit3 = {30, 31, 32}  # 3 omitted vertices -> m' = 30!
    H30 = [v for v in range(30)]
    res_adv = solve_relaxed_class_b_with_slack(
        st33, t1_adv, 16, 0, 16, 3, H30, omit_verts=omit3, forbid_colors=set(), require_pure_lemma6=True
    )
    assert res_adv is not None and res_adv[4]["b_branch"] == "B_Case1_split_peel"
    assert len(set(res_adv[4]["peel_hubs"])) == 2, "Expected split-peel across BOTH a and b!"
    # Attach the 3 peeled leaves to z_1, z_2, z_3 and verify T''_2 = S(16, 0, 16) directly!
    a_adv, b_adv = 33, 34
    e2_full = set(res_adv[3])
    for z_v, x_v in zip(sorted(omit3), res_adv[4]["peel_hubs"]):
        e2_full.add(_edge(x_v, z_v))
    # Verify e2_full is isomorphic to S(16, 0, 16) (order 35)
    v_e2 = sorted({v for e in e2_full for v in e})
    assert len(v_e2) == 35 and len(e2_full) == 34
    v_map = {v: i for i, v in enumerate(v_e2)}
    local_e2 = [_edge(v_map[u], v_map[v]) for u, v in e2_full]
    assert _canonical_ahu_code(35, local_e2) == _canonical_ahu_code(35, T3Tree(35, "T", 16, 0, 16).canonical_0based_edges())
    counts["L14_B_adv_m30_s3_split_peel"] = 1

    return dict(counts)


def suite5_end_to_end_5buffer_replay(
    *,
    seed: int = 20261230,
    cross_check: bool = False,
    stats: Dict[str, int],
) -> Dict[str, Any]:
    """Suite 5: 10 deterministic/adversarial & random end-to-end Simultaneous 5-Buffer Skip-Over
    replays (K_42 -> K_75), exercising ALL 5 classes, simultaneous r = 5 buffers, ALL ranks s = 0..4,
    Case R2 with c_0 = c_1, Class B split-peel, and Universal Reservoir {1, 2}!
    """
    base42 = PackingState.star_prefix(42)
    rng = random.Random(seed)

    def make_tree_of_class(k: int, cls: str, *, extreme: bool = False) -> T3Tree:
        if cls == "S":
            return T3Tree(k, "S", k - 1)
        if cls == "D":
            if extreme:
                b = (k - 2) // 2
                return T3Tree(k, "D", (k - 2) - b, b)
            cands = [t for t in all_t3_trees(k) if t.kind == "D"]
            return rng.choice(cands)
        if cls == "B" and extreme:
            # Force adversarial (p=half, q=0, r=S-half) or (half, S-half-1, 1) to stress Class B split-peel!
            S = k - 3
            half = S // 2
            if k % 2 == 1:
                return T3Tree(k, "T", half, 0, S - half)
            return T3Tree(k, "T", half, S - half - 1, 1)
        cands = [t for t in all_t3_trees(k) if t.t3_class() == cls]
        return rng.choice(cands)

    # Trial 0: Crafted adversarial stress sequence hitting:
    #   - r = 5 simultaneous buffers (D, B, Q, PQ, PR all open at once!)
    #   - ALL insertion ranks s = 0, 1, 2, 3, 4
    #   - Class B Case 1 split-peel (extreme S(half, half-1, 1) paired with S(half, 0, half))
    #   - Class PR Case R2 with c_0 = c_1 (high p_1 paired with lower p'_2)
    #   - Final unpaired trees in ALL 5 classes (including Class B spending reservoir {0, 1}!)
    crafted_0_classes = [
        # Open all 5 classes with staggered partner order so ranks 0, 1, 2, 3, 4 ALL hit!
        "D", "B", "Q", "PQ", "PR",       # 43..47: opens 5 buffers! (first D has rank 0, then B, Q, PQ, PR)
        "S",                             # 48: Star while r = 5 buffers active!
        "PR", "PQ", "Q", "B", "D",       # 49..53: closes PR(47->49 s=0), PQ(46->50 s=0), Q(45->51), B(44->52), D(43->53)
        # Second wave with reverse closing order to hit s = 0, 1, 2, 3, 4!
        "B", "D", "PR", "Q", "PQ",       # 54..58: open B, D, PR, Q, PQ
        "B", "D", "PR", "Q", "PQ",       # 59..63: close in exact FIFO order -> s = 0, 1, 2, 3, 4!!
        # Third wave: explicit PR R2 (p_1 > p'_2) + B split-peel + final unpaired in ALL 5 classes!
        "PR", "B", "PR", "B",            # 64..67
        "S", "D", "Q", "PQ", "PR", "B",  # 68..73: final unpaired D, Q, PQ, PR, and B (reservoir {0, 1}!)
        "S", "S",                        # 74..75
    ]
    seq0: Dict[int, T3Tree] = {}
    for idx, cls in enumerate(crafted_0_classes):
        k = 43 + idx
        if k == 64:
            # High p_1 in PR (order 64 -> sum 61, p=39, q=1, r=21)
            seq0[k] = T3Tree(k, "T", 39, 1, 21)
        elif k == 66:
            # Lower p_2 in PR (order 66 -> sum 63, p=32, q=10, r=21) -> forces Case R2 (p_1 >= p'_2 + 1)!
            seq0[k] = T3Tree(k, "T", 32, 10, 21)
        elif k == 54:
            seq0[k] = T3Tree(k, "T", 25, 24, 2)  # B with large q_1
        elif k == 59:
            seq0[k] = T3Tree(k, "T", 28, 0, 28)  # B with q''_2 = 0 <= q_1 -> forces Case 1 split-peel!
        else:
            seq0[k] = make_tree_of_class(k, cls, extreme=(cls in ("D", "B")))

    # Trial 1: Crafted to hit reservoir B with q = 0 (hub-rooted via untouched T_2 = {0, 1}) + all 5 classes
    seq1 = dict(seq0)
    seq1[73] = T3Tree(73, "T", 35, 0, 35)  # final unpaired B with q = 0!

    trials: List[Tuple[str, Dict[int, T3Tree]]] = [
        ("crafted_5buf_all_ranks_res_center", seq0),
        ("crafted_5buf_all_ranks_res_q0_hub", seq1),
    ]
    # Trials 2..9: 8 reproducible random zero-gap T_3 sequences (K_42 -> K_75) covering all 6 classes uniformly!
    all_cls = ["S", "D", "B", "Q", "PQ", "PR"]
    for t_idx in range(8):
        seq_r: Dict[int, T3Tree] = {}
        for k in range(43, 76):
            cls = rng.choice(all_cls)
            seq_r[k] = make_tree_of_class(k, cls)
        trials.append((f"rand_zerogap_{t_idx}_K42_K75", seq_r))

    agg = {
        "trials": len(trials),
        "max_r": 0,
        "ranks_hit": set(),
        "classes_paired": set(),
        "r2_c0_eq_c1": False,
        "b_split_peel": False,
        "reservoir_used": False,
        "total_intermediate_verified": 0,
    }
    for name, seq in trials:
        st_fin, tel = run_simultaneous_5buffer_engine(
            base42, seq, cross_check=cross_check, stats=stats, verify_every_step=True
        )
        assert st_fin.m == 75
        # Final K_75 full decomposition verification
        check_packing_both(75, st_fin.trees, st_fin.color_edges, cross_check=cross_check, stats=stats, ctx=f"Final_{name}")
        agg["max_r"] = max(agg["max_r"], tel["max_r"])
        agg["ranks_hit"] |= tel["ranks_hit"]
        agg["classes_paired"] |= tel["classes_paired"]
        agg["r2_c0_eq_c1"] = agg["r2_c0_eq_c1"] or tel["r2_c0_eq_c1"]
        agg["b_split_peel"] = agg["b_split_peel"] or tel["b_split_peel"]
        agg["reservoir_used"] = agg["reservoir_used"] or tel["reservoir_used"]
        agg["total_intermediate_verified"] += tel["steps_verified"]

    # Mandatory coverage assertions
    assert agg["max_r"] == 5, f"Expected max_r == 5, got {agg['max_r']}"
    assert agg["ranks_hit"] == {0, 1, 2, 3, 4}, f"Missed insertion ranks: {agg['ranks_hit']}"
    assert agg["classes_paired"] == {"D", "B", "Q", "PQ", "PR"}, f"Missed classes: {agg['classes_paired']}"
    assert agg["r2_c0_eq_c1"], "Did not hit Case R2 with c_0 == c_1!"
    assert agg["b_split_peel"], "Did not hit Class B Case 1 split-peel!"
    assert agg["reservoir_used"], "Did not hit Universal Reservoir {1, 2}!"

    return agg


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Standalone zero-dependency verifier for Zero-Gap Theorem D, Corollary A', and Theorems A & B (Erdos #743)"
    )
    parser.add_argument("--seed", type=int, default=20261230, help="PRNG seed for reproducible random trials (default: 20261230)")
    parser.add_argument(
        "--cross-check",
        action="store_true",
        help="Also cross-check 100% (N/N) of all built decompositions against verify/independent_checker.py",
    )
    args = parser.parse_args()

    t_start = time.perf_counter()
    stats = {"verified": 0, "cross_checked": 0}
    print("Zero-Gap Theorem D, Corollary A', & Theorems A/B Standalone Verifier (Erdos Problem #743)")
    print("=" * 88)

    # Suite 1: Negative-control mutation tests
    t0 = time.perf_counter()
    neg_c = suite1_negative_controls()
    print(f"[PASS] Suite 1 — Negative-control mutation tests: {neg_c}/{neg_c} defective packings rejected [{time.perf_counter()-t0:.2f}s]")

    # Suite 2: Exact Fraction thresholds & polynomials
    t0 = time.perf_counter()
    s2 = suite2_exact_fraction_thresholds()
    print(
        f"[PASS] Suite 2 — Exact Fraction thresholds: Thm A m_0(0.35)={s2['m0_035']}, m_0(0.40)={s2['m0_040']}; "
        f"Thm B m_0={s2['thm_b_m0']} (+m=323 direct); Thm D M_0={s2['thm_d_m0']} (h={s2['thm_d_h_at_m0']}, "
        f"11023 fails, 0 dips in [{s2['thm_d_checked_range'][0]},{s2['thm_d_checked_range'][1]}]) [{time.perf_counter()-t0:.2f}s]"
    )

    # Suite 3: Corollary A', Theorem A, and Theorem B
    t0 = time.perf_counter()
    s3 = suite3_cor_a_prime_thm_a_thm_b(cross_check=args.cross_check, stats=stats)
    print(
        f"[PASS] Suite 3 — Corollary A' & Thm A/B: {s3['bases_verified']}/43 bases n=2..44 (max_degen={s3['max_base_degen']}), "
        f"verbatim Thm A(0.35) K_42->K_120 (min|H|={s3['cor_a_min_h']['K_42->K_120']}) & K_43->K_119 (min|H|={s3['cor_a_min_h']['K_43->K_119']}), "
        f"Thm A(0.40) K_50->K_66, Thm B K_324->K_332 [{time.perf_counter()-t0:.2f}s]"
    )

    # Suite 4: Zero-Gap Theorem D building blocks
    t0 = time.perf_counter()
    s4 = suite4_theorem_d_building_blocks(cross_check=args.cross_check, stats=stats)
    print(
        f"[PASS] Suite 4 — Theorem D building blocks: L9({s4.get('L9_D_C1',0)}+{s4.get('L9_D_C2',0)}), "
        f"L12({s4.get('L12_Q1',0)}+{s4.get('L12_Q2',0)}), L13a({s4.get('L13a_P1',0)}+{s4.get('L13a_P2',0)}), "
        f"L13b(R1/R2[c0=c1 & diff]/R3: {sum(v for k,v in s4.items() if k.startswith('L13b_'))}), "
        f"L14 reductions({s4['L14_reductions']}) + adv B(m'=30,s=3) split-peel [{time.perf_counter()-t0:.2f}s]"
    )

    # Suite 5: End-to-End Simultaneous 5-Buffer Skip-Over Replay
    t0 = time.perf_counter()
    s5 = suite5_end_to_end_5buffer_replay(seed=args.seed, cross_check=args.cross_check, stats=stats)
    print(
        f"[PASS] Suite 5 — End-to-End 5-Buffer Skip-Over (K_42->K_75, {s5['trials']} trials, seed={args.seed}): "
        f"max_r={s5['max_r']}, ranks={sorted(s5['ranks_hit'])}, classes={sorted(s5['classes_paired'])}, "
        f"c0==c1={s5['r2_c0_eq_c1']}, B_split_peel={s5['b_split_peel']}, reservoir={s5['reservoir_used']} "
        f"({s5['total_intermediate_verified']} intermediate + {s5['trials']} final decompositions) [{time.perf_counter()-t0:.2f}s]"
    )

    if args.cross_check:
        assert stats["cross_checked"] == stats["verified"], (
            f"Silent skip detected: cross_checked={stats['cross_checked']} != verified={stats['verified']}"
        )
        print(
            f"[PASS] Cross-check against verify/independent_checker.py: "
            f"{stats['cross_checked']}/{stats['verified']} (100% PASS, zero skips)"
        )

    print("=" * 88)
    print(
        f"ALL CHECKS PASSED ({neg_c} negative controls + {s4['L14_reductions']} exact reductions + "
        f"{stats['verified']} verified K_m decompositions) in {time.perf_counter() - t_start:.2f}s."
    )


if __name__ == "__main__":
    main()
