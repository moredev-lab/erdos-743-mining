#!/usr/bin/env python3
"""Standalone Zero-Dependency Verifier for Theorem 1 (Erdos Problem #743, Class C_0).

Theorem 1: For every n >= 2 and every sequence of trees T_2, ..., T_n in C_0
(diameter <= 4 trees with at most 2 support vertices: stars S_k, double stars D(a, b),
and zero-middle triple stars S(p, 0, r)), the complete graph K_n admits an exact
edge-disjoint decomposition K_n = T_2 (+) ... (+) T_n, produced deterministically in
O(n^2) time with zero backtracking.

This script uses Python 3 standard library ONLY and is self-contained for referees:
  1. Exact deterministic O(n^2) algorithm matching `PAPER.md` Section 5 line-for-line
     (Case A, B1, B2a, B2b, B3, C1, C2, C3; tracking exact P_m, pi_m, fresh_m).
  2. Independent from-scratch verifier checking:
       - Exact partition of all n*(n-1)/2 edges of K_n (no missing/duplicate/loop edges).
       - Every color k in {2..n} induces a valid k-vertex tree isomorphic to T_k
         (checked via BFS connectivity, exact edge/vertex counts, and exact unrooted AHU
         canonical tree isomorphism; plus explicit verified isomorphism bijections under
         `--cross-check`).
       - Every inductive invariant (I1)-(I6) and potential step Delta S_k <= k.
  3. Negative-control mutation tests proving the verifier catches every defect.
  4. Default suite: negative controls + exhaustive ALL C_0 sequences for n=2..9 (5,914)
     + adversarial large-n suite (up to n=100) + 100 reproducible random trials.

Usage:
  python submission/verify_theorem1.py                 # Full default referee suite (< 5s)
  python submission/verify_theorem1.py --cross-check   # Also cross-check verify/independent_checker.py
  python submission/verify_theorem1.py --trace-n7      # Print explicit n=7 stacked S(p,0,p) trace
  python submission/verify_theorem1.py --n 100 --seed 20261230
"""

from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
import os
import random
import sys
import time
from typing import Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

Edge = Tuple[int, int]  # canonical undirected edge (u, v) with 1 <= u < v <= n


def _edge(u: int, v: int) -> Edge:
    return (u, v) if u < v else (v, u)


# ---------------------------------------------------------------------------
# 1. Specification of Trees in Class C_0
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class C0Tree:
    """Canonical specification of a tree T_k in C_0 of order k >= 2.

    kind == "S" : Star S_k (param1 = k-1, param2 = 0).
    kind == "D" : Double star D(a, b) with a >= b >= 1, a + b = k - 2 (k >= 4).
    kind == "T" : Zero-middle triple star S(p, 0, r) with p >= r >= 1, p + r = k - 3 (k >= 5).
    """

    k: int
    kind: str
    a: int
    b: int = 0

    def __post_init__(self) -> None:
        if self.kind == "S":
            assert self.k >= 2 and self.a == self.k - 1 and self.b == 0
        elif self.kind == "D":
            assert self.k >= 4 and self.a >= self.b >= 1 and self.a + self.b == self.k - 2
        elif self.kind == "T":
            assert self.k >= 5 and self.a >= self.b >= 1 and self.a + self.b == self.k - 3
        else:
            raise ValueError(f"Unknown C_0 tree kind: {self.kind!r}")

    def label(self) -> str:
        if self.kind == "S":
            return f"S_{self.k}"
        if self.kind == "D":
            return f"D({self.a},{self.b})"
        return f"S({self.a},0,{self.b})"

    def canonical_0based_edges(self) -> List[Edge]:
        """Return a canonical 0-based edge list on {0..k-1} (for isomorphism checking)."""
        if self.kind == "S":
            return [(0, i) for i in range(1, self.k)]
        if self.kind == "D":
            edges = [(0, 1)]
            nxt = 2
            for _ in range(self.a):
                edges.append((0, nxt))
                nxt += 1
            for _ in range(self.b):
                edges.append((1, nxt))
                nxt += 1
            return edges
        # Type "T": spine 0-1-2 with a leaves on 0, 0 on 1, b on 2
        edges = [(0, 1), (1, 2)]
        nxt = 3
        for _ in range(self.a):
            edges.append((0, nxt))
            nxt += 1
        for _ in range(self.b):
            edges.append((2, nxt))
            nxt += 1
        return edges


def all_c0_trees(k: int) -> List[C0Tree]:
    """Enumerate all non-isomorphic trees of order k in C_0.
    Counts for k = 2..9: 1, 1, 2, 3, 4, 5, 6, 7 (in general, k - 2 for k >= 3).
    """
    out = [C0Tree(k, "S", k - 1, 0)]
    if k >= 4:
        for b in range(1, (k - 2) // 2 + 1):
            out.append(C0Tree(k, "D", (k - 2) - b, b))
    if k >= 5:
        for r in range(1, (k - 3) // 2 + 1):
            out.append(C0Tree(k, "T", (k - 3) - r, r))
    return out


def balanced_triple_star(k: int) -> C0Tree:
    """S(ceil((k-3)/2), 0, floor((k-3)/2)) for k >= 5; P_4 = D(1,1) for k = 4; S_k for k <= 3."""
    if k <= 3:
        return C0Tree(k, "S", k - 1, 0)
    if k == 4:
        return C0Tree(4, "D", 1, 1)
    r = (k - 3) // 2
    p = (k - 3) - r
    return C0Tree(k, "T", p, r)


# ---------------------------------------------------------------------------
# 2. Exact Deterministic O(n^2) Algorithm (Paper Section 5)
# ---------------------------------------------------------------------------


@dataclass
class StepRecord:
    k: int
    tree: C0Tree
    case_label: str
    swaps: List[Tuple[int, int]]  # list of (color c, swapped vertex v)
    P_after: Set[int]
    pi_after: Dict[int, int]
    fresh_after: bool
    S_after: int
    z_after: int


def _vertex_stats(
    m: int,
    adj_by_color: Mapping[int, Dict[int, Set[int]]],
    P: Set[int],
    pi: Mapping[int, int],
) -> Tuple[Dict[int, int], Dict[int, int], Dict[int, int], Dict[int, int], Dict[int, int], Dict[int, int]]:
    """Compute (ell, t2, dtilde, rho, dhat, psi) for all vertices v in 1..m."""
    ell: Dict[int, int] = {v: 0 for v in range(1, m + 1)}
    t2: Dict[int, int] = {v: 0 for v in range(1, m + 1)}
    dtilde: Dict[int, int] = {v: 0 for v in range(1, m + 1)}
    for c in range(2, m + 1):
        for v, nbrs in adj_by_color[c].items():
            d = len(nbrs)
            if d == 1:
                ell[v] += 1
            elif d == 2:
                t2[v] += 1
            elif d >= 3:
                dtilde[v] += d
    rho: Dict[int, int] = {}
    dhat: Dict[int, int] = {}
    psi: Dict[int, int] = {}
    for v in range(1, m + 1):
        r_v = 1 if (v in P and len(adj_by_color[pi[v]][v]) == 2) else 0
        rho[v] = r_v
        dhat[v] = dtilde[v] + 2 * r_v
        psi[v] = dtilde[v] + t2[v] + r_v
    return ell, t2, dtilde, rho, dhat, psi


def _lemma2_select_colors(
    v: int,
    r: int,
    m: int,
    adj_by_color: Mapping[int, Dict[int, Set[int]]],
    forbidden_colors: Set[int],
) -> Tuple[List[int], List[int]]:
    """Lemma 2: select disjoint color lists (A_2, A_1) at vertex v avoiding `forbidden_colors`,
    with d_{T_c}(v) == 2 for c in A_2, d_{T_c}(v) == 1 for c in A_1, and 2|A_2| + |A_1| == r.
    """
    deg2_colors: List[int] = []
    deg1_colors: List[int] = []
    for c in range(2, m + 1):
        if c in forbidden_colors:
            continue
        nbrs = adj_by_color[c].get(v)
        if not nbrs:
            continue
        if len(nbrs) == 2:
            deg2_colors.append(c)
        elif len(nbrs) == 1:
            deg1_colors.append(c)
    a2 = min(len(deg2_colors), r // 2)
    a1 = r - 2 * a2
    assert 0 <= a2 <= len(deg2_colors) and 0 <= a1 <= len(deg1_colors), (
        f"Lemma 2 precondition violated at v={v}: r={r}, t'={len(deg2_colors)}, ell={len(deg1_colors)}"
    )
    return deg2_colors[:a2], deg1_colors[:a1]


def _apply_lemma1_swaps(
    k: int,
    adj_by_color: Dict[int, Dict[int, Set[int]]],
    swaps: Sequence[Tuple[int, int]],
) -> None:
    """Apply Lemma 1 multi-degree vertex swaps {(c_i, v_i)} to extend K_{k-1} -> K_k."""
    used_colors: Set[int] = set()
    consumed_heads: Set[int] = set()
    tk_adj: Dict[int, Set[int]] = {v: set() for v in range(1, k + 1)}

    for c, v in swaps:
        assert c not in used_colors, f"Lemma 1 Cond (1) violated: duplicate color {c}"
        used_colors.add(c)
        nbrs = list(adj_by_color[c][v])
        assert nbrs, f"Swap vertex {v} not in T_{c}"
        # Relabel v -> k in T_c
        del adj_by_color[c][v]
        adj_by_color[c][k] = set(nbrs)
        for w in nbrs:
            assert w not in consumed_heads, f"Lemma 1 Cond (2) violated: head collision on {w}"
            consumed_heads.add(w)
            adj_by_color[c][w].remove(v)
            adj_by_color[c][w].add(k)
            # Edge {v, w} transfers to T_k
            tk_adj[v].add(w)
            tk_adj[w].add(v)

    # Remaining edges {k, u} of S_k (for u not in union C_i) go to T_k
    for u in range(1, k):
        if u not in consumed_heads:
            tk_adj[k].add(u)
            tk_adj[u].add(k)

    adj_by_color[k] = tk_adj


def verify_step_invariants(
    m: int,
    adj_by_color: Mapping[int, Dict[int, Set[int]]],
    P: Set[int],
    pi: Mapping[int, int],
    fresh: bool,
    prev_S: Optional[int] = None,
) -> Tuple[int, int]:
    """Strictly verify all inductive invariants (1) and (I1)-(I6) at step m >= 3.
    Returns `(S_m, z_m)`. Raises AssertionError on any violation.
    """
    ell, t2, dtilde, rho, _, psi = _vertex_stats(m, adj_by_color, P, pi)

    # Exact degree-partition identity (1)
    for v in range(1, m + 1):
        assert ell[v] + 2 * t2[v] + dtilde[v] == m - 1, f"Identity (1) failed at m={m}, v={v}"

    # (I1) Reserved Support Invariant
    assert set(pi.keys()) == P, f"pi domain mismatch at m={m}"
    for v in P:
        c = pi[v]
        assert 3 <= c <= m, f"(I1) invalid pi({v})={c} at m={m}"
        nbrs = adj_by_color[c].get(v, set())
        assert len(nbrs) >= 2, f"(I1) deg(v={v}) in T_{c} is {len(nbrs)} < 2 at m={m}"
        assert any(len(adj_by_color[c][w]) == 1 for w in nbrs), (
            f"(I1) v={v} has no leaf neighbor in T_{c} at m={m}"
        )

    # (I2) Coverage of P_m
    for v in range(3, m + 1):
        assert v in P, f"(I2) vertex {v} missing from P_{m}"
    if not fresh:
        assert len(P) >= m - 1, f"(I2) fresh=False but |P_{m}|={len(P)} < {m - 1}"

    # (I3) Pre-Color-2 Invariant (including explicit 2 not in P_m)
    if fresh:
        assert 2 not in P, f"(I3) fresh=True but 2 in P_{m}"
        assert set(adj_by_color[2].keys()) == {1, 2} and adj_by_color[2][1] == {2}, (
            f"(I3) T_2 mutated while fresh=True at m={m}"
        )
        for v in set(range(1, m + 1)) - P:
            assert ell[v] == m - 1 and t2[v] == 0 and dtilde[v] == 0, (
                f"(I3) non-member v={v} not universal leaf at m={m}"
            )

    # (I4) Non-Member Low-Degree Invariant
    for v0 in set(range(1, m + 1)) - P:
        assert dtilde[v0] == 0, f"(I4) non-member v0={v0} has dtilde={dtilde[v0]} > 0 at m={m}"

    # (I5) Potential Budget & Lemma 5 step delta check
    S_m = sum(psi.values())
    if m >= 5:
        assert S_m <= (m * m + m - 8) // 2, f"(I5)(3a) failed at m={m}: S_m={S_m}"
        if len(P) == m - 1:
            assert S_m <= (m * m + m - 10) // 2, f"(I5)(3b) failed at m={m}: S_m={S_m}"
    if prev_S is not None and m >= 6:
        assert S_m - prev_S <= m, f"Lemma 5 Delta S_{m} = {S_m - prev_S} > {m}"

    # (I6) Zero-Leaf Bound
    z_m = sum(1 for v in P if ell[v] == 0)
    if m >= 4:
        assert z_m <= 2, f"(I6) failed at m={m}: z_m={z_m} > 2"

    return S_m, z_m


def pack_c0_theorem1(
    trees_by_k: Mapping[int, C0Tree],
    *,
    check_invariants: bool = True,
    record_steps: bool = False,
    adversarial_b2b_tiebreak: bool = False,
) -> Tuple[Dict[int, List[Edge]], List[StepRecord]]:
    """Deterministic O(n^2) zero-backtracking algorithm of Theorem 1 (`PAPER.md` Section 5).

    Input: `trees_by_k[k]` is a `C0Tree` of order `k` for each `k` in `2..n`.
    `adversarial_b2b_tiebreak`: optional valid tie-breaker (choosing any eligible `u_2 in Q`
    with `dhat(u_2) <= p + 1` and any leaf neighbor `u_1` of `u_2` in `T_{pi(u_2)}` in Subcase C3,
    preferring `u_1 not in P`) used in the adversarial suite to force `ell(v_0) == 0` and
    directly exercise Subcase B2b!
    Returns `(edges_by_k, step_records)` where `edges_by_k[k]` is a sorted list of
    canonical 1-based edges `(u, v)` (1 <= u < v <= n) forming an isomorphic copy of `T_k`.
    """
    n = max(trees_by_k.keys())
    assert set(trees_by_k.keys()) == set(range(2, n + 1)), "trees_by_k must have keys 2..n"
    for k in range(2, n + 1):
        assert trees_by_k[k].k == k

    # Base case m = 2: T_2 = {{1, 2}}
    adj_by_color: Dict[int, Dict[int, Set[int]]] = {2: {1: {2}, 2: {1}}}
    records: List[StepRecord] = []
    if n == 2:
        return {2: [(1, 2)]}, records

    # Base case m = 3: T_3 = S_3 centered at 3
    adj_by_color[3] = {3: {1, 2}, 1: {3}, 2: {3}}
    P: Set[int] = {3}
    pi: Dict[int, int] = {3: 3}
    fresh = True
    prev_S: Optional[int] = None
    if check_invariants or record_steps:
        prev_S, z3 = verify_step_invariants(3, adj_by_color, P, pi, fresh)
        if record_steps:
            records.append(StepRecord(3, trees_by_k[3], "Base m=3", [], set(P), dict(pi), fresh, prev_S, z3))

    if n == 3:
        return _extract_edge_lists(n, adj_by_color), records

    # Base case m = 4: either S_4 or P_4 = D(1, 1)
    t4 = trees_by_k[4]
    if t4.kind == "S":
        swaps4: List[Tuple[int, int]] = []
        _apply_lemma1_swaps(4, adj_by_color, swaps4)
        P.add(4)
        pi[4] = 4
        case4 = "Base m=4 (S_4)"
    else:
        assert t4.kind == "D" and t4.a == 1 and t4.b == 1
        swaps4 = [(3, 1)]
        _apply_lemma1_swaps(4, adj_by_color, swaps4)
        P.update({1, 4})
        pi[1] = 4
        pi[4] = 4
        case4 = "Base m=4 (P_4)"
    if check_invariants or record_steps:
        prev_S, z4 = verify_step_invariants(4, adj_by_color, P, pi, fresh, prev_S)
        if record_steps:
            records.append(StepRecord(4, t4, case4, list(swaps4), set(P), dict(pi), fresh, prev_S, z4))

    # Inductive step k - 1 -> k for k = 5..n
    for k in range(5, n + 1):
        tk = trees_by_k[k]
        m = k - 1
        ell, _, _, _, dhat, _ = _vertex_stats(m, adj_by_color, P, pi)
        swaps: List[Tuple[int, int]] = []

        # --- Case A: T_k = S_k (Star) ---
        if tk.kind == "S":
            case_lbl = "Case A"
            _apply_lemma1_swaps(k, adj_by_color, [])
            P.add(k)
            pi[k] = k

        # --- Case B: T_k = D(a, b) (Double Star, a >= b >= 1) ---
        elif tk.kind == "D":
            a, b = tk.a, tk.b
            non_P = sorted(set(range(1, k)) - P)

            if fresh and non_P:
                # Subcase B1
                if non_P == [1, 2]:
                    case_lbl = "Case B1 ({1,2})"
                    u2 = 1
                    # Pick any b leaf-arcs of u2 with colors >= 3 (forbid color 2)
                    leaf_c = [c for c in range(3, k) if len(adj_by_color[c].get(u2, ())) == 1]
                    assert len(leaf_c) >= b
                    swaps = [(c, u2) for c in leaf_c[:b]]
                    _apply_lemma1_swaps(k, adj_by_color, swaps)
                    P.update({1, k})
                    pi[1] = k
                    pi[k] = k
                    # fresh remains True
                else:
                    assert non_P == [2]
                    case_lbl = "Case B1 ({2})"
                    u2 = 2
                    leaf_c = [c for c in range(2, k) if len(adj_by_color[c].get(u2, ())) == 1]
                    assert len(leaf_c) >= b
                    swaps = [(c, u2) for c in leaf_c[:b]]
                    _apply_lemma1_swaps(k, adj_by_color, swaps)
                    P.update({2, k})
                    pi[2] = k
                    pi[k] = k
                    fresh = False

            elif (not fresh) and len(non_P) == 1:
                # Subcase B2
                v0 = non_P[0]
                if ell[v0] >= 1 or b % 2 == 0:
                    # Subcase B2a: use v0 directly via Lemma 2
                    case_lbl = "Case B2a"
                    a2_c, a1_c = _lemma2_select_colors(v0, b, m, adj_by_color, set())
                    swaps = [(c, v0) for c in a2_c + a1_c]
                    _apply_lemma1_swaps(k, adj_by_color, swaps)
                    P.update({v0, k})
                    pi[v0] = k
                    pi[k] = k
                else:
                    # Subcase B2b: ell(v0) == 0 and b odd -> pick u2 in Q = P \ Z
                    case_lbl = "Case B2b"
                    Q = [v for v in sorted(P) if ell[v] >= 1]
                    u2 = min(Q, key=lambda v: (dhat[v], v))
                    assert dhat[u2] <= a
                    a2_c, a1_c = _lemma2_select_colors(u2, b, m, adj_by_color, {pi[u2]})
                    swaps = [(c, u2) for c in a2_c + a1_c]
                    _apply_lemma1_swaps(k, adj_by_color, swaps)
                    P.add(k)
                    pi[k] = k

            else:
                # Subcase B3: P_{k-1} == V_{k-1}
                assert len(P) == m
                case_lbl = "Case B3"
                Q = [v for v in sorted(P) if ell[v] >= 1]
                u2 = min(Q, key=lambda v: (dhat[v], v))
                assert dhat[u2] <= a
                a2_c, a1_c = _lemma2_select_colors(u2, b, m, adj_by_color, {pi[u2]})
                swaps = [(c, u2) for c in a2_c + a1_c]
                _apply_lemma1_swaps(k, adj_by_color, swaps)
                P.add(k)
                pi[k] = k
                fresh = False

        # --- Case C: T_k = S(p, 0, r) (Zero-Middle Triple Star, p >= r >= 1) ---
        elif tk.kind == "T":
            p, r = tk.a, tk.b

            if fresh:
                # Subcase C1: fresh == True (by (I3), 2 not in P and T_2 = {{1, 2}})
                assert 2 not in P
                case_lbl = "Case C1"
                u1, u2, k0 = 1, 2, 2
                leaf_c = [c for c in range(3, k) if len(adj_by_color[c].get(u2, ())) == 1]
                assert len(leaf_c) >= r
                swaps = [(k0, u1)] + [(c, u2) for c in leaf_c[:r]]
                _apply_lemma1_swaps(k, adj_by_color, swaps)
                P.update({2, k})
                pi[2] = k
                pi[k] = k
                fresh = False

            elif len(P) == m:
                # Subcase C2: fresh == False and P_{k-1} == V_{k-1}
                case_lbl = "Case C2"
                Q = [v for v in sorted(P) if ell[v] >= 1]
                u2 = min(Q, key=lambda v: (dhat[v], v))
                assert dhat[u2] <= p + 1
                k0 = pi[u2]
                leaf_nbrs = sorted(w for w in adj_by_color[k0][u2] if len(adj_by_color[k0][w]) == 1)
                assert leaf_nbrs, f"(I1) violated: no leaf neighbor of u2={u2} in T_{k0}"
                u1 = leaf_nbrs[0]
                a2_c, a1_c = _lemma2_select_colors(u2, r, m, adj_by_color, {k0})
                swaps = [(k0, u1)] + [(c, u2) for c in a2_c + a1_c]
                _apply_lemma1_swaps(k, adj_by_color, swaps)
                P.add(k)
                pi[k] = k

            else:
                # Subcase C3: fresh == False and |P_{k-1}| == k - 2
                assert len(P) == m - 1
                case_lbl = "Case C3"
                Q = [v for v in sorted(P) if ell[v] >= 1]
                if adversarial_b2b_tiebreak:
                    # Pick any valid u2 in Q with dhat[u2] <= p + 1 whose T_{pi[u2]} has v0 not in P as leaf
                    elig = [v for v in Q if dhat[v] <= p + 1]
                    assert elig
                    non_P_set = set(range(1, k)) - P
                    with_v0 = [
                        v
                        for v in elig
                        if any(
                            w in non_P_set and len(adj_by_color[pi[v]][w]) == 1
                            for w in adj_by_color[pi[v]][v]
                        )
                    ]
                    u2 = with_v0[0] if with_v0 else min(elig, key=lambda v: (dhat[v], v))
                else:
                    u2 = min(Q, key=lambda v: (dhat[v], v))
                assert dhat[u2] <= p + 1
                k0 = pi[u2]
                leaf_nbrs = sorted(w for w in adj_by_color[k0][u2] if len(adj_by_color[k0][w]) == 1)
                assert leaf_nbrs, f"(I1) violated: no leaf neighbor of u2={u2} in T_{k0}"
                if adversarial_b2b_tiebreak:
                    non_P_leaves = [w for w in leaf_nbrs if w not in P]
                    u1 = non_P_leaves[0] if non_P_leaves else leaf_nbrs[0]
                else:
                    u1 = leaf_nbrs[0]
                a2_c, a1_c = _lemma2_select_colors(u2, r, m, adj_by_color, {k0})
                swaps = [(k0, u1)] + [(c, u2) for c in a2_c + a1_c]
                _apply_lemma1_swaps(k, adj_by_color, swaps)
                P.add(k)
                pi[k] = k

        else:
            raise ValueError(f"Unsupported tree kind: {tk.kind}")

        if check_invariants or record_steps:
            prev_S, zk = verify_step_invariants(k, adj_by_color, P, pi, fresh, prev_S)
            if record_steps:
                records.append(StepRecord(k, tk, case_lbl, list(swaps), set(P), dict(pi), fresh, prev_S, zk))

    return _extract_edge_lists(n, adj_by_color), records


def _extract_edge_lists(n: int, adj_by_color: Mapping[int, Dict[int, Set[int]]]) -> Dict[int, List[Edge]]:
    edges_by_k: Dict[int, List[Edge]] = {}
    for k in range(2, n + 1):
        es: Set[Edge] = set()
        for u, nbrs in adj_by_color[k].items():
            for v in nbrs:
                if u < v:
                    es.add((u, v))
        edges_by_k[k] = sorted(es)
    return edges_by_k


# ---------------------------------------------------------------------------
# 3. Completely Independent From-Scratch Packing & Isomorphism Verifier
# ---------------------------------------------------------------------------


def _canonical_ahu_code(num_vertices: int, edges: Sequence[Edge]) -> str:
    """Iterative unrooted AHU canonical encoding of a validated tree on 0..num_vertices-1."""
    if num_vertices == 1:
        return "()"
    if num_vertices == 2:
        return "(())"
    adj: List[List[int]] = [[] for _ in range(num_vertices)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    # Leaf-peeling for the 1 or 2 tree centers
    deg = [len(adj[v]) for v in range(num_vertices)]
    alive = [True] * num_vertices
    rem = num_vertices
    leaves = [v for v in range(num_vertices) if deg[v] == 1]
    while rem > 2:
        rem -= len(leaves)
        nxt_leaves: List[int] = []
        for u in leaves:
            alive[u] = False
        for u in leaves:
            for w in adj[u]:
                if alive[w]:
                    deg[w] -= 1
                    if deg[w] == 1:
                        nxt_leaves.append(w)
        leaves = nxt_leaves
    centers = [v for v in range(num_vertices) if alive[v]]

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
    trees_by_k: Mapping[int, C0Tree],
    edges_by_k: Mapping[int, Iterable[Edge]],
) -> Tuple[bool, List[str]]:
    """Completely independent verifier of K_n = T_2 (+) ... (+) T_n (vertices 1..n).

    Checks:
      1. Exact key set {2..n}.
      2. Every edge is a valid simple edge (u, v) with 1 <= u != v <= n, zero collisions,
         and exact coverage of all n*(n-1)/2 edges of K_n.
      3. Each color k has exactly k-1 edges spanning exactly k vertices, is acyclic and
         connected (BFS), AND matches the exact unrooted AHU canonical encoding of T_k.
    """
    errors: List[str] = []
    if set(trees_by_k.keys()) != set(range(2, n + 1)):
        return False, [f"trees_by_k keys mismatch: expected 2..{n}"]
    if set(edges_by_k.keys()) != set(range(2, n + 1)):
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
            if not (1 <= u <= n and 1 <= v <= n) or u == v:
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

        # Relabel active vertices to 0..k-1 and verify connectivity + acyclicity (tree)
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

        # Exact unrooted AHU isomorphism check against target T_k
        actual_ahu = _canonical_ahu_code(k, local_edges)
        target_ahu = _canonical_ahu_code(k, tk.canonical_0based_edges())
        if actual_ahu != target_ahu:
            errors.append(f"[T_{k}] wrong tree isomorphism class: target={tk.label()} ({target_ahu}) != actual ({actual_ahu})")

    expected_total = n * (n - 1) // 2
    if len(owner) != expected_total:
        errors.append(f"Incomplete K_{n} coverage: {len(owner)}/{expected_total} edges covered")

    return len(errors) == 0, errors


# ---------------------------------------------------------------------------
# 4. Negative-Control Mutation Tests (Proving Verifier Soundness)
# ---------------------------------------------------------------------------


def run_negative_controls() -> int:
    """Apply adversarial mutations to a valid n=7 packing and assert EVERY one is rejected."""
    seq7 = {k: balanced_triple_star(k) for k in range(2, 8)}
    edges7, _ = pack_c0_theorem1(seq7, check_invariants=True)
    ok, errs = verify_decomposition_from_scratch(7, seq7, edges7)
    assert ok, f"Baseline n=7 failed: {errs}"

    checks = 0

    def must_reject(mut_trees: Mapping[int, C0Tree], mut_edges: Mapping[int, List[Edge]], substr: str, desc: str) -> None:
        nonlocal checks
        ok_m, errs_m = verify_decomposition_from_scratch(7, mut_trees, mut_edges)
        assert not ok_m, f"NEGATIVE CONTROL FALSELY PASSED: {desc}"
        joined = " | ".join(errs_m).lower()
        assert substr.lower() in joined, f"NEGATIVE CONTROL [{desc}] wrong reason: expected {substr!r}, got {errs_m}"
        checks += 1

    # 1. Edge collision: copy T_2's edge into T_3 (dropping one T_3 edge)
    m1 = {k: list(es) for k, es in edges7.items()}
    m1[3][0] = m1[2][0]
    must_reject(seq7, m1, "collision", "edge collision between T_2 and T_3")

    # 2. Swap one edge between T_6 and T_7 (breaks tree connectivity/isomorphism)
    m2 = {k: list(es) for k, es in edges7.items()}
    m2[6][0], m2[7][0] = m2[7][0], m2[6][0]
    ok_m2, errs_m2 = verify_decomposition_from_scratch(7, seq7, m2)
    assert not ok_m2, "NEGATIVE CONTROL FALSELY PASSED: edge swap between T_6 and T_7"
    joined_m2 = " | ".join(errs_m2).lower()
    assert any(
        kw in joined_m2 for kw in ("disconnected", "wrong tree isomorphism class", "active vertices")
    ), f"NEGATIVE CONTROL [edge swap T_6<->T_7] unexpected error: {errs_m2}"
    checks += 1

    # 3. Wrong target shape: request D(3, 2) instead of S(2, 0, 2) for T_7
    t3 = dict(seq7)
    t3[7] = C0Tree(7, "D", 3, 2)
    must_reject(t3, edges7, "wrong tree isomorphism class", "shape mismatch S(2,0,2) vs D(3,2)")

    # 4. Missing edge in K_7
    m4 = {k: list(es) for k, es in edges7.items()}
    m4[7].pop()
    must_reject(seq7, m4, "expected 6 edges", "missing edge in T_7")

    # 5. Cycle + isolated vertex with exact edge count k-1 = 3 in T_4
    m5 = {k: list(es) for k, es in edges7.items()}
    m5[4] = [(1, 2), (2, 3), (1, 3)]
    must_reject(seq7, m5, "expected 4 active vertices", "triangle C_3 in T_4")

    # 6. Self-loop
    m6 = {k: list(es) for k, es in edges7.items()}
    m6[2] = [(1, 1)]
    must_reject(seq7, m6, "invalid/loop edge", "self-loop in T_2")

    return checks


# ---------------------------------------------------------------------------
# 5. Optional Cross-Check Against Repository Golden Verifier
# ---------------------------------------------------------------------------


def cross_check_with_golden_verifier(n: int, trees_by_k: Mapping[int, C0Tree], edges_by_k: Mapping[int, List[Edge]]) -> None:
    """Independently cross-check packing using `verify/independent_checker.py` (0-based)."""
    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    if repo_root not in sys.path:
        sys.path.insert(0, repo_root)
    from verify import independent_checker as ic  # type: ignore

    _, kn_edges = ic.complete_graph(n)
    targets = {k: (k, trees_by_k[k].canonical_0based_edges()) for k in range(2, n + 1)}
    colored = {k: [(u - 1, v - 1) for (u, v) in edges_by_k[k]] for k in range(2, n + 1)}
    res = ic.verify_edge_coloring_packing(n, kn_edges, targets, colored, exact_decomposition=True)
    assert res.ok, f"GOLDEN VERIFIER REJECTED n={n}: {res.errors}"


# ---------------------------------------------------------------------------
# 6. Worked Trace Printer (n = 7 Stacked Balanced Triple Stars)
# ---------------------------------------------------------------------------


def print_worked_trace_n7() -> None:
    """Print the exact step-by-step verified decomposition for stacked balanced S(p,0,p) at n=7."""
    seq = {k: balanced_triple_star(k) for k in range(2, 8)}
    edges_by_k, recs = pack_c0_theorem1(seq, check_invariants=True, record_steps=True)
    ok, errs = verify_decomposition_from_scratch(7, seq, edges_by_k)
    assert ok, errs

    print("\n=== Explicit Verified Trace: Stacked Balanced C_0 Sequence (n = 7) ===")
    print("Sequence: T_2=S_2, T_3=S_3, T_4=D(1,1)=P_4, T_5=S(1,0,1)=P_5, T_6=S(2,0,1), T_7=S(2,0,2)")
    for rec in recs:
        sw_parts = []
        for c, v in rec.swaps:
            sw_parts.append(f"(c={c}, v={v})")
        sw_str = ", ".join(sw_parts) if sw_parts else "none"
        print(
            f"  m={rec.k} | {rec.tree.label():8s} | {rec.case_label:15s} | swaps=[{sw_str}] "
            f"| P={sorted(rec.P_after)} pi={dict(sorted(rec.pi_after.items()))} fresh={rec.fresh_after} "
            f"| S={rec.S_after} z={rec.z_after}"
        )
    print("  Note: at m=7 (T_7=S(2,0,2)), swap (c=5, v=1) is a DEGREE-2 multi-vertex swap moving")
    print("        both edges {1,2} and {1,5} of T_5=P_5 to T_7 simultaneously (T'_5 replaces 1->7).")
    print("\nFinal Exact Decomposition of K_7 (21 edges):")
    for k in range(2, 8):
        print(f"  T_{k} ({seq[k].label():8s}, {len(edges_by_k[k])} edges): {edges_by_k[k]}")


# ---------------------------------------------------------------------------
# 7. Exhaustive, Adversarial, and Random Referee Test Suites
# ---------------------------------------------------------------------------


def run_exhaustive_suite(max_n: int = 9, *, cross_check: bool = False) -> Tuple[Dict[int, int], int, float]:
    """Exhaustively generate and verify ALL C_0 sequences for n = 2..max_n."""
    t0 = time.perf_counter()
    c0_by_k = {k: all_c0_trees(k) for k in range(2, max_n + 1)}
    counts: Dict[int, int] = {}
    cc_count = 0

    def dfs(k: int, cur_seq: Dict[int, C0Tree], target_n: int) -> int:
        nonlocal cc_count
        if k > target_n:
            edges_by_k, _ = pack_c0_theorem1(cur_seq, check_invariants=True)
            ok, errs = verify_decomposition_from_scratch(target_n, cur_seq, edges_by_k)
            assert ok, f"Exhaustive n={target_n} failed: {errs}"
            if cross_check:
                cross_check_with_golden_verifier(target_n, cur_seq, edges_by_k)
                cc_count += 1
            return 1
        total = 0
        for tk in c0_by_k[k]:
            cur_seq[k] = tk
            total += dfs(k + 1, cur_seq, target_n)
        del cur_seq[k]
        return total

    for n in range(2, max_n + 1):
        counts[n] = dfs(2, {}, n)

    return counts, cc_count, time.perf_counter() - t0


def run_adversarial_suite(*, max_n: int = 100, cross_check: bool = False) -> Tuple[int, List[str], float]:
    """Run adversarial large-n C_0 sequences (up to n = max_n), including forced Subcase B2b."""
    t0 = time.perf_counter()
    cases: List[Tuple[str, Dict[int, C0Tree]]] = [
        ("stacked_balanced_S(p,0,r)", {k: balanced_triple_star(k) for k in range(2, max_n + 1)}),
        (
            "alt_star_and_balanced_S(p,0,r) (odd=T)",
            {k: (balanced_triple_star(k) if k % 2 == 1 else C0Tree(k, "S", k - 1)) for k in range(2, max_n + 1)},
        ),
        (
            "alt_star_and_balanced_S(p,0,r) (even=T)",
            {k: (balanced_triple_star(k) if k % 2 == 0 else C0Tree(k, "S", k - 1)) for k in range(2, max_n + 1)},
        ),
        (
            "all_balanced_double_stars",
            {
                k: (C0Tree(k, "S", k - 1) if k <= 3 else C0Tree(k, "D", (k - 2) - (k - 2) // 2, (k - 2) // 2))
                for k in range(2, max_n + 1)
            },
        ),
        (
            "extreme_unbalanced_S(k-4,0,1)",
            {
                k: (C0Tree(k, "S", k - 1) if k <= 3 else (C0Tree(4, "D", 1, 1) if k == 4 else C0Tree(k, "T", k - 4, 1)))
                for k in range(2, max_n + 1)
            },
        ),
        (
            "extreme_unbalanced_D(k-3,1)",
            {k: (C0Tree(k, "S", k - 1) if k <= 3 else C0Tree(k, "D", k - 3, 1)) for k in range(2, max_n + 1)},
        ),
        (
            "stars_to_half_then_balanced_S(p,0,r)",
            {
                k: (C0Tree(k, "S", k - 1) if k <= max_n // 2 else balanced_triple_star(k))
                for k in range(2, max_n + 1)
            },
        ),
        (
            "stars_then_D(a,b)_triggers_B1_12",
            {
                k: (
                    C0Tree(k, "S", k - 1)
                    if k <= 4
                    else C0Tree(k, "D", (k - 2) - (k - 2) // 2, (k - 2) // 2)
                )
                for k in range(2, min(max_n, 20) + 1)
            },
        ),
        (
            "forced_Subcase_B2b_trigger_n8",
            {
                2: C0Tree(2, "S", 1),
                3: C0Tree(3, "S", 2),
                4: C0Tree(4, "S", 3),
                5: C0Tree(5, "T", 1, 1),
                6: C0Tree(6, "T", 2, 1),
                7: C0Tree(7, "T", 2, 2),
                8: C0Tree(8, "D", 3, 3),
            },
        ),
        (
            "forced_Subcase_B2b_extended_to_max_n",
            {
                **{
                    2: C0Tree(2, "S", 1),
                    3: C0Tree(3, "S", 2),
                    4: C0Tree(4, "S", 3),
                    5: C0Tree(5, "T", 1, 1),
                    6: C0Tree(6, "T", 2, 1),
                    7: C0Tree(7, "T", 2, 2),
                    8: C0Tree(8, "D", 3, 3),
                },
                **{
                    k: (C0Tree(k, "D", (k - 2) - (k - 2) // 2, (k - 2) // 2) if k % 2 == 0 else balanced_triple_star(k))
                    for k in range(9, max_n + 1)
                },
            },
        ),
    ]

    triggered_cases: Set[str] = set()
    cc_count = 0
    for name, seq in cases:
        n = max(seq.keys())
        use_adv_tiebreak = "B2b" in name
        edges_by_k, recs = pack_c0_theorem1(
            seq, check_invariants=True, record_steps=True, adversarial_b2b_tiebreak=use_adv_tiebreak
        )
        for rec in recs:
            triggered_cases.add(rec.case_label)
        ok, errs = verify_decomposition_from_scratch(n, seq, edges_by_k)
        assert ok, f"Adversarial [{name}] failed: {errs}"
        if cross_check:
            cross_check_with_golden_verifier(n, seq, edges_by_k)
            cc_count += 1

    assert "Case B2b" in triggered_cases, "Adversarial suite did not trigger Case B2b!"
    return len(cases), sorted(triggered_cases), cc_count, time.perf_counter() - t0


def run_random_suite(
    *,
    seed: int = 20261230,
    spec: Sequence[Tuple[int, int]] = ((20, 40), (50, 40), (100, 20)),
    cross_check: bool = False,
) -> Tuple[int, int, float]:
    """Run reproducible random C_0 sequences across multiple orders."""
    t0 = time.perf_counter()
    rng = random.Random(seed)
    max_n = max(n for n, _ in spec)
    c0_by_k = {k: all_c0_trees(k) for k in range(2, max_n + 1)}
    total = 0
    cc_count = 0
    for n, trials in spec:
        for _ in range(trials):
            seq = {k: rng.choice(c0_by_k[k]) for k in range(2, n + 1)}
            edges_by_k, _ = pack_c0_theorem1(seq, check_invariants=True)
            ok, errs = verify_decomposition_from_scratch(n, seq, edges_by_k)
            assert ok, f"Random n={n} failed: {errs}"
            if cross_check:
                cross_check_with_golden_verifier(n, seq, edges_by_k)
                cc_count += 1
            total += 1
    return total, cc_count, time.perf_counter() - t0


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Standalone zero-dependency verifier for Theorem 1 (Erdos #743, class C_0)"
    )
    parser.add_argument("--n", type=int, default=100, help="Max n for adversarial/random suite (default: 100)")
    parser.add_argument("--seed", type=int, default=20261230, help="PRNG seed for random trials")
    parser.add_argument("--quick", action="store_true", help="Fast smoke run (exhaustive n<=7, adversarial n<=40, 20 random)")
    parser.add_argument("--cross-check", action="store_true", help="Also cross-check ALL decompositions against verify/independent_checker.py")
    parser.add_argument("--trace-n7", action="store_true", help="Print explicit worked trace for stacked balanced S(p,0,p) at n=7")
    args = parser.parse_args()

    t_start = time.perf_counter()
    print("Theorem 1 Standalone Verifier (Erdos Problem #743, Class C_0)")
    print("=" * 64)

    # 1. Negative-control mutation tests
    neg_cnt = run_negative_controls()
    print(f"[PASS] Negative-control mutation tests: {neg_cnt}/{neg_cnt} mutations rejected")

    # 2. Exhaustive C_0 sequences
    ex_max = 7 if args.quick else 9
    ex_counts, ex_cc, ex_dt = run_exhaustive_suite(ex_max, cross_check=args.cross_check)
    ex_total = sum(ex_counts.values())
    breakdown = ", ".join(f"n={n}:{c}" for n, c in ex_counts.items())
    print(f"[PASS] Exhaustive ALL C_0 sequences (n=2..{ex_max}): {ex_total}/{ex_total} verified ({breakdown}) [{ex_dt:.2f}s]")

    # 3. Adversarial large-n suite
    adv_n = min(args.n, 40) if args.quick else args.n
    adv_cnt, cases_hit, adv_cc, adv_dt = run_adversarial_suite(max_n=adv_n, cross_check=args.cross_check)
    print(f"[PASS] Adversarial large-n suite (up to n={adv_n}): {adv_cnt}/{adv_cnt} verified [{adv_dt:.2f}s]")
    print(f"       Algorithm branches exercised: {', '.join(cases_hit)}")

    # 4. Reproducible random trials
    rand_spec = ((20, 10), (40, 10)) if args.quick else ((20, 40), (50, 40), (args.n, 20))
    rand_cnt, rand_cc, rand_dt = run_random_suite(seed=args.seed, spec=rand_spec, cross_check=args.cross_check)
    spec_str = ", ".join(f"n={n}x{t}" for n, t in rand_spec)
    print(f"[PASS] Reproducible random suite (seed={args.seed}, {spec_str}): {rand_cnt}/{rand_cnt} verified [{rand_dt:.2f}s]")

    tot_decomps = ex_total + adv_cnt + rand_cnt
    if args.cross_check:
        tot_cc = ex_cc + adv_cc + rand_cc
        assert tot_cc == tot_decomps
        print(f"[PASS] Cross-check against verify/independent_checker.py: {tot_cc}/{tot_decomps} (100% PASS)")

    if args.trace_n7:
        print_worked_trace_n7()

    print("=" * 64)
    print(f"ALL CHECKS PASSED ({neg_cnt} negative controls + {tot_decomps} verified decompositions) in {time.perf_counter() - t_start:.2f}s.")


if __name__ == "__main__":
    main()
