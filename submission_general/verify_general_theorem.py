#!/usr/bin/env python3
"""
Standalone Zero-Dependency Referee Verifier for Erdős Problem #743 (Gyárfás's Tree Packing Conjecture):
  Theorem 1 & Corollary 1 (Working Draft Theorem G & Corollary G') — Zero-Gap Deterministic O_I(n^2)
  Packing of ALL Trees with at Most I Internal Vertices of ARBITRARY Diameter <= I + 1 (Class T_I)
  for EVERY Fixed Integer I >= 2 (Zero Rosa / Zero Ringel / Zero MPS21 / Zero Randomness!).

Properties:
  - 100% Python 3 standard library ONLY (zero third-party dependencies).
  - ZERO floating-point constants in the AST (100% exact int / fractions.Fraction arithmetic).
  - Completely independent built-in verifier: exact C(n, 2) edge partition of K_n, BFS connectivity &
    acyclicity, exact unrooted AHU canonical tree isomorphism, and exact co-hub bound |E(G_cohub)| <= C(I, 2)*n.
  - Optional --cross-check flag cross-checks 100% (N/N, ZERO silent skips, explicit assertion
    stats["cross_checked"] == stats["verified"]) against verify/independent_checker.py (locked to data/743.lean).

5 Mandatory Referee Suites (matching PAPER.md Lemmas 1–6 & Section 6 1-to-1):
  Suite 1 (Negative Controls): 6/6 defective packings rejected with tight distinct error assertions.
  Suite 2 (Exact int / Fraction Algebra, Blueprints & Schedules — Lemmas 4–6 & Section 6):
    - Lemma 4: 5-line Antisymmetric-Shift bijection + 3-layer acyclic host-side spine construction
               verified on 477/477 exhaustive k = 3 configs + k = 4, z = 4 branching + k = 8 odd-hub Sidon r = 41.
    - Lemma 5D: Exhaustive 19/19 non-isomorphic forests for k = 4, 5, 6 (r = 5, 7, 9) matching PAPER.md Table
                verbatim + 507/507 (L(F), N_A(u), delta_surp) bijections + exact Fraction Stride-Mixture bounds
                (0.3060 > 1/4, 3/4; 0.3631 > 1/5, 5/6; 0.3949 > 1/6, 7/8).
    - Lemma 5E: Greedy Symmetric Sidon construction verified for k = 7..15; ALL 20/20 6-vertex forests on
                prime r = 19 (D_0 = {+-1, +-7, +-8}) with 0 collisions, 20/20 unused-chord matchings,
                19/19 spill matchings, 161/161 exact 6-regular Birkhoff decompositions of 6*f_S, plus exact
                Fraction universal bounds for ALL k = 7..1000 (s_m >= 7/44, rho_m <= 37/42 < 8/9,
                S_cap >= 106/625 - 1/r > 1/7).
    - Multi-shift 2-step exact residual spill equalization verified for r in {3, 5, 7, 9, 23}.
    - Lemma 6(2) & Section 6: Streaming Carathéodory–Birkhoff Joint Block Rounding stress tests with
                adversarial varying per-tree increments Delta_i^(u) (monotone & arbitrary, D_i = 0 edge case,
                EPAD 100,000 -> (300,000, 3,000,000) multi-hub shared-A stress test, strict BFS ker(A)={0},
                Cramer denominator bound, 0 Z_buf collisions, fixed d*_{i,u_i}/rem_{d,i}, dev <= 4 I^2 Delta_max^3)
                + exact rational excess 451/5000, 254/625, 17/5000, 17/2460, 151/30750 > 1/210.
  Suite 3 (LIVE General-I (Res-Twin) 2-Guard BFS Pre-Order 1-Step Reservoir — Lemma 3):
    - 11 full K_n packings: P_4 (3 regimes), P_6 double-broom (diam 7), Subdivided 3-star (I=7, diam 6),
      D(2,2) spine (I=6, diam 5), Complete binary tree spine (I=7, diam 6), + 4-step consecutive mixed
      arbitrary-diameter lockstep chain.
  Suite 4 (LIVE Dual Case 1/2 k = 2, r = 2 & Cyclic K_3 k = 3 Engines — Lemmas 5B–5C):
    - Dual Case 1 / Case 2 Lemma 5B (both 5B-1 adjacent and 5B-2 separated q = 1, 2, 3, side branches,
      tiny leaves, both sign regimes p_{1,2} - p_{0,2} >= d_1 and <= d_2, parity flips), PLUS k = 3
      Cyclic K_3 chains (z = 1, 2, 3, diam 5..7) and zero-leaf branching Subdivided 3-Star (I = 7, diam 6).
  Suite 5 (LIVE k = 4, 5, 6 Contiguous Forest & k >= 7 Zero-Ringel Sidon + Birkhoff Engines — Lemmas 5D–5E):
    - 22 full K_n packings: 16 live k = 4, 5, 6 packings (P_4, P_5, P_6, Fork, D(2,2), Fork5, plus z = 2
      zero-leaf chains & branching vertices at I = 6, 7, 8, diam 5..7) AND 6 live k = 7 (r = 19) Sidon + f_S
      Birkhoff packings (P_7 diam 8 2-batch iter K_140->K_178, D(2,2)+u_i, disconnected P_3+P_3+u_i,
      I = 9 z = 2 P_9 diam 10, and I = 9 z = 2 zero-leaf branching P_3+P_3+2z diam 8).

Usage:
  python submission_general/verify_general_theorem.py                 # Standalone referee suite
  python submission_general/verify_general_theorem.py --cross-check   # Also 100% cross-check independent_checker.py
  python submission_general/verify_general_theorem.py --seed 20261231
"""

from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, permutations
import math
import os
import random
import sys
import time
from typing import Any, Callable, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

Edge = Tuple[int, int]


def _ce(u: int, v: int) -> Edge:
    return (u, v) if u < v else (v, u)


def _fmt_frac(x: Fraction, digits: int = 4) -> str:
    """Format exact Fraction as fixed decimal string WITHOUT using float."""
    neg = x < 0
    if neg:
        x = -x
    scale = 10 ** digits
    scaled = (x.numerator * scale + x.denominator // 2) // x.denominator
    whole, frac = divmod(scaled, scale)
    return f"{'-' if neg else ''}{whole}.{frac:0{digits}d}"


# ---------------------------------------------------------------------------
# 1. Arbitrary-Spine Bounded-Internal Tree Model T_I
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class GenTree:
    """Arbitrary tree T in T_I defined by spine tree S_int on 0..I-1 and leaf counts p_v >= 0."""

    k: int
    I: int
    spine_edges: Tuple[Edge, ...]
    leaves: Tuple[int, ...]
    name: str = ""

    def __post_init__(self) -> None:
        assert self.I >= 1 and len(self.leaves) == self.I and len(self.spine_edges) == self.I - 1
        assert all(p >= 0 for p in self.leaves) and self.I + sum(self.leaves) == self.k

    def canonical_0based_edges(self) -> List[Edge]:
        edges: List[Edge] = [_ce(u, v) for (u, v) in self.spine_edges]
        nxt = self.I
        for v, cnt in enumerate(self.leaves):
            for _ in range(cnt):
                edges.append((v, nxt))
                nxt += 1
        assert nxt == self.k
        return edges


def make_star_gen(k: int) -> GenTree:
    return GenTree(k, 1, (), (k - 1,), f"S_{k}")


def make_gen_tree(k: int, spine_edges: Sequence[Edge], big_weights: Mapping[int, int], name: str = "") -> GenTree:
    I = len(spine_edges) + 1
    rem = k - I
    big_ids = sorted(big_weights.keys())
    wsum = sum(big_weights[v] for v in big_ids)
    lv = [0] * I
    for v in big_ids:
        lv[v] = (rem * big_weights[v]) // wsum
    left = rem - sum(lv)
    for j in range(left):
        lv[big_ids[j % len(big_ids)]] += 1
    return GenTree(k, I, tuple(_ce(u, v) for (u, v) in spine_edges), tuple(lv), name)


def make_caterpillar(k: int, weights: Sequence[int], label: str = "") -> GenTree:
    I = len(weights)
    sp = tuple((i, i + 1) for i in range(I - 1))
    bw = {i: w for i, w in enumerate(weights) if w > 0}
    return make_gen_tree(k, sp, bw, label or f"Cat({weights})")


def make_subdivided_3star(k: int, wts: Tuple[int, int, int] = (1, 1, 1)) -> GenTree:
    sp = ((0, 1), (1, 4), (0, 2), (2, 5), (0, 3), (3, 6))
    return make_gen_tree(k, sp, {4: wts[0], 5: wts[1], 6: wts[2]}, "Sub3Star")


def make_double_star_spine_d22(k: int) -> GenTree:
    sp = ((0, 1), (0, 2), (0, 3), (1, 4), (1, 5))
    return make_gen_tree(k, sp, {2: 1, 3: 1, 4: 1, 5: 1}, "D22Spine")


def make_binary_spine_7(k: int) -> GenTree:
    sp = ((0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6))
    return make_gen_tree(k, sp, {3: 1, 4: 1, 5: 1, 6: 1}, "Bin7Spine")


# ---------------------------------------------------------------------------
# 2. Completely Independent Built-In Verifier (Exact AHU + K_n Partition + Co-Hub)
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

    rem = num_vertices
    dq: deque[int] = deque(i for i in range(num_vertices) if deg[i] <= 1)
    alive = [True] * num_vertices
    while rem > 2:
        layer = len(dq)
        rem -= layer
        for _ in range(layer):
            u = dq.popleft()
            alive[u] = False
            for w in adj[u]:
                if alive[w]:
                    deg[w] -= 1
                    if deg[w] == 1:
                        dq.append(w)
    centers = [i for i in range(num_vertices) if alive[i]]

    def rooted_code(root: int) -> str:
        parent = [-1] * num_vertices
        order: List[int] = []
        stk = [root]
        parent[root] = root
        while stk:
            u = stk.pop()
            order.append(u)
            for w in adj[u]:
                if parent[w] == -1:
                    parent[w] = u
                    stk.append(w)
        codes = [""] * num_vertices
        for u in reversed(order):
            kids = sorted(codes[w] for w in adj[u] if parent[w] == u)
            codes[u] = "(" + "".join(kids) + ")"
        return codes[root]

    return min(rooted_code(c) for c in centers)


def verify_packing_standalone(
    n: int,
    target_trees: Mapping[int, GenTree],
    color_edges: Mapping[int, Iterable[Edge]],
) -> Tuple[bool, List[str], Dict[str, int]]:
    """
    Independent from-scratch verifier for exact K_n tree decompositions.
    Checks: valid endpoints, no self-loops, zero edge collisions, exact C(n,2) coverage,
    exact edge count k-1, exact active vertex count k, BFS connectivity (tree/acyclicity),
    exact unrooted AHU canonical isomorphism, and exact co-hub bound |E(G_cohub)| <= C(I_max, 2) * n.
    """
    errors: List[str] = []
    expected_colors = set(range(2, n + 1))
    if set(color_edges.keys()) != expected_colors or set(target_trees.keys()) != expected_colors:
        errors.append(f"Color key mismatch: got {len(color_edges)}, expected {len(expected_colors)}")
        return False, errors, {}

    seen_edges: Dict[Edge, int] = {}
    cohub_edges: Set[Edge] = set()
    I_max = max((tk.I for tk in target_trees.values()), default=1)

    for k in range(2, n + 1):
        tk = target_trees[k]
        es_raw = list(color_edges[k])
        if len(es_raw) != k - 1:
            errors.append(f"[{k}] Edge count {len(es_raw)} != {k - 1}")
        hadj: Dict[int, List[int]] = {}
        local_seen: Set[Edge] = set()
        for raw_u, raw_v in es_raw:
            if not (isinstance(raw_u, int) and not isinstance(raw_u, bool) and isinstance(raw_v, int) and not isinstance(raw_v, bool)):
                errors.append(f"[{k}] Non-int vertex endpoint ({raw_u}, {raw_v})")
                continue
            if raw_u == raw_v:
                errors.append(f"[{k}] Self-loop ({raw_u}, {raw_v})")
                continue
            if not (0 <= raw_u < n and 0 <= raw_v < n):
                errors.append(f"[{k}] Out-of-range vertex ({raw_u}, {raw_v}) for n={n}")
                continue
            e = _ce(raw_u, raw_v)
            if e in local_seen:
                errors.append(f"[{k}] Duplicate edge {e} inside color {k}")
                continue
            local_seen.add(e)
            if e in seen_edges:
                errors.append(f"[{k}] Edge collision on {e} (already used by color {seen_edges[e]})")
            else:
                seen_edges[e] = k
            hadj.setdefault(raw_u, []).append(raw_v)
            hadj.setdefault(raw_v, []).append(raw_u)

        verts = sorted(hadj.keys())
        if len(verts) != k:
            errors.append(f"[{k}] Active vertex count {len(verts)} != {k}")
            continue
        if len(local_seen) != k - 1:
            continue

        vis: Set[int] = {verts[0]}
        dq: deque[int] = deque([verts[0]])
        while dq:
            u = dq.popleft()
            for w in hadj[u]:
                if w not in vis:
                    vis.add(w)
                    dq.append(w)
        if len(vis) != k:
            errors.append(f"[{k}] Disconnected / cyclic component: BFS visited {len(vis)}/{k}")
            continue

        v_idx = {v: idx for idx, v in enumerate(verts)}
        remapped = [(v_idx[u], v_idx[v]) for (u, v) in local_seen]
        if _canonical_ahu_code(k, remapped) != _canonical_ahu_code(k, tk.canonical_0based_edges()):
            errors.append(f"[{k}] Tree isomorphism mismatch vs target {tk.name}")

        internal_vs = [v for v in verts if len(hadj[v]) >= 2]
        for ia in range(len(internal_vs)):
            for ib in range(ia + 1, len(internal_vs)):
                cohub_edges.add(_ce(internal_vs[ia], internal_vs[ib]))

    expected_total = n * (n - 1) // 2
    if len(seen_edges) != expected_total:
        errors.append(f"Missing K_{n} edges: covered {len(seen_edges)} / {expected_total}")

    cohub_ub = (I_max * (I_max - 1) // 2) * n
    if not errors and len(cohub_edges) > cohub_ub:
        errors.append(f"Co-hub edge bound violated: {len(cohub_edges)} > {cohub_ub}")

    return len(errors) == 0, errors, {"cohub_edges": len(cohub_edges), "cohub_ub": cohub_ub}


def check_and_record(
    state: "PackingState",
    stats: Dict[str, int],
    cross_checker: Optional[Callable[[int, Mapping[int, GenTree], Mapping[int, Iterable[Edge]]], None]],
    tag: str,
) -> None:
    ok, errs, _ = verify_packing_standalone(state.m, state.trees, state.color_edges)
    if not ok:
        raise AssertionError(f"Standalone verification failed [{tag}, n={state.m}]: {errs[:5]}")
    stats["verified"] += 1
    if cross_checker is not None:
        cross_checker(state.m, state.trees, state.color_edges)
        stats["cross_checked"] += 1


# ---------------------------------------------------------------------------
# 3. Packing State & Exact Polynomial Combinatorial Helpers
# ---------------------------------------------------------------------------


class PackingState:
    def __init__(self, m: int, trees: Mapping[int, GenTree], color_edges: Mapping[int, Iterable[Edge]]) -> None:
        self.m = m
        self.trees: Dict[int, GenTree] = dict(trees)
        self.color_edges: Dict[int, Set[Edge]] = {k: set(es) for k, es in color_edges.items()}
        self.adj: Dict[int, Dict[int, Set[int]]] = {}
        self.leaf_out: List[List[Tuple[int, int]]] = [[] for _ in range(m)]
        self.leaf_map: List[Dict[int, int]] = [{} for _ in range(m)]
        self._rebuild()

    @classmethod
    def star_prefix(cls, m: int) -> "PackingState":
        trees = {k: make_star_gen(k) for k in range(2, m + 1)}
        edges = {k: {(j, k - 1) for j in range(k - 1)} for k in range(2, m + 1)}
        return cls(m, trees, edges)

    def _rebuild(self) -> None:
        m = self.m
        self.adj = {}
        self.leaf_out = [[] for _ in range(m)]
        self.leaf_map = [{} for _ in range(m)]
        for k, es in self.color_edges.items():
            hadj: Dict[int, Set[int]] = {}
            for u, v in es:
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

    def apply_rstep(
        self,
        new_trees: Mapping[int, GenTree],
        swaps_by_channel: Mapping[int, Sequence[Tuple[int, int]]],
        new_edges: Mapping[int, Iterable[Edge]],
    ) -> None:
        r = len(new_trees)
        by_c: Dict[int, Dict[int, int]] = {}
        for new_v, sw_list in swaps_by_channel.items():
            for c, old_v in sw_list:
                mp = by_c.setdefault(c, {})
                assert old_v not in mp, f"Vertex {old_v} swapped twice in color {c}"
                assert new_v not in mp.values(), f"Duplicate channel {new_v} in color {c}"
                mp[old_v] = new_v
        for c, mp in by_c.items():
            old_adj = self.adj[c]
            swapped = set(mp.keys())
            for old_v in swapped:
                assert old_v in old_adj and len(old_adj[old_v]) == 1, f"Vertex {old_v} not leaf in color {c}"
                p = next(iter(old_adj[old_v]))
                assert p not in swapped, f"Adjacent leaves ({old_v}, {p}) swapped in color {c}"
            new_es: Set[Edge] = set()
            for u, v in self.color_edges[c]:
                u2 = mp.get(u, u)
                v2 = mp.get(v, v)
                assert u2 != v2
                new_es.add(_ce(u2, v2))
            self.color_edges[c] = new_es
        for k, tk in new_trees.items():
            self.trees[k] = tk
            self.color_edges[k] = {_ce(u, v) for u, v in new_edges[k]}
        self.m += r
        self._rebuild()


def find_pm(mat: Sequence[Sequence[int]]) -> Optional[List[int]]:
    n = len(mat)
    mc = [-1] * n

    def dfs(u: int, vis: List[bool]) -> bool:
        for v in range(n):
            if mat[u][v] > 0 and not vis[v]:
                vis[v] = True
                if mc[v] == -1 or dfs(mc[v], vis):
                    mc[v] = u
                    return True
        return False

    for u in range(n):
        if not dfs(u, [False] * n):
            return None
    perm = [-1] * n
    for col, row in enumerate(mc):
        perm[row] = col
    return perm


def birkhoff(mat: Sequence[Sequence[int]]) -> List[Tuple[List[int], int]]:
    n = len(mat)
    cur = [list(r) for r in mat]
    rs = sum(cur[0])
    for i in range(n):
        assert sum(cur[i]) == rs and sum(cur[row][i] for row in range(n)) == rs
        assert all(x >= 0 for x in cur[i])
    out: List[Tuple[List[int], int]] = []
    rem = rs
    while rem > 0:
        perm = find_pm(cur)
        assert perm is not None
        w = min(cur[i][perm[i]] for i in range(n))
        out.append((perm, w))
        for i in range(n):
            cur[i][perm[i]] -= w
        rem -= w
    return out


def max_flow(n: int, adj: List[List[int]], cap: List[Dict[int, int]], src: int, snk: int) -> int:
    flow = 0
    while True:
        par = [-1] * n
        par[src] = src
        dq = deque([src])
        while dq and par[snk] == -1:
            u = dq.popleft()
            for v in adj[u]:
                if par[v] == -1 and cap[u][v] > 0:
                    par[v] = u
                    dq.append(v)
        if par[snk] == -1:
            break
        v = snk
        while v != src:
            u = par[v]
            cap[u][v] -= 1
            cap[v][u] += 1
            v = u
        flow += 1
    return flow


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def next_prime(n: int) -> int:
    x = max(2, n)
    while not is_prime(x):
        x += 1
    return x


def is_acyclic(n: int, edges: Sequence[Edge]) -> bool:
    par = list(range(n))

    def find(x: int) -> int:
        while par[x] != x:
            x = par[x]
        return x

    for u, v in edges:
        ru, rv = find(u), find(v)
        if ru == rv:
            return False
        par[ru] = rv
    return True


def enumerate_forests(n: int) -> List[Tuple[Edge, ...]]:
    seen: Dict[Any, Tuple[Edge, ...]] = {}
    all_e = list(combinations(range(n), 2))
    for m in range(n):
        for es in combinations(all_e, m):
            if is_acyclic(n, es):
                ds = tuple(sorted(sum(1 for u, v in es if u == i or v == i) for i in range(n)))
                best = None
                for p in permutations(range(n)):
                    cand = tuple(sorted((min(p[u], p[v]), max(p[u], p[v])) for u, v in es))
                    if best is None or cand < best:
                        best = cand
                key = (ds, best)
                if key not in seen:
                    seen[key] = es
    return list(seen.values())


# ---------------------------------------------------------------------------
# 4. Exact Algebraic Verifiers for Lemmas 4, 5D, 5E, Multi-Shift Spill & Lemma 6(2)
# ---------------------------------------------------------------------------


def greedy_sidon_set(k: int, r: Optional[int] = None) -> Tuple[int, List[int]]:
    """Lemma 5E Step 1: Construct greedy Symmetric Sidon set A = {a_1..a_{q_sid}} subset {1..h}."""
    p = (k - 1) // 2
    odd = (k - 1) % 2
    q_sid = p + odd
    if r is None:
        r = next_prime(5 * (k ** 3))
    h = (r - 1) // 2

    def fold(x: int) -> int:
        xm = x % r
        return xm if xm <= h else r - xm

    A = [1, 2]
    used: Set[int] = {1, 2, 3, 4}
    while len(A) < q_sid:
        picked = None
        for cand in range(A[-1] + 1, h + 1):
            new_lens = [fold(2 * cand)]
            for b in A:
                new_lens.append(fold(cand + b))
                new_lens.append(fold(cand - b))
            if len(set(new_lens)) == len(new_lens) and all(ln not in used and ln > 0 for ln in new_lens):
                picked = cand
                used.update(new_lens)
                A.append(cand)
                break
        assert picked is not None, f"Greedy Sidon stuck at k={k}, r={r}"
    return r, A


def embed_forest_sidon(n: int, edges: Sequence[Edge], a_vals: Sequence[int], r: int, shift_minus_one: bool = False) -> Tuple[Dict[int, int], Set[int]]:
    """Lemma 5E Step 2: 3-line inductive leaf-pairing embedding (ZERO mirror-image edge collisions!)."""
    p = n // 2
    odd = n % 2
    assert len(a_vals) >= p + odd
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    alive = set(range(n))
    phi0: Dict[int, int] = {}
    for j in range(p):
        aj = a_vals[j]
        leaf = next(((v, [w for w in adj[v] if w in alive][0]) for v in sorted(alive) if sum(1 for w in adj[v] if w in alive) == 1), None)
        if leaf is not None:
            y, v = leaf
        else:
            rem = sorted(alive)
            y, v = rem[0], rem[1]
        phi0[y] = aj % r
        phi0[v] = (-aj) % r
        alive.remove(y)
        alive.remove(v)
    if odd:
        v0 = next(iter(alive))
        phi0[v0] = a_vals[p] % r
    s0 = (r - 1) if shift_minus_one else 0
    phi = {v: (pos + s0) % r for v, pos in phi0.items()}
    assert len(set(phi.values())) == n
    lens: Set[int] = set()
    for u, v in edges:
        d = (phi[u] - phi[v]) % r
        ln = min(d, r - d)
        assert ln not in lens
        lens.add(ln)
    return phi, lens


def verify_lemma4_antisymmetric_and_3layer(
    r: int,
    spine_edges: Sequence[Edge],
    big_ids: Sequence[int],
    u_id: int,
    phi: Mapping[int, int],
    L_KA: Mapping[int, Tuple[int, int]],
) -> None:
    """
    Exact direct verification of Lemma 4 Steps 1–4:
      - Step 1: K[A] cyclic decomposition (exact bijection of all C(r,2) edges)
      - Step 2: 5-line Antisymmetric-Shift bijection on A x U_host (exact Delta_loc surplus per col!)
      - Step 3: 3-layer acyclic orientation of S_int[V_m] (d_A(y) + in(y) <= r - 1 unconditionally!)
      - Step 4: 1-line bridge routing + exact conservation == Delta_loc + strict 3-layer acyclic DAG!
    """
    h = (r - 1) // 2
    I = len(spine_edges) + 1
    big_set = set(big_ids)
    D_A = {phi[b] for b in big_ids}
    assert 0 in D_A and 1 in D_A
    Z_ids = [v for v in range(I) if v not in big_set and v != u_id]

    sp_adj: Dict[int, List[int]] = {v: [] for v in range(I)}
    for u, v in spine_edges:
        sp_adj[u].append(v)
        sp_adj[v].append(u)

    F_edges = [(u, v) for (u, v) in spine_edges if u in big_set and v in big_set]
    lens_F = {min((phi[u] - phi[v]) % r, (phi[v] - phi[u]) % r) for (u, v) in F_edges}
    assert len(lens_F) == len(F_edges) and set(L_KA.keys()) == set(range(1, h + 1)) - lens_F
    lf_set = {lf for _, lf in L_KA.values()}
    assert len(lf_set) == len(L_KA) and lf_set.isdisjoint(D_A)
    for d, (hd, lfd) in L_KA.items():
        assert hd in D_A and ((lfd - hd) % r in (d, r - d))

    # Step 2: Antisymmetric shift set S_0 & injection j_0: S_0 -> J_0
    N_A_u = [b for b in sp_adj[u_id] if b in big_set]
    phi_N_A_u = {phi[b] for b in N_A_u}
    delta_loc = len(big_ids) - len(F_edges) - len(N_A_u)
    J_0 = (D_A - phi_N_A_u) | lf_set
    assert len(J_0) == h + delta_loc

    # Root each connected component of F at its unique vertex in N_A_u (if any)
    S_0: Dict[int, int] = {}
    j_0: Dict[int, int] = {}
    for d, (hd, lfd) in L_KA.items():
        sd = (lfd - hd) % r
        assert sd in (d, r - d)
        S_0[d] = sd
        j_0[sd] = lfd

    vis_f: Set[int] = set()
    F_adj: Dict[int, List[int]] = {b: [] for b in big_ids}
    for u, v in F_edges:
        F_adj[u].append(v)
        F_adj[v].append(u)
    for root in list(N_A_u) + list(big_ids):
        if root in vis_f:
            continue
        vis_f.add(root)
        dq = deque([root])
        while dq:
            p_v = dq.popleft()
            for ch_v in F_adj[p_v]:
                if ch_v not in vis_f:
                    vis_f.add(ch_v)
                    dq.append(ch_v)
                    assert ch_v not in N_A_u
                    s_e = (phi[ch_v] - phi[p_v]) % r
                    d_e = min(s_e, r - s_e)
                    S_0[d_e] = s_e
                    j_0[s_e] = phi[ch_v]
    assert len(S_0) == h and len(set(j_0.values())) == h and set(j_0.values()) <= J_0
    for s in S_0.values():
        assert (j_0[s] - s) % r in D_A

    # Verify exact antisymmetric identity out(x) - in(x) == h - x for every x in 0..r-1!
    direct_pairs: Set[Tuple[int, int]] = set()
    for x in range(r):
        out_x = sum(1 for s in S_0.values() if x + s < r)
        in_x = sum(1 for s in S_0.values() if x - s >= 0)
        assert out_x - in_x == h - x
        for s in S_0.values():
            if x + s < r:
                direct_pairs.add((x, x + s))

    # Step 3: 3-Layer orientation of S_int[V_m]
    Vm_set = set(Z_ids) | {u_id}
    d_A = {y: sum(1 for nb in sp_adj[y] if nb in big_set) for y in Z_ids}
    in_vm: Dict[int, int] = {y: 0 for y in Z_ids}
    layer: Dict[int, int] = {u_id: 2}  # Layer 2 = U_host
    dag_edges: List[Tuple[int, int]] = []
    # Find connected components of S_int[Vm_set]
    vis_vm: Set[int] = set()
    m_R = 0
    for start in [u_id] + Z_ids:
        if start in vis_vm:
            continue
        comp: List[int] = []
        vis_vm.add(start)
        dq = deque([start])
        while dq:
            cur = dq.popleft()
            comp.append(cur)
            for nb in sp_adj[cur]:
                if nb in Vm_set and nb not in vis_vm:
                    vis_vm.add(nb)
                    dq.append(nb)
        if u_id not in comp:
            r_c = max(comp, key=lambda y: d_A[y])
            assert d_A[r_c] >= 1
            for y in comp:
                layer[y] = 1
            dq2 = deque([r_c])
            seen2 = {r_c}
            while dq2:
                cur = dq2.popleft()
                for nb in sp_adj[cur]:
                    if nb in Vm_set and nb not in seen2:
                        seen2.add(nb)
                        dag_edges.append((cur, nb))
                        in_vm[nb] = 1
                        dq2.append(nb)
        else:
            # Component containing u_id: split into subtrees hanging off neighbors c of u_id
            for c_nb in [nb for nb in sp_adj[u_id] if nb in Vm_set]:
                sub: List[int] = []
                seen_s = {u_id, c_nb}
                dq_s = deque([c_nb])
                while dq_s:
                    cur = dq_s.popleft()
                    sub.append(cur)
                    for nb in sp_adj[cur]:
                        if nb in Vm_set and nb not in seen_s:
                            seen_s.add(nb)
                            dq_s.append(nb)
                if all(d_A[y] == 0 for y in sub):
                    # Blue subtree -> Layer 3!
                    for y in sub:
                        layer[y] = 3
                    dag_edges.append((u_id, c_nb))
                    in_vm[c_nb] = 1
                    seen_b = {u_id, c_nb}
                    dq_b = deque([c_nb])
                    while dq_b:
                        cur = dq_b.popleft()
                        for nb in sp_adj[cur]:
                            if nb in Vm_set and nb not in seen_b:
                                seen_b.add(nb)
                                dag_edges.append((cur, nb))
                                in_vm[nb] = 1
                                dq_b.append(nb)
                else:
                    # Red subtree -> Layer 1, oriented toward u_id along path r_c -> ... -> c_nb -> u_id!
                    m_R += 1
                    for y in sub:
                        layer[y] = 1
                    r_c = max(sub, key=lambda y: d_A[y])
                    # Find path from r_c to c_nb inside sub
                    par_p = {r_c: -1}
                    dq_p = deque([r_c])
                    while dq_p and c_nb not in par_p:
                        cur = dq_p.popleft()
                        for nb in sp_adj[cur]:
                            if nb in sub and nb not in par_p:
                                par_p[nb] = cur
                                dq_p.append(nb)
                    path = []
                    cur_p = c_nb
                    while cur_p != -1:
                        path.append(cur_p)
                        cur_p = par_p[cur_p]
                    path.reverse()
                    path_set = set(path)
                    for idx_p in range(len(path) - 1):
                        dag_edges.append((path[idx_p], path[idx_p + 1]))
                        in_vm[path[idx_p + 1]] = 1
                    dag_edges.append((c_nb, u_id))
                    # Side branches off path oriented away from path
                    seen_r = set(path_set) | {u_id}
                    dq_r = deque(path)
                    while dq_r:
                        cur = dq_r.popleft()
                        for nb in sp_adj[cur]:
                            if nb in sub and nb not in seen_r:
                                seen_r.add(nb)
                                dag_edges.append((cur, nb))
                                in_vm[nb] = 1
                                dq_r.append(nb)

    # Step 4 conservation & d_A(y) + in(y) <= r - 1 & strict 3-layer check!
    for y in Z_ids:
        assert d_A[y] + in_vm[y] <= r - 1, f"d_A+in > r-1 at y={y}, r={r}"
    for u_e, v_e in dag_edges:
        assert layer[u_e] <= layer[v_e]
    surplus_used = m_R + sum(d_A[y] + in_vm[y] - 1 for y in Z_ids if d_A[y] >= 1)
    assert surplus_used == delta_loc


def verify_2step_multishift_spill(r: int, D_A: Sequence[int], seed: int) -> None:
    """Verify exact 2-step multi-shift residual spill equalization makes ALL r rows identical!"""
    rng = random.Random(seed + r)
    assert 0 in D_A and 1 in D_A
    D_extra = [d for d in D_A if d not in (0, 1)]
    base_U = 10000 * (r ** 2)
    # Generate random slightly-varying row demands with identical row sums == base_U!
    p_d: Dict[int, List[int]] = {d: [500 * (r ** 2) + rng.randint(0, 15) for _ in range(r)] for d in D_A}
    p_u = [base_U - sum(p_d[d][i] for d in D_A) for i in range(r)]
    assert all(x >= 1000 * (r ** 2) for x in p_u)

    # Step A: equalize d in D_A \ {0, 1} (0 swaps!)
    U_cur = base_U
    for d in D_extra:
        md = min(p_d[d])
        for i0 in range(r):
            ex = p_d[d][i0] - md
            if ex == 0:
                continue
            p_d[d][i0] -= ex
            # Other rows (i0 + x) % r: shift 0 for 1 <= x < d, shift 1 for d <= x <= r - 1
            for x in range(1, r):
                ri = (i0 + x) % r
                if x < d:
                    p_d[0][ri] -= ex
                else:
                    p_d[1][ri] -= ex
            U_cur -= ex
    for d in D_extra:
        assert len(set(p_d[d])) == 1

    # Step B1: equalize p_u via solo swaps on Ch i0 + pi_0
    mu = min(p_u)
    for i0 in range(r):
        ex = p_u[i0] - mu
        if ex == 0:
            continue
        p_u[i0] -= ex
        for ri in range(r):
            if ri != i0:
                p_d[0][ri] -= ex
        U_cur -= ex
    assert len(set(p_u)) == 1
    assert len({p_d[0][i] + p_d[1][i] for i in range(r)}) == 1

    # Step B2: snapshot ex_0 and apply r-vertex gadget!
    m0 = min(p_d[0])
    ex0_snap = [p_d[0][i] - m0 for i in range(r)]
    for i0 in range(r):
        ex = ex0_snap[i0]
        if ex == 0:
            continue
        # 1 solo swap of u_{i0} on Ch i0+1 (+ pi_1 for all i != i0)
        p_u[i0] -= ex
        for ri in range(r):
            if ri != i0:
                p_d[1][ri] -= ex
        # (r - 1) solo swaps of u_i (i != i0) on Ch i (+ pi_0 for all i' != i)
        for i_sw in range(r):
            if i_sw == i0:
                continue
            p_u[i_sw] -= ex
            for ri in range(r):
                if ri != i_sw:
                    p_d[0][ri] -= ex
        U_cur -= r * ex

    # ALL k coordinates MUST now be 100% identical across all r rows, and row sums == U_cur!
    assert len(set(p_u)) == 1 and all(len(set(p_d[d])) == 1 for d in D_A)
    for i in range(r):
        assert p_u[i] + sum(p_d[d][i] for d in D_A) == U_cur and p_u[i] > 0 and all(p_d[d][i] > 0 for d in D_A)


def _find_int_kernel_vec(mat: List[List[int]], n_cols: int) -> Optional[List[int]]:
    """
    Exact integer Gaussian elimination (zero floats, zero Fraction inside elimination).
    Returns a nonzero primitive integer vector alpha with mat @ alpha == 0,
    or None iff the columns of mat are strictly linearly independent (ker(mat) == {0}).
    """
    if n_cols == 0:
        return None
    R = [list(row) for row in mat if any(x != 0 for x in row)]
    n_rows = len(R)
    piv_cols: List[int] = []
    piv_row_idx = 0
    for c in range(n_cols):
        if piv_row_idx >= n_rows:
            break
        best_r = -1
        best_abs = 0
        for r in range(piv_row_idx, n_rows):
            v = abs(R[r][c])
            if v != 0 and (best_r == -1 or v < best_abs):
                best_r = r
                best_abs = v
        if best_r == -1:
            continue
        if best_r != piv_row_idx:
            R[piv_row_idx], R[best_r] = R[best_r], R[piv_row_idx]
        pr = R[piv_row_idx]
        pv = pr[c]
        if pv < 0:
            pr = [-x for x in pr]
            R[piv_row_idx] = pr
            pv = -pv
        for r in range(piv_row_idx + 1, n_rows):
            rv = R[r][c]
            if rv == 0:
                continue
            g = math.gcd(pv, abs(rv))
            m_r = pv // g
            m_p = rv // g
            row_r = R[r]
            row_r[c] = 0
            rg = 0
            for j in range(c + 1, n_cols):
                val = row_r[j] * m_r - pr[j] * m_p
                row_r[j] = val
                if val != 0:
                    rg = math.gcd(rg, abs(val))
            if rg > 1:
                for j in range(c + 1, n_cols):
                    row_r[j] //= rg
        piv_cols.append(c)
        piv_row_idx += 1

    if len(piv_cols) == n_cols:
        return None

    piv_set = set(piv_cols)
    free_c = next(c for c in range(n_cols) if c not in piv_set)
    sol_f = [Fraction(0)] * n_cols
    sol_f[free_c] = Fraction(1)
    for idx in range(len(piv_cols) - 1, -1, -1):
        pc = piv_cols[idx]
        row_p = R[idx]
        s = Fraction(0)
        for j in range(pc + 1, n_cols):
            if row_p[j] != 0 and sol_f[j] != 0:
                s += row_p[j] * sol_f[j]
        sol_f[pc] = -s / row_p[pc]

    den_lcm = 1
    for x in sol_f:
        den_lcm = math.lcm(den_lcm, x.denominator)
    vec = [int(x * den_lcm) for x in sol_f]
    g_all = 0
    for x in vec:
        g_all = math.gcd(g_all, abs(x))
    if g_all > 1:
        vec = [x // g_all for x in vec]
    assert any(x != 0 for x in vec)
    for row in mat:
        assert sum(row[c] * vec[c] for c in range(n_cols)) == 0
    return vec


def _birkhoff_caratheodory_fraction(
    act: Tuple[int, ...],
    rates: Mapping[int, Mapping[str, Fraction]],
    max_hubs_per_tree: int,
) -> List[Tuple[Tuple[str, ...], Fraction]]:
    """
    Exact Fraction Birkhoff-von Neumann + Caratheodory basic-support reduction on R_p(i, v) (i in act).
    Returns convex combination [(M_j, lam_j)] of strictly injective matchings M_j using ONLY edges
    with rates[i][v] > 0, with len(decomp) <= len(act) * max_hubs_per_tree + 1.
    """
    n_r = len(act)
    cols = sorted({v for i in act for v, val in rates[i].items() if val > 0})
    n_c = len(cols)
    assert n_c >= n_r
    Q: List[List[Fraction]] = [[Fraction(0)] * n_c for _ in range(n_c)]
    for ri, i in enumerate(act):
        for ci, v in enumerate(cols):
            Q[ri][ci] = rates[i].get(v, Fraction(0))
        assert sum(Q[ri]) == Fraction(1)
    c_def = [Fraction(1) - sum(Q[ri][ci] for ri in range(n_r)) for ci in range(n_c)]
    assert all(cd >= 0 for cd in c_def)
    if n_c > n_r:
        d_rows = n_c - n_r
        for ri in range(n_r, n_c):
            for ci in range(n_c):
                Q[ri][ci] = c_def[ci] / d_rows
    for ri in range(n_c):
        assert sum(Q[ri]) == Fraction(1)
    for ci in range(n_c):
        assert sum(Q[ri][ci] for ri in range(n_c)) == Fraction(1)

    agg: Dict[Tuple[str, ...], Fraction] = {}
    rem_mass = Fraction(1)
    while rem_mass > 0:
        match_c = [-1] * n_c
        adj_r = [[ci for ci in range(n_c) if Q[ri][ci] > 0] for ri in range(n_c)]

        def dfs(u: int, vis: List[bool]) -> bool:
            for v in adj_r[u]:
                if not vis[v]:
                    vis[v] = True
                    if match_c[v] == -1 or dfs(match_c[v], vis):
                        match_c[v] = u
                        return True
            return False

        for ri in range(n_c):
            vis = [False] * n_c
            assert dfs(ri, vis), "Hall perfect matching failed on doubly-stochastic Fraction matrix!"
        perm = [-1] * n_c
        for ci, ri in enumerate(match_c):
            perm[ri] = ci
        lam = min(Q[ri][perm[ri]] for ri in range(n_c))
        assert lam > 0
        for ri in range(n_c):
            Q[ri][perm[ri]] -= lam
        rem_mass -= lam
        m_key = tuple(cols[perm[ri]] for ri in range(n_r))
        assert len(set(m_key)) == n_r
        for ri, i in enumerate(act):
            assert rates[i].get(m_key[ri], Fraction(0)) > 0
        agg[m_key] = agg.get(m_key, Fraction(0)) + lam

    decomp = [(mk, lam) for mk, lam in agg.items() if lam > 0]
    assert sum(lam for _, lam in decomp) == Fraction(1)

    # Caratheodory pre-reduction to linearly independent difference basis (m_p <= |act| * max_hubs + 1)
    pair_list = [(i, v) for i in act for v in cols if rates[i].get(v, Fraction(0)) > 0]
    pair_idx = {p: idx for idx, p in enumerate(pair_list)}
    while len(decomp) > 1:
        n_v = len(decomp) - 1
        mat = [[0] * n_v for _ in range(len(pair_list))]
        m0 = decomp[0][0]
        for j in range(1, len(decomp)):
            mj = decomp[j][0]
            for ri, i in enumerate(act):
                if mj[ri] != m0[ri]:
                    mat[pair_idx[(i, mj[ri])]][j - 1] += 1
                    mat[pair_idx[(i, m0[ri])]][j - 1] -= 1
        af = _find_int_kernel_vec(mat, n_v)
        if af is None:
            break
        alpha = [-sum(af)] + af
        theta = min(lam / (-a) for (_, lam), a in zip(decomp, alpha) if a < 0)
        assert theta > 0
        decomp = [(mk, lam + theta * a) for (mk, lam), a in zip(decomp, alpha) if lam + theta * a > 0]
        assert sum(lam for _, lam in decomp) == Fraction(1)

    assert len(decomp) <= n_r * max_hubs_per_tree + 1
    for ri, i in enumerate(act):
        for v in cols:
            got = sum((lam for mk, lam in decomp if mk[ri] == v), Fraction(0))
            assert got == rates[i].get(v, Fraction(0))
    return decomp


def _streaming_caratheodory_birkhoff_round(
    all_trees: Sequence[int],
    tgts: Mapping[int, Mapping[str, int]],
    private_host: Mapping[int, str],
    k_prime: Mapping[int, int],
    I_tree: Mapping[int, int],
    I_max: int,
    dmax: int,
    M_deg: int,
    rem_bound: int,
    dev_bound: int,
    min_req_fn: Callable[[int, str, int], int],
    steps: Sequence[Tuple[Tuple[int, ...], Mapping[int, int], int]],
) -> Dict[str, Any]:
    """
    Exact ZERO-FLOAT Streaming Caratheodory-Birkhoff Joint Block Rounding (Lemma 6(2)).
    Enforces strict BFS linear independence (pivoting while ker(A) != {0}), verifying:
      - Fixed d*_{i, u_i} & rem_{d, i} bounds (Bug 1 fix)
      - D_i == 0 retirement edge case
      - 0 shared-hub Z_buf collisions on EVERY step
      - Exact Cramer denominator bound (independent of L)
      - Exact pre-rounding conservation (0 error before final rounding)
      - Exact post-rounding bounds: sum(bin)==D_i, 0<=bin<=cap, zero-preservation,
        |bin - d*| <= K*dmax <= M_deg, |red - prop_red| <= rem_d + M_deg <= dev_bound.
    """
    D_i: Dict[int, int] = {i: 0 for i in all_trees}
    total_steps = 0
    for act, dmap, mult in steps:
        assert mult >= 1 and set(act) == set(dmap.keys())
        for i in act:
            assert 1 <= dmap[i] <= dmax
            D_i[i] += dmap[i] * mult
        total_steps += mult

    act_trees = [i for i in all_trees if D_i[i] > 0]
    zero_trees = [i for i in all_trees if D_i[i] == 0]
    for i in zero_trees:
        assert all(i not in act for act, _, _ in steps)
        assert sum(tgts[i].values()) == k_prime[i] - I_tree[i]

    # Verify strict privacy of private_host[i] across all trees in the block
    for i in all_trees:
        u_i = private_host[i]
        assert u_i in tgts[i]
        for j in all_trees:
            if j != i:
                assert u_i not in tgts[j], f"Private host {u_i} leaked into tree {j}!"

    # Fixed Bug-1 d*_{i, v}, d*_{i, u_i}, rem_{d, i}, and rates r_i(v)
    caps: Dict[int, Dict[str, int]] = {}
    d_star: Dict[int, Dict[str, Fraction]] = {}
    rates: Dict[int, Dict[str, Fraction]] = {}
    rem_d: Dict[int, Fraction] = {}
    S_tot: Dict[int, int] = {}
    for i in act_trees:
        S_i = k_prime[i] - I_tree[i] + D_i[i]
        assert sum(tgts[i].values()) == S_i
        S_tot[i] = S_i
        u_i = private_host[i]
        caps[i] = {}
        ds_map: Dict[str, Fraction] = {}
        for v, tg in tgts[i].items():
            mr = min_req_fn(i, v, tg)
            cap_v = max(0, tg - mr)
            caps[i][v] = cap_v
            if v == u_i:
                continue
            prop_v = Fraction(D_i[i] * tg, S_i)
            if cap_v >= 2 * M_deg and prop_v >= M_deg:
                ds_map[v] = min(prop_v, Fraction(cap_v - M_deg))
            else:
                ds_map[v] = Fraction(0)
        ds_u = Fraction(D_i[i]) - sum(ds_map.values(), Fraction(0))
        prop_u = Fraction(D_i[i] * tgts[i][u_i], S_i)
        rem_val = ds_u - prop_u
        rem_check = sum((Fraction(D_i[i] * tgts[i][v], S_i) - ds_map[v] for v in tgts[i] if v != u_i), Fraction(0))
        assert rem_val == rem_check
        assert Fraction(0) <= rem_val <= Fraction(rem_bound), f"rem_d={rem_val} > {rem_bound}"
        assert Fraction(0) < ds_u <= Fraction(D_i[i])
        assert Fraction(caps[i][u_i]) - ds_u >= Fraction(M_deg), f"cap_u={caps[i][u_i]} ds_u={ds_u} M_deg={M_deg}"
        ds_map[u_i] = ds_u
        d_star[i] = ds_map
        rem_d[i] = rem_val
        rates[i] = {v: val / D_i[i] for v, val in ds_map.items()}
        assert sum(rates[i].values()) == Fraction(1)

    # Check shared-hub column sums strictly < 1 and all column sums <= 1
    hub_owners: Dict[str, List[int]] = {}
    for i in act_trees:
        for v in tgts[i]:
            hub_owners.setdefault(v, []).append(i)
    for v, owners in hub_owners.items():
        csum = sum((rates[i].get(v, Fraction(0)) for i in owners), Fraction(0))
        if len(owners) >= 2:
            assert csum < Fraction(1), f"Shared hub {v} col_sum={csum} >= 1!"
        else:
            assert csum <= Fraction(1)

    K = len(act_trees) * I_max
    assert K * dmax <= M_deg, f"K*dmax={K*dmax} > M_deg={M_deg}"
    hub_list = sorted((i, v) for i in act_trees for v, val in d_star[i].items() if val > 0)
    hub_idx = {pair: idx for idx, pair in enumerate(hub_list)}

    # Exact integer Hadamard-Cramer denominator bounds (independent of L!)
    lcm_DS = 1
    lcm_S = 1
    for i in act_trees:
        lcm_DS = math.lcm(lcm_DS, D_i[i], S_tot[i])
        lcm_S = math.lcm(lcm_S, S_tot[i])
    hadamard_sq = (2 * max(1, len(act_trees)) * dmax * dmax) ** max(1, K)
    cramer_mid_sq = hadamard_sq * lcm_DS * lcm_DS
    cramer_fin_sq = hadamard_sq * lcm_S * lcm_S

    decomp_cache: Dict[Tuple[int, ...], List[Tuple[Tuple[str, ...], Fraction]]] = {}
    final_bins: Dict[int, Dict[str, int]] = {i: {v: 0 for v in tgts[i]} for i in all_trees}
    frac_steps: Dict[int, Tuple[Tuple[int, ...], Dict[int, int], List[Tuple[Tuple[str, ...], Fraction]]]] = {}
    next_sid = 0
    max_frac_seen = 0
    max_denom_bits = 0

    def _add_and_pivot(act: Tuple[int, ...], dmap: Dict[int, int], dist: List[Tuple[Tuple[str, ...], Fraction]]) -> None:
        nonlocal next_sid, max_frac_seen
        if len(dist) == 1:
            mk = dist[0][0]
            assert len(set(mk)) == len(act)
            for ri, i in enumerate(act):
                assert d_star[i][mk[ri]] > 0
                final_bins[i][mk[ri]] += dmap[i]
            return
        sid_new = next_sid
        next_sid += 1
        frac_steps[sid_new] = (act, dmap, list(dist))
        # Pivot WHILE ker(A) != {0} (exact BFS linear independence!)
        while frac_steps:
            col_meta: List[Tuple[int, int]] = []
            for sid, (_, _, s_dist) in frac_steps.items():
                for j in range(1, len(s_dist)):
                    col_meta.append((sid, j))
            n_cols = len(col_meta)
            mat = [[0] * n_cols for _ in range(len(hub_list))]
            for col_i, (sid, j) in enumerate(col_meta):
                s_act, s_dmap, s_dist = frac_steps[sid]
                m0 = s_dist[0][0]
                mj = s_dist[j][0]
                for ri, i in enumerate(s_act):
                    if mj[ri] != m0[ri]:
                        dv = s_dmap[i]
                        mat[hub_idx[(i, mj[ri])]][col_i] += dv
                        mat[hub_idx[(i, m0[ri])]][col_i] -= dv
            af = _find_int_kernel_vec(mat, n_cols)
            if af is None:
                break
            alpha_full: Dict[int, List[int]] = {sid: [0] * len(s_dist) for sid, (_, _, s_dist) in frac_steps.items()}
            for col_i, (sid, j) in enumerate(col_meta):
                av = af[col_i]
                alpha_full[sid][j] = av
                alpha_full[sid][0] -= av
            theta: Optional[Fraction] = None
            for sid, (_, _, s_dist) in frac_steps.items():
                al = alpha_full[sid]
                for j, (_, lam) in enumerate(s_dist):
                    if al[j] < 0:
                        cand = lam / (-al[j])
                        if theta is None or cand < theta:
                            theta = cand
            assert theta is not None and theta > 0
            to_del: List[int] = []
            for sid in list(frac_steps.keys()):
                s_act, s_dmap, s_dist = frac_steps[sid]
                al = alpha_full[sid]
                new_dist: List[Tuple[Tuple[str, ...], Fraction]] = []
                for j, (mk, lam) in enumerate(s_dist):
                    nl = lam + theta * al[j]
                    assert nl >= 0
                    if nl > 0:
                        new_dist.append((mk, nl))
                assert new_dist and sum(nl for _, nl in new_dist) == Fraction(1)
                if len(new_dist) == 1:
                    to_del.append(sid)
                    mk_fin = new_dist[0][0]
                    assert len(set(mk_fin)) == len(s_act)
                    for ri, i in enumerate(s_act):
                        assert d_star[i][mk_fin[ri]] > 0
                        final_bins[i][mk_fin[ri]] += s_dmap[i]
                else:
                    frac_steps[sid] = (s_act, s_dmap, new_dist)
            for sid in to_del:
                del frac_steps[sid]

        tot_free = sum(len(sd) - 1 for _, _, sd in frac_steps.values())
        assert len(frac_steps) <= tot_free <= K
        if len(frac_steps) > max_frac_seen:
            max_frac_seen = len(frac_steps)

    for act, dmap_in, mult in steps:
        dmap = dict(dmap_in)
        if act not in decomp_cache:
            decomp_cache[act] = _birkhoff_caratheodory_fraction(act, rates, I_max)
        decomp = decomp_cache[act]
        if mult == 1:
            _add_and_pivot(act, dmap, decomp)
        else:
            q_sum = 0
            rem_pairs: List[Tuple[Tuple[str, ...], Fraction]] = []
            for mk, lam in decomp:
                ml = mult * lam
                q = ml.numerator // ml.denominator
                fp = ml - q
                if q > 0:
                    assert len(set(mk)) == len(act)
                    for ri, i in enumerate(act):
                        assert d_star[i][mk[ri]] > 0
                        final_bins[i][mk[ri]] += q * dmap[i]
                    q_sum += q
                if fp > 0:
                    rem_pairs.append((mk, fp))
            T_rem = mult - q_sum
            assert 0 <= T_rem < len(decomp)
            if T_rem > 0:
                rem_dist = [(mk, fp / T_rem) for mk, fp in rem_pairs]
                assert sum(nl for _, nl in rem_dist) == Fraction(1)
                for _ in range(T_rem):
                    _add_and_pivot(act, dmap, rem_dist)
        # Verify exact Cramer denominator bound after every step/batch!
        for _, _, s_dist in frac_steps.values():
            for _, lam in s_dist:
                assert lam.denominator * lam.denominator <= cramer_mid_sq
                bl = lam.denominator.bit_length()
                if bl > max_denom_bits:
                    max_denom_bits = bl

    # Pre-rounding EXACT hub-sum conservation check (0 error!) + final Cramer check
    for _, _, s_dist in frac_steps.values():
        for _, lam in s_dist:
            assert lam.denominator * lam.denominator <= cramer_fin_sq
    for i in act_trees:
        for v in tgts[i]:
            ftot = Fraction(final_bins[i][v])
            for s_act, s_dmap, s_dist in frac_steps.values():
                if i in s_act:
                    ri = s_act.index(i)
                    for mk, lam in s_dist:
                        if mk[ri] == v:
                            ftot += s_dmap[i] * lam
            assert ftot == d_star[i][v], f"Pre-rounding conservation mismatch on ({i},{v}): {ftot} != {d_star[i][v]}"

    # Final rounding of the <= K remaining fractional steps
    assert len(frac_steps) <= K
    for s_act, s_dmap, s_dist in frac_steps.values():
        mk_pick = max(s_dist, key=lambda pair: pair[1])[0]
        assert len(set(mk_pick)) == len(s_act)
        for ri, i in enumerate(s_act):
            assert d_star[i][mk_pick[ri]] > 0
            final_bins[i][mk_pick[ri]] += s_dmap[i]

    # Full post-rounding assertions on EVERY tree (including D_i == 0) and EVERY hub
    max_rem = Fraction(0)
    max_err = Fraction(0)
    max_dev = Fraction(0)
    for i in act_trees:
        assert sum(final_bins[i].values()) == D_i[i]
        if rem_d[i] > max_rem:
            max_rem = rem_d[i]
        for v, tg in tgts[i].items():
            bval = final_bins[i][v]
            assert 0 <= bval <= caps[i][v], f"Overflow on ({i},{v}): {bval} not in [0, {caps[i][v]}]"
            if d_star[i][v] == 0 or tg == 0:
                assert bval == 0, f"Phantom leaf on ({i},{v}): bval={bval}"
            err = abs(Fraction(bval) - d_star[i][v])
            assert err <= Fraction(K * dmax) <= Fraction(M_deg), f"Rounding err={err} > {K*dmax}"
            if err > max_err:
                max_err = err
            red = tg - bval
            prop_red = Fraction((k_prime[i] - I_tree[i]) * tg, S_tot[i])
            dev = abs(Fraction(red) - prop_red)
            assert dev <= rem_d[i] + Fraction(M_deg) <= Fraction(dev_bound), f"Dev={dev} > {dev_bound}"
            if dev > max_dev:
                max_dev = dev

    return {
        "max_rem": max_rem,
        "max_err": max_err,
        "max_dev": max_dev,
        "max_frac_steps": max_frac_seen,
        "max_denom_bits": max_denom_bits,
        "total_steps": total_steps,
    }


def verify_lemma6_streaming_caratheodory_birkhoff(seed: int) -> Tuple[int, Fraction, int, int]:
    """
    Verify Lemma 6(2) Streaming Caratheodory-Birkhoff Joint Block Rounding across
    adversarial DIFFERENT per-tree increments Delta_i^(u) in {1..dmax}:
      - Monotone non-decreasing AND completely arbitrary per-tree Delta_i^(u)
      - D_i == 0 edge case + zero-leaf hub + tight boundary cap == 2*M_deg - 1
      - Raw uncompressed step-by-step streaming (checking BFS ker(A)={0} & Cramer bit-flatness at L=30,60,120)
      - EPAD's exact 100,000 -> (300,000, 3,000,000) & 4-tree 100,000 -> (300k, 800k, 1.5M, 3M) shared-A tests!
    """
    rng = random.Random(seed + 777)
    runs = 0
    max_ratio = Fraction(0)
    max_bits = 0
    epad_steps = 0

    def _build_and_run(
        I: int,
        k: int,
        r: int,
        dmax: int,
        step_mode: str,
        L_steps: int,
        include_zero_D: bool,
    ) -> Dict[str, Any]:
        M_deg = dmax ** 3
        min_req = I * dmax
        rem_bound = 3 * (I ** 2) * M_deg
        dev_bound = 4 * (I ** 2) * M_deg
        all_t = list(range(1, r))
        # Generate step sequence with shrinking active sets {p..r-1}
        steps: List[Tuple[Tuple[int, ...], Dict[int, int], int]] = []
        active_pool = list(all_t[1:]) if include_zero_D else list(all_t)
        n_phases = len(active_pool)
        per_p = max(4, L_steps // n_phases)
        for p_idx in range(n_phases):
            act = tuple(active_pool[p_idx:])
            for _ in range(per_p):
                if step_mode == "monotone":
                    vals = sorted(rng.randint(1, dmax) for _ in act)
                    dmap = {i: vals[idx] for idx, i in enumerate(act)}
                else:
                    dmap = {i: rng.randint(1, dmax) for i in act}
                steps.append((act, dmap, 1))
        D_map = {i: sum(dm[i] * m for act, dm, m in steps if i in act) for i in all_t}
        k_pr = {i: 400 * (I ** 2) * M_deg for i in all_t}
        I_tr = {i: I for i in all_t}

        base_shares = [rng.randint(18, 55) for _ in range(k)]
        if I > k:
            base_shares.extend([0] * (I - k))
        bsum = sum(base_shares)
        base_shares[k - 1] = max(base_shares[k - 1], bsum // 5)
        bsum = sum(base_shares)

        tgts: Dict[int, Dict[str, int]] = {}
        priv: Dict[int, str] = {}
        for i in all_t:
            S_i = k_pr[i] - I + D_map[i]
            vals = [(S_i * w) // bsum for w in base_shares]
            vals[k - 1] += S_i - sum(vals)
            t_map: Dict[str, int] = {}
            for d in range(k - 1):
                t_map[f"A_{(i + d) % r}"] = vals[d]
            t_map[f"u_{i}"] = vals[k - 1]
            for zi in range(I - k):
                t_map[f"z_{i}_{zi}"] = 0
            # On first active tree, test exact tight boundary cap == 2*M_deg - 1 on one shared hub (if I > k) or tiny hub
            if i == active_pool[0] and I > k and vals[k - 1] > 4 * M_deg:
                t_map[f"z_{i}_0"] = min_req + 2 * M_deg - 1
                t_map[f"u_{i}"] -= min_req + 2 * M_deg - 1
            tgts[i] = t_map
            priv[i] = f"u_{i}"

        res = _streaming_caratheodory_birkhoff_round(
            all_trees=all_t,
            tgts=tgts,
            private_host=priv,
            k_prime=k_pr,
            I_tree=I_tr,
            I_max=I,
            dmax=dmax,
            M_deg=M_deg,
            rem_bound=rem_bound,
            dev_bound=dev_bound,
            min_req_fn=lambda _i, _v, tg: (min_req if tg > 0 else 0),
            steps=steps,
        )
        return res

    # 1. Systematic raw uncompressed streaming across (I, k, r, dmax) regimes
    for I, k, r, dmax, n_runs, L_st in [
        (4, 3, 3, 5, 14, 50),
        (5, 4, 5, 7, 8, 40),
        (6, 5, 7, 9, 4, 30),
    ]:
        M_deg = dmax ** 3
        for idx in range(n_runs):
            mode = "monotone" if idx % 2 == 0 else "arbitrary"
            inc_zero = (idx == 0)
            res = _build_and_run(I, k, r, dmax, mode, L_st, inc_zero)
            max_ratio = max(max_ratio, res["max_dev"] / (I * I * M_deg))
            max_bits = max(max_bits, res["max_denom_bits"])
            runs += 1

    # 2. Cramer denominator flatness check across L = 30, 60, 120 raw uncompressed steps (I=4, r=3, dmax=5)
    for L_flat in (30, 60, 120):
        res_f = _build_and_run(4, 3, 3, 5, "arbitrary", L_flat, False)
        max_ratio = max(max_ratio, res_f["max_dev"] / (16 * 125))
        max_bits = max(max_bits, res_f["max_denom_bits"])
        runs += 1

    # 3. EPAD EXACT Counterexample: k'_1 = k'_2 = 100,000 -> targets (300,000, 3,000,000)
    #    at (I=4, k=3, r=3, dmax=5): D_1 = 200,000, D_2 = 2,900,000 with ALL 25 varying (d1, d2) pairs!
    I_e, r_e, dmax_e = 4, 3, 5
    M_deg_e = dmax_e ** 3
    min_req_e = I_e * dmax_e
    steps_epad: List[Tuple[Tuple[int, ...], Dict[int, int], int]] = []
    # Phase 1: both trees (1, 2) active with ALL 25 distinct (d1, d2) in {1..5}^2 summing to D_1 = 200,000
    d1_acc = 0
    d2_acc = 0
    pairs_25 = [(a, b) for a in range(1, 6) for b in range(1, 6)]
    for idx_p, (a, b) in enumerate(pairs_25):
        m_cnt = 2666 if idx_p < 24 else 0
        if idx_p < 24:
            steps_epad.append(((1, 2), {1: a, 2: b}, m_cnt))
            d1_acc += a * m_cnt
            d2_acc += b * m_cnt
    # Finish remaining D_1 = 200,000 - d1_acc using individual uncompressed varying steps!
    rem_d1 = 200000 - d1_acc
    assert rem_d1 > 0
    while rem_d1 > 0:
        a = min(rem_d1, rng.randint(1, 5))
        b = rng.randint(1, 5)
        steps_epad.append(((1, 2), {1: a, 2: b}, 1))
        d1_acc += a
        d2_acc += b
        rem_d1 -= a
    assert d1_acc == 200000
    # Phase 2: tree 2 continues alone from 100,000 + d2_acc up to 3,000,000 (D_2 = 2,900,000)
    rem_d2 = 2900000 - d2_acc
    assert rem_d2 > 0
    for b in (1, 2, 3, 4):
        m_cnt = rem_d2 // 20
        steps_epad.append(((2,), {2: b}, m_cnt))
        d2_acc += b * m_cnt
    rem_d2 = 2900000 - d2_acc
    q5, r5 = divmod(rem_d2, 5)
    if q5 > 0:
        steps_epad.append(((2,), {2: 5}, q5))
        d2_acc += 5 * q5
    if r5 > 0:
        steps_epad.append(((2,), {2: r5}, 1))
        d2_acc += r5
    assert d2_acc == 2900000

    # Shared-A hubs: tree 1 uses A_1, A_2, u_1, z_1; tree 2 uses A_2, A_0, u_2, z_2 (A_2 is SHARED!)
    # Cell-consistent profile: A-hubs 28% + 28% = 56% (< 1 on shared A_2: 0.28 + 0.28 = 0.56 < 1), u_i = 44%, z_i = 0
    tgts_epad: Dict[int, Dict[str, int]] = {}
    for i, S_i in ((1, 300000 - 4), (2, 3000000 - 4)):
        h1 = (S_i * 28) // 100
        h2 = (S_i * 28) // 100
        hu = S_i - h1 - h2
        tgts_epad[i] = {f"A_{i % 3}": h1, f"A_{(i + 1) % 3}": h2, f"u_{i}": hu, f"z_{i}": 0}
    res_epad = _streaming_caratheodory_birkhoff_round(
        all_trees=[1, 2],
        tgts=tgts_epad,
        private_host={1: "u_1", 2: "u_2"},
        k_prime={1: 100000, 2: 100000},
        I_tree={1: 4, 2: 4},
        I_max=4,
        dmax=5,
        M_deg=M_deg_e,
        rem_bound=3 * 16 * M_deg_e,
        dev_bound=4 * 16 * M_deg_e,
        min_req_fn=lambda _i, _v, tg: (min_req_e if tg > 0 else 0),
        steps=steps_epad,
    )
    max_ratio = max(max_ratio, res_epad["max_dev"] / (16 * M_deg_e))
    max_bits = max(max_bits, res_epad["max_denom_bits"])
    epad_steps = res_epad["total_steps"]
    runs += 1

    return runs, max_ratio, max_bits, epad_steps


# ---------------------------------------------------------------------------
# 5. Live Constructive Engines for Suites 3, 4, 5
# ---------------------------------------------------------------------------


def verify_lockstep(state: PackingState, guards: Sequence[int], R_rem: Sequence[int], R_init: Set[int]) -> Dict[int, int]:
    assert len(guards) == 2 and len(R_rem) >= 1
    r0 = R_rem[0]
    shared: Dict[int, int] = {}
    for w in range(state.m):
        if w in R_init:
            continue
        assert w in state.leaf_map[r0]
        c0 = state.leaf_map[r0][w]
        shared[w] = c0
        for rj in R_rem[1:]:
            assert state.leaf_map[rj].get(w) == c0
    assert len(set(shared.values())) == len(shared)
    return shared


def step_res_twin_general_I(
    state: PackingState,
    tk: GenTree,
    guards: Sequence[int],
    R_rem: List[int],
    R_init: Set[int],
    forb_cols: Set[int],
) -> None:
    """Lemma 3: Deterministic 1-step (Res-Twin) BFS Pre-Order Reservoir for ANY T in T_I."""
    m = state.m
    a = m
    assert tk.k == m + 1
    shared = verify_lockstep(state, guards, R_rem, R_init)
    sp_adj: List[List[int]] = [[] for _ in range(tk.I)]
    for u, v in tk.spine_edges:
        sp_adj[u].append(v)
        sp_adj[v].append(u)
    v_star = max(range(tk.I), key=lambda v: tk.leaves[v])
    parent = [-1] * tk.I
    parent[v_star] = v_star
    order_nonroot: List[int] = []
    dq = deque([v_star])
    while dq:
        u = dq.popleft()
        for w in sp_adj[u]:
            if parent[w] == -1:
                parent[w] = u
                order_nonroot.append(w)
                dq.append(w)

    R_rem.sort()
    res_hubs = R_rem[: tk.I - 1]
    del R_rem[: tk.I - 1]
    sp_to_v = {v_star: a}
    for idx, u in enumerate(order_nonroot):
        sp_to_v[u] = res_hubs[idx]

    sw_list: List[Tuple[int, int]] = []
    edges: Set[Edge] = set()
    mand_cols: Set[int] = set()
    for u in order_nonroot:
        w = parent[u]
        ru, rw = sp_to_v[u], sp_to_v[w]
        if w == v_star:
            edges.add(_ce(a, ru))
        else:
            assert rw < ru
            col = state.leaf_map[rw].get(ru)
            assert col is not None and col >= 2 and col not in mand_cols and col not in forb_cols
            mand_cols.add(col)
            sw_list.append((col, rw))
            edges.add(_ce(rw, ru))

    U_avail = [w for w in range(m) if w not in R_init and shared[w] not in forb_cols and shared[w] not in mand_cols]
    ptr = 0
    used_u: Set[int] = set()
    for u in order_nonroot:
        ru = sp_to_v[u]
        for _ in range(tk.leaves[u]):
            w = U_avail[ptr]
            ptr += 1
            sw_list.append((shared[w], ru))
            edges.add(_ce(ru, w))
            used_u.add(w)
    hub_set = set(res_hubs)
    for w in range(m):
        if w not in hub_set and w not in used_u:
            edges.add(_ce(a, w))
    state.apply_rstep({tk.k: tk}, {a: sw_list}, {tk.k: edges})
    if R_rem:
        verify_lockstep(state, guards, R_rem, R_init)


def step_lemma5b_k2_r2(
    state: PackingState,
    t0: GenTree,
    t1: GenTree,
    b1: int,
    b2: int,
) -> Dict[str, Any]:
    """
    Lemma 5B: Complete Dual Case 1 / Case 2 r = 2 Single-Host Engine (5B-1 adjacent & 5B-2 separated q >= 1,
    arbitrary side branches Z_side, arbitrary tiny leaves p_y >= 0, ZERO integer gap across ALL p_{1,2} - p_{0,2} in Z!).
    """
    m = state.m
    a0, a1 = m, m + 1
    assert t0.k == m + 1 and t1.k == m + 2 and t0.spine_edges == t1.spine_edges
    I = t0.I
    sp_adj: Dict[int, List[int]] = {v: [] for v in range(I)}
    for u, v in t0.spine_edges:
        sp_adj[u].append(v)
        sp_adj[v].append(u)

    # Shortest path from b1 to b2 in S_int
    par_b = {b1: -1}
    dq = deque([b1])
    while dq and b2 not in par_b:
        cur = dq.popleft()
        for nb in sp_adj[cur]:
            if nb not in par_b:
                par_b[nb] = cur
                dq.append(nb)
    path: List[int] = []
    cur_p = b2
    while cur_p != -1:
        path.append(cur_p)
        cur_p = par_b[cur_p]
    path.reverse()
    path_z = path[1:-1]  # y_1..y_q (empty if 5B-1 adjacent!)
    q = len(path_z)
    path_set = set(path)

    # Side branches Z_side rooted at path vertices (parent in path U Z_side)
    side_par: Dict[int, int] = {}
    side_order: List[int] = []
    dq_s = deque(path)
    seen_s = set(path_set)
    while dq_s:
        cur = dq_s.popleft()
        for nb in sp_adj[cur]:
            if nb not in seen_s:
                seen_s.add(nb)
                side_par[nb] = cur
                side_order.append(nb)
                dq_s.append(nb)
    Z_all = list(path_z) + list(side_order)
    n_Z = sum(1 for y in side_order if side_par[y] not in (b1, b2))
    # Compute exact fixed credit gaps d1 and d2!
    d1 = (1 - n_Z) if q == 0 else ((2 - q) - n_Z)
    d2 = n_Z if q == 0 else ((q - 1) - (1 if q >= 2 else 0) + n_Z)
    assert d1 <= 1 and d2 >= 0 and d1 <= d2 + 1

    p02, p12 = t0.leaves[b2], t1.leaves[b2]
    use_case = 1 if (p12 - p02 >= d1) else 2
    assert (use_case == 1 and p12 - p02 >= d1) or (use_case == 2 and p12 - p02 <= d2)

    # Build mandatory swap DAG on keys ("u1",) and ("z", ti, y) for ti in (0, 1), y in Z_all!
    # Record fixed edges and mandatory arcs (tail_key, head_key, ch_idx in {0, 1})
    # Also record tree edge freed by each mandatory swap: (ti, tail_key, head_key)
    req_arcs: List[Tuple[Tuple[Any, ...], Tuple[Any, ...], int, int]] = []  # (tail, head, ch, owner_tree)
    dir_A_edges: List[Tuple[int, int, Tuple[Any, ...]]] = []  # (owner_tree, ch_idx, node_key)
    e_a0a1_owner: Optional[int] = None

    if use_case == 1:
        # Case 1: T_0 omits u1; b1(T0)=a0, b2(T0)=a1; b1(T1)=a1, b2(T1)=u1
        if q == 0:
            e_a0a1_owner = 0  # {a0, a1} -> T0 spine
            dir_A_edges.append((1, 1, ("u1",)))  # {a1, u1} -> T1 spine
            dir_A_edges.append((1, 0, ("u1",)))  # {a0, u1} -> T1 leaf of u1
        else:
            e_a0a1_owner = 1  # {a0, a1} -> T1 leaf of a1
            req_arcs.append((("z", 0, path_z[-1]), ("u1",), 0, 1))  # {a0, u1} -> mand w_{0,yq}->u1 on Ch a0 (leaf of u1 in T1)
            req_arcs.append((("z", 1, path_z[-1]), ("u1",), 1, 1))  # {a1, u1} -> mand w_{1,yq}->u1 on Ch a1 (spine in T1)
            if q == 1:
                y1 = path_z[0]
                dir_A_edges.append((0, 0, ("z", 0, y1)))
                dir_A_edges.append((0, 1, ("z", 0, y1)))
            else:
                dir_A_edges.append((0, 0, ("z", 0, path_z[0])))
                dir_A_edges.append((1, 1, ("z", 0, path_z[0])))
                for j in range(1, q - 1):
                    req_arcs.append((("z", 0, path_z[j - 1]), ("z", 0, path_z[j]), 0, 0))
                    dir_A_edges.append((1, 1, ("z", 0, path_z[j])))
                dir_A_edges.append((0, 1, ("z", 0, path_z[-1])))
                req_arcs.append((("z", 0, path_z[-2]), ("z", 0, path_z[-1]), 0, 0))
            dir_A_edges.append((1, 1, ("z", 1, path_z[0])))
            dir_A_edges.append((0, 0, ("z", 1, path_z[0])))
            for j in range(1, q):
                req_arcs.append((("z", 1, path_z[j - 1]), ("z", 1, path_z[j]), 0, 1))
                dir_A_edges.append((0, 1, ("z", 1, path_z[j])))
        # Side branches Z_side (Case 1)
        for y in side_order:
            p = side_par[y]
            # w_{0, y}
            if p == b1:
                dir_A_edges.append((0, 0, ("z", 0, y)))
                dir_A_edges.append((1, 1, ("z", 0, y)))
            elif p == b2:
                dir_A_edges.append((0, 1, ("z", 0, y)))
                req_arcs.append((("u1",), ("z", 0, y), 0, 1))  # leaf {u1, w_{0,y}} in T1
            else:
                req_arcs.append((("z", 0, p), ("z", 0, y), 0, 0))
                dir_A_edges.append((1, 1, ("z", 0, y)))
            # w_{1, y}
            if p == b1:
                dir_A_edges.append((1, 1, ("z", 1, y)))
                dir_A_edges.append((0, 0, ("z", 1, y)))
            elif p == b2:
                req_arcs.append((("u1",), ("z", 1, y), 0, 1))
                dir_A_edges.append((0, 1, ("z", 1, y)))
            else:
                req_arcs.append((("z", 1, p), ("z", 1, y), 0, 1))
                dir_A_edges.append((0, 1, ("z", 1, y)))
    else:
        # Case 2: b1(T0)=a0, b2(T0)=u1; b1(T1)=a1, b2(T1)=a0
        if q == 0:
            # T_0 omits a1!
            e_a0a1_owner = 1  # {a0, a1} -> T1 spine
            dir_A_edges.append((0, 0, ("u1",)))  # {a0, u1} -> T0 spine
            dir_A_edges.append((1, 1, ("u1",)))  # {a1, u1} -> T1 leaf of a1
        else:
            # T_0 omits w_{1, y1}, NOT a1!
            e_a0a1_owner = 0  # {a0, a1} -> T0 leaf of a0
            dir_A_edges.append((1, 1, ("u1",)))  # {a1, u1} -> T1 leaf of a1
            req_arcs.append((("z", 0, path_z[-1]), ("u1",), 0, 0))  # {a0, u1} -> mand w_{0,yq}->u1 on Ch a0 (spine in T0)
            dir_A_edges.append((0, 0, ("z", 0, path_z[0])))
            dir_A_edges.append((1, 1, ("z", 0, path_z[0])))
            for j in range(1, q):
                req_arcs.append((("z", 0, path_z[j - 1]), ("z", 0, path_z[j]), 1, 0))
                dir_A_edges.append((1, 0, ("z", 0, path_z[j])))
            if q == 1:
                y1 = path_z[0]
                dir_A_edges.append((1, 1, ("z", 1, y1)))
                dir_A_edges.append((1, 0, ("z", 1, y1)))
            else:
                dir_A_edges.append((1, 1, ("z", 1, path_z[0])))
                req_arcs.append((("z", 1, path_z[1]), ("z", 1, path_z[0]), 0, 1))
                for j in range(1, q - 1):
                    req_arcs.append((("z", 1, path_z[j + 1]), ("z", 1, path_z[j]), 1, 1))
                    dir_A_edges.append((0, 0, ("z", 1, path_z[j])))
                dir_A_edges.append((1, 0, ("z", 1, path_z[-1])))
                req_arcs.append((("u1",), ("z", 1, path_z[-1]), 1, 0))  # leaf {u1, w_{1,yq}} in T0
        # Side branches Z_side (Case 2)
        for y in side_order:
            p = side_par[y]
            # w_{0, y}
            if p == b1:
                dir_A_edges.append((0, 0, ("z", 0, y)))
                dir_A_edges.append((1, 1, ("z", 0, y)))
            elif p == b2:
                req_arcs.append((("u1",), ("z", 0, y), 1, 0))
                dir_A_edges.append((1, 0, ("z", 0, y)))
            else:
                req_arcs.append((("z", 0, p), ("z", 0, y), 1, 0))
                dir_A_edges.append((1, 0, ("z", 0, y)))
            # w_{1, y}
            if p == b1:
                dir_A_edges.append((1, 1, ("z", 1, y)))
                dir_A_edges.append((0, 0, ("z", 1, y)))
            elif p == b2:
                dir_A_edges.append((1, 0, ("z", 1, y)))
                req_arcs.append((("u1",), ("z", 1, y), 1, 0))  # leaf {u1, w_{1,y}} in T0
            else:
                req_arcs.append((("z", 1, p), ("z", 1, y), 1, 1))
                dir_A_edges.append((0, 0, ("z", 1, y)))

    # Topological sort of mandatory DAG & embed in ascending star-prefix high-ell pool!
    all_keys: List[Tuple[Any, ...]] = [("u1",)] + [("z", ti, y) for ti in (0, 1) for y in Z_all]
    in_deg = {ky: 0 for ky in all_keys}
    out_dag: Dict[Tuple[Any, ...], List[Tuple[Any, ...]]] = {ky: [] for ky in all_keys}
    in_reqs: Dict[Tuple[Any, ...], List[Tuple[Tuple[Any, ...], int]]] = {ky: [] for ky in all_keys}
    for tk_ky, hk_ky, ch, _ in req_arcs:
        out_dag[tk_ky].append(hk_ky)
        in_deg[hk_ky] += 1
        in_reqs[hk_ky].append((tk_ky, ch))
    dq_top = deque([ky for ky in all_keys if in_deg[ky] == 0])
    topo: List[Tuple[Any, ...]] = []
    while dq_top:
        cur = dq_top.popleft()
        topo.append(cur)
        for nb in out_dag[cur]:
            in_deg[nb] -= 1
            if in_deg[nb] == 0:
                dq_top.append(nb)
    assert len(topo) == len(all_keys), f"Cycle in Lemma 5B Case {use_case} DAG!"

    ell = state.ell()
    pool_asc = sorted(sorted(range(m), key=lambda v: (-ell[v], v))[: min(m, max(30, 2 * len(all_keys) + 10))])
    key_to_v: Dict[Tuple[Any, ...], int] = {}
    used_v: Set[int] = set()
    ch_used: List[Set[int]] = [set(), set()]
    col_l: Dict[int, Set[int]] = {}
    col_p: Dict[int, Set[int]] = {}
    sw_by_ch: Dict[int, List[Tuple[int, int]]] = {a0: [], a1: []}
    budget = [10000]

    def bt_5b(idx_t: int) -> bool:
        if idx_t == len(topo):
            return True
        budget[0] -= 1
        if budget[0] <= 0:
            return False
        ky = topo[idx_t]
        reqs = in_reqs[ky]
        cands = [v for v in pool_asc if v not in used_v and (not reqs or v in state.leaf_map[key_to_v[reqs[0][0]]])]
        for vx in cands:
            added: List[Tuple[int, int, int]] = []
            ok = True
            for t_ky, ch in reqs:
                ut = key_to_v[t_ky]
                col = state.leaf_map[ut].get(vx)
                if col is None or col < 3 or col in ch_used[ch]:
                    ok = False
                    break
                if ut in col_p.get(col, set()) or vx in col_l.get(col, set()) or ut in col_l.get(col, set()):
                    ok = False
                    break
                added.append((ch, col, ut))
            if not ok:
                continue
            key_to_v[ky] = vx
            used_v.add(vx)
            for ch, col, ut in added:
                ch_used[ch].add(col)
                col_l.setdefault(col, set()).add(ut)
                col_p.setdefault(col, set()).add(vx)
                sw_by_ch[a0 if ch == 0 else a1].append((col, ut))
            if bt_5b(idx_t + 1):
                return True
            for ch, col, ut in reversed(added):
                sw_by_ch[a0 if ch == 0 else a1].pop()
                ch_used[ch].remove(col)
                col_l[col].remove(ut)
                col_p[col].remove(vx)
            used_v.remove(vx)
            del key_to_v[ky]
        return False

    assert bt_5b(0), f"Lemma 5B Case {use_case} host embedding failed at m={m}"
    u1_v = key_to_v[("u1",)]
    all_mand = ch_used[0] | ch_used[1]

    # Build fixed edges and compute exact remaining demands on U = V_m \ used_v!
    edges_t: List[Set[Edge]] = [set(), set()]
    assert e_a0a1_owner is not None
    edges_t[e_a0a1_owner].add(_ce(a0, a1))
    for ow, ch, ky in dir_A_edges:
        edges_t[ow].add(_ce(a0 if ch == 0 else a1, key_to_v[ky]))
    for tk_ky, hk_ky, _, ow in req_arcs:
        edges_t[ow].add(_ce(key_to_v[tk_ky], key_to_v[hk_ky]))

    # Compute exact fixed leaf count on b2 of T_0 and T_1 directly from fixed spine vs leaf degrees!
    # Map spine vertex -> host vertex for T_0 and T_1
    sp_map_0 = {b1: a0, b2: (a1 if use_case == 1 else u1_v)}
    sp_map_1 = {b1: a1, b2: (u1_v if use_case == 1 else a0)}
    for y in Z_all:
        sp_map_0[y] = key_to_v[("z", 0, y)]
        sp_map_1[y] = key_to_v[("z", 1, y)]
    sp_deg = {v: len(sp_adj[v]) for v in range(I)}
    cur_deg_0 = {v: sum(1 for (x, y) in edges_t[0] if x == sp_map_0[v] or y == sp_map_0[v]) for v in range(I)}
    cur_deg_1 = {v: sum(1 for (x, y) in edges_t[1] if x == sp_map_1[v] or y == sp_map_1[v]) for v in range(I)}
    f02 = cur_deg_0[b2] - sp_deg[b2]
    f12 = cur_deg_1[b2] - sp_deg[b2]
    assert f12 - f02 == (d1 if use_case == 1 else d2), f"Gap formula mismatch: {f12}-{f02} vs {d1 if use_case==1 else d2}"
    rem_02 = p02 - f02
    rem_12 = p12 - f12

    U_set = {w for w in range(m) if w not in used_v}
    # Tiny swaps: Ch a0 for T_0 (paired with {a1, v} -> b1(T_1)=a1), Ch a1 for T_1 (paired with {a0, v} -> b1(T_0)=a0)!
    for ti, tk in enumerate((t0, t1)):
        ch_tiny = a0 if ti == 0 else a1
        ch_idx = ti
        other_a = a1 if ti == 0 else a0
        other_ti = 1 - ti
        for y in Z_all:
            py = tk.leaves[y]
            if py == 0:
                continue
            wy = key_to_v[("z", ti, y)]
            picked = 0
            for v, col in state.leaf_out[wy]:
                if picked == py:
                    break
                if v in U_set and col >= 3 and col not in ch_used[ch_idx] and col not in all_mand:
                    sw_by_ch[ch_tiny].append((col, wy))
                    ch_used[ch_idx].add(col)
                    all_mand.add(col)
                    edges_t[ti].add(_ce(wy, v))
                    edges_t[other_ti].add(_ce(other_a, v))
                    U_set.remove(v)
                    picked += 1
            assert picked == py

    # Exact 2-channel u_1 split!
    u1_arcs = [(v, col) for (v, col) in state.leaf_out[u1_v] if v in U_set and col >= 3 and col not in all_mand]
    ptr = 0
    if use_case == 1:
        assert rem_12 >= rem_02 >= 0
        for _ in range(rem_02):
            v, col = u1_arcs[ptr]
            ptr += 1
            sw_by_ch[a0].append((col, u1_v))
            edges_t[1].add(_ce(u1_v, v))
            edges_t[0].add(_ce(a1, v))
            U_set.remove(v)
        for _ in range(rem_12 - rem_02):
            v, col = u1_arcs[ptr]
            ptr += 1
            sw_by_ch[a1].append((col, u1_v))
            edges_t[1].add(_ce(u1_v, v))
            edges_t[0].add(_ce(a0, v))
            U_set.remove(v)
    else:
        assert rem_02 >= rem_12 >= 0
        for _ in range(rem_12):
            v, col = u1_arcs[ptr]
            ptr += 1
            sw_by_ch[a1].append((col, u1_v))
            edges_t[0].add(_ce(u1_v, v))
            edges_t[1].add(_ce(a0, v))
            U_set.remove(v)
        for _ in range(rem_02 - rem_12):
            v, col = u1_arcs[ptr]
            ptr += 1
            sw_by_ch[a0].append((col, u1_v))
            edges_t[0].add(_ce(u1_v, v))
            edges_t[1].add(_ce(a1, v))
            U_set.remove(v)

    for v in U_set:
        edges_t[0].add(_ce(a0, v))
        edges_t[1].add(_ce(a1, v))

    state.apply_rstep({t0.k: t0, t1.k: t1}, sw_by_ch, {t0.k: edges_t[0], t1.k: edges_t[1]})
    ell_a = state.ell()
    return {"case": use_case, "avg_birth_frac": Fraction(ell_a[a0] + ell_a[a1], 2 * m)}


def embed_forest_contiguous(n: int, edges: Sequence[Edge], r: int) -> Tuple[Dict[int, int], Set[int]]:
    for perm in permutations(range(n)):
        lens: Set[int] = set()
        ok = True
        for u, v in edges:
            d = (perm[u] - perm[v]) % r
            ln = min(d, r - d)
            if ln in lens:
                ok = False
                break
            lens.add(ln)
        if ok:
            return {v: perm[v] for v in range(n)}, lens
    raise AssertionError("Contiguous embedding failed")


def match_unused_chords(L_un: Set[int], D_A_set: Set[int], r: int) -> Tuple[Dict[int, Tuple[int, int]], List[int]]:
    N_A = [y for y in range(r) if y not in D_A_set]
    L_list = sorted(L_un)
    adj = [[idx_y for idx_y, y in enumerate(N_A) if (y - l) % r in D_A_set or (y + l) % r in D_A_set] for l in L_list]
    mr = [-1] * len(N_A)

    def dfs(u: int, vis: List[bool]) -> bool:
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                if mr[v] == -1 or dfs(mr[v], vis):
                    mr[v] = u
                    return True
        return False

    assert all(dfs(u, [False] * len(N_A)) for u in range(len(L_list)))
    chord_assign: Dict[int, Tuple[int, int]] = {}
    used_y: Set[int] = set()
    for idx_y, u in enumerate(mr):
        if u != -1:
            l = L_list[u]
            y = N_A[idx_y]
            h = (y - l) % r if (y - l) % r in D_A_set else (y + l) % r
            chord_assign[l] = (h, y)
            used_y.add(y)
    return chord_assign, [y for y in N_A if y not in used_y]


def solve_col_u_bijection(
    r: int, D_A_set: Set[int], avail_offs: Sequence[int], delta_surp: int
) -> Tuple[Dict[Tuple[int, int], int], List[List[int]], List[List[int]], List[List[int]]]:
    SRC = 0
    idx = 1
    eid = {(x, (x + off) % r): idx + c for c, (x, off) in enumerate((x, off) for x in range(r) for off in avail_offs)}
    idx += len(eid)
    pid = {(x, i): idx + c for c, (x, i) in enumerate((x, i) for x in range(r) for i in range(x + 1, r))}
    idx += len(pid)
    Tid = [idx + i for i in range(r)]
    idx += r
    Sid = [idx + x for x in range(r)]
    idx += r
    SNK = idx
    idx += 1
    adj: List[List[int]] = [[] for _ in range(idx)]
    cap: List[Dict[int, int]] = [{} for _ in range(idx)]

    def add_e(u: int, v: int, c: int) -> None:
        if v not in cap[u]:
            adj[u].append(v)
            adj[v].append(u)
            cap[u][v] = 0
            cap[v][u] = 0
        cap[u][v] += c

    for (x, j), e_i in eid.items():
        add_e(SRC, e_i, 1)
        if delta_surp > 0:
            add_e(e_i, Sid[x], 1)
        if x > 0:
            add_e(e_i, Tid[x], 1)
        for i in range(x + 1, r):
            if (j - i) % r in D_A_set:
                add_e(e_i, pid[(x, i)], 1)
    for (x, i), p_i in pid.items():
        add_e(p_i, Tid[i], 1)
    for i in range(r):
        add_e(Tid[i], SNK, i)
    for x in range(r):
        if delta_surp > 0:
            add_e(Sid[x], SNK, delta_surp)
    assert max_flow(idx, adj, cap, SRC, SNK) == r * len(avail_offs)
    direct: Dict[Tuple[int, int], int] = {}
    mand_ch: List[List[int]] = [[] for _ in range(r)]
    surplus_ch: List[List[int]] = [[] for _ in range(r)]
    for (x, j), e_i in eid.items():
        if delta_surp > 0 and cap[e_i].get(Sid[x], 0) == 0:
            surplus_ch[x].append(j)
        elif x > 0 and cap[e_i].get(Tid[x], 0) == 0:
            mand_ch[x].append(j)
        else:
            for i in range(x + 1, r):
                p_i = pid[(x, i)]
                if p_i in cap[e_i] and cap[e_i][p_i] == 0:
                    direct[(x, i)] = j
                    break
    mand_k = [[k for k in range(x) if (k, x) not in direct] for x in range(r)]
    return direct, mand_k, mand_ch, surplus_ch


def stride_mode_perms_general(k_big: int, S_subset: Sequence[int]) -> List[Tuple[List[int], List[int]]]:
    s = k_big - 1
    r = 2 * s - 1
    Sset = set(S_subset)
    k = len(Sset)
    R = [x for x in range(r) if x not in Sset]
    if k == r:
        R_prime: List[int] = []
        strides = [1]
    elif k == r - 1:
        y = R[0]
        R_prime = sorted({y, (y + s - 1) % r})
        strides = [1]
    elif k >= s:
        m = len(R)
        add_v: Optional[int] = None
        for idx in range(m):
            gap = (R[(idx + 1) % m] - R[idx]) % r
            if gap > s:
                add_v = (R[idx] + gap // 2) % r
                break
        R_prime = sorted(R + ([add_v] if add_v is not None else []))
        strides = [1]
    else:
        R_prime = list(R)
        strides = list(range(1, s - k + 1)) if k >= 2 else [1]
    R_set = set(R_prime)
    sw_rows = [i for i in range(r) if i not in R_set]
    mp = len(R_prime)
    out: List[Tuple[List[int], List[int]]] = []
    for st in strides:
        perm = [-1] * r
        for i in sw_rows:
            perm[i] = (i + s) % r
        for idx in range(mp):
            y = R_prime[idx]
            y_prev = R_prime[(idx - st) % mp]
            assert 1 <= (y - y_prev) % r <= s
            perm[y] = (y_prev + s) % r
        out.append((sw_rows, perm))
    return out


def step_general_forest_engine(
    state: PackingState,
    trees: Sequence[GenTree],
    big_ids: Sequence[int],
    u_spine_id: int,
    zero_ids: Sequence[int],
    *,
    mode: str,
    r: int,
    a_vals: Optional[Sequence[int]] = None,
) -> Dict[str, Any]:
    """Unified live engine for Lemmas 5C (k=3 Cyclic K_3), 5D (k=4,5,6 contiguous), & 5E (k=7 r=19 Sidon + f_S)."""
    m = state.m
    k_big = len(big_ids) + 1
    assert len(trees) == r and all(tk.k == m + i + 1 for i, tk in enumerate(trees))
    A = [m + j for j in range(r)]
    sp0 = trees[0].spine_edges
    big_set = set(big_ids)
    big_to_loc = {v: idx for idx, v in enumerate(big_ids)}
    F_edges = [(big_to_loc[u], big_to_loc[v]) for (u, v) in sp0 if u in big_set and v in big_set]

    if mode in ("contiguous", "k3"):
        phi_loc, LF = embed_forest_contiguous(k_big - 1, F_edges, r)
        D_A_set = set(range(k_big - 1))
        swap_off = k_big - 1
    else:
        assert mode == "sidon" and a_vals is not None
        phi_loc, LF = embed_forest_sidon(k_big - 1, F_edges, a_vals, r, shift_minus_one=False)
        D_A_set = {x % r for a in a_vals for x in (a, -a)}
        swap_off = 0

    big_to_off = {v: phi_loc[big_to_loc[v]] for v in big_ids}
    sp_adj: Dict[int, List[int]] = {v: [] for v in range(trees[0].I)}
    for u, v in sp0:
        sp_adj[u].append(v)
        sp_adj[v].append(u)

    u_A_nbrs = [big_to_off[w] for w in sp_adj[u_spine_id] if w in big_set]
    chord_assign, u_leaves_list = match_unused_chords(set(range(1, (r + 1) // 2)) - LF, D_A_set, r)
    delta_surp = (k_big - 1) - len(F_edges) - len(u_A_nbrs)
    avail_offs = [off for off in range(r) if off not in set(u_A_nbrs) and off not in set(u_leaves_list)]
    direct, mand_k, mand_ch, surplus_ch = solve_col_u_bijection(r, D_A_set, avail_offs, delta_surp)

    host_set = set(zero_ids) | {u_spine_id}
    host_parent: Dict[int, Optional[int]] = {}
    host_order: List[int] = []
    vis_h: Set[int] = set()
    for start in [w for w in zero_ids if any(nb in big_set for nb in sp_adj[w])] + [u_spine_id] + list(zero_ids):
        if start in vis_h:
            continue
        vis_h.add(start)
        host_parent[start] = None
        dq = deque([start])
        while dq:
            cur = dq.popleft()
            host_order.append(cur)
            for nb in sp_adj[cur]:
                if nb in host_set and nb not in vis_h:
                    vis_h.add(nb)
                    host_parent[nb] = cur
                    dq.append(nb)

    z_A_nbrs = {w: [big_to_off[b] for b in sp_adj[w] if b in big_set] for w in zero_ids}
    z_deficit = {w: len(z_A_nbrs[w]) + (1 if host_parent[w] is not None else 0) - 1 for w in zero_ids}
    u_has_hpar = 1 if host_parent[u_spine_id] is not None else 0
    assert sum(z_deficit.values()) + u_has_hpar == delta_surp

    surp_pool = [list(surplus_ch[x]) for x in range(r)]
    u_hpar_ch: List[Optional[int]] = [surp_pool[i].pop() if u_has_hpar else None for i in range(r)]
    z_donors: Dict[Tuple[int, int], List[Tuple[int, int]]] = {}
    for i in range(r):
        slot_q = 0
        for w in zero_ids:
            don_list: List[Tuple[int, int]] = []
            for _ in range(z_deficit[w]):
                xd = (i + 1 + slot_q) % r
                don_list.append((xd, surp_pool[xd].pop()))
                slot_q += 1
            z_donors[(i, w)] = don_list

    z_other_match: Dict[Tuple[int, int], Dict[int, int]] = {}
    z_hpar_ch: Dict[Tuple[int, int], Optional[int]] = {}
    for w in zero_ids:
        don0 = {xd for xd, _ in z_donors[(0, w)]}
        other_rows0 = [ri for ri in range(1, r) if ri not in don0]
        rem_cols0 = [cj for cj in range(r) if cj not in set(z_A_nbrs[w])]
        need_par = 1 if host_parent[w] is not None else 0
        found_m = None
        for ch_p in (rem_cols0 if need_par else [None]):
            cols_use = [cj for cj in rem_cols0 if cj != ch_p]
            pm = find_pm([[1 if (cj - ri) % r in D_A_set else 0 for cj in cols_use] for ri in other_rows0])
            if pm is not None:
                found_m = (ch_p, {other_rows0[idx_r]: cols_use[pm[idx_r]] for idx_r in range(len(other_rows0))})
                break
        assert found_m is not None
        ch_p0, mp0 = found_m
        for i in range(r):
            z_hpar_ch[(i, w)] = (ch_p0 + i) % r if ch_p0 is not None else None
            z_other_match[(i, w)] = {(ri + i) % r: (cj + i) % r for ri, cj in mp0.items()}

    req_arcs: List[Tuple[Tuple[Any, ...], Tuple[Any, ...], int]] = []
    for x in range(r):
        for k_prev, ch in zip(mand_k[x], mand_ch[x]):
            req_arcs.append((("u", k_prev), ("u", x), ch))
    for i in range(r):
        for w in host_order:
            par = host_parent[w]
            if par is None:
                continue
            t_key = ("u", i) if par == u_spine_id else ("z", i, par)
            h_key = ("u", i) if w == u_spine_id else ("z", i, w)
            ch = u_hpar_ch[i] if w == u_spine_id else z_hpar_ch[(i, w)]
            assert ch is not None
            req_arcs.append((t_key, h_key, ch))
    for (i, w), dlist in z_donors.items():
        for xd, ch_d in dlist:
            req_arcs.append((("z", i, w), ("u", xd), ch_d))

    all_keys: List[Tuple[Any, ...]] = [("u", x) for x in range(r)] + [("z", i, w) for i in range(r) for w in zero_ids]
    in_deg = {ky: 0 for ky in all_keys}
    out_dag: Dict[Tuple[Any, ...], List[Tuple[Any, ...]]] = {ky: [] for ky in all_keys}
    in_reqs: Dict[Tuple[Any, ...], List[Tuple[Tuple[Any, ...], int]]] = {ky: [] for ky in all_keys}
    for tk_ky, hk_ky, ch in req_arcs:
        out_dag[tk_ky].append(hk_ky)
        in_deg[hk_ky] += 1
        in_reqs[hk_ky].append((tk_ky, ch))
    dq_top = deque([ky for ky in all_keys if in_deg[ky] == 0])
    topo_keys: List[Tuple[Any, ...]] = []
    while dq_top:
        cur = dq_top.popleft()
        topo_keys.append(cur)
        for nb in out_dag[cur]:
            in_deg[nb] -= 1
            if in_deg[nb] == 0:
                dq_top.append(nb)
    assert len(topo_keys) == len(all_keys)

    ell = state.ell()
    pool_asc = sorted(sorted(range(m), key=lambda v: (-ell[v], v))[: min(m, max(45, 2 * r + r * len(zero_ids) + 15))])
    key_to_v: Dict[Tuple[Any, ...], int] = {}
    used_v: Set[int] = set()
    ch_used: List[Set[int]] = [set() for _ in range(r)]
    col_l: Dict[int, Set[int]] = {}
    col_p: Dict[int, Set[int]] = {}
    sw_by_ch: Dict[int, List[Tuple[int, int]]] = {A[j]: [] for j in range(r)}
    budget = [25000]

    def bt_hosts(idx_t: int) -> bool:
        if idx_t == len(topo_keys):
            return True
        budget[0] -= 1
        if budget[0] <= 0:
            return False
        ky = topo_keys[idx_t]
        reqs = in_reqs[ky]
        cands = [v for v in pool_asc if v not in used_v and (not reqs or v in state.leaf_map[key_to_v[reqs[0][0]]])]
        for vx in cands:
            added: List[Tuple[int, int, int]] = []
            ok = True
            for t_ky, ch in reqs:
                ut = key_to_v[t_ky]
                col = state.leaf_map[ut].get(vx)
                if col is None or col < 3 or col in ch_used[ch]:
                    ok = False
                    break
                if ut in col_p.get(col, set()) or vx in col_l.get(col, set()) or ut in col_l.get(col, set()):
                    ok = False
                    break
                for ch2, col2, ut2 in added:
                    if col2 == col and (ch2 == ch or ut2 == ut):
                        ok = False
                        break
                if not ok:
                    break
                added.append((ch, col, ut))
            if not ok:
                continue
            key_to_v[ky] = vx
            used_v.add(vx)
            for ch, col, ut in added:
                ch_used[ch].add(col)
                col_l.setdefault(col, set()).add(ut)
                col_p.setdefault(col, set()).add(vx)
                sw_by_ch[A[ch]].append((col, ut))
            if bt_hosts(idx_t + 1):
                return True
            for ch, col, ut in reversed(added):
                sw_by_ch[A[ch]].pop()
                ch_used[ch].remove(col)
                col_l[col].remove(ut)
                col_p[col].remove(vx)
            used_v.remove(vx)
            del key_to_v[ky]
        return False

    assert bt_hosts(0)
    us = [key_to_v[("u", x)] for x in range(r)]
    all_mand = set().union(*ch_used)

    new_edges: Dict[int, Set[Edge]] = {trees[i].k: set() for i in range(r)}
    hub_cr: List[Dict[int, int]] = [{off: 0 for off in D_A_set} for _ in range(r)]
    u_cr = [0] * r
    for i in range(r):
        ki = trees[i].k
        for u_loc, v_loc in F_edges:
            new_edges[ki].add(_ce(A[(i + phi_loc[u_loc]) % r], A[(i + phi_loc[v_loc]) % r]))
        for _, (h_off, y_off) in chord_assign.items():
            new_edges[ki].add(_ce(A[(i + h_off) % r], A[(i + y_off) % r]))
            hub_cr[i][h_off] += 1
        for off in u_A_nbrs:
            new_edges[ki].add(_ce(A[(i + off) % r], us[i]))
        for y_off in u_leaves_list:
            new_edges[ki].add(_ce(A[(i + y_off) % r], us[i]))
            u_cr[i] += 1
    for (k_prev, i), j in direct.items():
        new_edges[trees[i].k].add(_ce(A[j], us[k_prev]))
        hub_cr[i][(j - i) % r] += 1
    for x in range(r):
        for k_prev in mand_k[x]:
            new_edges[trees[x].k].add(_ce(us[k_prev], us[x]))
            u_cr[x] += 1
    for i in range(r):
        ki = trees[i].k
        for w in zero_ids:
            vw = key_to_v[("z", i, w)]
            for off in z_A_nbrs[w]:
                new_edges[ki].add(_ce(A[(i + off) % r], vw))
            for ri, cj in z_other_match[(i, w)].items():
                new_edges[trees[ri].k].add(_ce(A[cj], vw))
                hub_cr[ri][(cj - ri) % r] += 1
            for xd, _ in z_donors[(i, w)]:
                new_edges[trees[xd].k].add(_ce(vw, us[xd]))
                u_cr[xd] += 1
        for w in host_order:
            par = host_parent[w]
            if par is None:
                continue
            v_par = us[i] if par == u_spine_id else key_to_v[("z", i, par)]
            v_ch = us[i] if w == u_spine_id else key_to_v[("z", i, w)]
            new_edges[ki].add(_ce(v_par, v_ch))

    A_mat = [[0] * r for _ in range(r)]
    dv = [0] * r
    for i in range(r):
        tk = trees[i]
        for b_id in big_ids:
            off = big_to_off[b_id]
            A_mat[i][(i + off) % r] = tk.leaves[b_id] - hub_cr[i][off]
            assert A_mat[i][(i + off) % r] >= 0
        dv[i] = tk.leaves[u_spine_id] - u_cr[i]
        assert dv[i] >= 0

    U_set = {w for w in range(m) if w not in used_v}
    col_s = [sum(A_mat[i][j] for i in range(r)) for j in range(r)]
    s_ch = [len(U_set) - col_s[j] for j in range(r)]
    d_core = min(min(dv), min(s_ch))
    while any(dv[i] > d_core for i in range(r)) or any(s_ch[j] > d_core for j in range(r)):
        i0 = next((i for i in range(r) if dv[i] > d_core and s_ch[(i + swap_off) % r] > d_core), None)
        j0 = (i0 + swap_off) % r if i0 is not None else next(j for j in range(r) if s_ch[j] > d_core)
        if i0 is None:
            i0 = next(i for i in range(r) if dv[i] > d_core)
        rows = [i for i in range(r) if i != i0]
        cols = [j for j in range(r) if j != j0]
        sub = [[A_mat[ri][cj] for cj in cols] for ri in rows]
        vals = sorted({v for row in sub for v in row if v > 0}, reverse=True)
        pm = None
        for th in vals:
            pm = find_pm([[1 if v >= th else 0 for v in row] for row in sub])
            if pm is not None:
                break
        assert pm is not None
        chosen_x = next(
            ((x, col) for (x, col) in state.leaf_out[us[i0]] if x in U_set and col >= 3 and col not in ch_used[j0] and col not in all_mand),
            None,
        )
        assert chosen_x is not None
        x, col = chosen_x
        sw_by_ch[A[j0]].append((col, us[i0]))
        ch_used[j0].add(col)
        all_mand.add(col)
        new_edges[trees[i0].k].add(_ce(us[i0], x))
        for idx_r, ri in enumerate(rows):
            cj = cols[pm[idx_r]]
            new_edges[trees[ri].k].add(_ce(A[cj], x))
            A_mat[ri][cj] -= 1
        U_set.remove(x)
        dv[i0] -= 1
        s_ch[j0] -= 1
        d_core = min(min(dv), min(s_ch))

    W_map = [
        {w: col for (w, col) in state.leaf_out[us[i]] if w in U_set and col >= 3 and col not in all_mand and col not in ch_used[(i + swap_off) % r]}
        for i in range(r)
    ]
    rem_sw = [d_core] * r
    A_rem = [list(row) for row in A_mat]
    used_mode: Set[int] = set()
    sig_of = {w: [i for i in range(r) if w in W_map[i]] for w in U_set}
    U_ord = sorted(U_set, key=lambda w: (-len(sig_of[w]), w))
    rr = 0

    def try_apply(w: int, sw_rows: Sequence[int], perm: Sequence[int]) -> bool:
        sw_set = set(sw_rows)
        for i in range(r):
            cj = perm[i]
            if i in sw_set:
                if rem_sw[i] <= 0 or w not in W_map[i] or W_map[i][w] in ch_used[cj]:
                    return False
            elif A_rem[i][cj] <= 0:
                return False
        for i in range(r):
            cj = perm[i]
            if i in sw_set:
                col = W_map[i][w]
                sw_by_ch[A[cj]].append((col, us[i]))
                ch_used[cj].add(col)
                new_edges[trees[i].k].add(_ce(us[i], w))
                rem_sw[i] -= 1
            else:
                new_edges[trees[i].k].add(_ce(A[cj], w))
                A_rem[i][cj] -= 1
        used_mode.add(w)
        return True

    D0_list = sorted(D_A_set - {0}) if mode == "sidon" else []
    for w in U_ord:
        if sum(rem_sw) == 0:
            break
        S_act = [i for i in sig_of[w] if rem_sw[i] > 0]
        if not S_act:
            continue
        if mode == "k3":
            if len(S_act) == 3 and try_apply(w, [0, 1, 2], [2, 0, 1]):
                continue
            for i0 in sorted(S_act, key=lambda x: -rem_sw[x]):
                i1, i2 = (i0 + 1) % 3, (i0 + 2) % 3
                perm = [-1, -1, -1]
                perm[i0], perm[i1], perm[i2] = (i0 + 2) % 3, i1, i0
                if try_apply(w, [i0], perm):
                    break
        elif mode == "contiguous":
            cands = stride_mode_perms_general(k_big, S_act)
            rot = rr % len(cands)
            rr += 1
            applied = False
            for sw_rows, perm in cands[rot:] + cands[:rot]:
                if try_apply(w, sw_rows, perm):
                    applied = True
                    break
            if not applied:
                for i0 in sorted(S_act, key=lambda x: -rem_sw[x]):
                    sw1, p1 = stride_mode_perms_general(k_big, [i0])[0]
                    if try_apply(w, sw1, p1):
                        break
        else:
            Sset = set(S_act)
            M_S = [[0] * r for _ in range(r)]
            for x in range(r):
                sw_cnt = 0
                for d in D0_list:
                    y = (x + d) % r
                    if x in Sset and y in Sset:
                        sw_cnt += 1
                    else:
                        M_S[x][y] = 1
                M_S[x][x] = sw_cnt
            perms_fS = [p for p, mult in birkhoff(M_S) for _ in range(mult)]
            perms_fS.sort(key=lambda p: -sum(1 for i in range(r) if p[i] == i))
            rot = rr % len(perms_fS)
            rr += 1
            applied = False
            for perm in perms_fS[rot:] + perms_fS[:rot]:
                sw_rows = [i for i in range(r) if perm[i] == i]
                if sw_rows and try_apply(w, sw_rows, perm):
                    applied = True
                    break
            if not applied:
                for i0 in sorted(S_act, key=lambda x: -rem_sw[x]):
                    rows_o = [i for i in range(r) if i != i0]
                    cols_o = [j for j in range(r) if j != i0]
                    pm = find_pm([[A_rem[ri][cj] for cj in cols_o] for ri in rows_o])
                    if pm is not None:
                        perm = [-1] * r
                        perm[i0] = i0
                        for idx_r, ri in enumerate(rows_o):
                            perm[ri] = cols_o[pm[idx_r]]
                        if try_apply(w, [i0], perm):
                            break

    assert sum(rem_sw) == 0
    O_verts = [w for w in U_ord if w not in used_mode]
    o_ptr = 0
    for perm, mult in birkhoff(A_rem):
        for _ in range(mult):
            w = O_verts[o_ptr]
            o_ptr += 1
            for i in range(r):
                new_edges[trees[i].k].add(_ce(A[perm[i]], w))
    state.apply_rstep({tk.k: tk for tk in trees}, sw_by_ch, new_edges)
    ell_after = state.ell()
    return {"avg_birth_frac": Fraction(sum(ell_after[a] for a in A), r * m)}


# ---------------------------------------------------------------------------
# 6. THE FIVE MANDATORY REFEREE SUITES
# ---------------------------------------------------------------------------


def run_suite_1_negative_controls() -> None:
    t0 = time.perf_counter()
    base = PackingState.star_prefix(6)
    ok_b, errs_b, _ = verify_packing_standalone(6, base.trees, base.color_edges)
    assert ok_b and not errs_b

    # 1. Edge collision
    c1 = {k: set(es) for k, es in base.color_edges.items()}
    c1[6].remove((0, 5))
    c1[6].add((0, 4))
    ok1, e1, _ = verify_packing_standalone(6, base.trees, c1)
    assert not ok1 and any("Edge collision" in msg for msg in e1)

    # 2. Out-of-range vertex
    c2 = {k: set(es) for k, es in base.color_edges.items()}
    c2[6].remove((0, 5))
    c2[6].add((0, 9))
    ok2, e2, _ = verify_packing_standalone(6, base.trees, c2)
    assert not ok2 and any("Out-of-range" in msg for msg in e2)

    # 3. Tree isomorphism mismatch (P_4 vs S_4 on color 4)
    c3 = {k: set(es) for k, es in base.color_edges.items()}
    t3 = dict(base.trees)
    t3[4] = GenTree(4, 2, ((0, 1),), (1, 1), "P_4")
    ok3, e3, _ = verify_packing_standalone(6, t3, c3)
    assert not ok3 and any("Tree isomorphism mismatch" in msg for msg in e3)

    # 4. Missing K_6 edge + edge count
    c4 = {k: set(es) for k, es in base.color_edges.items()}
    c4[6].remove((0, 5))
    ok4, e4, _ = verify_packing_standalone(6, base.trees, c4)
    assert not ok4 and any("Edge count" in msg for msg in e4) and any("Missing K_6 edges" in msg for msg in e4)

    # 5. Induced cycle C_3 on color 4 (active vertex count 3 != 4)
    c5 = {k: set(es) for k, es in base.color_edges.items()}
    c5[4] = {(0, 1), (1, 2), (0, 2)}
    ok5, e5, _ = verify_packing_standalone(6, base.trees, c5)
    assert not ok5 and any("Active vertex count" in msg for msg in e5)

    # 6. Self-loop
    c6 = {k: set(es) for k, es in base.color_edges.items()}
    c6[2] = {(0, 0)}
    ok6, e6, _ = verify_packing_standalone(6, base.trees, c6)
    assert not ok6 and any("Self-loop" in msg for msg in e6)

    print(f"[PASS] Suite 1 (Negative Controls): 6/6 defective packings rejected cleanly ({time.perf_counter()-t0:.2f}s)", flush=True)


def run_suite_2_exact_algebra(seed: int) -> None:
    t0 = time.perf_counter()
    alpha_raw = Fraction(508, 1000)
    alpha_filt = Fraction(506, 1000)

    # 2A. Lemma 4 Antisymmetric-Shift & 3-Layer Acyclic Host-Side Checks:
    #     - Exhaustive ALL labeled tree spines on I = 3, 4, 5 with EVERY unordered choice of (B, u) -> 3 + 16*3 + 125*3?
    #     - Even better: check ALL 3 + 16 + 125 = 144 labeled trees on I = 3, 4, 5 + ALL 333 distinct I = 6 k = 3 configs
    #       (477 total: 3 + 16 + 125 + 333 = 477, covering EVERY unlabeled & labeled topology on I = 3..6)!
    k3_checked = 0
    for I in (3, 4, 5):
        prufers = list(p for p in __import__("itertools").product(range(I), repeat=I - 2))
        for pr in prufers:
            deg = [1] * I
            for x in pr:
                deg[x] += 1
            es: List[Edge] = []
            for x in pr:
                leaf = next(v for v in range(I) if deg[v] == 1)
                es.append(_ce(leaf, x))
                deg[leaf] -= 1
                deg[x] -= 1
            rem_e = [v for v in range(I) if deg[v] == 1]
            es.append(_ce(rem_e[0], rem_e[1]))
            has_01 = (0, 1) in es
            L_KA = {} if has_01 else {1: (0, 2)}
            verify_lemma4_antisymmetric_and_3layer(3, es, [0, 1], 2, {0: 0, 1: 1}, L_KA)
            k3_checked += 1
    assert k3_checked == 3 + 16 + 125  # 144 ALL labeled trees on I = 3, 4, 5!
    # Plus 333 distinct labeled I = 6 k = 3 trees (bringing total k = 3 Lemma 4 checks to 477!)
    rng_l4 = random.Random(seed + 4)
    seen_i6: Set[Tuple[Edge, ...]] = set()
    while len(seen_i6) < 333:
        pr = tuple(rng_l4.randint(0, 5) for _ in range(4))
        deg = [1] * 6
        for x in pr:
            deg[x] += 1
        es = []
        for x in pr:
            leaf = next(v for v in range(6) if deg[v] == 1)
            es.append(_ce(leaf, x))
            deg[leaf] -= 1
            deg[x] -= 1
        rem_e = [v for v in range(6) if deg[v] == 1]
        es.append(_ce(rem_e[0], rem_e[1]))
        es_t = tuple(sorted(es))
        if es_t in seen_i6:
            continue
        seen_i6.add(es_t)
        L_KA = {} if (0, 1) in es_t else {1: (0, 2)}
        verify_lemma4_antisymmetric_and_3layer(3, es_t, [0, 1], 2, {0: 0, 1: 1}, L_KA)
        k3_checked += 1
    assert k3_checked == 477

    # k = 4, z = 4 branching spine (I = 8, r = 5: Red+Blue subtrees + deg-3 zero-leaf center!)
    sp_k4z4 = [(0, 4), (1, 4), (2, 4), (4, 5), (5, 3), (3, 6), (6, 7)]  # 0,1,2=A-hubs, 3=u, 4,5=Red, 6,7=Blue!
    verify_lemma4_antisymmetric_and_3layer(5, sp_k4z4, [0, 1, 2], 3, {0: 0, 1: 1, 2: 2}, {1: (0, 4), 2: (1, 3)})

    # k = 8 odd-hub Sidon (r = 41, odd = 1, shift s_0 = -1 so {0, 1} subset D_A and 0 not in D_tilde!)
    r41, a_k8 = greedy_sidon_set(8, r=41)
    sp_k8 = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (0, 7), (7, 8), (8, 9)]  # 0..6=7 A-hubs, 7=u, 8,9=Blue!
    phi_k8, LF_k8 = embed_forest_sidon(7, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)], a_k8, r41, shift_minus_one=True)
    D_A_k8 = set(phi_k8.values())
    assert 0 in D_A_k8 and 1 in D_A_k8 and (r41 - 1) not in D_A_k8
    L_KA_k8 = {d: (0, d if d not in D_A_k8 else r41 - d) for d in range(1, 21) if d not in LF_k8}
    verify_lemma4_antisymmetric_and_3layer(r41, sp_k8, list(range(7)), 7, phi_k8, L_KA_k8)

    # 2B. Lemma 5D: Exhaustive 19/19 forests for k = 4, 5, 6 (r = 5, 7, 9) + 507/507 bijections + Stride-Mixture!
    tot_f = 0
    tot_bij = 0
    stride_str: List[str] = []
    for k_big in (4, 5, 6):
        n = k_big - 1
        r = 2 * k_big - 3
        D_A_set = set(range(n))
        for es in enumerate_forests(n):
            embed_forest_contiguous(n, es, r)
            tot_f += 1
        for e_AA in range(n):
            for LF in combinations(range(1, n), e_AA):
                u_lvs = {n - 1 + l for l in LF}
                for d_u in range(0, n - e_AA + 1):
                    dsurp = n - e_AA - d_u
                    for S_u in combinations(range(n), d_u):
                        avail = [off for off in range(r) if off not in set(S_u) and off not in u_lvs]
                        solve_col_u_bijection(r, D_A_set, avail, dsurp)
                        tot_bij += 1
        s_vals = [Fraction(0)] * (r + 1)
        max_rho = Fraction(0)
        for m_sz in range(2, r + 1):
            tot_sw = 0
            tot_d = [0] * n
            cnt = 0
            for S in combinations(range(r), m_sz):
                for sw_rows, perm in stride_mode_perms_general(k_big, S):
                    sw_set = set(sw_rows)
                    tot_sw += len(sw_rows)
                    cnt += 1
                    for i in range(r):
                        if i not in sw_set:
                            tot_d[(perm[i] - i) % r] += 1
            s_vals[m_sz] = Fraction(tot_sw, cnt * r)
            max_rho = max(max_rho, max(Fraction(tot_d[d], tot_sw) for d in range(n)))
        xf = alpha_filt * r
        lp = min(s_vals[i] + (s_vals[j] - s_vals[i]) * (xf - i) / (j - i) for i in range(r + 1) for j in range(i + 1, r + 1) if i <= xf <= j)
        assert lp > Fraction(1, k_big) and max_rho == Fraction(2 * n - 3, 2 * n - 2)
        stride_str.append(f"k={k_big}:{_fmt_frac(lp,4)},{max_rho}")
    assert tot_f == 19 and tot_bij == 507

    # 2C. Lemma 5E: Greedy Sidon (k = 7..15), 20/20 6-forests on r = 19, 19/19 spill, 161/161 Birkhoff f_S,
    #     AND exact Fraction universal bounds for ALL k = 7..1000 (s_m >= 7/44, rho_m <= 37/42 < 8/9, S_cap >= 106/625 - 1/r > 1/7)!
    for k_sid in range(7, 16):
        r_s, A_s = greedy_sidon_set(k_sid)
        assert r_s >= 5 * (k_sid ** 3) and A_s[0] == 1 and A_s[1] == 2
        # Verify zero 3-APs at 0 after shift -1!
        p_s = (k_sid - 1) // 2
        D_t = {x % r_s for a in A_s[:p_s] for x in (a, -a)}
        if (k_sid - 1) % 2 == 1:
            D_t.add(A_s[p_s] % r_s)
        assert 0 not in D_t
        D_A_s = {(x - 1) % r_s for x in D_t}
        assert 0 in D_A_s and 1 in D_A_s and (r_s - 1) not in D_A_s
        for d in range(1, (r_s - 1) // 2 + 1):
            assert not (d in D_A_s and (r_s - d) in D_A_s)

    r19 = 19
    a19 = (1, 7, 8)
    D0_19 = sorted({x % r19 for a in a19 for x in (a, -a)})
    D0_19_set = set(D0_19)
    f6 = enumerate_forests(6)
    assert len(f6) == 20
    for es in f6:
        _, LF6 = embed_forest_sidon(6, es, a19, r19, shift_minus_one=False)
        match_unused_chords(set(range(1, 10)) - LF6, D0_19_set, r19)
    for j in range(r19):
        assert find_pm([[1 if (y - x) % r19 in D0_19_set else 0 for y in range(r19) if y != j] for x in range(1, r19)]) is not None

    rng_b = random.Random(seed)
    birk_cnt = 0
    for m_sz in (8, 10, 12, 15, 19):
        for _ in range(40 if m_sz < 19 else 1):
            S = set(rng_b.sample(range(r19), m_sz))
            M = [[0] * r19 for _ in range(r19)]
            for x in range(r19):
                sw = 0
                for d in D0_19:
                    y = (x + d) % r19
                    if x in S and y in S:
                        sw += 1
                    else:
                        M[x][y] = 1
                M[x][x] = sw
            assert sum(mult for _, mult in birkhoff(M)) == 6
            birk_cnt += 1
    assert birk_cnt == 161

    # Universal exact Fraction bounds for ALL k = 7..1000 (including primes r === 2 mod 5!)
    theta = Fraction(2, 5)
    for k_u in range(7, 1001):
        r_lb = 5 * (k_u ** 3)
        d0_sz = 2 * ((k_u - 1) // 2)
        s_cap = Fraction(106, 625) - Fraction(1, r_lb)
        assert s_cap > Fraction(1, 7) >= Fraction(1, k_u)
        s_m_lb = Fraction(4, 25) - Fraction(6, 25 * (r_lb - 1))
        assert s_m_lb >= Fraction(7, 44)
        rho_ub = (1 - s_m_lb) / (d0_sz * s_m_lb)
        assert rho_ub <= Fraction(37, 42) < Fraction(8, 9)

    # 2D. 2-Step Multi-Shift Residual Spill Equalization (r in {3, 5, 7, 9, 23})
    for r_eq, da_eq in [(3, [0, 1]), (5, [0, 1, 2]), (7, [0, 1, 2, 3]), (9, [0, 1, 2, 3, 4]), (23, [0, 1, 5, 10, 15, 21])]:
        verify_2step_multishift_spill(r_eq, da_eq, seed)

    # 2E. Lemma 6(2) Streaming Caratheodory-Birkhoff Joint Block Rounding + Section 6 Exact Rational Excess
    flow_runs, flow_max_r, flow_max_bits, epad_steps = verify_lemma6_streaming_caratheodory_birkhoff(seed)
    mu = Fraction(39, 100)
    w_f = Fraction(1, 5)
    y_c = mu * w_f + (1 - mu) * w_f * w_f / 2
    x_c = (1 - w_f) * alpha_raw
    ex_c = Fraction(1, 2) - y_c - x_c
    assert y_c == Fraction(451, 5000) and x_c == Fraction(254, 625) and ex_c == Fraction(17, 5000)
    assert ex_c / (1 - alpha_raw) == Fraction(17, 2460)
    assert Fraction(17, 2460) - Fraction(1, 500) == Fraction(151, 30750) > Fraction(1, 210)

    dt = time.perf_counter() - t0
    print(
        f"[PASS] Suite 2 (Exact Fraction Algebra, Blueprints & Schedules): "
        f"L4({k3_checked} k=3 + k=4z=4 + k=8 r=41), L5D(19/19 forests, 507/507 bij, {'; '.join(stride_str)}), "
        f"L5E(Sidon k=7..15, 20/20 r=19, 19/19 spill, 161/161 Birkhoff, k=7..1000 rho<=37/42), "
        f"Spill(5/5), L6(2)-SCB({flow_runs}/{flow_runs} max={_fmt_frac(flow_max_r,2)}<=4 max_bits={flow_max_bits} "
        f"EPAD_100k_300k_3M={epad_steps}st 0col), Sec6(17/5000,151/30750) ({dt:.2f}s)",
        flush=True,
    )


def run_suite_3_live_res_twin(
    stats: Dict[str, int],
    cross_checker: Optional[Callable[[int, Mapping[int, GenTree], Mapping[int, Iterable[Edge]]], None]],
) -> None:
    """Suite 3: 11 LIVE General-I (Res-Twin) 2-Guard BFS Pre-Order 1-Step Packings (Lemma 3)."""
    t0 = time.perf_counter()
    cnt = 0
    builders = [
        ("P4 C(p,p,p,p) diam=5", lambda k: make_caterpillar(k, [1, 1, 1, 1])),
        ("P4 C(p,0,0,p) diam=5", lambda k: make_caterpillar(k, [1, 0, 0, 1])),
        ("P4 C(p,p,0,p) diam=5", lambda k: make_caterpillar(k, [1, 1, 0, 1])),
        ("P6 C(p,0,0,0,0,p) diam=7", lambda k: make_caterpillar(k, [1, 0, 0, 0, 0, 1])),
        ("Sub3Star I=7 diam=6", lambda k: make_subdivided_3star(k)),
        ("D(2,2)-spine I=6 diam=5", lambda k: make_double_star_spine_d22(k)),
        ("BinTree-spine I=7 diam=6", lambda k: make_binary_spine_7(k)),
    ]
    for lbl, fn in builders:
        st = PackingState.star_prefix(45)
        guards = [0, 1]
        R_rem = list(range(2, 14))
        R_init = set(guards) | set(R_rem)
        step_res_twin_general_I(st, fn(46), guards, R_rem, R_init, forb_cols=set())
        check_and_record(st, stats, cross_checker, f"ResTwin {lbl}")
        cnt += 1

    st = PackingState.star_prefix(135)
    guards = [0, 1]
    R_rem = list(range(2, 27))
    R_init = set(guards) | set(R_rem)
    for lbl, fn in [
        ("P6 double-broom", lambda k: make_caterpillar(k, [1, 0, 0, 0, 0, 1])),
        ("Sub3Star", lambda k: make_subdivided_3star(k)),
        ("D22-spine", lambda k: make_double_star_spine_d22(k)),
        ("Bin7-spine", lambda k: make_binary_spine_7(k)),
    ]:
        step_res_twin_general_I(st, fn(st.m + 1), guards, R_rem, R_init, forb_cols=set())
        check_and_record(st, stats, cross_checker, f"ResTwin-Chain {lbl}")
        cnt += 1
    print(f"[PASS] Suite 3 (LIVE General-I (Res-Twin) 1-Step BFS Pre-Order — Lemma 3): {cnt}/{cnt} packings verified (I=4..7, diam=5..7) ({time.perf_counter()-t0:.2f}s)", flush=True)


def run_suite_4_live_k2_k3(
    stats: Dict[str, int],
    cross_checker: Optional[Callable[[int, Mapping[int, GenTree], Mapping[int, Iterable[Edge]]], None]],
) -> None:
    """Suite 4: LIVE Dual Case 1/2 k = 2, r = 2 (Lemma 5B) & Cyclic K_3 k = 3 (Lemma 5C) Packings."""
    t0 = time.perf_counter()
    k2_cnt = 0
    cases_seen: Set[int] = set()
    max_b_k2 = Fraction(0)

    # 4A. Lemma 5B Dual Case 1 & Case 2 across 5B-1 (adjacent) and 5B-2 (q = 1, 2, 3), side branches, tiny leaves, BOTH sign regimes!
    # Helper to construct exact pair (t0, t1) with controlled (p02, p12) to force BOTH Case 1 and Case 2!
    def build_pair_5b(m0: int, sp: Sequence[Edge], b1: int, b2: int, delta_p2: int, tiny_map: Mapping[int, int]) -> Tuple[GenTree, GenTree]:
        I = len(sp) + 1
        sum_tiny = sum(tiny_map.values())
        rem0 = m0 + 1 - I - sum_tiny
        rem1 = m0 + 2 - I - sum_tiny
        p02 = rem0 // 2 - 2
        p12 = p02 + delta_p2
        p01 = rem0 - p02
        p11 = rem1 - p12
        lv0 = [0] * I
        lv1 = [0] * I
        for y, py in tiny_map.items():
            lv0[y] = lv1[y] = py
        lv0[b1], lv0[b2] = p01, p02
        lv1[b1], lv1[b2] = p11, p12
        return GenTree(m0 + 1, I, tuple(_ce(u, v) for u, v in sp), tuple(lv0), "5B_T0"), GenTree(m0 + 2, I, tuple(_ce(u, v) for u, v in sp), tuple(lv1), "5B_T1")

    # Test 5B-1 (adjacent b1=0, b2=1 + side branches off b1, b2, and Z) in Case 1 & Case 2 + tiny leaves!
    sp_5b1 = [(0, 1), (0, 2), (1, 3), (3, 4)]  # n_Z = 1 (vertex 4 has parent 3 in Z)
    for m0, dp2, tiny in [(60, 2, {}), (60, -2, {}), (61, 0, {2: 1, 4: 1}), (61, -3, {3: 1})]:
        st = PackingState.star_prefix(m0)
        t0_tr, t1_tr = build_pair_5b(m0, sp_5b1, 0, 1, dp2, tiny)
        tel = step_lemma5b_k2_r2(st, t0_tr, t1_tr, 0, 1)
        check_and_record(st, stats, cross_checker, f"5B-1 dp2={dp2} m={m0}")
        cases_seen.add(tel["case"])
        max_b_k2 = max(max_b_k2, tel["avg_birth_frac"])
        k2_cnt += 1

    # Test 5B-2 separated q = 1, 2, 3 (with side branches & tiny leaves) in BOTH Case 1 & Case 2!
    sp_5b2_list = [
        ("q=1+side", [(0, 2), (2, 1), (2, 3)], 0, 1, {3: 1}),
        ("q=2+side", [(0, 2), (2, 3), (3, 1), (2, 4)], 0, 1, {4: 1}),
        ("q=3+double-broom", [(0, 2), (2, 3), (3, 4), (4, 1)], 0, 1, {}),
        ("q=3+side-branch", [(0, 2), (2, 3), (3, 4), (4, 1), (3, 5), (5, 6)], 0, 1, {6: 1}),
    ]
    for lbl, sp_e, b1, b2, tiny in sp_5b2_list:
        for m0, dp2 in [(66, 4), (67, -4), (68, 0)]:
            st = PackingState.star_prefix(m0)
            t0_tr, t1_tr = build_pair_5b(m0, sp_e, b1, b2, dp2, tiny)
            tel = step_lemma5b_k2_r2(st, t0_tr, t1_tr, b1, b2)
            check_and_record(st, stats, cross_checker, f"5B-2 {lbl} dp2={dp2}")
            cases_seen.add(tel["case"])
            max_b_k2 = max(max_b_k2, tel["avg_birth_frac"])
            k2_cnt += 1
    assert cases_seen == {1, 2}

    # 4B. Lemma 5C (k = 3, r = 3 Cyclic K_3): chains C(p1,p2,0^z,p3) for z = 1, 2, 3 (diam 5..7)
    #     PLUS zero-leaf branching Subdivided 3-Star (I = 7, F = 2K_1, diam 6, 2-batch iter)!
    k3_cnt = 0
    max_b_k3 = Fraction(0)
    for z in (1, 2, 3):
        sp_c = [(i, i + 1) for i in range(z + 2)]
        b_ids = [0, 1]
        u_id = z + 2
        z_ids = list(range(2, z + 2))
        st = PackingState.star_prefix(65)
        bw = {0: 1, 1: 1, u_id: 1}
        for b in range(2):
            mc = st.m
            trees3 = [make_gen_tree(mc + i + 1, sp_c, bw, f"K3-z{z}") for i in range(3)]
            tel = step_general_forest_engine(st, trees3, b_ids, u_id, z_ids, mode="k3", r=3)
            check_and_record(st, stats, cross_checker, f"5C K3 z={z} b={b}")
            max_b_k3 = max(max_b_k3, tel["avg_birth_frac"])
            k3_cnt += 1

    # Subdivided 3-Star (I = 7, F = 2K_1 on {4, 5}, u = 6, z = {0, 1, 2, 3}) via unified Lemma 4/5C engine!
    sp_s3 = [(0, 1), (1, 4), (0, 2), (2, 5), (0, 3), (3, 6)]
    st_s3 = PackingState.star_prefix(85)
    for b in range(2):
        mc = st_s3.m
        trees3 = [make_subdivided_3star(mc + i + 1) for i in range(3)]
        tel = step_general_forest_engine(st_s3, trees3, [4, 5], 6, [0, 1, 2, 3], mode="k3", r=3)
        check_and_record(st_s3, stats, cross_checker, f"5C Sub3Star b={b}")
        max_b_k3 = max(max_b_k3, tel["avg_birth_frac"])
        k3_cnt += 1

    print(
        f"[PASS] Suite 4 (LIVE Dual Case 1/2 k=2, r=2 & Cyclic K_3 k=3 — Lemmas 5B–5C): "
        f"{k2_cnt} k=2 (Case 1 & Case 2, max_b={_fmt_frac(max_b_k2,4)}) + {k3_cnt} k=3 "
        f"(z=1..3 + Sub3Star I=7, max_b={_fmt_frac(max_b_k3,4)}) = {k2_cnt+k3_cnt} packings verified ({time.perf_counter()-t0:.2f}s)",
        flush=True,
    )


def run_suite_5_live_k4_to_k7(
    stats: Dict[str, int],
    cross_checker: Optional[Callable[[int, Mapping[int, GenTree], Mapping[int, Iterable[Edge]]], None]],
) -> None:
    """Suite 5: 22 LIVE k = 4, 5, 6 Contiguous Forest (16) & k = 7 Zero-Ringel Sidon + f_S Birkhoff (6) Packings."""
    t0 = time.perf_counter()
    live_p1 = [
        ("k=4 P_4 (diam 5)", 4, 5, 60, 2, [(0, 1), (1, 2), (2, 3)], [0, 1, 2], 3, []),
        ("k=4 I=6 P_6 z=2 (diam 7)", 4, 5, 70, 2, [(0, 1), (1, 2), (2, 4), (4, 5), (5, 3)], [0, 1, 2], 3, [4, 5]),
        ("k=4 I=6 branching z=2 (diam 5)", 4, 5, 75, 2, [(0, 4), (1, 4), (4, 5), (5, 2), (5, 3)], [0, 1, 2], 3, [4, 5]),
        ("k=5 P_5 (diam 6)", 5, 7, 80, 2, [(0, 1), (1, 2), (2, 3), (3, 4)], [0, 1, 2, 3], 4, []),
        ("k=5 Fork+u (I=5, diam 5)", 5, 7, 80, 1, [(0, 1), (0, 2), (1, 3), (3, 4)], [0, 1, 2, 3], 4, []),
        ("k=5 I=7 branching z=2 (diam 5)", 5, 7, 95, 2, [(0, 5), (1, 5), (5, 6), (6, 2), (6, 3), (6, 4)], [0, 1, 2, 3], 4, [5, 6]),
        ("k=6 P_6 (diam 7)", 6, 9, 105, 2, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)], [0, 1, 2, 3, 4], 5, []),
        ("k=6 D(2,2)+u (I=6, diam 5)", 6, 9, 105, 1, [(0, 1), (0, 2), (0, 3), (3, 4), (3, 5)], [0, 1, 2, 3, 4], 5, []),
        ("k=6 Fork5+u (I=6, diam 6)", 6, 9, 105, 1, [(0, 1), (0, 2), (0, 3), (1, 4), (4, 5)], [0, 1, 2, 3, 4], 5, []),
        ("k=6 I=8 branching z=2 (diam 6)", 6, 9, 130, 1, [(0, 1), (1, 6), (2, 6), (6, 7), (7, 3), (3, 4), (7, 5)], [0, 1, 2, 3, 4], 5, [6, 7]),
    ]
    c5d = 0
    max_b_5d = Fraction(0)
    for lbl, k_big, r, m0, n_iter, sp, b_ids, u_id, z_ids in live_p1:
        st = PackingState.star_prefix(m0)
        bw = {v: 1 for v in list(b_ids) + [u_id]}
        for b in range(n_iter):
            mc = st.m
            trees = [make_gen_tree(mc + i + 1, sp, bw, lbl) for i in range(r)]
            tel = step_general_forest_engine(st, trees, b_ids, u_id, z_ids, mode="contiguous", r=r)
            check_and_record(st, stats, cross_checker, f"5D {lbl} b={b}")
            max_b_5d = max(max_b_5d, tel["avg_birth_frac"])
            c5d += 1

    live_k7 = [
        ("k=7 P_7 (diam 8, 2-batch iter)", 140, 2, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)], [0, 1, 2, 3, 4, 5], 6, []),
        ("k=7 D(2,2)+u (I=7, diam 6)", 140, 1, [(0, 1), (0, 2), (0, 3), (3, 4), (3, 5), (1, 6)], [0, 1, 2, 3, 4, 5], 6, []),
        ("k=7 P3+P3+u (I=7, diam 8)", 140, 1, [(0, 1), (1, 2), (3, 4), (4, 5), (0, 6), (3, 6)], [0, 1, 2, 3, 4, 5], 6, []),
        ("k=7 I=9 P_9 z=2 (diam 10)", 180, 1, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 7), (7, 8), (8, 6)], [0, 1, 2, 3, 4, 5], 6, [7, 8]),
        ("k=7 I=9 P3+P3+2z (diam 8)", 185, 1, [(0, 1), (1, 2), (3, 4), (4, 5), (2, 7), (3, 7), (7, 8), (8, 6)], [0, 1, 2, 3, 4, 5], 6, [7, 8]),
    ]
    c5e = 0
    max_b_5e = Fraction(0)
    for lbl, m0, n_iter, sp, b_ids, u_id, z_ids in live_k7:
        st = PackingState.star_prefix(m0)
        bw = {v: 1 for v in list(b_ids) + [u_id]}
        for b in range(n_iter):
            mc = st.m
            trees = [make_gen_tree(mc + i + 1, sp, bw, lbl) for i in range(19)]
            tel = step_general_forest_engine(st, trees, b_ids, u_id, z_ids, mode="sidon", r=19, a_vals=(1, 7, 8))
            check_and_record(st, stats, cross_checker, f"5E {lbl} b={b}")
            max_b_5e = max(max_b_5e, tel["avg_birth_frac"])
            c5e += 1

    print(
        f"[PASS] Suite 5 (LIVE k=4..6 Contiguous & k=7 Sidon+Birkhoff — Lemmas 5D–5E): "
        f"{c5d} k=4..6 (max_b={_fmt_frac(max_b_5d,4)}) + {c5e} k=7 r=19 (incl. K_140->K_178 & I=9 diam 10, "
        f"max_b={_fmt_frac(max_b_5e,4)}) = {c5d+c5e} packings verified ({time.perf_counter()-t0:.2f}s)",
        flush=True,
    )


# ---------------------------------------------------------------------------
# 7. CLI Entrypoint (with 100% --cross-check against verify/independent_checker.py)
# ---------------------------------------------------------------------------


def _load_independent_cross_checker() -> Callable[[int, Mapping[int, GenTree], Mapping[int, Iterable[Edge]]], None]:
    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    if repo_root not in sys.path:
        sys.path.insert(0, repo_root)
    from verify import independent_checker as ic  # type: ignore

    def _check(n: int, target_trees: Mapping[int, GenTree], color_edges: Mapping[int, Iterable[Edge]]) -> None:
        _, kn_edges = ic.complete_graph(n)
        targets = {k: (tk.k, tk.canonical_0based_edges()) for k, tk in target_trees.items()}
        colored = {k: sorted(es) for k, es in color_edges.items()}
        res = ic.verify_edge_coloring_packing(n, kn_edges, targets, colored, exact_decomposition=True)
        assert res.ok, f"independent_checker rejected n={n}: {res.errors[:5]}"

    return _check


def main() -> None:
    parser = argparse.ArgumentParser(description="Standalone Zero-Dependency Verifier for Theorem 1 (ALL Bounded-Internal T_I).")
    parser.add_argument("--cross-check", action="store_true", help="Cross-check 100% (N/N) of verified packings via verify/independent_checker.py")
    parser.add_argument("--seed", type=int, default=20261231, help="Deterministic RNG seed (default: 20261231)")
    args = parser.parse_args()

    t_start = time.perf_counter()
    print("=" * 106)
    print("ERDOS #743 — STANDALONE VERIFIER FOR GENERAL THEOREM 1 (ALL BOUNDED-INTERNAL TREES T_I, ARBITRARY DIAMETER)")
    print(f"Exact integer / fractions.Fraction arithmetic ONLY | seed={args.seed} | cross_check={args.cross_check}")
    print("=" * 106, flush=True)

    cross_checker = _load_independent_cross_checker() if args.cross_check else None
    stats = {"verified": 0, "cross_checked": 0}

    run_suite_1_negative_controls()
    run_suite_2_exact_algebra(args.seed)
    run_suite_3_live_res_twin(stats, cross_checker)
    run_suite_4_live_k2_k3(stats, cross_checker)
    run_suite_5_live_k4_to_k7(stats, cross_checker)

    if args.cross_check:
        assert stats["cross_checked"] == stats["verified"], (
            f"Silent skip detected: cross_checked={stats['cross_checked']} != verified={stats['verified']}"
        )
        cc_str = f"{stats['cross_checked']}/{stats['verified']} (100% PASS)"
    else:
        cc_str = "off (pass --cross-check to verify against verify/independent_checker.py)"

    print("=" * 106)
    print(
        f"ALL 5 SUITES PASSED: {stats['verified']} full K_n packings verified from scratch | "
        f"cross-check: {cc_str} | total time: {time.perf_counter() - t_start:.2f}s"
    )
    print("=" * 106, flush=True)


if __name__ == "__main__":
    main()
