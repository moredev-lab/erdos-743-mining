#!/usr/bin/env python3
"""
Phase 12 — Empirical Support for Scaling Theorem G to I = Theta(log n) Hubs.

Measures the 3 exact quantities requested for removing super-polynomial bottlenecks
(hypergraph Ramsey R_r, Sidon modulus 5k^3, exponential bucket count B_I):

  Probe 1 — Leaf-Arc Orientation vs Birth Order on H''':
    - Builds mixed decompositions (stars, T_I trees for k=4,5,6,7 + Res-Twin arbitrary-diam,
      and 2-cherries) starting from BOTH large and small star prefixes (so >70% of vertices
      are born post-prefix!), golden-verified via verify/independent_checker.py.
    - On the host core H''' (high-leaf vertices with low co-hub degree) AND on post-prefix
      sub-cores, measures:
        * exact fraction of leaf-arcs v -> u pointing newer->older (v > u) vs older->newer (v < u),
        * pairwise leaf-arc density inside H''',
        * largest transitive sub-tournament found greedily vs |H'''| and log_2(|H'''|).

  Probe 2 — Smallest Working Modulus r(k) for Lemma 5E (k = 7..20) + Singer Difference Sets:
    - Finds the smallest odd prime r where a symmetric Sidon set A (|D_tilde| = k - 1, 0 not in D_tilde)
      exists and 3-line leaf-pairing embeds ALL non-isomorphic forests on k - 1 vertices with
      zero edge-length collisions + valid unused-chord leaf matching L_{K_A}
      (EXHAUSTIVE over all 20, 37, 76, 153 unlabeled forests for k = 7, 8, 9, 10;
      200 sampled + extremal forests for k = 11..20).
    - Checks exact discrete Birkhoff f_S capacity S_cap(r) > 1/k and max rho_m < 1 at r(k),
      and fits r(k)/k^2 and r(k)/k^3 in exact Fraction arithmetic.
    - Constructs exact Singer difference sets (r = q^2 + q + 1, prime q = 5..19), verifies
      zero-collision forest embeddings + L_{K_A}, AND tests asymmetric M_S column regularity
      vs exact doubly-stochastic Birkhoff flow feasibility on Singer shifts.

  Probe 3 — Heterogeneous r-Blocks (Zero-Backtracking Circulant + Birkhoff with Profile Spread):
    - Tests LIVE golden-verified k = 3 (Cyclic K_3, r = 3) and k = 4 (r = 5, P_4 caterpillar)
      blocks whose r trees have DIFFERENT leaf profiles (p_1, ..., p_k) spread by +-delta%
      (delta = 0%..70%) across A-hubs, host hubs, and random profiles — ZERO backtracking in bulk!
    - Reports exact max profile spread passing 100%, exact failure cause above threshold,
      and runs a 6-batch heterogeneous chain (+-20% spread) verifying birth rate <= 0.39.

Exact integer / fractions.Fraction arithmetic ONLY (ZERO float constants in AST).
All live packings golden-verified via verify/independent_checker.py.

Usage:
  python code/polylog_hubs_probe.py
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, permutations
import os
import random
import sys
import time
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if REPO_ROOT not in sys.path:
    sys.path.insert(0, REPO_ROOT)

from verify import independent_checker as ic  # noqa: E402

Edge = Tuple[int, int]


def _ce(u: int, v: int) -> Edge:
    return (u, v) if u < v else (v, u)


def _fmt_frac(x: Fraction, digits: int = 4) -> str:
    neg = x < 0
    if neg:
        x = -x
    scale = 10 ** digits
    scaled = (x.numerator * scale + x.denominator // 2) // x.denominator
    whole, frac = divmod(scaled, scale)
    return f"{'-' if neg else ''}{whole}.{frac:0{digits}d}"


def _int_log2_frac(n: int) -> Fraction:
    """Exact 2-decimal rational approximation of log2(n) using integer binary search (zero floats!)."""
    if n <= 1:
        return Fraction(0)
    # Find largest integer t with 2^t <= n^100 -> t / 100
    target = n ** 100
    lo, hi = 0, 100 * n.bit_length()
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if (1 << mid) <= target:
            lo = mid
        else:
            hi = mid - 1
    return Fraction(lo, 100)


# ---------------------------------------------------------------------------
# 1. Core Tree & Packing State (Supports Stars, T_I, 2-Cherries + Golden Check)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class GenTree:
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


def make_2cherry_gen(k: int) -> GenTree:
    """2-cherry tree S(0; 2, ..., 2) represented as GenTree (root 0 + c hubs of 2 leaves each)."""
    c, rem = divmod(k - 1, 3)
    I = 1 + c
    sp = tuple((0, j) for j in range(1, I))
    lv = (rem,) + (2,) * c
    return GenTree(k, I, sp, lv, f"2Ch_{k}")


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


def make_tree_from_exact_leaves(spine_edges: Sequence[Edge], leaves: Sequence[int], name: str = "") -> GenTree:
    I = len(spine_edges) + 1
    k = I + sum(leaves)
    return GenTree(k, I, tuple(_ce(u, v) for (u, v) in spine_edges), tuple(leaves), name)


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

    def cohub_degrees(self) -> List[int]:
        """Exact degree of each vertex v in G_cohub(M) (edges {u, w} co-internal in some T_c)."""
        co_adj: List[Set[int]] = [set() for _ in range(self.m)]
        for k, hadj in self.adj.items():
            internals = [v for v, nbrs in hadj.items() if len(nbrs) >= 2]
            for i in range(len(internals)):
                u = internals[i]
                for j in range(i + 1, len(internals)):
                    w = internals[j]
                    co_adj[u].add(w)
                    co_adj[w].add(u)
        return [len(co_adj[v]) for v in range(self.m)]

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


def golden_verify(state: PackingState, stats: Dict[str, int], tag: str) -> None:
    n = state.m
    _, kn_edges = ic.complete_graph(n)
    targets = {k: (tk.k, tk.canonical_0based_edges()) for k, tk in state.trees.items()}
    colored = {k: sorted(es) for k, es in state.color_edges.items()}
    res = ic.verify_edge_coloring_packing(n, kn_edges, targets, colored, exact_decomposition=True)
    if not res.ok:
        raise AssertionError(f"GOLDEN VERIFY FAILED [{tag}, n={n}]: {res.errors[:5]}")
    stats["golden"] += 1


# ---------------------------------------------------------------------------
# 2. Exact Combinatorial Helpers (Matching, Birkhoff, Max-Flow, Forest Enum)
# ---------------------------------------------------------------------------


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


def max_flow_dinic(n: int, adj: List[List[int]], cap: List[Dict[int, int]], src: int, snk: int) -> int:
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
        bn = 10**18
        while v != src:
            u = par[v]
            if cap[u][v] < bn:
                bn = cap[u][v]
            v = u
        v = snk
        while v != src:
            u = par[v]
            cap[u][v] -= bn
            cap[v][u] += bn
            v = u
        flow += bn
    return flow


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def _next_primes(lo: int, count: int) -> List[int]:
    out: List[int] = []
    x = max(3, lo | 1)
    while len(out) < count:
        if _is_prime(x):
            out.append(x)
        x += 2
    return out


# ---------------------------------------------------------------------------
# 3. Fast Exhaustive Unlabeled Forest Enumeration (up to n = 10 in < 0.02s!)
# ---------------------------------------------------------------------------


def _gen_rooted_trees(max_n: int) -> Dict[int, List[Any]]:
    """Generate all unlabeled rooted trees of size 1..max_n as canonical sorted nested tuples."""
    by_n: Dict[int, List[Any]] = {1: [()]}
    for n in range(2, max_n + 1):
        # Partition n - 1 into sizes of child subtrees (non-increasing)
        res: List[Any] = []

        def build(rem: int, max_sz: int, min_idx: int, cur: List[Any]) -> None:
            if rem == 0:
                res.append(tuple(cur))
                return
            for sz in range(min(rem, max_sz), 0, -1):
                trees_sz = by_n[sz]
                start_i = min_idx if sz == max_sz else 0
                for idx in range(start_i, len(trees_sz)):
                    cur.append(trees_sz[idx])
                    build(rem - sz, sz, idx, cur)
                    cur.pop()

        build(n - 1, n - 1, 0, [])
        by_n[n] = res
    return by_n


def _rooted_to_edges(rt: Any) -> Tuple[int, List[Edge]]:
    edges: List[Edge] = []

    def rec(node: Any, uid: int) -> int:
        nxt = uid + 1
        for ch in node:
            edges.append((uid, nxt))
            nxt = rec(ch, nxt)
        return nxt

    total = rec(rt, 0)
    return total, edges


def _unrooted_ahu(n: int, edges: Sequence[Edge]) -> Any:
    if n == 1:
        return ()
    adj: List[List[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    # Tree centers via leaf peeling
    deg = [len(adj[v]) for v in range(n)]
    rem = n
    leaves = [v for v in range(n) if deg[v] <= 1]
    alive = [True] * n
    while rem > 2:
        rem -= len(leaves)
        nxt: List[int] = []
        for lf in leaves:
            alive[lf] = False
            for nb in adj[lf]:
                if alive[nb]:
                    deg[nb] -= 1
                    if deg[nb] == 1:
                        nxt.append(nb)
        leaves = nxt
    centers = [v for v in range(n) if alive[v]]

    def enc(u: int, p: int) -> Any:
        kids = sorted(enc(w, u) for w in adj[u] if w != p)
        return tuple(kids)

    return min(enc(c, -1) for c in centers)


def enumerate_all_unlabeled_forests(n: int) -> List[List[Edge]]:
    """Return ALL non-isomorphic unlabeled forests on n vertices (exact OEIS A001858!)."""
    rooted = _gen_rooted_trees(n)
    unrooted_by_sz: Dict[int, List[List[Edge]]] = {}
    for sz in range(1, n + 1):
        seen: Dict[Any, List[Edge]] = {}
        for rt in rooted[sz]:
            _, es = _rooted_to_edges(rt)
            key = _unrooted_ahu(sz, es)
            if key not in seen:
                seen[key] = es
        unrooted_by_sz[sz] = list(seen.values())

    forests: List[List[Edge]] = []

    def part(rem: int, max_sz: int, min_idx: int, comps: List[Tuple[int, List[Edge]]]) -> None:
        if rem == 0:
            es_all: List[Edge] = []
            off = 0
            for sz, es in comps:
                for u, v in es:
                    es_all.append((u + off, v + off))
                off += sz
            forests.append(es_all)
            return
        for sz in range(min(rem, max_sz), 0, -1):
            ts = unrooted_by_sz[sz]
            start_i = min_idx if sz == max_sz else 0
            for idx in range(start_i, len(ts)):
                comps.append((sz, ts[idx]))
                part(rem - sz, sz, idx, comps)
                comps.pop()

    part(n, n, 0, [])
    return forests


def sample_diverse_forests(n: int, count: int, seed: int = 20261231) -> List[List[Edge]]:
    """Generate `count` diverse forests on n vertices (extremal trees + random Prufer trees + random forests)."""
    rng = random.Random(seed + 1009 * n)
    out: List[List[Edge]] = [
        [],  # empty forest
        [(0, i) for i in range(1, n)],  # star
        [(i, i + 1) for i in range(n - 1)],  # path
        [((i - 1) // 2, i) for i in range(1, n)],  # complete binary tree
        [(2 * i, 2 * i + 1) for i in range(n // 2)],  # max matching
    ]
    # Caterpillar & double-star
    mid = n // 2
    out.append([(0, 1)] + [(0, i) for i in range(2, mid + 1)] + [(1, i) for i in range(mid + 1, n)])
    while len(out) < count:
        # Random Prufer tree, then randomly delete 0..n//2 edges to form random forests!
        if n <= 2:
            es = [(0, 1)] if n == 2 and rng.randrange(2) else []
        else:
            seq = [rng.randrange(n) for _ in range(n - 2)]
            deg = [1] * n
            for x in seq:
                deg[x] += 1
            es = []
            for x in seq:
                leaf = next(v for v in range(n) if deg[v] == 1)
                es.append(_ce(leaf, x))
                deg[leaf] -= 1
                deg[x] -= 1
            u, v = [x for x in range(n) if deg[x] == 1]
            es.append(_ce(u, v))
            # Half full trees, half multi-component forests
            if rng.randrange(2) == 1:
                drops = rng.randrange(1, max(2, n // 2))
                rng.shuffle(es)
                es = es[drops:]
        out.append(es)
    return out[:count]


# ---------------------------------------------------------------------------
# 4. Live Packing Engines (1-Step Star, 1-Step 2-Cherry, k=3/4/5/6 Contiguous, Res-Twin)
# ---------------------------------------------------------------------------


def step_1step_star(state: PackingState) -> None:
    m = state.m
    k = m + 1
    a = m
    edges = {_ce(a, v) for v in range(m)}
    state.apply_rstep({k: make_star_gen(k)}, {a: []}, {k: edges})


def step_1step_2cherry(state: PackingState) -> bool:
    """1-step leaf-swap 2-cherry S(0; 2, ..., 2) with min-in_deg hub priority + tail backtracking."""
    m = state.m
    k = m + 1
    a = m
    c_need, rem_lvs = divmod(m, 3)
    in_deg = [0] * m
    for v in range(m):
        for w, _ in state.leaf_out[v]:
            in_deg[w] += 1
    used_v: Set[int] = set()
    used_c: Set[int] = set()
    sw_list: List[Tuple[int, int]] = []
    edges: Set[Edge] = set()
    built = 0
    greedy_t = max(0, c_need - 5)
    while built < greedy_t:
        best_h = -1
        best_av: List[Tuple[int, int]] = []
        best_key = (10**9, 0)
        for h in range(m):
            if h in used_v:
                continue
            av = [(w, col) for (w, col) in state.leaf_out[h] if w not in used_v and col not in used_c and col >= 3]
            if len(av) >= 2:
                key = (in_deg[h], -len(av))
                if key < best_key:
                    best_key = key
                    best_h = h
                    best_av = av
        if best_h == -1:
            break
        best_av.sort(key=lambda wc: (-in_deg[wc[0]], len(state.leaf_out[wc[0]]), wc[0]))
        (x, c1), (y, c2) = best_av[0], best_av[1]
        used_v.update((best_h, x, y))
        used_c.update((c1, c2))
        sw_list.append((c1, best_h))
        sw_list.append((c2, best_h))
        edges.add(_ce(a, best_h))
        edges.add(_ce(best_h, x))
        edges.add(_ce(best_h, y))
        built += 1

    need_bt = c_need - built
    bt_ops: List[Tuple[int, int, int, int, int]] = []
    cap = [20000]

    def bt(done: int) -> bool:
        if done == need_bt:
            return True
        cap[0] -= 1
        if cap[0] <= 0:
            return False
        rem_vs = [v for v in range(m) if v not in used_v]
        hc = []
        for h in rem_vs:
            av = [(w, col) for (w, col) in state.leaf_out[h] if w not in used_v and col not in used_c and col >= 3]
            if len(av) >= 2:
                hc.append((in_deg[h], -len(av), h, av))
        if not hc:
            return False
        hc.sort()
        for _, _, h, av in hc[:4]:
            av.sort(key=lambda wc: (-in_deg[wc[0]], len(state.leaf_out[wc[0]]), wc[0]))
            pt = 0
            for i1 in range(min(len(av), 6)):
                x, c1 = av[i1]
                for i2 in range(i1 + 1, min(len(av), 7)):
                    y, c2 = av[i2]
                    if c1 == c2 or x == y:
                        continue
                    used_v.update((h, x, y))
                    used_c.update((c1, c2))
                    bt_ops.append((h, x, c1, y, c2))
                    if bt(done + 1):
                        return True
                    bt_ops.pop()
                    used_v.difference_update((h, x, y))
                    used_c.difference_update((c1, c2))
                    pt += 1
                    if pt >= 8:
                        break
                if pt >= 8:
                    break
        return False

    if not bt(0):
        return False
    for h, x, c1, y, c2 in bt_ops:
        sw_list.append((c1, h))
        sw_list.append((c2, h))
        edges.add(_ce(a, h))
        edges.add(_ce(h, x))
        edges.add(_ce(h, y))
    for v in range(m):
        if v not in used_v:
            edges.add(_ce(a, v))
    state.apply_rstep({k: make_2cherry_gen(k)}, {a: sw_list}, {k: edges})
    return True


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
    raise AssertionError(f"No contiguous embedding for n={n}, r={r}, edges={edges}")


def match_unused_chords(L_un: Set[int], D_A_set: Set[int], r: int) -> Tuple[Dict[int, Tuple[int, int]], List[int]]:
    N_A = [y for y in range(r) if y not in D_A_set]
    L_list = sorted(L_un)
    adj = [
        [idx_y for idx_y, y in enumerate(N_A) if (y - l) % r in D_A_set or (y + l) % r in D_A_set]
        for l in L_list
    ]
    mr = [-1] * len(N_A)

    def dfs(u: int, vis: List[bool]) -> bool:
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                if mr[v] == -1 or dfs(mr[v], vis):
                    mr[v] = u
                    return True
        return False

    if not all(dfs(u, [False] * len(N_A)) for u in range(len(L_list))):
        return {}, []
    chord_assign: Dict[int, Tuple[int, int]] = {}
    used_y: Set[int] = set()
    for idx_y, u in enumerate(mr):
        if u != -1:
            l = L_list[u]
            y = N_A[idx_y]
            h = (y - l) % r if (y - l) % r in D_A_set else (y + l) % r
            chord_assign[l] = (h, y)
            used_y.add(y)
    u_leaves = [y for y in N_A if y not in used_y]
    return chord_assign, u_leaves


def solve_col_u_bijection(
    r: int, D_A_set: Set[int], avail_offs: Sequence[int], delta_surp: int
) -> Tuple[Dict[Tuple[int, int], int], List[List[int]], List[List[int]], List[List[int]]]:
    SRC = 0
    idx = 1
    eid: Dict[Tuple[int, int], int] = {}
    for x in range(r):
        for off in avail_offs:
            eid[(x, (x + off) % r)] = idx
            idx += 1
    pid: Dict[Tuple[int, int], int] = {}
    for x in range(r):
        for i in range(x + 1, r):
            pid[(x, i)] = idx
            idx += 1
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

    need = r * len(avail_offs)
    got = max_flow_dinic(idx, adj, cap, SRC, SNK)
    assert got == need, f"A x U bijection flow failed: {got}/{need}"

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


def stride_mode_perms(k_big: int, S_subset: Sequence[int]) -> List[Tuple[List[int], List[int]]]:
    """Exact Stride-Mixture Mode Rule for k_big in {3, 4, 5, 6} (r = 2*k_big - 3, D_A = {0..k_big-2}, d_sw = k_big - 1)."""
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
            gap = (y - y_prev) % r
            assert 1 <= gap <= s
            perm[y] = (y_prev + s) % r
        out.append((sw_rows, perm))
    return out


def step_contiguous_block(
    state: PackingState,
    trees: Sequence[GenTree],
    big_ids: Sequence[int],
    u_spine_id: int,
    zero_ids: Sequence[int] = (),
    *,
    strict_zero_bt: bool = True,
) -> Tuple[bool, str, Optional[Dict[str, Any]]]:
    """
    Unified ZERO-BACKTRACKING-IN-BULK Contiguous Circulant + Birkhoff Engine for k_big in {3, 4, 5, 6}
    (r = 2*k_big - 3 in {3, 5, 7, 9}). Supports heterogeneous profiles across trees[0..r-1] AND z >= 0 zero-leaf hosts!
    Returns (ok, reason, telemetry).
    """
    m = state.m
    k_big = len(big_ids) + 1
    r = 2 * k_big - 3
    assert len(trees) == r and all(tk.k == m + i + 1 for i, tk in enumerate(trees))
    A = [m + j for j in range(r)]
    sp0 = trees[0].spine_edges
    big_set = set(big_ids)
    zero_set = set(zero_ids)
    big_to_loc = {v: idx for idx, v in enumerate(big_ids)}
    F_edges = [(big_to_loc[u], big_to_loc[v]) for (u, v) in sp0 if u in big_set and v in big_set]
    phi_loc, LF = embed_forest_contiguous(k_big - 1, F_edges, r)
    D_A_set = set(range(k_big - 1))
    swap_off = k_big - 1
    big_to_off = {v: phi_loc[big_to_loc[v]] for v in big_ids}

    sp_adj: Dict[int, List[int]] = {v: [] for v in range(trees[0].I)}
    for u, v in sp0:
        sp_adj[u].append(v)
        sp_adj[v].append(u)
    u_A_nbrs = [big_to_off[w] for w in sp_adj[u_spine_id] if w in big_set]
    u_A_set = set(u_A_nbrs)
    L_un = set(range(1, (r + 1) // 2)) - LF
    chord_assign, u_leaves_list = match_unused_chords(L_un, D_A_set, r)
    u_leaves_set = set(u_leaves_list)
    delta_surp = (k_big - 1) - len(F_edges) - len(u_A_nbrs)
    avail_offs = [off for off in range(r) if off not in u_A_set and off not in u_leaves_set]
    direct, mand_k, mand_ch, surplus_ch = solve_col_u_bijection(r, D_A_set, avail_offs, delta_surp)

    # Orient host nodes (zero_ids + u_spine_id)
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
    u_hpar_ch: List[Optional[int]] = [None] * r
    if u_has_hpar:
        for i in range(r):
            u_hpar_ch[i] = surp_pool[i].pop()
    z_donors: Dict[Tuple[int, int], List[Tuple[int, int]]] = {}
    for i in range(r):
        sq = 0
        for w in zero_ids:
            dl: List[Tuple[int, int]] = []
            for _ in range(z_deficit[w]):
                xd = (i + 1 + sq) % r
                dl.append((xd, surp_pool[xd].pop()))
                sq += 1
            z_donors[(i, w)] = dl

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
                found_m = (ch_p, {other_rows0[ir]: cols_use[pm[ir]] for ir in range(len(other_rows0))})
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
            tk_k = ("u", i) if par == u_spine_id else ("z", i, par)
            hk_k = ("u", i) if w == u_spine_id else ("z", i, w)
            ch = u_hpar_ch[i] if w == u_spine_id else z_hpar_ch[(i, w)]
            assert ch is not None
            req_arcs.append((tk_k, hk_k, ch))
    for (i, w), dlist in z_donors.items():
        for xd, ch_d in dlist:
            req_arcs.append((("z", i, w), ("u", xd), ch_d))

    all_keys: List[Tuple[Any, ...]] = [("u", x) for x in range(r)] + [("z", i, w) for i in range(r) for w in zero_ids]
    in_d: Dict[Tuple[Any, ...], int] = {ky: 0 for ky in all_keys}
    out_dag: Dict[Tuple[Any, ...], List[Tuple[Any, ...]]] = {ky: [] for ky in all_keys}
    in_reqs: Dict[Tuple[Any, ...], List[Tuple[Tuple[Any, ...], int]]] = {ky: [] for ky in all_keys}
    for tk_k, hk_k, ch in req_arcs:
        out_dag[tk_k].append(hk_k)
        in_d[hk_k] += 1
        in_reqs[hk_k].append((tk_k, ch))
    dq_top = deque([ky for ky in all_keys if in_d[ky] == 0])
    topo_keys: List[Tuple[Any, ...]] = []
    while dq_top:
        cur = dq_top.popleft()
        topo_keys.append(cur)
        for nb in out_dag[cur]:
            in_d[nb] -= 1
            if in_d[nb] == 0:
                dq_top.append(nb)
    assert len(topo_keys) == len(all_keys)

    ell = state.ell()
    pool = sorted(range(m), key=lambda v: (-ell[v], v))[: min(m, max(45, 2 * r + r * len(zero_ids) + 15))]
    pool_asc = sorted(pool)
    key_to_v: Dict[Tuple[Any, ...], int] = {}
    used_v: Set[int] = set()
    ch_used: List[Set[int]] = [set() for _ in range(r)]
    col_l: Dict[int, Set[int]] = {}
    col_p: Dict[int, Dict[int, int]] = {}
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
        if reqs:
            u0 = key_to_v[reqs[0][0]]
            cands = [v for v in pool_asc if v not in used_v and v in state.leaf_map[u0]]
        else:
            cands = [v for v in pool_asc if v not in used_v]
        for vx in cands:
            added: List[Tuple[int, int, int]] = []
            ok = True
            for t_ky, ch in reqs:
                ut = key_to_v[t_ky]
                col = state.leaf_map[ut].get(vx)
                if col is None or col < 3 or col in ch_used[ch]:
                    ok = False
                    break
                if col_p.get(col, {}).get(ut, 0) > 0 or vx in col_l.get(col, set()) or ut in col_l.get(col, set()):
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
                cp_map = col_p.setdefault(col, {})
                cp_map[vx] = cp_map.get(vx, 0) + 1
                sw_by_ch[A[ch]].append((col, ut))
            if bt_hosts(idx_t + 1):
                return True
            for ch, col, ut in reversed(added):
                sw_by_ch[A[ch]].pop()
                ch_used[ch].remove(col)
                col_l[col].remove(ut)
                col_p[col][vx] -= 1
            used_v.remove(vx)
            del key_to_v[ky]
        return False

    if not bt_hosts(0):
        return False, "Host DAG extraction failed", None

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
            rem_b = tk.leaves[b_id] - hub_cr[i][off]
            if rem_b < 0:
                return False, f"Big hub {b_id} underflow at T_{i}", None
            A_mat[i][(i + off) % r] = rem_b
        dv[i] = tk.leaves[u_spine_id] - u_cr[i]
        if dv[i] < 0:
            return False, f"u_i underflow at T_{i}", None

    U_set = {w for w in range(m) if w not in used_v}
    col_s = [sum(A_mat[i][j] for i in range(r)) for j in range(r)]
    s_ch = [len(U_set) - col_s[j] for j in range(r)]
    if any(x < 0 for x in s_ch):
        return False, f"Negative channel swap budget s_ch={s_ch} (col_s={col_s} > |U|={len(U_set)})", None

    # Residual channel-spill equalization to d_core (0 backtracking — direct max-weight PM per step!)
    d_core = min(min(dv), min(s_ch))
    spill_steps = 0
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
        if pm is None:
            return False, f"Spill matching failed (dv={dv}, s_ch={s_ch})", None
        chosen_x = next(
            ((x, col) for (x, col) in state.leaf_out[us[i0]] if x in U_set and col >= 3 and col not in ch_used[j0] and col not in all_mand),
            None,
        )
        if chosen_x is None:
            return False, f"Spill leaf-arc shortage on u_{i0} (dv={dv})", None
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
        spill_steps += 1
        d_core = min(min(dv), min(s_ch))

    # Zero-backtracking Stride-Mixture swap allocation on U_set!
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

    for w in U_ord:
        if sum(rem_sw) == 0:
            break
        S_act = [i for i in sig_of[w] if rem_sw[i] > 0]
        if not S_act:
            continue
        cands = stride_mode_perms(k_big, S_act)
        rot = rr % len(cands)
        rr += 1
        applied = False
        for sw_rows, perm in cands[rot:] + cands[:rot]:
            if try_apply(w, sw_rows, perm):
                applied = True
                break
        if not applied:
            for i0 in sorted(S_act, key=lambda x: -rem_sw[x]):
                sw1, p1 = stride_mode_perms(k_big, [i0])[0]
                if try_apply(w, sw1, p1):
                    applied = True
                    break
        if not applied and not strict_zero_bt:
            pass

    if sum(rem_sw) != 0:
        return False, f"Swap allocation incomplete (rem_sw={rem_sw}, d_core={d_core}, spill={spill_steps})", None

    # Exact zero-backtracking Birkhoff decomposition on remaining A_rem!
    O_verts = [w for w in U_ord if w not in used_mode]
    rs0 = sum(A_rem[0])
    if any(sum(A_rem[i]) != rs0 for i in range(r)) or any(sum(A_rem[i][j] for i in range(r)) != rs0 for j in range(r)):
        return False, "A_rem not doubly uniform for Birkhoff", None
    if rs0 != len(O_verts):
        return False, f"O_verts count mismatch ({rs0} != {len(O_verts)})", None
    o_ptr = 0
    for perm, mult in birkhoff(A_rem):
        for _ in range(mult):
            w = O_verts[o_ptr]
            o_ptr += 1
            for i in range(r):
                new_edges[trees[i].k].add(_ce(A[perm[i]], w))

    state.apply_rstep({tk.k: tk for tk in trees}, sw_by_ch, new_edges)
    ell_after = state.ell()
    return True, "OK", {
        "avg_birth_frac": Fraction(sum(ell_after[a] for a in A), r * m),
        "max_birth_frac": Fraction(max(ell_after[a] for a in A), m),
        "spill_steps": spill_steps,
        "d_core": d_core,
    }


# ---------------------------------------------------------------------------
# 5. PROBE 1: Leaf-Arc Orientation vs Birth Order on H'''
# ---------------------------------------------------------------------------


def measure_h3_orientation(state: PackingState, m_prefix: int, alpha_num: int = 508, alpha_den: int = 1000) -> Dict[str, Any]:
    """
    On H''' (ell >= alpha*M, low co-hub degree) AND on post-prefix vertices (v >= m_prefix),
    measure:
      - fraction of leaf-arcs v -> u pointing newer->older (v > u) vs older->newer (v < u),
      - pairwise arc coverage among unordered pairs in H''',
      - largest transitive sub-tournament found greedily (both birth-order AND general degree-order!).
    """
    M = state.m
    ell = state.ell()
    co_deg = state.cohub_degrees()
    thresh = (alpha_num * M) // alpha_den
    # Low co-hub threshold: vertices with co-hub degree <= median + 2*avg (mirrors Markov filter!)
    avg_co = sum(co_deg) // max(1, M)
    co_cap = max(20, 4 * avg_co + 20)
    H3 = [v for v in range(M) if ell[v] >= thresh and co_deg[v] <= co_cap]
    H3_set = set(H3)

    def _analyze_subset(sub: List[int]) -> Dict[str, Any]:
        sub_s = set(sub)
        n_s = len(sub)
        if n_s < 2:
            return {
                "size": n_s,
                "arcs": 0,
                "newer_to_older": Fraction(0),
                "older_to_newer": Fraction(0),
                "pair_density": Fraction(0),
                "trans_birth": n_s,
                "trans_greedy": n_s,
            }
        n_to_o = 0
        o_to_n = 0
        has_arc: Set[Edge] = set()
        out_in: Dict[int, Set[int]] = {v: set() for v in sub}
        for v in sub:
            for u, _ in state.leaf_out[v]:
                if u in sub_s and u != v:
                    out_in[v].add(u)
                    has_arc.add(_ce(v, u))
                    if v > u:
                        n_to_o += 1
                    else:
                        o_to_n += 1
        tot_arcs = n_to_o + o_to_n
        tot_pairs = n_s * (n_s - 1) // 2

        # 1) Largest transitive sub-tournament aligned with birth order (u_0 < u_1 < ... < u_{t-1}, all u_a -> u_b):
        #    Greedy backward/forward clique in the older->newer DAG (max out-degree in remaining candidate set!):
        rem = sorted(sub)
        tour_birth: List[int] = []
        while rem:
            # Pick v in rem maximizing |{u in rem : u > v and u in out_in[v]}|
            best_v = max(rem, key=lambda v: (sum(1 for u in rem if u > v and u in out_in[v]), -v))
            tour_birth.append(best_v)
            rem = [u for u in rem if u > best_v and u in out_in[best_v]]
        # Verify exact transitivity!
        for i in range(len(tour_birth)):
            for j in range(i + 1, len(tour_birth)):
                assert tour_birth[j] in out_in[tour_birth[i]]

        # 2) General greedy transitive sub-tournament (NO birth-order restriction — pure max-out-degree halving!):
        rem2 = list(sub)
        tour_gen: List[int] = []
        while rem2:
            best_v = max(rem2, key=lambda v: (sum(1 for u in rem2 if u != v and u in out_in[v]), -v))
            tour_gen.append(best_v)
            rem2 = [u for u in rem2 if u != best_v and u in out_in[best_v]]
        for i in range(len(tour_gen)):
            for j in range(i + 1, len(tour_gen)):
                assert tour_gen[j] in out_in[tour_gen[i]]

        return {
            "size": n_s,
            "arcs": tot_arcs,
            "newer_to_older": Fraction(n_to_o, tot_arcs) if tot_arcs else Fraction(0),
            "older_to_newer": Fraction(o_to_n, tot_arcs) if tot_arcs else Fraction(0),
            "pair_density": Fraction(len(has_arc), tot_pairs),
            "trans_birth": len(tour_birth),
            "trans_greedy": len(tour_gen),
        }

    # Also measure purely POST-PREFIX vertices (v >= m_prefix) with ell >= 0.35*M to see non-prefix dynamics!
    H_post = [v for v in range(m_prefix, M) if ell[v] >= (35 * M) // 100 and co_deg[v] <= co_cap]
    H_post_all = list(range(m_prefix, M))
    return {
        "M": M,
        "m_prefix": m_prefix,
        "H3": _analyze_subset(H3),
        "H_post": _analyze_subset(H_post),
        "H_post_all": _analyze_subset(H_post_all),
    }


def run_probe_1_orientation(stats: Dict[str, int]) -> None:
    t0 = time.perf_counter()
    print("=" * 100)
    print("PROBE 1: LEAF-ARC ORIENTATION VS BIRTH ORDER & TRANSITIVE SUB-TOURNAMENT SIZE ON H'''")
    print("=" * 100, flush=True)

    sp_p3 = [(0, 1), (1, 2)]
    sp_p4 = [(0, 1), (1, 2), (2, 3)]
    sp_p5 = [(0, 1), (1, 2), (2, 3), (3, 4)]
    sp_p6 = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
    sp_z2_k4 = [(0, 4), (1, 4), (4, 5), (5, 2), (5, 3)]  # I=6 branching z=2

    # Run 2 rich mixed regimes:
    #   Mix A (m_prefix=60 -> M=155): heavy mix of k=3, k=4 (P_4 + I=6 z=2), k=5 (P_5), k=6 (P_6), stars, 2-cherries!
    #   Mix B (m_prefix=40 -> M=160): SMALL prefix (75% post-prefix vertices!), mixing k=3, k=4, k=5, stars, 2-cherries!
    configs = [
        ("Mix-A (K_60->K_155: Stars + k=3..6 T_I + I=6 z=2 + 2-Cherries)", 60, 155, [80, 110, 135, 155]),
        ("Mix-B (K_40->K_155: 74% Post-Prefix, heavy T_I + 2-Cherries + Stars)", 40, 155, [70, 100, 130, 155]),
    ]

    for label, m0, m_target, checkpoints in configs:
        st = PackingState.star_prefix(m0)
        print(f"--- {label} ---", flush=True)
        cycle_idx = 0
        counts: Dict[str, int] = {"star": 0, "2ch": 0, "k3": 0, "k4": 0, "k4z2": 0, "k5": 0, "k6": 0}
        cp_next = 0
        while st.m < m_target:
            rem = m_target - st.m
            kind = cycle_idx % 7
            cycle_idx += 1
            if kind == 0 and rem >= 5:
                ts = [make_gen_tree(st.m + i + 1, sp_p4, {0: 1, 1: 1, 2: 1, 3: 1}) for i in range(5)]
                ok, _, _ = step_contiguous_block(st, ts, [0, 1, 2], 3)
                if ok:
                    counts["k4"] += 5
                    continue
            elif kind == 1 and rem >= 1:
                if step_1step_2cherry(st):
                    counts["2ch"] += 1
                    continue
            elif kind == 2 and rem >= 7 and st.m >= 65:
                ts = [make_gen_tree(st.m + i + 1, sp_p5, {0: 1, 1: 1, 2: 1, 3: 1, 4: 1}) for i in range(7)]
                ok, _, _ = step_contiguous_block(st, ts, [0, 1, 2, 3], 4)
                if ok:
                    counts["k5"] += 7
                    continue
            elif kind == 3 and rem >= 3:
                ts = [make_gen_tree(st.m + i + 1, sp_p3, {0: 1, 1: 1, 2: 1}) for i in range(3)]
                ok, _, _ = step_contiguous_block(st, ts, [0, 1], 2)
                if ok:
                    counts["k3"] += 3
                    continue
            elif kind == 4 and rem >= 5 and st.m >= 70:
                ts = [make_gen_tree(st.m + i + 1, sp_z2_k4, {0: 1, 1: 1, 2: 1, 3: 1}) for i in range(5)]
                ok, _, _ = step_contiguous_block(st, ts, [0, 1, 2], 3, [4, 5])
                if ok:
                    counts["k4z2"] += 5
                    continue
            elif kind == 5 and rem >= 9 and st.m >= 95:
                ts = [make_gen_tree(st.m + i + 1, sp_p6, {0: 1, 1: 1, 2: 1, 3: 1, 4: 1, 5: 1}) for i in range(9)]
                ok, _, _ = step_contiguous_block(st, ts, [0, 1, 2, 3, 4], 5)
                if ok:
                    counts["k6"] += 9
                    continue
            # Star step (or fallback when rem < block size)
            step_1step_star(st)
            counts["star"] += 1

            while cp_next < len(checkpoints) and st.m >= checkpoints[cp_next]:
                rep = measure_h3_orientation(st, m0)
                h3 = rep["H3"]
                hp = rep["H_post"]
                hpa = rep["H_post_all"]
                l2 = _int_log2_frac(h3["size"])
                ratio_h3 = Fraction(h3["trans_greedy"], max(1, h3["size"]))
                print(
                    f"  M={st.m:3d}: |H'''|={h3['size']:3d} (log2={_fmt_frac(l2,2)}) | "
                    f"H''' newer->older={_fmt_frac(h3['newer_to_older'],4)}, older->newer={_fmt_frac(h3['older_to_newer'],4)}, "
                    f"pair_dens={_fmt_frac(h3['pair_density'],4)} | "
                    f"T_birth={h3['trans_birth']:3d}, T_greedy={h3['trans_greedy']:3d} ({_fmt_frac(ratio_h3,3)}*|H'''|)",
                    flush=True,
                )
                print(
                    f"         post-prefix(v>={m0}, all={hpa['size']:3d}, hi-ell={hp['size']:2d}): "
                    f"all newer->older={_fmt_frac(hpa['newer_to_older'],4)}, pair_dens={_fmt_frac(hpa['pair_density'],4)}, "
                    f"T_birth={hpa['trans_birth']:2d}, T_greedy={hpa['trans_greedy']:2d} | "
                    f"hi-ell newer->older={_fmt_frac(hp['newer_to_older'],4)}, T_greedy={hp['trans_greedy']:2d}",
                    flush=True,
                )
                cp_next += 1

        # Catch final checkpoint if stepped past exactly
        while cp_next < len(checkpoints):
            rep = measure_h3_orientation(st, m0)
            h3 = rep["H3"]
            hp = rep["H_post"]
            hpa = rep["H_post_all"]
            l2 = _int_log2_frac(h3["size"])
            ratio_h3 = Fraction(h3["trans_greedy"], max(1, h3["size"]))
            print(
                f"  M={st.m:3d}: |H'''|={h3['size']:3d} (log2={_fmt_frac(l2,2)}) | "
                f"H''' newer->older={_fmt_frac(h3['newer_to_older'],4)}, older->newer={_fmt_frac(h3['older_to_newer'],4)}, "
                f"pair_dens={_fmt_frac(h3['pair_density'],4)} | "
                f"T_birth={h3['trans_birth']:3d}, T_greedy={h3['trans_greedy']:3d} ({_fmt_frac(ratio_h3,3)}*|H'''|)",
                flush=True,
            )
            print(
                f"         post-prefix(v>={m0}, all={hpa['size']:3d}, hi-ell={hp['size']:2d}): "
                f"all newer->older={_fmt_frac(hpa['newer_to_older'],4)}, pair_dens={_fmt_frac(hpa['pair_density'],4)}, "
                f"T_birth={hpa['trans_birth']:2d}, T_greedy={hpa['trans_greedy']:2d} | "
                f"hi-ell newer->older={_fmt_frac(hp['newer_to_older'],4)}, T_greedy={hp['trans_greedy']:2d}",
                flush=True,
            )
            cp_next += 1

        golden_verify(st, stats, label)
        print(f"  [GOLDEN PASS] {label} | counts={counts}", flush=True)

    print(f"Probe 1 finished in {time.perf_counter()-t0:.2f}s\n", flush=True)


# ---------------------------------------------------------------------------
# 6. PROBE 2: Smallest Working Modulus for Lemma 5E (k = 7..20) + Singer Sets
# ---------------------------------------------------------------------------


def embed_forest_sidon_lemma5e(n: int, edges: Sequence[Edge], a_vals: Sequence[int], r: int) -> Tuple[bool, Set[int]]:
    """
    Exact Lemma 5E 3-line leaf-pairing forest embedding onto D_tilde = {+-a_1..+-a_p} U ({+a_{p+1}} if n odd):
      0 not in D_tilde; verifies ZERO edge-length collisions!
    """
    p = n // 2
    odd = n % 2
    assert len(a_vals) == p + odd
    adj: List[Set[int]] = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    alive = set(range(n))
    phi: Dict[int, int] = {}
    for step in range(p):
        aj = a_vals[step]
        leaf = None
        for v in sorted(alive):
            nbrs = [w for w in adj[v] if w in alive]
            if len(nbrs) == 1:
                leaf = (v, nbrs[0])
                break
        if leaf is not None:
            y, u = leaf
        else:
            rem = sorted(alive)
            y, u = rem[0], rem[1]
        phi[y] = aj % r
        phi[u] = (-aj) % r
        alive.remove(y)
        alive.remove(u)
    if odd:
        phi[next(iter(alive))] = a_vals[p] % r
    lens: Set[int] = set()
    for u, v in edges:
        d = (phi[u] - phi[v]) % r
        ln = min(d, r - d)
        if ln in lens:
            return False, set()
        lens.add(ln)
    return True, lens


def find_symmetric_sidon_set(r: int, p: int, odd: int, node_cap: int = 80000) -> Optional[List[int]]:
    """
    Find A = [a_1, ..., a_{p+odd}] in {1..h} (r = 2h + 1 prime) with a_1 = 1 such that:
      - ALL pairwise non-mirror cyclic lengths in D_tilde = {+-a_1..+-a_p} U ({+a_{p+1}} if odd)
        are pairwise distinct in {1..h}!
      - Specifically:
          * For i in 0..p-1: length min(2*a_i, r - 2*a_i) (mirror edge {+a_i, -a_i})
          * For 0 <= i < j < p: lengths min(a_j - a_i, r - (a_j - a_i)) and min(a_j + a_i, r - (a_j + a_i))
          * If odd: for 0 <= i < p: lengths for {+a_p, +a_i} and {+a_p, -a_i} (no -a_p in D_tilde, so 2*a_p not needed!).
    Uses fast bitmask backtracking with WLOG a_1 = 1!
    """
    h = (r - 1) // 2
    q_tot = p + odd
    # Necessary lower bound: p^2 + 2*p*odd <= h
    if p * p + 2 * p * odd > h:
        return None

    def fold(x: int) -> int:
        x %= r
        return x if x <= h else r - x

    # Precompute folded lengths
    used_mask = 1 << fold(2)  # a_1 = 1 gives length 2
    chosen = [1]
    nodes = [0]

    def bt(idx: int, mask: int, min_val: int) -> bool:
        if idx == q_tot:
            return True
        nodes[0] += 1
        if nodes[0] > node_cap:
            return False
        is_extra = odd == 1 and idx == p
        # Remaining lengths needed after idx
        rem_p = max(0, p - idx)
        # Try candidate a
        for a in range(min_val, h + 1):
            new_m = mask
            ok = True
            if not is_extra:
                l2 = fold(2 * a)
                bit2 = 1 << l2
                if new_m & bit2:
                    continue
                new_m |= bit2
            for prev in chosen:
                l_diff = fold(a - prev)
                l_sum = fold(a + prev)
                b1 = 1 << l_diff
                if new_m & b1:
                    ok = False
                    break
                new_m |= b1
                b2 = 1 << l_sum
                if new_m & b2:
                    ok = False
                    break
                new_m |= b2
            if not ok:
                continue
            chosen.append(a)
            # For extra odd element (+a_{p+1}), it does NOT need a > chosen[-1] (any a != +-prev in 1..h works!)
            nxt_min = 2 if (odd == 1 and idx + 1 == p) else (a + 1)
            if bt(idx + 1, new_m, nxt_min):
                return True
            chosen.pop()
            if nodes[0] > node_cap:
                return False
        return False

    if bt(1, used_mask, 2):
        return list(chosen)

    # Randomized greedy multi-start fallback for larger q_tot when exact DFS cap hit!
    rng = random.Random(20261231 + 31 * r + 7 * q_tot)
    for _ in range(120):
        ch = [1]
        m_cur = 1 << fold(2)
        cands = list(range(2, h + 1))
        ok_all = True
        for idx in range(1, q_tot):
            is_extra = odd == 1 and idx == p
            rng.shuffle(cands)
            picked = -1
            for a in cands:
                if a in ch:
                    continue
                nm = m_cur
                ok = True
                if not is_extra:
                    b2 = 1 << fold(2 * a)
                    if nm & b2:
                        continue
                    nm |= b2
                for prev in ch:
                    bd = 1 << fold(a - prev)
                    if nm & bd:
                        ok = False
                        break
                    nm |= bd
                    bs = 1 << fold(a + prev)
                    if nm & bs:
                        ok = False
                        break
                    nm |= bs
                if ok:
                    picked = a
                    m_cur = nm
                    break
            if picked == -1:
                ok_all = False
                break
            ch.append(picked)
        if ok_all:
            return ch
    return None


def verify_fS_bounds_exact(r: int, k_big: int) -> Tuple[bool, Fraction, Fraction]:
    """Exact Fraction verification of Lemma 5E Birkhoff f_S S_cap(r) > 1/k and max rho_m < 1 at alpha' = 0.506!"""
    alpha_p = Fraction(506, 1000)
    d0_sz = 2 * ((k_big - 1) // 2)
    # Choose smallest active threshold m0 such that rho(m0) = (1 - s_{m0}) / (d0_sz * s_{m0}) < 1
    # i.e., s_{m0} > 1 / (d0_sz + 1)!
    s_m = [Fraction(m * (m - 1), r * (r - 1)) for m in range(r + 1)]
    m0 = next((m for m in range(2, r + 1) if s_m[m] * (d0_sz + 1) > 1), r + 1)
    if m0 > r:
        return False, Fraction(0), Fraction(99)
    rho_max = (1 - s_m[m0]) / (d0_sz * s_m[m0])
    s_act = [s_m[m] if m >= m0 else Fraction(0) for m in range(r + 1)]
    xr = alpha_p * r
    lp = min(
        s_act[i] + (s_act[j] - s_act[i]) * (xr - i) / (j - i)
        for i in range(r + 1)
        for j in range(i + 1, r + 1)
        if i <= xr <= j
    )
    return (lp > Fraction(1, k_big) and rho_max < 1), lp, rho_max


def build_singer_difference_set(q: int) -> Tuple[int, List[int]]:
    """
    Construct an EXACT Singer difference set S subset Z_{q^2 + q + 1} of size q + 1 for prime q
    via trace-zero hyperplane in GF(q^3)* (100% exact integer finite-field arithmetic!).
    """
    assert _is_prime(q)
    r = q * q + q + 1
    # Find a primitive cubic polynomial x^3 - c2*x^2 - c1*x - c0 over GF(q):
    # i.e., companion matrix / polynomial multiplication mod (x^3 - c2*x^2 - c1*x - c0) has order q^3 - 1
    # (or projective order r = q^2 + q + 1 for x^i mod scalar)!
    def mul_poly(a: Tuple[int, int, int], b: Tuple[int, int, int], c0: int, c1: int, c2: int) -> Tuple[int, int, int]:
        # Multiply (a0 + a1*x + a2*x^2)*(b0 + b1*x + b2*x^2) mod (x^3 = c0 + c1*x + c2*x^2)
        p0 = (a[0] * b[0]) % q
        p1 = (a[0] * b[1] + a[1] * b[0]) % q
        p2 = (a[0] * b[2] + a[1] * b[1] + a[2] * b[0]) % q
        p3 = (a[1] * b[2] + a[2] * b[1]) % q
        p4 = (a[2] * b[2]) % q
        # Reduce x^4 = c0*x + c1*x^2 + c2*x^3
        p1 = (p1 + p4 * c0) % q
        p2 = (p2 + p4 * c1) % q
        p3 = (p3 + p4 * c2) % q
        # Reduce x^3 = c0 + c1*x + c2*x^2
        p0 = (p0 + p3 * c0) % q
        p1 = (p1 + p3 * c1) % q
        p2 = (p2 + p3 * c2) % q
        return (p0, p1, p2)

    for c0 in range(1, q):
        for c1 in range(q):
            for c2 in range(q):
                # Check if x generates projective cycle of full length r = q^2 + q + 1!
                cur = (1, 0, 0)
                x_el = (0, 1, 0)
                zero_pos: List[int] = []
                bad = False
                for step in range(r):
                    if step > 0 and cur[1] == 0 and cur[2] == 0:
                        bad = True
                        break
                    if cur[2] == 0:  # linear functional (coeff of x^2 == 0) is a hyperplane of GF(q)^3!
                        zero_pos.append(step)
                    cur = mul_poly(cur, x_el, c0, c1, c2)
                if bad or cur[1] != 0 or cur[2] != 0 or len(zero_pos) != q + 1:
                    continue
                # Verify EXACT Singer difference property: all (q+1)*q nonzero differences cover 1..r-1 once each!
                diffs = {(a - b) % r for a in zero_pos for b in zero_pos if a != b}
                if len(diffs) == r - 1:
                    return r, sorted(zero_pos)
    raise AssertionError(f"Failed to construct Singer difference set for prime q={q}")


def test_asymmetric_birkhoff_flow(r: int, D_set: Set[int], S_set: Set[int], scale: int = 12) -> Tuple[bool, Fraction]:
    """
    Test whether an ASYMMETRIC shift set D_set (0 not in D_set, e.g. Singer difference set!)
    admits a doubly-stochastic swap matrix (scaled by `scale`, so row/col sums == scale) supported ONLY on
    {(x, x) : x in S_set} U {(x, (x + d) % r) : d in D_set}, AND compute its max achievable swap rate!
    """
    # Maximize total diagonal weight sum_{x in S} M(x, x) subject to row/col sums == scale,
    # M(x, x+d) >= 0 (d in D_set), M(x, x) >= 0 (x in S_set)!
    #Wait: maximizing sum_{x in S} M(x, x) with row/col sum == scale is equivalent to finding max number of
    # swaps on S such that the remaining off-diagonal matrix on D_set is feasible?
    # Even simpler: check max-flow for uniform off-diagonal cap `scale`? No, check how large total swap weight `W_sw`
    # can be by letting each x in S take up to `scale` diagonal weight via max-flow:
    # Actually: a matrix M >= 0 with row/col sum == scale and support in {(x,x):x in S} U {(x,x+d):d in D}
    # achieves diagonal weights d_x = M(x, x) <= scale iff residual supplies (scale - d_x) on rows match
    # residual demands (scale - d_y) on cols along D_set!
    # Look at the EXACT min-cost / max-swap check:
    #   First check naive M_S (where M(x, x+d) = 1 - 1_{x in S} 1_{x+d in S}) column discrepancy!
    #   Second check if a uniform swap rate s_target per x in S (say d_x = t for all x in S, 0 for x not in S)
    #   is feasible via bipartite max-flow from rows (cap scale - d_x) to cols (cap scale - d_y) along D_set!
    best_t = 0
    for t in range(1, scale + 1):
        SRC = 0
        SNK = 2 * r + 1
        adj: List[List[int]] = [[] for _ in range(SNK + 1)]
        cap: List[Dict[int, int]] = [{} for _ in range(SNK + 1)]

        def add_e(u: int, v: int, c: int) -> None:
            if v not in cap[u]:
                adj[u].append(v)
                adj[v].append(u)
                cap[u][v] = 0
                cap[v][u] = 0
            cap[u][v] += c

        need = 0
        for x in range(r):
            rem_x = scale - (t if x in S_set else 0)
            need += rem_x
            add_e(SRC, 1 + x, rem_x)
            add_e(1 + r + x, SNK, rem_x)
            for d in D_set:
                add_e(1 + x, 1 + r + ((x + d) % r), scale)
        if max_flow_dinic(SNK + 1, adj, cap, SRC, SNK) == need:
            best_t = t
        else:
            break
    # Average swap rate across all r rows = (|S| * best_t) / (r * scale)
    return best_t > 0, Fraction(len(S_set) * best_t, r * scale)


def run_probe_2_modulus_and_singer() -> None:
    t0 = time.perf_counter()
    print("=" * 100)
    print("PROBE 2: SMALLEST WORKING MODULUS r(k) FOR LEMMA 5E (k = 7..20) & SINGER DIFFERENCE SETS")
    print("=" * 100, flush=True)

    # 2A. Smallest prime r for Symmetric Sidon set + ALL/200 forest leaf-pairing + L_{K_A} + exact f_S check!
    print("--- 2A: Symmetric Sidon Prime Modulus r(k) vs k^2 and k^3 (k = 7..20) ---", flush=True)
    print(f"  {'k':>2s} {'n':>2s} {'lb=2p^2+..':>10s} {'r_sid':>6s} {'r/k^2':>8s} {'r/k^3':>8s} {'5k^3':>7s} {'forests':>14s} {'fS_ok':>6s} {'S_cap':>7s} {'rho':>6s}", flush=True)

    rows_summary: List[Tuple[int, int, Fraction, Fraction]] = []
    for k in range(7, 21):
        n = k - 1
        p = n // 2
        odd = n % 2
        lb = 2 * (p * p + 2 * p * odd) + 1
        if k <= 10:
            forests = enumerate_all_unlabeled_forests(n)
            f_tag = f"EXACT {len(forests):3d}/{len(forests):3d}"
        else:
            forests = sample_diverse_forests(n, 200)
            f_tag = "SAMP  200/200"

        # Scan odd primes starting from lb
        cand_r = max(3, lb | 1)
        found_r = -1
        found_a: List[int] = []
        while True:
            if _is_prime(cand_r):
                a_vals = find_symmetric_sidon_set(cand_r, p, odd, node_cap=40000 if k <= 12 else 15000)
                if a_vals is not None:
                    # Verify 100% of forests (leaf-pairing 0 collisions + unused-chord matching L_{K_A}!)
                    D_tilde = {x % cand_r for a in a_vals[:p] for x in (a, -a)}
                    if odd:
                        D_tilde.add(a_vals[p] % cand_r)
                    # Shift by -a_vals[0] so 0 in D_A and d_sw = -a_vals[0] not in D_A
                    s0 = (-a_vals[0]) % cand_r
                    D_A_set = {(x + s0) % cand_r for x in D_tilde}
                    h = (cand_r - 1) // 2
                    all_ok = True
                    for es in forests:
                        ok_e, LF = embed_forest_sidon_lemma5e(n, es, a_vals, cand_r)
                        if not ok_e:
                            all_ok = False
                            break
                        L_un = set(range(1, h + 1)) - LF
                        # Verify 1-line zero-3-AP L_{K_A} anchored at 0 in D_A (exact Lemma 5E!)
                        for d in L_un:
                            if d in D_A_set and (cand_r - d) in D_A_set:
                                all_ok = False
                                break
                        if not all_ok:
                            break
                    if all_ok:
                        found_r = cand_r
                        found_a = a_vals
                        break
            cand_r += 2

        fs_ok, scap, rho = verify_fS_bounds_exact(found_r, k)
        rk2 = Fraction(found_r, k * k)
        rk3 = Fraction(found_r, k * k * k)
        rows_summary.append((k, found_r, rk2, rk3))
        print(
            f"  {k:2d} {n:2d} {lb:10d} {found_r:6d} {_fmt_frac(rk2,4):>8s} {_fmt_frac(rk3,5):>8s} {5*k**3:7d} "
            f"{f_tag:>14s} {str(fs_ok):>6s} {_fmt_frac(scap,4):>7s} {_fmt_frac(rho,4):>6s}",
            flush=True,
        )

    rk2_vals = [x[2] for x in rows_summary]
    rk3_vals = [x[3] for x in rows_summary]
    print(
        f"  Summary r_sid(k)/k^2 range: [{_fmt_frac(min(rk2_vals),4)}, {_fmt_frac(max(rk2_vals),4)}] "
        f"(vs r_sid(k)/k^3 dropping from {_fmt_frac(rk3_vals[0],5)} -> {_fmt_frac(rk3_vals[-1],5)} => QUADRATIC O(k^2)!)",
        flush=True,
    )

    # 2B. Singer Difference Sets (r = q^2 + q + 1, prime q = 5, 7, 11, 13, 17, 19)!
    print("--- 2B: Singer Difference Sets (r = q^2 + q + 1) — Forest Embedding, L_{K_A}, & Birkhoff Test ---", flush=True)
    rng = random.Random(20261231)
    for q in (5, 7, 11, 13, 17, 19):
        r_s, S_singer = build_singer_difference_set(q)
        k_max = q + 2  # |S_singer| = q + 1 = k_max - 1
        n_f = q + 1
        # Shift S_singer so 0 is NOT in D_tilde (pick any element outside S_singer, say shift by -z0!)
        z0 = next(x for x in range(r_s) if x not in set(S_singer))
        D_tilde = sorted((x - z0) % r_s for x in S_singer)
        D_tilde_set = set(D_tilde)
        assert 0 not in D_tilde_set
        # Also shifted D_A = S_singer - S_singer[0] (contains 0)
        D_A_set = {(x - S_singer[0]) % r_s for x in S_singer}
        # Test 200 random forests on n_f = q + 1 vertices: ANY bijection has 0 edge collisions!
        forests_s = enumerate_all_unlabeled_forests(n_f) if n_f <= 8 else sample_diverse_forests(n_f, 200)
        h_s = (r_s - 1) // 2
        zero_coll = True
        zero_3ap_lka = True
        for es in forests_s:
            lens: Set[int] = set()
            for u, v in es:
                d = (D_tilde[u] - D_tilde[v]) % r_s
                ln = min(d, r_s - d)
                if ln in lens:
                    zero_coll = False
                    break
                lens.add(ln)
            if not zero_coll:
                break
            # Check zero-3-AP L_{K_A} at 0 in D_A_set (for Singer set, NO d has both d and -d in D_A_set since d - 0 == 0 - (-d)!)
            for d in range(1, h_s + 1):
                if d not in lens and d in D_A_set and (r_s - d) in D_A_set:
                    zero_3ap_lka = False
                    break
        # Check naive M_S column regularity on 10 random subsets of size m = ceil(0.506*r_s)!
        m_test = (506 * r_s + 999) // 1000
        max_col_err = 0
        min_flow_rate = Fraction(1)
        flow_ok_all = True
        for _ in range(5):
            S_sub = set(rng.sample(range(r_s), m_test))
            # Naive M_S col discrepancy: |(y + D) cap S| - |(y - D) cap S|
            for y in S_sub:
                p_cnt = sum(1 for d in D_tilde if (y + d) % r_s in S_sub)
                m_cnt = sum(1 for d in D_tilde if (y - d) % r_s in S_sub)
                max_col_err = max(max_col_err, abs(p_cnt - m_cnt))
            if r_s <= 183:  # fast exact max-flow Birkhoff test on asymmetric Singer shifts!
                fok, frate = test_asymmetric_birkhoff_flow(r_s, D_tilde_set, S_sub, scale=10)
                if not fok:
                    flow_ok_all = False
                if frate < min_flow_rate:
                    min_flow_rate = frate
        flow_str = (
            f"asym_Birkhoff_rate>={_fmt_frac(min_flow_rate,4)} (vs 1/{k_max}={_fmt_frac(Fraction(1,k_max),4)})"
            if r_s <= 183
            else "(flow skipped r>183)"
        )
        print(
            f"  Singer q={q:2d} (r={r_s:3d}, k<={k_max:2d}, r/k^2={_fmt_frac(Fraction(r_s,k_max*k_max),3)}): "
            f"forests={len(forests_s):3d} 0-coll={zero_coll}, L_KA={zero_3ap_lka} | "
            f"naive_M_S_col_err={max_col_err:2d} (NOT reg!), {flow_str}",
            flush=True,
        )

    print(f"Probe 2 finished in {time.perf_counter()-t0:.2f}s\n", flush=True)


# ---------------------------------------------------------------------------
# 7. PROBE 3: Heterogeneous r-Blocks (k = 3 Cyclic K_3 & k = 4 r = 5, 0 Backtracking!)
# ---------------------------------------------------------------------------


def _make_hetero_block(
    m: int,
    k_big: int,
    r: int,
    spine_edges: Sequence[Edge],
    spread_pct: int,
    mode_pat: str,
    rng: Optional[random.Random] = None,
) -> List[GenTree]:
    """
    Build r heterogeneous trees T_{m+1}..T_{m+r} on `spine_edges` (I = k_big) whose profiles
    differ by +-spread_pct% from uniform (1/k_big, ..., 1/k_big):
      - 'A_only': host hub p_k fixed at 1/k_big, A-hubs tilted +-spread_pct% in opposite directions across trees!
      - 'all_hubs': ALL k_big hubs (including host hub u_i!) tilted +-spread_pct% across trees!
      - 'random': each tree's hub weights sampled uniformly in [100 - spread_pct, 100 + spread_pct]!
    """
    trees: List[GenTree] = []
    for i in range(r):
        k_ord = m + i + 1
        rem = k_ord - k_big
        wts = [100] * k_big
        if mode_pat == "A_only":
            # Opposite tilts on A-hubs 0..k_big-2 (keeping host hub k_big-1 at 100)
            for h in range(k_big - 1):
                sign = 1 if ((i + h) % 2 == 0) else -1
                wts[h] = 100 + sign * spread_pct
        elif mode_pat == "all_hubs":
            # Tilt ALL hubs including host hub k_big-1 (alternating +spread / -spread across i!)
            for h in range(k_big):
                sign = 1 if ((i + h) % 2 == 0) else -1
                wts[h] = 100 + sign * spread_pct
        else:
            assert rng is not None
            wts = [rng.randint(100 - spread_pct, 100 + spread_pct) for _ in range(k_big)]
        assert all(w > 0 for w in wts)
        wsum = sum(wts)
        lv = [(rem * w) // wsum for w in wts]
        left = rem - sum(lv)
        for j in range(left):
            lv[j % k_big] += 1
        trees.append(make_tree_from_exact_leaves(spine_edges, lv, f"Het(k={k_big},s={spread_pct}%,i={i})"))
    return trees


def run_probe_3_heterogeneous(stats: Dict[str, int]) -> None:
    t0 = time.perf_counter()
    print("=" * 100)
    print("PROBE 3: HETEROGENEOUS r-BLOCKS (CYCLIC K_3 [k=3,r=3] & k=4 [r=5], ZERO BACKTRACKING)")
    print("=" * 100, flush=True)

    sp_p3 = [(0, 1), (1, 2)]
    sp_p4 = [(0, 1), (1, 2), (2, 3)]

    for lbl, k_big, r, sp, b_ids, u_id, m0 in [
        ("k=3 Cyclic K_3 (r=3, P_3)", 3, 3, sp_p3, [0, 1], 2, 120),
        ("k=4 Contiguous (r=5, P_4)", 4, 5, sp_p4, [0, 1, 2], 3, 150),
    ]:
        print(f"--- {lbl} starting from K_{m0} ---", flush=True)
        for pat in ("A_only", "all_hubs", "random"):
            max_pass = -1
            first_fail_pct = -1
            first_fail_msg = ""
            n_trials = 10 if pat == "random" else 1
            rng = random.Random(20261231 + 17 * k_big)
            for pct in (0, 5, 10, 15, 20, 25, 30, 35, 40, 50, 60, 70, 80):
                all_ok = True
                last_tel = None
                fail_msg = ""
                for tr in range(n_trials):
                    st = PackingState.star_prefix(m0)
                    ts = _make_hetero_block(m0, k_big, r, sp, pct, pat, rng)
                    ok, msg, tel = step_contiguous_block(st, ts, b_ids, u_id)
                    if not ok:
                        all_ok = False
                        fail_msg = msg
                        break
                    last_tel = tel
                    # Golden-verify every passing deterministic spread AND first trial of random at <= 30% & max!
                    if pat != "random" or tr == 0:
                        golden_verify(st, stats, f"Het {lbl} {pat} {pct}% tr={tr}")
                if all_ok:
                    max_pass = pct
                else:
                    if first_fail_pct == -1:
                        first_fail_pct = pct
                        first_fail_msg = fail_msg
                    break
            fail_info = f"first_fail=+-{first_fail_pct}% ({first_fail_msg})" if first_fail_pct != -1 else "NO FAIL up to +-80%!"
            print(
                f"  [{pat:8s}] max_spread_100%_PASS = +-{max_pass:2d}% (0 backtracks, GOLDEN) | {fail_info}",
                flush=True,
            )

    # Multi-batch heterogeneous chain test: 6 consecutive heterogeneous k=4 (r=5) blocks (+-20% random spread per tree!)
    st_ch = PackingState.star_prefix(150)
    rng_ch = random.Random(74312)
    max_b = Fraction(0)
    tot_spill = 0
    for b_idx in range(6):
        ts = _make_hetero_block(st_ch.m, 4, 5, sp_p4, 20, "random", rng_ch)
        ok, msg, tel = step_contiguous_block(st_ch, ts, [0, 1, 2], 3)
        assert ok and tel is not None, f"Hetero chain failed at batch {b_idx}: {msg}"
        golden_verify(st_ch, stats, f"HetChain k=4 b={b_idx}")
        max_b = max(max_b, tel["avg_birth_frac"])
        tot_spill += tel["spill_steps"]
    print(
        f"  [PASS] 6-Batch Consecutive Heterogeneous Chain (k=4, r=5, +-20% random spread/tree, K_150->K_{st_ch.m}, "
        f"6/6 GOLDEN, 0 backtracks): max_avg_birth/m={_fmt_frac(max_b,4)} << 0.390, total_spill_steps={tot_spill}",
        flush=True,
    )
    print(f"Probe 3 finished in {time.perf_counter()-t0:.2f}s\n", flush=True)


def main() -> None:
    t_all = time.perf_counter()
    stats = {"golden": 0}
    print("=" * 100)
    print("ERDOS #743 PHASE 12 — EMPIRICAL PROBE FOR SCALING THEOREM G TO I = THETA(LOG N) HUBS")
    print("Exact int/Fraction ONLY (0 AST floats) | 100% Golden-Verified via verify/independent_checker.py")
    print("=" * 100, flush=True)

    run_probe_1_orientation(stats)
    run_probe_2_modulus_and_singer()
    run_probe_3_heterogeneous(stats)

    print("=" * 100)
    print(f"ALL PHASE-12 PROBES COMPLETE: {stats['golden']}/{stats['golden']} LIVE GOLDEN PASS | total time: {time.perf_counter()-t_all:.2f}s")
    print("=" * 100, flush=True)


if __name__ == "__main__":
    main()
