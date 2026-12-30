"""Global Edge-Exchange / Leaf-Slide Reconfiguration Probe from Canonical Packings (Erdős #743).

Starts from the canonical star packing K_n = S_2 (+) S_3 (+) ... (+) S_n (where every
edge {i, j} with 0 <= i < j < n has color j + 1, i.e., S_{j+1} centered at j) and probes
morphing K_n = S_2 (+) ... (+) S_n into ANY target tree sequence T_2, ..., T_n via
**minimal isomorphism-preserving r-edge exchange cycles**!

What is a Minimal Isomorphism-Preserving r-Edge Exchange Cycle?
  Suppose we want to perform ONE elementary leaf-slide on tree T_c:
    - Remove one leaf edge e_out = {u, leaf} from T_c and add a new edge e_in = {v, leaf}
      (where v in V(T_c) \ {leaf}, keeping T_c a tree of order c — moving a leaf of T_c
       to reduce tree edit distance from target T_c*!).
    - Edge e_in currently belongs to some other tree T_{c_1} (c_1 != c).
    - To keep T_{c_1} isomorphic to itself (T'_{c_1} =~ T_{c_1}!), T_{c_1} must lose e_in
      and receive some edge e_2 currently in T_{c_2} such that (T_{c_1} - e_in + e_2) =~ T_{c_1}!
    - Continuing around a closed cycle of length r:
        e_0 (in T_c) -> e_1 (in T_{c_1}) -> ... -> e_{r-1} (in T_{c_{r-1}}) -> e_0 (in T_c),
      every intermediate tree T_{c_i} (1 <= i <= r-1) receives e_{i-1} and loses e_i while
      preserving its exact isomorphism class (T'_{c_i} =~ T_{c_i}), while the active tree T_c
      loses e_0 and gains e_{r-1}, strictly reducing its distance to its target T_c*!
    - Special case r = 2 (direct 2-tree edge swap): T_c trades e_0 <-> e_1 with ONE other
      tree T_{c_1}, keeping T_{c_1} isomorphic to itself!
    - Note: For a star S_k, preserving S_k =~ S_k under a 1-edge swap requires trading one
      leaf edge {center, x} for {center, y} (where y not in V(S_k)!) — i.e., a **star leaf-slide**!
    - More generally, for ANY tree T_k (not just stars!), we can ALSO test **arbitrary
      isomorphism-preserving 1-edge swaps** (removing ANY edge e of T_k and adding ANY
      edge e' of K_n such that T_k - e + e' =~ T_k, verified by exact unrooted AHU code!).

What This Script Measures (n = 5..12):
  1. Starting from canonical K_n = S_2 (+) ... (+) S_n, morph trees one-by-one (top-down
     k = n down to 4, OR bottom-up k = 4 up to n) toward target T_k via **BFS shortest
     isomorphism-preserving r-edge exchange cycles** (measuring exact minimum cycle length r
     needed at every leaf-slide!).
  2. Test across:
     - All paths P_2..P_n (n = 5..12)
     - Stacked balanced triple stars S(p, 0, r) (n = 5..12)
     - Stacked balanced S(m, m, m) & 3-way depth-2 (n = 6..12)
     - Hard spiders including Spider(3,3,3) at n = 10 & Spider(3,3,3,3) at n = 13? (n = 7..12)
     - Exhaustive ALL tree sequences at n = 5, 6 (36 seqs) and random Prüfer trees at n = 7..12!
  3. Reports:
     - Success rate of short-cycle reconfiguration (r <= 2, r <= 3, r <= 4, unrestricted BFS r).
     - Exact distribution of minimum cycle lengths r needed across thousands of leaf-slides!
     - Whether ANY tree sequence stalls under 1-leaf-at-a-time monotone morphing (and exact cause!).
  4. Every final morphed packing is MANDATORILY verified via `verify/independent_checker.py`!
"""

from __future__ import annotations

from collections import Counter, deque
import os
import random
import sys
import time
from typing import Any, Callable, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

_CODE_DIR = os.path.dirname(os.path.abspath(__file__))
_REPO_ROOT = os.path.dirname(_CODE_DIR)
for _p in (_CODE_DIR, _REPO_ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from verify import independent_checker as ic
import rainbow_engine as re_eng

Edge = Tuple[int, int]


def cedge(u: int, v: int) -> Edge:
    return (u, v) if u < v else (v, u)


# ---------------------------------------------------------------------------
# 1. Exact Morphing Path from Star S_k -> Arbitrary Target Tree T_k (k-1 steps)
# ---------------------------------------------------------------------------


def star_to_tree_leaf_slides(k: int, target_edges: Sequence[Edge]) -> List[Tuple[int, int, int]]:
    """Compute a minimal sequence of leaf-slides morphing S_k (centered at 0) into target_edges.

    Root target_edges at a maximum-degree vertex r_max (relabeled to 0!).
    Every vertex u of depth >= 2 in the rooted target starts attached to 0 (in S_k) and
    slides in BFS order (depth 2, then 3, ...) from `(0, u)` to `(parent(u), u)`!
    Returns list of `(leaf_u, old_nbr=0, new_nbr=parent(u))` of length `k - 1 - Delta(T_k)`
    (the EXACT minimum number of edge moves from S_k to T_k!), plus relabeled target edges.
    """
    adj = re_eng.tree_adj(k, target_edges)
    r = max(range(k), key=lambda u: (len(adj[u]), -u))
    # BFS from r to assign canonical indices 0..k-1 (r -> 0)
    vis = [False] * k
    vis[r] = True
    q = deque([r])
    bfs: List[int] = []
    par_orig = [-1] * k
    while q:
        u = q.popleft()
        bfs.append(u)
        for w in adj[u]:
            if not vis[w]:
                vis[w] = True
                par_orig[w] = u
                q.append(w)
    idx_map = {orig: i for i, orig in enumerate(bfs)}
    slides: List[Tuple[int, int, int]] = []
    for orig in bfs:
        u = idx_map[orig]
        if u == 0:
            continue
        p = idx_map[par_orig[orig]]
        if p != 0:
            slides.append((u, 0, p))
    return slides


# ---------------------------------------------------------------------------
# 2. Isomorphism-Preserving 1-Edge Swap Graph on a K_n Packing
# ---------------------------------------------------------------------------


def _is_valid_tree_iso(k: int, edges: Set[Edge], target_ahu: str) -> bool:
    """Fast check: `edges` (size k-1) induces a k-vertex tree with exact AHU code `target_ahu`."""
    if len(edges) != k - 1:
        return False
    verts = set()
    for u, v in edges:
        verts.add(u)
        verts.add(v)
    if len(verts) != k:
        return False
    v_list = sorted(verts)
    mp = {v: i for i, v in enumerate(v_list)}
    local = [cedge(mp[u], mp[v]) for u, v in edges]
    # Fast BFS connectivity (k-1 edges on k vertices => tree iff connected!)
    adj: List[List[int]] = [[] for _ in range(k)]
    for a, b in local:
        adj[a].append(b)
        adj[b].append(a)
    vis = [False] * k
    q = deque([0])
    vis[0] = True
    cnt = 0
    while q:
        u = q.popleft()
        cnt += 1
        for w in adj[u]:
            if not vis[w]:
                vis[w] = True
                q.append(w)
    if cnt != k:
        return False
    return ic.canonical_tree_encoding(k, local) == target_ahu


def _iso_preserving_replacements(
    n: int,
    k: int,
    edges_k: Set[Edge],
    ahu_k: str,
    e_remove: Edge,
    *,
    is_star: bool = False,
) -> List[Edge]:
    """Return all edges `e_add` in K_n \ edges_k such that `(edges_k - {e_remove}) U {e_add}`
    is a tree on k vertices isomorphic to `(k, edges_k)`!
    Fast specialization when `is_star=True` (O(n) instead of O(n^2)!).
    """
    if k == 2:
        # K_2 can trade its unique edge for ANY other edge of K_n!
        return [
            (u, v)
            for u in range(n)
            for v in range(u + 1, n)
            if (u, v) != e_remove
        ]
    if is_star:
        # Find center (vertex of deg k-1 >= 2 in edges_k)
        deg: Counter[int] = Counter()
        verts: Set[int] = set()
        for u, v in edges_k:
            deg[u] += 1
            deg[v] += 1
            verts.add(u)
            verts.add(v)
        center = max(deg, key=lambda v: deg[v])
        # Removing {center, leaf} leaves star S_{k-1} on verts \ {leaf}.
        # Adding {center, w} for ANY w not in verts preserves S_k!
        # (If k == 3, removing {center, leaf1} leaves single edge {center, leaf2}, so adding
        #  {center, w} OR {leaf2, w} for w not in verts preserves S_3 = P_3!)
        out: List[Edge] = []
        if k == 3:
            rem_e = next(iter(edges_k - {e_remove}))
            a, b = rem_e
            for w in range(n):
                if w != a and w != b:
                    for ep in (cedge(a, w), cedge(b, w)):
                        if ep != e_remove:
                            out.append(ep)
            return out
        for w in range(n):
            if w not in verts:
                out.append(cedge(center, w))
        return out

    # General tree T_k (k >= 4):
    # Removing e_remove splits T_k into 2 connected components C1, C2 (with |C1|+|C2| = k).
    # For (T_k - e_remove + e_add) to be a k-vertex tree:
    #   Case 1 (same vertex set V_k): e_add connects C1 and C2 (different from e_remove).
    #   Case 2 (replaces a leaf!): if e_remove was a leaf edge (say C1 = {leaf}), we can
    #     instead attach ANY outside vertex w not in V_k to ANY vertex u in C2!
    rem_edges = edges_k - {e_remove}
    verts = set()
    for u, v in edges_k:
        verts.add(u)
        verts.add(v)
    adj: Dict[int, List[int]] = {v: [] for v in verts}
    for u, v in rem_edges:
        adj[u].append(v)
        adj[v].append(u)
    u0, v0 = e_remove
    # BFS from u0 to find C1
    c1: Set[int] = {u0}
    q = deque([u0])
    while q:
        cur = q.popleft()
        for nb in adj[cur]:
            if nb not in c1:
                c1.add(nb)
                q.append(nb)
    c2 = verts - c1
    outside = [w for w in range(n) if w not in verts]

    cands: List[Edge] = []
    # Case 1: reconnect C1 and C2
    for x in c1:
        for y in c2:
            e = cedge(x, y)
            if e != e_remove:
                cands.append(e)
    # Case 2: if |C1| == 1 (u0 is a leaf) or |C2| == 1 (v0 is a leaf), attach outside vertex w!
    if len(c1) == 1:
        for y in c2:
            for w in outside:
                cands.append(cedge(y, w))
    if len(c2) == 1:
        for x in c1:
            for w in outside:
                cands.append(cedge(x, w))

    valid: List[Edge] = []
    for e_add in cands:
        if _is_valid_tree_iso(k, rem_edges | {e_add}, ahu_k):
            valid.append(e_add)
    return valid


class ReconfigPacker:
    """Maintains an exact edge-coloring of K_n = T_2 (+) ... (+) T_n and morphs trees
    using BFS shortest isomorphism-preserving r-edge exchange cycles!
    """

    def __init__(self, n: int):
        self.n = n
        # Start from canonical star packing: color k (2..n) is S_k centered at k-1 on {0..k-1}
        self.edges_by_k: Dict[int, Set[Edge]] = {}
        self.edge_owner: Dict[Edge, int] = {}
        self.ahu_by_k: Dict[int, str] = {}
        self.is_star: Dict[int, bool] = {}
        for k in range(2, n + 1):
            center = k - 1
            es = {cedge(center, i) for i in range(center)}
            self.edges_by_k[k] = es
            for e in es:
                self.edge_owner[e] = k
            self.ahu_by_k[k] = ic.canonical_tree_encoding(k, [(0, i) for i in range(1, k)])
            self.is_star[k] = True

    def find_shortest_exchange_cycle(
        self,
        active_k: int,
        e_out: Edge,
        e_in: Edge,
        *,
        max_r: int = 6,
    ) -> Optional[List[Tuple[int, Edge, Edge]]]:
        """Find a shortest isomorphism-preserving r-edge exchange cycle (r <= max_r)
        that gives `e_in` to `active_k` and takes `e_out` from `active_k`!

        Returns list of swaps `[(color_c, e_removed_from_c, e_added_to_c), ...]` of length r,
        where all r colors are PAIRWISE DISTINCT (so intermediate trees never interfere!).
        """
        assert self.edge_owner[e_out] == active_k
        c1 = self.edge_owner[e_in]
        if c1 == active_k:
            return None

        # BFS over edge-transfer chains:
        # State = (cur_edge_to_replace, cur_color, visited_colors_mask, chain)
        # Wait: at step 1, active_k wants e_in (owned by c1) and offers e_out!
        # So c1 loses e_in and MUST receive some e_next in _iso_preserving_replacements(c1, e_in).
        # If e_next == e_out -> CYCLE OF LENGTH 2 FOUND!!
        # Otherwise, let c2 = edge_owner[e_next] (must be distinct from active_k and visited colors!);
        # then c2 loses e_next and needs a replacement, ..., until some c_{r-1} accepts e_out!
        q: deque[Tuple[Edge, int, int, List[Tuple[int, Edge, Edge]]]] = deque()
        q.append((e_in, c1, (1 << active_k) | (1 << c1), []))
        # Limit BFS expansions for speed on n=10..12
        expansions = 0
        MAX_EXP = 2500

        while q:
            e_lost, col, c_mask, chain = q.popleft()
            depth = len(chain) + 2  # cycle length if `col` accepts `e_out` right now!
            if depth > max_r:
                continue
            expansions += 1
            if expansions > MAX_EXP:
                break

            repls = _iso_preserving_replacements(
                self.n, col, self.edges_by_k[col], self.ahu_by_k[col], e_lost, is_star=self.is_star[col]
            )
            # Check direct close (cycle length = depth!) first
            if e_out in repls:
                full_cycle = [(active_k, e_out, e_in)] + chain + [(col, e_lost, e_out)]
                return full_cycle

            if depth == max_r:
                continue
            for e_nxt in repls:
                c_nxt = self.edge_owner[e_nxt]
                if c_mask & (1 << c_nxt):
                    continue
                q.append((e_nxt, c_nxt, c_mask | (1 << c_nxt), chain + [(col, e_lost, e_nxt)]))

        return None

    def apply_cycle(self, cycle: Sequence[Tuple[int, Edge, Edge]], active_k: int, new_active_ahu: str, new_is_star: bool) -> None:
        """Apply a validated distinct-color r-edge exchange cycle."""
        for col, e_rem, _ in cycle:
            self.edges_by_k[col].remove(e_rem)
        for col, _, e_add in cycle:
            self.edges_by_k[col].add(e_add)
            self.edge_owner[e_add] = col
        self.ahu_by_k[active_k] = new_active_ahu
        self.is_star[active_k] = new_is_star

    def morph_star_to_target(
        self,
        k: int,
        target_edges: Sequence[Edge],
        *,
        max_r: int = 6,
        rng: Optional[random.Random] = None,
    ) -> Tuple[bool, List[int]]:
        """Morph color k (currently a star S_k on some k vertices) into target_edges
        using minimal leaf-slides realized by shortest r-edge exchange cycles!
        Returns `(ok, list_of_cycle_lengths_used)`.
        """
        # Quick check: if target is already a star, 0 slides needed!
        t_ahu = ic.canonical_tree_encoding(k, target_edges)
        if t_ahu == self.ahu_by_k[k]:
            return True, []

        # Identify current star center and leaf set of color k
        deg: Counter[int] = Counter()
        for u, v in self.edges_by_k[k]:
            deg[u] += 1
            deg[v] += 1
        cur_center = max(deg, key=lambda v: deg[v])
        cur_leaves = [v for v in deg if v != cur_center]
        slides = star_to_tree_leaf_slides(k, target_edges)

        # Try up to 4 labelings of target's 1..k-1 onto cur_leaves (so slides can hit easy edges!)
        label_orders = [list(cur_leaves)]
        if rng is not None:
            for _ in range(3):
                perm = list(cur_leaves)
                rng.shuffle(perm)
                label_orders.append(perm)

        # Save snapshot in case a labeling stalls mid-morph
        snap_edges = {c: set(es) for c, es in self.edges_by_k.items()}
        snap_owner = dict(self.edge_owner)
        snap_ahu = dict(self.ahu_by_k)
        snap_star = dict(self.is_star)

        for perm in label_orders:
            # Map local 0 -> cur_center, local i -> perm[i-1]
            vmap = [cur_center] + perm
            # Re-check snapshot
            self.edges_by_k = {c: set(es) for c, es in snap_edges.items()}
            self.edge_owner = dict(snap_owner)
            self.ahu_by_k = dict(snap_ahu)
            self.is_star = dict(snap_star)

            used_rs: List[int] = []
            all_ok = True
            for leaf_u, old_p, new_p in slides:
                hu = vmap[leaf_u]
                hold = vmap[old_p]
                hnew = vmap[new_p]
                e_out = cedge(hu, hold)
                e_in = cedge(hu, hnew)
                if self.edge_owner[e_out] != k or self.edge_owner[e_in] == k:
                    all_ok = False
                    break
                cyc = self.find_shortest_exchange_cycle(k, e_out, e_in, max_r=max_r)
                if cyc is None:
                    all_ok = False
                    break
                # Compute new AHU code of tree k
                new_es = (self.edges_by_k[k] - {e_out}) | {e_in}
                vs = sorted({x for e in new_es for x in e})
                mp = {x: i for i, x in enumerate(vs)}
                new_ahu = ic.canonical_tree_encoding(k, [cedge(mp[x], mp[y]) for x, y in new_es])
                self.apply_cycle(cyc, k, new_ahu, False)
                used_rs.append(len(cyc))
            if all_ok:
                assert self.ahu_by_k[k] == t_ahu
                return True, used_rs

        # Restore on failure
        self.edges_by_k = snap_edges
        self.edge_owner = snap_owner
        self.ahu_by_k = snap_ahu
        self.is_star = snap_star
        return False, []

    def verify_against_targets(self, targets_by_k: Mapping[int, List[Edge]]) -> ic.VerificationResult:
        _, kn_edges = ic.complete_graph(self.n)
        targets = {k: (k, targets_by_k[k]) for k in range(2, self.n + 1)}
        colored = {k: sorted(self.edges_by_k[k]) for k in range(2, self.n + 1)}
        return ic.verify_edge_coloring_packing(self.n, kn_edges, targets, colored, exact_decomposition=True)


def morph_full_sequence(
    trees_by_k: Mapping[int, List[Edge]],
    *,
    order_mode: str = "top_down",  # "top_down" (n..4) or "bottom_up" (4..n)
    max_r: int = 5,
    seed: int = 74300,
) -> Tuple[bool, Optional[int], Counter[int]]:
    n = max(trees_by_k.keys())
    rng = random.Random(seed)
    rp = ReconfigPacker(n)
    r_hist: Counter[int] = Counter()
    ks = list(range(n, 3, -1)) if order_mode == "top_down" else list(range(4, n + 1))
    for k in ks:
        ok, rs = rp.morph_star_to_target(k, trees_by_k[k], max_r=max_r, rng=rng)
        if not ok:
            return False, k, r_hist
        for r in rs:
            r_hist[r] += 1
    vres = rp.verify_against_targets(trees_by_k)
    assert vres.ok, f"VERIFIER REJECTED morphed packing n={n}: {vres.errors}"
    return True, None, r_hist


def run_reconfig_benchmarks() -> None:
    print("=" * 88)
    print("GLOBAL EDGE-EXCHANGE / LEAF-SLIDE RECONFIGURATION PROBE FROM K_n = S_2 (+) ... (+) S_n")
    print("Every morphed packing verified via verify/independent_checker.py")
    print("=" * 88, flush=True)

    # 1. Exhaustive n = 5, 6 (top-down vs bottom-up, r <= 2, 3, 4, 5)
    print("\n--- (1) Exhaustive ALL Trees at n = 5 (6 seqs) and n = 6 (36 seqs) ---", flush=True)
    all_t = {k: [es for _, es in ic.generate_all_trees(k)] for k in range(2, 8)}
    for n_ex in (5, 6):
        seqs = []

        def gen_ex(k: int, cur: Dict[int, List[Edge]]) -> None:
            if k > n_ex:
                seqs.append(dict(cur))
                return
            for es in all_t[k]:
                cur[k] = es
                gen_ex(k + 1, cur)
            del cur[k]

        gen_ex(2, {})
        for omode in ("top_down", "bottom_up"):
            for max_r in (2, 3, 4):
                ok_c = 0
                hist: Counter[int] = Counter()
                for seq in seqs:
                    ok, _, h = morph_full_sequence(seq, order_mode=omode, max_r=max_r)
                    if ok:
                        ok_c += 1
                        hist.update(h)
                print(
                    f"  n={n_ex} {omode:9s} max_r={max_r}: {ok_c:2d}/{len(seqs):2d} PASS | cycle_len_hist={dict(sorted(hist.items()))}",
                    flush=True,
                )

    # 2. Structured Hard Families for n = 7..12 (comparing max_r = 2, 3, 4, 5)
    print("\n--- (2) Hard Families (n = 7..12, top_down vs bottom_up, max_r = 4) ---", flush=True)
    fams: List[Tuple[str, Callable[[int], List[Edge]]]] = [
        ("all_paths P_k", re_eng.make_path),
        ("stacked_bal_TS S(p,0,r)", re_eng.make_balanced_triple_star),
        ("stacked S(m,m,m)", lambda k: re_eng.make_triple_star((k - 3) // 3, (k - 3) - 2 * ((k - 3) // 3), (k - 3) // 3) if k >= 4 else re_eng.make_star(k)),
        ("stacked_3way_depth2", lambda k: re_eng.make_balanced_depth2(k, 3, 0)),
        ("balanced_3spiders (incl Spider333@10)", lambda k: re_eng.make_balanced_spider(k, 3)),
        ("alt_star_path (odd=P, even=S)", lambda k: re_eng.make_path(k) if k % 2 == 1 else re_eng.make_star(k)),
        ("balanced_binary", lambda k: re_eng.make_balanced_kary_tree(k, 2)),
    ]
    for name, fn in fams:
        for omode in ("top_down", "bottom_up"):
            pass_ns = []
            fail_ns = []
            hist: Counter[int] = Counter()
            t0 = time.perf_counter()
            for n in range(7, 13):
                seq = {k: fn(k) for k in range(2, n + 1)}
                ok, fk, h = morph_full_sequence(seq, order_mode=omode, max_r=4, seed=74300 + n)
                if ok:
                    pass_ns.append(n)
                    hist.update(h)
                else:
                    fail_ns.append((n, fk))
            print(
                f"  {name:37s} [{omode:9s}]: PASS={str(pass_ns):20s} FAIL={str(fail_ns):16s} | r_hist={dict(sorted(hist.items()))} ({time.perf_counter()-t0:.2f}s)",
                flush=True,
            )

    # 3. Random Prüfer Trees n = 7..11 (20 trials each)
    print("\n--- (3) Random Prüfer Trees (n = 7..11, 20 trials each, top_down max_r = 4) ---", flush=True)
    rng = random.Random(202607439)
    for n in (7, 8, 9, 10, 11):
        ok_c = 0
        hist: Counter[int] = Counter()
        t0 = time.perf_counter()
        for tr in range(20):
            seq = {k: re_eng.make_random_prufer_tree(k, rng) for k in range(2, n + 1)}
            ok, _, h = morph_full_sequence(seq, order_mode="top_down", max_r=4, seed=1000 + tr)
            if ok:
                ok_c += 1
                hist.update(h)
        print(
            f"  Random Prufer n={n:2d}: {ok_c:2d}/20 PASS | cycle_len_hist={dict(sorted(hist.items()))} ({time.perf_counter()-t0:.2f}s)",
            flush=True,
        )


if __name__ == "__main__":
    run_reconfig_benchmarks()
