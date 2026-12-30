#!/usr/bin/env python3
"""
Phase 1 Part 3: Star-Packing Edge-Exchange / Tournament Re-Orientation Probe in K_n.

Starts from the canonical star packing K_n = S_2 (+) S_3 (+) ... (+) S_n
(edge {i, j} with 0 <= i < j < n initially colored j, i.e., star S_{j+1} centered at j).

Probes TWO mechanisms on hard tree sequences (all balanced triple stars, alternating
triple-stars + stars, extremal diameter-4 trees, hard caterpillars, symmetric spiders):
  1. Pure triangle-swap / 2-edge-exchange local search from canonical star packing
     (measuring exact tree-structure match / isomorphism distance & whether pure swaps
     transform S_2..S_n into T_2..T_n!).
  2. Exact constructive / greedy-with-backtracking packing in K_n via:
     (a) Fishburn parity split H_n (+) H_{n-1}
     (b) Direct K_n packing of hard sequences (testing whether ANY hard sequence resists
         simple tournament / degree-guided packing!).
"""
import random
import time
from collections import Counter, deque

# --- Tree constructors (returning edge list on 0..k-1) ---

def make_star(k):
    return [(0, i) for i in range(1, k)]

def make_path(k):
    return [(i, i + 1) for i in range(k - 1)]

def make_triple_star(p, q, r):
    # 0--1--2, p leaves on 0, q on 1, r on 2
    edges = [(0, 1), (1, 2)]
    nxt = 3
    for _ in range(p):
        edges.append((0, nxt)); nxt += 1
    for _ in range(q):
        edges.append((1, nxt)); nxt += 1
    for _ in range(r):
        edges.append((2, nxt)); nxt += 1
    return edges

def make_balanced_triple_star(k):
    if k <= 3:
        return make_star(k)
    if k == 4:
        return make_path(4)
    p = (k - 3) // 2
    r = (k - 3) - p
    return make_triple_star(p, 0, r)

def make_diam4_balanced(k, num_branches=3):
    """Center 0 with num_branches equal star-branches, 0 direct leaves on 0."""
    if k <= 3:
        return make_star(k)
    if k <= num_branches + 1:
        return make_star(k)
    edges = []
    # 1..num_branches are branch hubs
    for b in range(1, num_branches + 1):
        edges.append((0, b))
    rem = k - 1 - num_branches
    nxt = num_branches + 1
    for i in range(rem):
        hub = 1 + (i % num_branches)
        edges.append((hub, nxt))
        nxt += 1
    return edges

def make_spider(k, num_legs=3):
    """Balanced spider with num_legs legs."""
    if k <= num_legs + 1:
        return make_star(k)
    edges = []
    ends = [0] * num_legs
    nxt = 1
    for i in range(k - 1):
        leg = i % num_legs
        edges.append((ends[leg], nxt))
        ends[leg] = nxt
        nxt += 1
    return edges

def make_zero_mid_caterpillar(k):
    """Caterpillar with 2 equal end stars separated by a long degree-2 spine."""
    if k <= 4:
        return make_path(k)
    # spine of length L ~ k//3, remaining leaves split equally at both ends
    L = max(3, k // 2)
    rem = k - L
    p = rem // 2
    r = rem - p
    edges = [(i, i + 1) for i in range(L - 1)]
    nxt = L
    for _ in range(p):
        edges.append((0, nxt)); nxt += 1
    for _ in range(r):
        edges.append((L - 1, nxt)); nxt += 1
    return edges

# --- Exact verifier for packing in K_n ---

def ahu_canonical(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v); adj[v].append(u)
    if n <= 2:
        centers = list(range(n))
    else:
        deg = [len(adj[i]) for i in range(n)]
        q = [i for i in range(n) if deg[i] == 1]
        rem = n
        while rem > 2:
            rem -= len(q)
            nq = []
            for u in q:
                for v in adj[u]:
                    deg[v] -= 1
                    if deg[v] == 1:
                        nq.append(v)
            q = nq
        centers = q
    def rec(u, p):
        subs = sorted(rec(v, u) for v in adj[u] if v != p)
        return "(" + "".join(subs) + ")"
    return min(rec(c, -1) for c in centers)

def verify_packing(n, trees, embeddings):
    used_edges = set()
    for k, edges in trees.items():
        mp = embeddings[k]
        assert len(mp) == k and len(set(mp.values())) == k
        mapped_edges = []
        for u, v in edges:
            a, b = mp[u], mp[v]
            assert 0 <= a < n and 0 <= b < n and a != b
            e = (min(a, b), max(a, b))
            assert e not in used_edges, f"Collision at {e}!"
            used_edges.add(e)
            mapped_edges.append(e)
        # Iso check
        verts = sorted(set(mp.values()))
        idx = {v: i for i, v in enumerate(verts)}
        re_edges = [(idx[a], idx[b]) for a, b in mapped_edges]
        assert ahu_canonical(k, edges) == ahu_canonical(k, re_edges)
    assert len(used_edges) == n * (n - 1) // 2
    return True

# --- Probe 1: Triangle-Swap / Tourney-Flip Constructive Analysis ---
# In K_n = S_2 (+) ... (+) S_n (canonical transitive tournament: edge (i,j) i<j has color j):
# What if we test PURE ONE-WAY TRIANGLE SWAPS S(v, x; c) with v < x < c?
# Wait: in S(v, x; c), color c drops (c, x) and takes (v, x) from color x; color x takes (c, x).
# Notice! Every triangle swap keeps EVERY color a TREE if:
#   - For each color c, its kept edges + gained edges form a tree!
#   - Specifically, if color c starts as star centered at c on {0..c-1}:
#     - Some larger colors c' > c may steal edges (c, v) (v < c) and return (c, c') (c' > c).
#       Notice those swapped edges are STILL incident to c, and connect c to c' (distinct from {0..c-1})!
#       SO AS LONG AS COLOR c ITSELF ONLY SWAPS EDGES (c, x) THAT WERE NOT STOLEN,
#       AND ONLY RE-ATTACHES x TO SOME v THAT IS STILL CONNECTED TO c IN COLOR c,
#       EVERY COLOR REMAINS A VALID TREE!!
# Let's test EXACTLY which tree sequences can be realized by PURE ONE-WAY TRIANGLE SWAPS!
# Wait: in a pure triangle swap, if color c steals (v, x) from x (v < x < c):
#   - Color c re-attaches x from c to v (provided v is STILL in color c, i.e., (c, v) wasn't stolen by >c!).
#   - Color x loses (x, v) and gains (x, c) (still a leaf of x, unless x ALSO swaps (x, c)??).
# Let's test BOTH:
#   (A) Pure non-cascading triangle swaps (each edge swapped at most once, greedy/exact from top c=n-1 down to 1!)
#   (B) Exact descending greedy-degree-balanced embedding in K_n (and in H_n)!

def test_pure_triangle_swaps(n, trees):
    """
    Test if trees T_2..T_n can be packed via pure descending triangle swaps from K_n = S_2 (+) ... (+) S_n!
    Process c = n-1 down to 1 (for T_{c+1} on k = c+1 vertices):
      Color c currently owns a star S_{c+1} centered at c with leaves L_c (initially {0..c-1},
      modified by swaps from larger colors c' > c: whenever c' > c stole (c, v) from c,
      c lost leaf v and gained leaf c'!).
      So at the moment we process c, color c is STILL AN EXACT STAR centered at c with c leaves L_c!
      WAIT A SECOND!
      Look at what edges color c can steal from SMALLER stars x in L_c (x < c):
      If x in L_c and x < c, color x STILL owns its star centered at x with some leaf set L_x!
      If v in L_c and v in L_x (so edge (x, v) currently belongs to color x!),
      then color c can swap (c, x) <-> (x, v):
        - Color x loses leaf v and gains leaf c! (Still a star centered at x!)
        - Color c loses edge (c, x) and gains edge (v, x) -> x is now attached to v instead of c!
      EVEN MORE: we can re-attach MULTIPLE vertices x to v, OR chain re-attachments (attach x1 to v,
      then attach x2 to x1, as long as (x2, x1) belongs to x2 or x1!!)!
      WAIT A SECOND!!
      Which edges (a, b) among L_c are currently owned by smaller stars {0..c-1}?
      For ANY a, b in L_c with a < b < c: edge (a, b) initially belonged to color b, and is STILL
      owned by color b UNLESS some c' > c already stole (a, b) from b!!
      Wait: if color c' > c stole (a, b) from b, then b's star lost a and gained c', so (a, b) is GONE!
      So the AVAILABLE "stealable" graph A_c on L_c is simply:
        directed edge x -> v (x, v in L_c) is available iff edge (x, v) is currently owned by color x (x < c)!
      If we pick ANY rooted spanning arborescence of T_{c+1} (rooted at root r mapped to c) such that
      for every non-root tree edge (parent p -> child x) with p != r:
        edge (x, p) is currently owned by color x (so color c can swap (c, x) <-> (x, p), keeping x a star!!),
      THEN EVERY SINGLE COLOR x < c REMAINS AN EXACT STAR CENTERED AT x!!
    HOLD EVERYTHING! Let's implement this EXACT descending star-preserving arborescence invariant!
    """
    # Owner of each edge (i, j) (i < j): initially color j
    # For each color x in 0..n-1, track its current star leaves L[x] (set of vertices)
    L = [set(range(x)) for x in range(n)]
    # owner[(min,max)] = color
    owner = {}
    for i in range(n):
        for j in range(i + 1, n):
            owner[(i, j)] = j

    embeddings = {}
    for c in range(n - 1, 0, -1):
        k = c + 1
        edges = trees[k]
        adj = [[] for _ in range(k)]
        for u, v in edges:
            adj[u].append(v); adj[v].append(u)
        # Available vertices for T_k: {c} U L[c] (size k!)
        # Root of T_k MUST map to c!
        # Every child x of root r maps to some v in L[c] (uses edge (c, v), already owned by c!).
        # Every deeper node y with parent p (p != r) mapped to h_p must map to some h_y in L[c] such that:
        #   edge (h_y, h_p) is currently owned by h_y!! (i.e. h_p in L[h_y] AND h_y < c!)
        # Wait: what if h_y > c?! Then color h_y is ALREADY FINALIZED (not a star anymore!), so we CANNOT steal from h_y!
        # Therefore, ALL non-root-child vertices (depth >= 2 from root!) MUST map to vertices h_y < c with h_p in L[h_y]!
        # Wait: vertices at depth 1 (children of root r) CAN map to ANY vertex in L[c] (including h > c!),
        # because their edge to root is (c, h), which is ALREADY owned by color c!!
        Lc = sorted(L[c])
        # Available directed edges (parent_host -> child_host) for depth >= 2:
        # allowed iff child_host < c and parent_host in L[child_host]
        avail_children = {h: [] for h in Lc}
        for hp in Lc:
            for hy in Lc:
                if hy != hp and hy < c and hp in L[hy]:
                    avail_children[hp].append(hy)

        # Try rooting T_k at each distinct vertex (prefer highest degree first!)
        deg = [len(adj[u]) for u in range(k)]
        roots = sorted(range(k), key=lambda u: -deg[u])

        found_map = None
        for r in roots:
            # Build BFS/DFS order from r
            order = []
            par = [-1] * k
            depth = [0] * k
            vis = [False] * k
            q = deque([r])
            vis[r] = True
            while q:
                u = q.popleft()
                order.append(u)
                # sort children by subtree size desc
                for v in adj[u]:
                    if not vis[v]:
                        vis[v] = True
                        par[v] = u
                        depth[v] = depth[u] + 1
                        q.append(v)
            # Re-order depth>=1 by DFS with deepest/largest subtrees first
            sub_sz = [1] * k
            for u in reversed(order):
                if par[u] != -1:
                    sub_sz[par[u]] += sub_sz[u]
            dfs_order = []
            def build_dfs(u):
                dfs_order.append(u)
                ch = [v for v in adj[u] if par[v] == u]
                ch.sort(key=lambda v: (-sub_sz[v], -deg[v]))
                for v in ch:
                    build_dfs(v)
            build_dfs(r)

            used_host = {c}
            mp = {r: c}
            # Sort Lc candidates: for depth 1, prefer hosts with large |avail_children| if u has children,
            # else prefer hosts > c or small |L[h]| (leave high-flexibility hosts for deeper nodes!)
            nodes_tried = [0]
            LIMIT = 30000

            def bt(idx):
                nodes_tried[0] += 1
                if nodes_tried[0] > LIMIT:
                    return False
                if idx == k:
                    return True
                u = dfs_order[idx]
                p = par[u]
                if p == r:
                    # Depth 1: any unused h in Lc
                    # Heuristic: if u is a leaf in T_k, prefer h > c or smallest deg in avail_children
                    need_ch = deg[u] - 1
                    cands = [h for h in Lc if h not in used_host and len(avail_children[h]) >= need_ch]
                    if need_ch == 0:
                        cands.sort(key=lambda h: (0 if h > c else 1, len(avail_children[h])))
                    else:
                        cands.sort(key=lambda h: -len(avail_children[h]))
                else:
                    hp = mp[p]
                    need_ch = deg[u] - 1
                    cands = [h for h in avail_children[hp] if h not in used_host and len(avail_children[h]) >= need_ch]
                    if need_ch == 0:
                        cands.sort(key=lambda h: len(avail_children[h]))
                    else:
                        cands.sort(key=lambda h: -len(avail_children[h]))
                for h in cands:
                    used_host.add(h)
                    mp[u] = h
                    if bt(idx + 1):
                        return True
                    del mp[u]
                    used_host.remove(h)
                return False

            if bt(1):
                found_map = (r, par, mp)
                break

        if found_map is None:
            return False, c, embeddings

        r, par, mp = found_map
        embeddings[k] = mp
        # Execute all swaps for depth >= 2 vertices!
        for u in range(k):
            if u == r or par[u] == r:
                continue
            hy = mp[u]
            hp = mp[par[u]]
            # Swap (c, hy) <-> (hy, hp) between color c and color hy!
            assert hp in L[hy] and hy < c
            L[hy].remove(hp)
            L[hy].add(c)
            L[c].remove(hy)
            e1 = (min(c, hy), max(c, hy))
            e2 = (min(hy, hp), max(hy, hp))
            assert owner[e1] == c and owner[e2] == hy
            owner[e1] = hy
            owner[e2] = c

    return True, 0, embeddings

if __name__ == "__main__":
    families = {
        "balanced_triple_stars S(p,0,r)": lambda n: {k: make_balanced_triple_star(k) for k in range(2, n + 1)},
        "alt_triple_star_and_star": lambda n: {k: (make_balanced_triple_star(k) if k % 2 == 1 else make_star(k)) for k in range(2, n + 1)},
        "alt_triple_star_and_star_2": lambda n: {k: (make_balanced_triple_star(k) if (k // 2) % 2 == 1 else make_star(k)) for k in range(2, n + 1)},
        "diam4_3branch_zero_root_leaves": lambda n: {k: make_diam4_balanced(k, 3) for k in range(2, n + 1)},
        "diam4_4branch_zero_root_leaves": lambda n: {k: make_diam4_balanced(k, 4) for k in range(2, n + 1)},
        "balanced_3spiders": lambda n: {k: make_spider(k, 3) for k in range(2, n + 1)},
        "balanced_4spiders": lambda n: {k: make_spider(k, 4) for k in range(2, n + 1)},
        "zero_mid_caterpillars": lambda n: {k: make_zero_mid_caterpillar(k) for k in range(2, n + 1)},
        "all_paths": lambda n: {k: make_path(k) for k in range(2, n + 1)},
    }

    print("=== Pure Descending Star-Preserving Triangle-Swap Invariant Test in K_n ===")
    for name, gen in families.items():
        results = []
        for n in range(7, 22):
            trees = gen(n)
            ok, fail_c, emb = test_pure_triangle_swaps(n, trees)
            if ok:
                assert verify_packing(n, trees, emb)
                results.append(f"{n}:OK")
            else:
                results.append(f"{n}:FAIL@{fail_c+1}")
        print(f"{name:34s} -> " + " ".join(results))
