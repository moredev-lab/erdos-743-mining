#!/usr/bin/env python3
"""
Independently verify the closed-form Fishburn 1-step decomposition
H_k = H_{k-2} (+) T_{a, b} for ALL 2-spiders T_{a, b} (k = 2a + b + 1) up to k = 60.
"""

def verify_2spider(a, b):
    k = 2 * a + b + 1
    assert k >= 2
    # Build H_k edges: {i, j} with 0 <= i < j < k and i + j >= k - 1
    H_edges = set()
    for i in range(k):
        for j in range(i + 1, k):
            if i + j >= k - 1:
                H_edges.add((i, j))

    # Build T_{a, b} edges directly on vertex set {0, ..., k-1} via closed-form embedding
    T_edges = set()
    if b == 0:
        # k = 2a + 1, a >= 1
        # hub = a - 1
        # length-2 legs:
        #   for i = 0 .. a - 2: hub -- (2a - i) -- i
        #   last leg:           hub -- (a + 1) -- a
        hub = a - 1
        for i in range(a - 1):
            mid = k - 1 - i
            leaf = i
            T_edges.add((min(hub, mid), max(hub, mid)))
            T_edges.add((min(mid, leaf), max(mid, leaf)))
        # last leg
        mid_last = a + 1
        leaf_last = a
        T_edges.add((min(hub, mid_last), max(hub, mid_last)))
        T_edges.add((min(mid_last, leaf_last), max(mid_last, leaf_last)))
    else:
        # b >= 1, k = 2a + b + 1
        # hub = a + b
        # length-2 legs: for i = 0 .. a - 1: hub -- (k - 1 - i) -- i
        # length-1 legs: for j = a .. a + b - 1: hub -- j
        hub = a + b
        for i in range(a):
            mid = k - 1 - i
            leaf = i
            T_edges.add((min(hub, mid), max(hub, mid)))
            T_edges.add((min(mid, leaf), max(mid, leaf)))
        for j in range(a, a + b):
            T_edges.add((min(hub, j), max(hub, j)))

    # 1. Verify T_edges has k - 1 edges, is connected, and has exact degree multiset of T_{a, b}
    assert len(T_edges) == k - 1, f"Wrong edge count for (a={a}, b={b}): {len(T_edges)}"
    assert T_edges.issubset(H_edges), f"T_edges not subset of H_k for (a={a}, b={b}): {T_edges - H_edges}"

    # Verify T is a tree isomorphic to T_{a,b}
    T_adj = [set() for _ in range(k)]
    for u, v in T_edges:
        T_adj[u].add(v)
        T_adj[v].add(u)
    # BFS connectivity
    vis = {hub}
    q = [hub]
    while q:
        u = q.pop()
        for v in T_adj[u]:
            if v not in vis:
                vis.add(v)
                q.append(v)
    assert len(vis) == k, f"Not connected for (a={a}, b={b})"
    # Verify exact 2-spider structure from hub
    assert len(T_adj[hub]) == a + b
    deg1_nbrs = [u for u in T_adj[hub] if len(T_adj[u]) == 1]
    deg2_nbrs = [u for u in T_adj[hub] if len(T_adj[u]) == 2]
    assert len(deg1_nbrs) == b and len(deg2_nbrs) == a
    for m in deg2_nbrs:
        other = [x for x in T_adj[m] if x != hub]
        assert len(other) == 1 and len(T_adj[other[0]]) == 1

    # 2. Verify R = H_k \ T_edges is EXPLICITLY isomorphic to H_{k-2} U 2K_1 via threshold peeling
    R_edges = H_edges - T_edges
    R_adj = [set() for _ in range(k)]
    for u, v in R_edges:
        R_adj[u].add(v)
        R_adj[v].add(u)

    active = set(range(k))
    zeros = [v for v in active if len(R_adj[v]) == 0]
    assert len(zeros) >= 2, f"Fewer than 2 isolated vertices for (a={a}, b={b}): {zeros}"
    active.remove(zeros[0])
    active.remove(zeros[1])

    m = k - 2
    while m >= 2:
        univ = None
        for v in active:
            if len(R_adj[v] & active) == m - 1:
                univ = v
                break
        assert univ is not None, f"Peeling failed (no universal) at m={m} for (a={a}, b={b})"
        leaf = None
        for v in active:
            if v != univ and (R_adj[v] & active) == {univ}:
                leaf = v
                break
        assert leaf is not None, f"Peeling failed (no leaf) at m={m} for (a={a}, b={b})"
        active.remove(univ)
        active.remove(leaf)
        m -= 2
    if m == 1:
        rem_v = next(iter(active))
        assert len(R_adj[rem_v] & active) == 0

if __name__ == "__main__":
    count = 0
    for k in range(2, 61):
        for a in range(0, (k - 1) // 2 + 1):
            b = k - 1 - 2 * a
            verify_2spider(a, b)
            count += 1
    print(f"VERIFIED ALL {count} 2-spiders for 2 <= k <= 60: 100% PASS (explicit graph peeling)!")
