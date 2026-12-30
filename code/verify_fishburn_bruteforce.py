#!/usr/bin/env python3
"""
Independent brute-force cross-checker for Fishburn 1-step decomposition H_k = H_{k-2} (+) T_k
for small k (k <= 8), testing ALL k! bijections without using the peeling theorem,
to verify zero false negatives in fishburn_1step.cpp.
"""
import itertools
import sys

def H_adj(k):
    adj = [[False] * k for _ in range(k)]
    for i in range(k):
        for j in range(i + 1, k):
            if i + j >= k - 1:
                adj[i][j] = adj[j][i] = True
    return adj

def is_iso_H_plus_2K1(k, adj):
    """Verify via explicit threshold peeling that adj is isomorphic to H_{k-2} U 2K_1."""
    deg = [sum(adj[i]) for i in range(k)]
    active = [True] * k
    zeros = [i for i in range(k) if deg[i] == 0]
    if len(zeros) < 2:
        return False
    for z in zeros[:2]:
        active[z] = False
    m = k - 2
    while m >= 2:
        univ = None
        for i in range(k):
            if active[i] and deg[i] == m - 1:
                univ = i
                break
        if univ is None:
            return False
        leaf = None
        for i in range(k):
            if active[i] and i != univ and deg[i] == 1 and adj[i][univ]:
                leaf = i
                break
        if leaf is None:
            return False
        for i in range(k):
            if active[i] and i != univ and not adj[univ][i]:
                return False
        active[univ] = False
        active[leaf] = False
        for i in range(k):
            if active[i]:
                if adj[i][univ]:
                    deg[i] -= 1
                if adj[i][leaf]:
                    deg[i] -= 1
        m -= 2
    if m == 1:
        for i in range(k):
            if active[i] and deg[i] != 0:
                return False
    return True

def brute_force_fishburn(k, edges):
    """Try all k! bijections pi: V(T_k) -> {0..k-1}."""
    base = H_adj(k)
    for perm in itertools.permutations(range(k)):
        ok = True
        for u, v in edges:
            if not base[perm[u]][perm[v]]:
                ok = False
                break
        if not ok:
            continue
        rem = [row[:] for row in base]
        for u, v in edges:
            a, b = perm[u], perm[v]
            rem[a][b] = rem[b][a] = False
        if is_iso_H_plus_2K1(k, rem):
            return perm
    return None

if __name__ == "__main__":
    # Parse fishburn_1step_failures.txt for k <= 8 and verify NONE of them have a solution
    path = sys.argv[1] if len(sys.argv) > 1 else "/home/antigravity/mathmining/erdos743/code/fishburn_1step_failures.txt"
    cur_k = None
    checked = 0
    errors = 0
    with open(path) as f:
        for line in f:
            line = line.strip()
            if line.startswith("=== k ="):
                cur_k = int(line.split()[3])
            elif "edges={" in line and cur_k is not None and cur_k <= 9:
                if cur_k > 8:
                    continue
                es = line.split("edges={")[1].split("}")[0]
                edges = [tuple(map(int, e.split("-"))) for e in es.split(",") if e]
                sol = brute_force_fishburn(cur_k, edges)
                checked += 1
                if sol is not None:
                    print(f"BUG! Brute force found solution for k={cur_k} edges={edges}: {sol}")
                    errors += 1
                else:
                    print(f"CONFIRMED FAIL (brute force {cur_k}!): k={cur_k} edges={edges}")
    print(f"Checked {checked} failing trees for k<=8; errors={errors}")
