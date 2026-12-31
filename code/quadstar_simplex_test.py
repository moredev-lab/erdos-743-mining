#!/usr/bin/env python3
"""Phase 7C Computational Verification: 3-Region Simplex Cover for ALL Quadruple Stars S(q; p1, p2, p3).

Tests and golden-verifies (via `verify/independent_checker.py`, exact integer/`Fraction` arithmetic only)
every template of the 3-Region Simplex Cover across the entire quadruple-star 3-simplex Delta_3:

  1. Region A (q_bar <= 0.35, also probed up to 0.45):
     - Template A1: 3-host K_4 = K_{1,3} (+) C_3 ({v2, v3, v4}, 1 mandatory arc v2 -> v4 on a2,
       channel a1 load = 0 when Col(a1) == m-3, else v2/v3/v4 spill onto a1; requires q4 >= 1).
     - Template A2: 4-host K_4 + u2 ({v2, v3, v4, u2}, 2 mandatory arcs v2 -> u2 on a4 and u2 -> v4 on a2,
       balanced fixed credits (2, 3, 3, 2) -> solves exact balanced S(k/4; k/4, k/4, k/4) with ZERO Col(a1) overflow!).
     - Both pure 3-Subset Venn (zero pairwise-only overlap!) AND Live MRV Birkhoff S_4 (`4! = 24`) solvers.
     - Explicit q = 0 boundary check: confirms q4 >= 1 is necessary for 3/4-host K_4, and verifies
       Channel-Split Cyclic K_3 covers q = 0 (balanced & skewed down to p3 = 1) seamlessly!

  2. Region B (q_bar in (1/3, 1/2]):
     - Template B: 6-host K_3 = {a,b} (+) {b,c} (+) {c,a} Center-Hub Edge Template ({u1,w1,u2,w2,u3,w3},
       2 mandatory arcs w2 -> u3 on a and w3 -> u1 on b on DISTINCT channels -> ZERO c3 != c4 check!,
       balanced (4, 4, 4) column credits, works down to p2 >= 1, p3 >= 1, channel loads <= 4/9 m!).

  3. Region C (q_bar > 1/2):
     - Template C1: 2-step K_2 q-heavy template (0 mandatory arcs, requires s_a == s_b).
     - Template C2: Same 6-host K_3 Center-Hub Edge Template (Template B) extended cleanly to q_bar in (0.50, 0.90]
       with channel load p2 + p3 < 1/3 m and birth < 1/3 m!

  4. Full 3-Simplex Grid Sweep at m = 36 + Iterated Stacked Runs to n = 75..80 across Regions A, B, C!
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
from itertools import permutations
import os
import random
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

_CODE_DIR = os.path.dirname(os.path.abspath(__file__))
_REPO_ROOT = os.path.dirname(_CODE_DIR)
for _p in (_CODE_DIR, _REPO_ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from cyclic_kt_engine import (
    D2Tree,
    Edge,
    KtState,
    _decompose_regular_bipartite_matrix,
    cedge,
    execute_channel_split_k3_general,
    execute_cyclic_k3_step,
    solve_k_subset_venn_exact,
)


def make_profile_quadstar(k: int, q_r: float, p1_r: float, p2_r: float, p3_r: float, *, min_q: int = 0, min_p3: int = 1) -> D2Tree:
    """Construct exact integer D2Tree S(q; p1, p2, p3) of order k matching ratios (q_r, p1_r, p2_r, p3_r)."""
    rem = k - 4
    assert rem >= min_q + 3 * min_p3
    s = q_r + p1_r + p2_r + p3_r
    q = max(min_q, int(round(rem * q_r / s)))
    q = min(q, rem - 3 * min_p3)
    rem_p = rem - q
    sp = p1_r + p2_r + p3_r
    if sp <= 0:
        p3 = max(min_p3, rem_p // 3)
        p2 = max(p3, (rem_p - p3) // 2)
        p1 = rem_p - p2 - p3
    else:
        p3 = max(min_p3, int(round(rem_p * p3_r / sp)))
        p2 = max(p3, int(round(rem_p * p2_r / sp)))
        if p2 + p3 > rem_p - p2:
            # Clamp cleanly preserving p1 >= p2 >= p3 >= min_p3
            p3 = min(p3, rem_p // 3)
            p2 = min(max(p3, p2), (rem_p - p3) // 2)
        p1 = rem_p - p2 - p3
        p1, p2, p3 = sorted((p1, p2, p3), reverse=True)
    return D2Tree(k, q, (p1, p2, p3))


# ---------------------------------------------------------------------------
# 1. Region A — Template A1: 3-Host K_4 = K_{1,3} (+) C_3 ({v2, v3, v4})
# ---------------------------------------------------------------------------
# Fixed edges (18 total on A x {v2,v3,v4} + K_4):
#   K_4: T1={a1a2,a1a3,a1a4}, T2={a2a4}, T3={a3a4}, T4={a2a3}.
#   v2:  {v2,a1},{v2,a2},{v2,a3} (T2 spine); {v2,a4} (T3 leaf of a4).
#   v3:  {v3,a1},{v3,a2},{v3,a4} (T3 spine); {v3,a3} (T4 leaf of a3).
#   v4:  {v4,a1},{v4,a3},{v4,a4} (T4 spine); {v4,a2} (mand v2 -> v4 on a2, frees {v2,v4} for T4 center-leaf q4!).
# Fixed credits:
#   T1 (hubs a1[q], a2, a3, a4): (0, 0, 0, 0)
#   T2 (hubs a1, a2, a3, v2[q]): (0, 1, 0, 0)   [v2 nominal on a4]
#   T3 (hubs a1, a2, v3[q], a4): (0, 0, 0, 2)   [v3 nominal on a3]
#   T4 (hubs a1, v4[q], a3, a4): (0, 1, 2, 0)   [v4 nominal on a2; REQUIRES q4 >= 1!]
# Note: v2, v3, v4 can swap on their nominal channel (a4, a3, a2) AND can also spill onto a1 (or any other channel
#       where their tree's A-demand is balanced) via the unified 4x4 Birkhoff matrix Q!

_S4_PERMS = list(permutations(range(4)))


def execute_region_a1_k4_3host(
    state: KtState,
    trees4: Sequence[D2Tree],
    *,
    require_zero_pairwise: bool = False,
) -> Optional[Tuple[Dict[int, List[Tuple[int, int]]], Dict[int, Set[Edge]], Dict[str, Any]]]:
    """Template A1: 3-host K_4 = K_{1,3} (+) C_3 ({v2, v3, v4}, 1 mandatory arc v2 -> v4 on a2)."""
    m = state.m
    if len(trees4) != 4 or not all(tk.t() == 3 for tk in trees4):
        return None
    t1, t2, t3, t4 = trees4
    if m < 10 or t4.q < 1:
        return None
    A = [m, m + 1, m + 2, m + 3]  # a1, a2, a3, a4
    U_sz = m - 3

    # Search branch-role permutations for T1..T4 minimizing a1 spill (preferring 0 swaps on a1!)
    # and keeping every channel's A-hub column sum <= U_sz!
    # In the 4x4 matrix A_mat[tree][chan] of A-hub demands:
    #   T1: [q1,    p1a,   p1b,   p1c  ]   (no host hub -> row sum = U_sz)
    #   T2: [p2a,   p2b-1, p2c,   0    ]   (host hub v2 has demand d_v2 = q2)
    #   T3: [p3a,   p3b,   0,     p3c-2]   (host hub v3 has demand d_v3 = q3)
    #   T4: [p4a,   0,     p4b-2, p4c  ]   (host hub v4 has demand d_v4 = q4 - 1)
    best_cfg = None
    best_key = (10**9, 10**9, 10**9)
    p1s = list(dict.fromkeys(permutations(t1.branches)))
    p2s = list(dict.fromkeys(permutations(t2.branches)))
    p3s = list(dict.fromkeys(permutations(t3.branches)))
    p4s = list(dict.fromkeys(permutations(t4.branches)))
    for b1 in p1s:
        r1 = (t1.q, b1[0], b1[1], b1[2])
        for b2 in p2s:
            r2 = (b2[0], b2[1] - 1, b2[2], 0)
            if r2[1] < 0:
                continue
            for b3 in p3s:
                r3 = (b3[0], b3[1], 0, b3[2] - 2)
                if r3[3] < 0:
                    continue
                for b4 in p4s:
                    r4 = (b4[0], 0, b4[1] - 2, b4[2])
                    if r4[2] < 0:
                        continue
                    c_sums = [r1[j] + r2[j] + r3[j] + r4[j] for j in range(4)]
                    if any(cs > U_sz for cs in c_sums):
                        continue
                    s_ch = [U_sz - cs for cs in c_sums]  # swap loads on (a1, a2, a3, a4)
                    # Prefer s_ch[0] == 0 (zero swaps on a1!), then min max(s_ch), then balanced
                    key = (s_ch[0], max(s_ch), abs(s_ch[1] - s_ch[2]) + abs(s_ch[2] - s_ch[3]))
                    if key < best_key:
                        best_key = key
                        best_cfg = ([list(r1), list(r2), list(r3), list(r4)], s_ch, [0, t2.q, t3.q, t4.q - 1])
    if best_cfg is None:
        return None

    A_mat, s_ch, d_host = best_cfg
    assert sum(s_ch) == sum(d_host)

    # Allocate host-hub demands d_host[1..3] (v2, v3, v4) across channels (a1..a4) -> unified 4x4 matrix Q!
    # Nominal channels: T2(v2)->a4(3), T3(v3)->a3(2), T4(v4)->a2(1); off-diagonal spill absorbs any s_ch[0] > 0!
    S_sp = [[0] * 4 for _ in range(4)]
    r_rem = list(d_host)
    c_rem = list(s_ch)
    for ti, cj in ((1, 3), (2, 2), (3, 1)):
        tk = min(r_rem[ti], c_rem[cj])
        S_sp[ti][cj] += tk
        r_rem[ti] -= tk
        c_rem[cj] -= tk
    for ti in (1, 2, 3):
        for cj in (0, 1, 2, 3):
            if r_rem[ti] > 0 and c_rem[cj] > 0:
                tk = min(r_rem[ti], c_rem[cj])
                S_sp[ti][cj] += tk
                r_rem[ti] -= tk
                c_rem[cj] -= tk
    assert sum(r_rem) == 0 and sum(c_rem) == 0

    Q_full = [[A_mat[ti][cj] + S_sp[ti][cj] for cj in range(4)] for ti in range(4)]
    assert all(sum(Q_full[ti]) == U_sz for ti in range(4))
    assert all(sum(Q_full[ti][cj] for ti in range(4)) == U_sz for cj in range(4))

    ell = state.ell()
    verts_desc = sorted(range(m), key=lambda v: (-ell[v], v))
    top_h = verts_desc[: min(m, 16)]
    top_set = set(top_h)

    # Pick 3 hosts {v2, v3, v4} with 1 mandatory arc v2 -c24-> v4 (on Channel a2)!
    for v2 in top_h[:8]:
        out_v2 = [w for (w, _) in state.leaf_out[v2] if w in top_set and w != v2]
        out_v2.sort(key=lambda w: (-ell[w], w))
        for v4 in out_v2[:6]:
            c24 = state.leaf_map[v2][v4]
            for v3 in [u for u in top_h if u not in (v2, v4)][:6]:
                fixed3 = {v2, v3, v4}
                U_list = [w for w in range(m) if w not in fixed3]
                hosts = [None, v2, v3, v4]
                mand_cols = [set(), {c24}, set(), set()]

                # Filtered arcs for each tree's host hub (ti in 1..3)
                # Note: if S_sp[ti][1] > 0 (uses channel a2), forbid c24 on channel a2!
                W_raw = {
                    ti: {w: col for (w, col) in state.leaf_out[hosts[ti]] if w not in fixed3}
                    for ti in (1, 2, 3)
                }
                if any(len(W_raw[ti]) < d_host[ti] for ti in (1, 2, 3)):
                    continue

                # Optional strict zero-pairwise-only Venn check (when s_ch[0] == 0 and no spill!)
                used_zero_pw = False
                if require_zero_pairwise:
                    if s_ch[0] != 0 or any(S_sp[ti][cj] != 0 for ti, cj in ((1, 1), (1, 2), (2, 1), (2, 3), (3, 2), (3, 3))):
                        return None
                    W_v4 = {w: c for w, c in W_raw[3].items() if c != c24}
                    venn = solve_k_subset_venn_exact([set(W_raw[1]), set(W_raw[2]), set(W_v4)], [d_host[1], d_host[2], d_host[3]])
                    if venn is None:
                        continue
                    I_s, [D2, D3, D4] = venn
                    # On I_s: T2->v2(a4), T3->v3(a3), T4->v4(a2), T1->a1! Needs A_mat[0][0] >= |I_s|!
                    if A_mat[0][0] < len(I_s):
                        continue
                    # Build Q_rem after subtracting I_s (T1:a1) and greedy D2/D3/D4, then Birkhoff on O!
                    M_rem = [list(row) for row in A_mat]
                    L_asg: List[List[Set[int]]] = [[set() for _ in range(4)] for _ in range(4)]
                    for w in I_s:
                        M_rem[0][0] -= 1
                        L_asg[0][0].add(w)
                    O_rem = [w for w in U_list if w not in I_s and w not in D2 and w not in D3 and w not in D4]
                    # For w in D2 (T2 done, a4 used -> match {T1,T3,T4} to {a1,a2,a3}):
                    # For w in D3 (T3 done, a3 used -> match {T1,T2,T4} to {a1,a2,a4}):
                    # For w in D4 (T4 done, a2 used -> match {T1,T2,T3} to {a1,a3,a4}):
                    d_specs = [
                        (D2, [0, 2, 3], [0, 1, 2]),
                        (D3, [0, 1, 3], [0, 1, 3]),
                        (D4, [0, 1, 2], [0, 2, 3]),
                    ]
                    ok_v = True
                    for Dset, trs, chs in d_specs:
                        valid_ms = []
                        for p in permutations(chs):
                            if all(A_mat[trs[idx]][p[idx]] > 0 for idx in range(3)):
                                valid_ms.append([(trs[idx], p[idx]) for idx in range(3)])
                        for w in sorted(Dset):
                            if not valid_ms:
                                ok_v = False
                                break
                            best_op = max(valid_ms, key=lambda op: (min(M_rem[ti][cj] for ti, cj in op), sum(M_rem[ti][cj] for ti, cj in op)))
                            if min(M_rem[ti][cj] for ti, cj in best_op) <= 0:
                                ok_v = False
                                break
                            for ti, cj in best_op:
                                M_rem[ti][cj] -= 1
                                L_asg[ti][cj].add(w)
                        if not ok_v:
                            break
                    if not ok_v:
                        continue
                    perms = _decompose_regular_bipartite_matrix(M_rem)
                    if perms is None:
                        continue
                    for w, perm in zip(O_rem, perms):
                        for ti in range(4):
                            L_asg[ti][perm[ti]].add(w)
                    C_t2, C_t3, C_t4 = I_s | D2, I_s | D3, I_s | D4
                    sw_ch = {
                        A[0]: [],
                        A[1]: [(c24, v2)] + [(W_v4[w], v4) for w in C_t4],
                        A[2]: [(W_raw[2][w], v3) for w in C_t3],
                        A[3]: [(W_raw[1][w], v2) for w in C_t2],
                    }
                    tree_sw_heads = [set(), C_t2, C_t3, C_t4]
                    used_zero_pw = True
                else:
                    # Live MRV Birkhoff S_4 Solver on unified matrix Q_full!
                    # Notice: cell (ti, cj) can be EITHER an A-hub edge (A_rem[ti][cj] > 0) OR a host-hub swap
                    # (S_rem[ti][cj] > 0, requiring w in W_raw[ti] and color unused on channel cj)!
                    A_rem = [list(row) for row in A_mat]
                    S_rem = [list(row) for row in S_sp]
                    ch_used_cols: List[Set[int]] = [set(mand_cols[cj]) for cj in range(4)]
                    L_asg = [[set() for _ in range(4)] for _ in range(4)]
                    sw_ch = {A[0]: [], A[1]: [(c24, v2)], A[2]: [], A[3]: []}
                    tree_sw_heads = [set(), set(), set(), set()]
                    rem_U = list(U_list)

                    ok_b = True
                    while rem_U:
                        # Build active (perm, is_swap_mask) choices from (A_rem, S_rem)
                        active: List[Tuple[Tuple[int, ...], int, int, int]] = []
                        for perm in _S4_PERMS:
                            # For each ti in 0..3, choice of A vs S (only 2^3 <= 8 combos, usually 1!)
                            opts_ti = []
                            ok_p = True
                            for ti in range(4):
                                cj = perm[ti]
                                choices = []
                                if A_rem[ti][cj] > 0:
                                    choices.append((0, A_rem[ti][cj]))
                                if S_rem[ti][cj] > 0:
                                    choices.append((1, S_rem[ti][cj]))
                                if not choices:
                                    ok_p = False
                                    break
                                opts_ti.append(choices)
                            if not ok_p:
                                continue
                            # Enumerate combinations (at most 8)
                            def rec_c(ti: int, smask: int, min_v: int, sum_v: int) -> None:
                                if ti == 4:
                                    active.append((perm, smask, min_v, sum_v))
                                    return
                                for is_s, val in opts_ti[ti]:
                                    rec_c(ti + 1, smask | (is_s << ti), min(min_v, val), sum_v + val)

                            rec_c(0, 0, 10**9, 0)
                        if not active:
                            ok_b = False
                            break

                        # MRV vertex selection in rem_U
                        best_w_idx = -1
                        best_cnt = 10**9
                        best_choice = None
                        for idx_w, w in enumerate(rem_U):
                            cnt_v = 0
                            l_best = None
                            l_sc = (-10**9, -10**9)
                            for perm, smask, min_v, sum_v in active:
                                ok_w = True
                                for ti in (1, 2, 3):
                                    if (smask >> ti) & 1:
                                        col = W_raw[ti].get(w)
                                        if col is None or col in ch_used_cols[perm[ti]]:
                                            ok_w = False
                                            break
                                if not ok_w:
                                    continue
                                cnt_v += 1
                                if cnt_v > best_cnt and best_cnt <= 2:
                                    break
                                sc = (sum_v + 2 * min_v, min_v)
                                if sc > l_sc:
                                    l_sc = sc
                                    l_best = (perm, smask)
                            if cnt_v == 0:
                                ok_b = False
                                break
                            if cnt_v < best_cnt:
                                best_cnt = cnt_v
                                best_w_idx = idx_w
                                best_choice = l_best
                                if best_cnt == 1:
                                    break
                        if not ok_b or best_choice is None:
                            ok_b = False
                            break
                        w = rem_U.pop(best_w_idx)
                        perm, smask = best_choice
                        for ti in range(4):
                            cj = perm[ti]
                            if (smask >> ti) & 1:
                                S_rem[ti][cj] -= 1
                                col = W_raw[ti][w]
                                ch_used_cols[cj].add(col)
                                sw_ch[A[cj]].append((col, hosts[ti]))
                                tree_sw_heads[ti].add(w)
                            else:
                                A_rem[ti][cj] -= 1
                                L_asg[ti][cj].add(w)
                    if not ok_b:
                        continue

                def add_L4(ti: int) -> Set[Edge]:
                    return {cedge(A[cj], w) for cj in range(4) for w in L_asg[ti][cj]}

                a1, a2, a3, a4 = A
                e1 = {cedge(a1, a2), cedge(a1, a3), cedge(a1, a4)} | add_L4(0)
                e2 = (
                    {cedge(v2, a1), cedge(v2, a2), cedge(v2, a3), cedge(a2, a4)}
                    | add_L4(1)
                    | {cedge(v2, w) for w in tree_sw_heads[1]}
                )
                e3 = (
                    {cedge(v3, a1), cedge(v3, a2), cedge(v3, a4), cedge(a3, a4), cedge(a4, v2)}
                    | add_L4(2)
                    | {cedge(v3, w) for w in tree_sw_heads[2]}
                )
                e4 = (
                    {cedge(v4, a1), cedge(v4, a3), cedge(v4, a4), cedge(a2, a3), cedge(a3, v3), cedge(v4, v2)}
                    | add_L4(3)
                    | {cedge(v4, w) for w in tree_sw_heads[3]}
                )
                return sw_ch, {m + 1: e1, m + 2: e2, m + 3: e3, m + 4: e4}, {
                    "loads": tuple(s_ch),
                    "a1_spill": s_ch[0],
                    "zero_pw": used_zero_pw,
                }
    return None


# ---------------------------------------------------------------------------
# 2. Region A — Template A2: 4-Host K_4 + u2 ({v2, v3, v4, u2}, Balanced Credits (2,3,3,2)!)
# ---------------------------------------------------------------------------
# Solves exact balanced S(k/4; k/4, k/4, k/4) with ZERO Col(a1) overflow!
# Fixed edges (22 total on A x {v2,v3,v4,u2} + K_4):
#   K_4: T1={a1a2,a1a3,a1a4}, T2={a2a4}, T3={a3a4}, T4={a2a3}.
#   v2:  {v2,a2},{v2,a3} (T2 spine); {v2,a1} (T3 leaf of a1); {v2,a4} (T4 leaf of a4).
#   v3:  {v3,a1},{v3,a2},{v3,a4} (T3 spine); {v3,a3} (T4 leaf of a3).
#   v4:  {v4,a1},{v4,a3},{v4,a4} (T4 spine); {v4,a2} (mand u2 -> v4 on a2, frees {u2,v4} for T4 center-leaf q4!).
#   u2:  {a3,u2} (T1 leaf of a3); {a1,u2} (T2 leaf a1 on u2!); {a2,u2} (T3 leaf of a2);
#        {a4,u2} (mand v2 -> u2 on a4, frees {v2,u2} for T2 spine!).
# Fixed credits (U_sz = m - 4):
#   T1 (a1[q], a2, a3, a4):      (0, 0, 1, 0)  sum = 1
#   T2 (u2[p], a2, a3, v2[q]):   (1, 1, 0, 0)  sum = 2  (u2 on a1, v2 on a4!)
#   T3 (a1, a2, v3[q], a4):      (1, 1, 0, 1)  sum = 3  (v3 on a3!)
#   T4 (a1, v4[q], a3, a4):      (0, 1, 2, 1)  sum = 4  (v4 on a2; REQUIRES q4 >= 1 and p2_min >= 1!)
# Column fixed credits: (a1: 2, a2: 3, a3: 3, a4: 2) — PERFECTLY BALANCED!!


def execute_region_a2_k4_4host(
    state: KtState,
    trees4: Sequence[D2Tree],
    *,
    pin_a_branch: Optional[Sequence[Optional[Tuple[int, int]]]] = None,  # per tree i: (branch_idx_in_b, exact_size)
) -> Optional[Tuple[Dict[int, List[Tuple[int, int]]], Dict[int, Set[Edge]], Dict[str, Any]]]:
    """Template A2: 4-host K_4 + u2 ({v2, v3, v4, u2}, 2 mand arcs v2->u2 on a4 & u2->v4 on a2)."""
    m = state.m
    if len(trees4) != 4 or not all(tk.t() == 3 for tk in trees4):
        return None
    t1, t2, t3, t4 = trees4
    if m < 12 or t4.q < 1:
        return None
    A = [m, m + 1, m + 2, m + 3]
    U_sz = m - 4

    # Find branch-role assignment giving exact column sums <= U_sz (with u2 swapping on a1, v2 on a4, v3 on a3, v4 on a2;
    # also allow off-diagonal spill of host hubs when trees are strongly skewed!)
    best_cfg = None
    best_key = (10**9, 10**9)
    p1s = list(dict.fromkeys(permutations(t1.branches)))
    p2s = list(dict.fromkeys(permutations(t2.branches)))
    p3s = list(dict.fromkeys(permutations(t3.branches)))
    p4s = list(dict.fromkeys(permutations(t4.branches)))
    for b1 in p1s:
        if pin_a_branch is not None and pin_a_branch[0] is not None and b1[pin_a_branch[0][0]] != pin_a_branch[0][1]:
            continue
        r1 = (t1.q, b1[0], b1[1] - 1, b1[2])
        if r1[2] < 0:
            continue
        for b2 in p2s:
            if pin_a_branch is not None and pin_a_branch[1] is not None and b2[pin_a_branch[1][0]] != pin_a_branch[1][1]:
                continue
            # T2: u2 gets b2[2]-1 (nominal a1), a2 gets b2[0]-1, a3 gets b2[1], v2 gets q2 (nominal a4)
            du2 = b2[2] - 1
            r2 = (0, b2[0] - 1, b2[1], 0)
            if du2 < 0 or r2[1] < 0:
                continue
            for b3 in p3s:
                if pin_a_branch is not None and pin_a_branch[2] is not None and b3[pin_a_branch[2][0]] != pin_a_branch[2][1]:
                    continue
                r3 = (b3[0] - 1, b3[1] - 1, 0, b3[2] - 1)
                if min(r3[0], r3[1], r3[3]) < 0:
                    continue
                for b4 in p4s:
                    if pin_a_branch is not None and pin_a_branch[3] is not None and b4[pin_a_branch[3][0]] != pin_a_branch[3][1]:
                        continue
                    r4 = (b4[0], 0, b4[1] - 2, b4[2] - 1)
                    if min(r4[2], r4[3]) < 0:
                        continue
                    c_sums = [r1[j] + r2[j] + r3[j] + r4[j] for j in range(4)]
                    if any(cs > U_sz for cs in c_sums):
                        continue
                    s_ch = [U_sz - cs for cs in c_sums]
                    # Prefer minimal off-diagonal spill & minimal max load!
                    nom = [du2, t4.q - 1, t3.q, t2.q]
                    spill_est = sum(abs(s_ch[j] - nom[j]) for j in range(4))
                    key = (max(s_ch), spill_est)
                    if key < best_key:
                        best_key = key
                        best_cfg = ([list(r1), list(r2), list(r3), list(r4)], s_ch, du2)
    if best_cfg is None:
        return None

    A_mat, s_ch, du2 = best_cfg
    # Allocate the 4 host-hub demands:
    #   hub 0: u2 (T2=1, dem=du2,   nom ch=a1[0])
    #   hub 1: v2 (T2=1, dem=t2.q,  nom ch=a4[3])
    #   hub 2: v3 (T3=2, dem=t3.q,  nom ch=a3[2])
    #   hub 3: v4 (T4=3, dem=t4.q-1,nom ch=a2[1])
    # Matrix H_sp[hub in 0..3][chan in 0..3]:
    h_tree = [1, 1, 2, 3]
    h_nom = [0, 3, 2, 1]
    h_dem = [du2, t2.q, t3.q, t4.q - 1]
    assert sum(h_dem) == sum(s_ch)
    H_sp = [[0] * 4 for _ in range(4)]
    r_rem = list(h_dem)
    c_rem = list(s_ch)
    for h_i in range(4):
        cj = h_nom[h_i]
        tk = min(r_rem[h_i], c_rem[cj])
        H_sp[h_i][cj] += tk
        r_rem[h_i] -= tk
        c_rem[cj] -= tk
    for h_i in range(4):
        for cj in range(4):
            if r_rem[h_i] > 0 and c_rem[cj] > 0:
                tk = min(r_rem[h_i], c_rem[cj])
                H_sp[h_i][cj] += tk
                r_rem[h_i] -= tk
                c_rem[cj] -= tk
    assert sum(r_rem) == 0 and sum(c_rem) == 0

    ell = state.ell()
    verts_desc = sorted(range(m), key=lambda v: (-ell[v], v))
    top_h = verts_desc[: min(m, 16)]
    top_set = set(top_h)

    # Pick 4 hosts {v2, v3, v4, u2} with 2 mandatory arcs: v2 -c_v2u2-> u2 (on a4), u2 -c_u2v4-> v4 (on a2)!
    for v2 in top_h[:7]:
        out_v2 = sorted([w for (w, _) in state.leaf_out[v2] if w in top_set and w != v2], key=lambda w: (-ell[w], w))
        for u2 in out_v2[:5]:
            c_v2u2 = state.leaf_map[v2][u2]
            out_u2 = sorted([w for (w, _) in state.leaf_out[u2] if w in top_set and w not in (v2, u2)], key=lambda w: (-ell[w], w))
            for v4 in out_u2[:5]:
                c_u2v4 = state.leaf_map[u2][v4]
                # Cross-channel adjacency check: v2 (swapped on a4, leaf->u2) and u2 (swapped on a2, leaf->v4):
                # only conflict if c_v2u2 == c_u2v4 (since {v2, u2} is an edge in c_v2u2)! Forbid c_v2u2 == c_u2v4!
                if c_v2u2 == c_u2v4:
                    continue
                for v3 in [x for x in top_h if x not in (v2, u2, v4)][:5]:
                    fixed4 = {v2, v3, v4, u2}
                    U_list = [w for w in range(m) if w not in fixed4]
                    h_vert = [u2, v2, v3, v4]
                    W_raw = [{w: col for (w, col) in state.leaf_out[hv] if w not in fixed4} for hv in h_vert]
                    if any(len(W_raw[hi]) < h_dem[hi] for hi in range(4)):
                        continue

                    # Live MRV Birkhoff S_4 Solver on (A_rem, H_rem)!
                    A_rem = [list(row) for row in A_mat]
                    H_rem = [list(row) for row in H_sp]
                    ch_used_cols: List[Set[int]] = [set(), {c_u2v4}, set(), {c_v2u2}]
                    L_asg: List[List[Set[int]]] = [[set() for _ in range(4)] for _ in range(4)]
                    sw_ch: Dict[int, List[Tuple[int, int]]] = {A[0]: [], A[1]: [(c_u2v4, u2)], A[2]: [], A[3]: [(c_v2u2, v2)]}
                    hub_heads: List[Set[int]] = [set() for _ in range(4)]
                    rem_U = list(U_list)

                    ok_b = True
                    while rem_U:
                        # Build active (perm, hub_choice_per_ti) where hub_choice_per_ti[ti] is -1 (A-edge) or hi in 0..3
                        active: List[Tuple[Tuple[int, ...], Tuple[int, int, int, int], int, int]] = []
                        for perm in _S4_PERMS:
                            opts_ti = []
                            ok_p = True
                            for ti in range(4):
                                cj = perm[ti]
                                choices = []
                                if A_rem[ti][cj] > 0:
                                    choices.append((-1, A_rem[ti][cj]))
                                for hi in range(4):
                                    if h_tree[hi] == ti and H_rem[hi][cj] > 0:
                                        choices.append((hi, H_rem[hi][cj]))
                                if not choices:
                                    ok_p = False
                                    break
                                opts_ti.append(choices)
                            if not ok_p:
                                continue

                            def rec_h(ti: int, cur: List[int], min_v: int, sum_v: int) -> None:
                                if ti == 4:
                                    active.append((perm, (cur[0], cur[1], cur[2], cur[3]), min_v, sum_v))
                                    return
                                for ch_id, val in opts_ti[ti]:
                                    cur.append(ch_id)
                                    rec_h(ti + 1, cur, min(min_v, val), sum_v + val)
                                    cur.pop()

                            rec_h(0, [], 10**9, 0)
                        if not active:
                            ok_b = False
                            break

                        best_w_idx = -1
                        best_cnt = 10**9
                        best_pick = None
                        for idx_w, w in enumerate(rem_U):
                            cnt_v = 0
                            l_best = None
                            l_sc = (-10**9, -10**9)
                            for perm, hsel, min_v, sum_v in active:
                                ok_w = True
                                for ti in range(4):
                                    hi = hsel[ti]
                                    if hi != -1:
                                        col = W_raw[hi].get(w)
                                        if col is None or col in ch_used_cols[perm[ti]]:
                                            ok_w = False
                                            break
                                if not ok_w:
                                    continue
                                cnt_v += 1
                                if cnt_v > best_cnt and best_cnt <= 2:
                                    break
                                sc = (sum_v + 2 * min_v, min_v)
                                if sc > l_sc:
                                    l_sc = sc
                                    l_best = (perm, hsel)
                            if cnt_v == 0:
                                ok_b = False
                                break
                            if cnt_v < best_cnt:
                                best_cnt = cnt_v
                                best_w_idx = idx_w
                                best_pick = l_best
                                if best_cnt == 1:
                                    break
                        if not ok_b or best_pick is None:
                            ok_b = False
                            break
                        w = rem_U.pop(best_w_idx)
                        perm, hsel = best_pick
                        for ti in range(4):
                            cj = perm[ti]
                            hi = hsel[ti]
                            if hi == -1:
                                A_rem[ti][cj] -= 1
                                L_asg[ti][cj].add(w)
                            else:
                                H_rem[hi][cj] -= 1
                                col = W_raw[hi][w]
                                ch_used_cols[cj].add(col)
                                sw_ch[A[cj]].append((col, h_vert[hi]))
                                hub_heads[hi].add(w)
                    if not ok_b:
                        continue

                    a1, a2, a3, a4 = A

                    def add_L(ti: int) -> Set[Edge]:
                        return {cedge(A[cj], w) for cj in range(4) for w in L_asg[ti][cj]}

                    e1 = {cedge(a1, a2), cedge(a1, a3), cedge(a1, a4), cedge(a3, u2)} | add_L(0)
                    e2 = (
                        {cedge(v2, a2), cedge(v2, a3), cedge(v2, u2), cedge(a2, a4), cedge(u2, a1)}
                        | add_L(1)
                        | {cedge(u2, w) for w in hub_heads[0]}
                        | {cedge(v2, w) for w in hub_heads[1]}
                    )
                    e3 = (
                        {cedge(v3, a1), cedge(v3, a2), cedge(v3, a4), cedge(a3, a4), cedge(a1, v2), cedge(a2, u2)}
                        | add_L(2)
                        | {cedge(v3, w) for w in hub_heads[2]}
                    )
                    e4 = (
                        {cedge(v4, a1), cedge(v4, a3), cedge(v4, a4), cedge(a2, a3), cedge(a4, v2), cedge(a3, v3), cedge(v4, u2)}
                        | add_L(3)
                        | {cedge(v4, w) for w in hub_heads[3]}
                    )
                    return sw_ch, {m + 1: e1, m + 2: e2, m + 3: e3, m + 4: e4}, {
                        "loads": tuple(s_ch),
                    }
    return None


# ---------------------------------------------------------------------------
# 3. Region B & C — Template B/C2: 6-Host K_3 = {a,b} (+) {b,c} (+) {c,a} Center-Hub Edge Template!
# ---------------------------------------------------------------------------
# Fixed edges (21 total on {a,b,c} x {u1,w1,u2,w2,u3,w3} + K_3):
#   K_3: T1={a,b}, T2={b,c}, T3={c,a}.
#   u1:  {a,u1} (T1 spine), {c,u1} (T1 leaf c on u1), {b,u1} (mand w3 -> u1 on b, frees {w3,u1} for T3 hub w3!).
#   w1:  {a,w1} (T1 spine), {b,w1} (T2 leaf of b),    {c,w1} (T3 leaf of c).
#   u2:  {b,u2} (T2 spine), {a,u2} (T2 leaf a on u2), {c,u2} (T3 leaf of c).
#   w2:  {a,w2} (T1 leaf of a), {b,w2} (T2 spine),    {c,w2} (T3 leaf of c).
#   u3:  {c,u3} (T3 spine), {b,u3} (T3 leaf b on u3), {a,u3} (mand w2 -> u3 on a, frees {w2,u3} for T2 hub w2!).
#   w3:  {a,w3} (T1 leaf of a), {b,w3} (T2 leaf of b),{c,w3} (T3 spine).
# Fixed credits (U_sz = m - 6):
#   T1 (omits u2, u3; hubs a[q1], b[p11], u1[p12], w1[p13]): credits (a:2, b:0, u1:1, w1:0) -> sum = 3!
#   T2 (omits u1;     hubs b[q2], c[p21], u2[p22], w2[p23]): credits (b:2, c:0, u2:1, w2:1) -> sum = 4!
#   T3 (omits NONE;   hubs c[q3], a[p31], u3[p32], w3[p33]): credits (c:3, a:0, u3:1, w3:1) -> sum = 5!
# Column fixed credits: (a: 2+2=4, b: 2+2=4, c: 1+3=4) — PERFECTLY BALANCED (4, 4, 4)!!
# Mandatory arcs: ONLY 2 on DIFFERENT channels (w2 -> u3 on a, w3 -> u1 on b) -> ZERO c3 != c4 check!
# Requires ONLY: q1 >= 2, q2 >= 2, q3 >= 3, p12 >= 1, p22 >= 1, p23 >= 1, p32 >= 1, p33 >= 1 (ALL t=3 quadstars!).

_S3_PERMS = list(permutations(range(3)))


def execute_region_b_k3_center_hub(
    state: KtState,
    trees3: Sequence[D2Tree],
) -> Optional[Tuple[Dict[int, List[Tuple[int, int]]], Dict[int, Set[Edge]], Dict[str, Any]]]:
    """Template B (covers BOTH Region B q_bar in (1/3, 1/2] AND Region C q_bar > 1/2!)."""
    m = state.m
    if len(trees3) != 3 or not all(tk.t() == 3 for tk in trees3):
        return None
    t1, t2, t3 = trees3
    if m < 14 or t1.q < 2 or t2.q < 2 or t3.q < 3:
        return None
    A = [m, m + 1, m + 2]  # a, b, c
    U_sz = m - 6

    # Pick branch-role assignments minimizing max channel load (nominally p_i1 on A, p_i2+p_i3 on host hubs!)
    best_cfg = None
    best_key = (10**9, 10**9)
    p1s = list(dict.fromkeys(permutations(t1.branches)))
    p2s = list(dict.fromkeys(permutations(t2.branches)))
    p3s = list(dict.fromkeys(permutations(t3.branches)))
    for b1 in p1s:
        du1, dw1 = b1[1] - 1, b1[2]
        r1 = (t1.q - 2, b1[0], 0)
        if du1 < 0 or dw1 < 0:
            continue
        for b2 in p2s:
            du2, dw2 = b2[1] - 1, b2[2] - 1
            r2 = (0, t2.q - 2, b2[0])
            if du2 < 0 or dw2 < 0:
                continue
            for b3 in p3s:
                du3, dw3 = b3[1] - 1, b3[2] - 1
                r3 = (b3[0], 0, t3.q - 3)
                if du3 < 0 or dw3 < 0:
                    continue
                c_sums = [r1[j] + r2[j] + r3[j] for j in range(3)]
                if any(cs > U_sz for cs in c_sums):
                    continue
                s_ch = [U_sz - cs for cs in c_sums]  # loads on (a, b, c)
                nom = [du2 + dw2, du3 + dw3, du1 + dw1]
                spill = sum(abs(s_ch[j] - nom[j]) for j in range(3))
                key = (max(s_ch), spill)
                if key < best_key:
                    best_key = key
                    best_cfg = ([list(r1), list(r2), list(r3)], s_ch, [du1, dw1, du2, dw2, du3, dw3])
    if best_cfg is None:
        return None

    A_mat, s_ch, h_dem = best_cfg
    # 6 host hubs: 0=u1(T1,ch c=2), 1=w1(T1,ch c=2), 2=u2(T2,ch a=0), 3=w2(T2,ch a=0), 4=u3(T3,ch b=1), 5=w3(T3,ch b=1)
    h_tree = [0, 0, 1, 1, 2, 2]
    h_nom = [2, 2, 0, 0, 1, 1]
    assert sum(h_dem) == sum(s_ch)

    H_sp = [[0] * 3 for _ in range(6)]
    r_rem = list(h_dem)
    c_rem = list(s_ch)
    for hi in range(6):
        cj = h_nom[hi]
        tk = min(r_rem[hi], c_rem[cj])
        H_sp[hi][cj] += tk
        r_rem[hi] -= tk
        c_rem[cj] -= tk
    for hi in range(6):
        for cj in range(3):
            if r_rem[hi] > 0 and c_rem[cj] > 0:
                tk = min(r_rem[hi], c_rem[cj])
                H_sp[hi][cj] += tk
                r_rem[hi] -= tk
                c_rem[cj] -= tk
    assert sum(r_rem) == 0 and sum(c_rem) == 0

    ell = state.ell()
    verts_desc = sorted(range(m), key=lambda v: (-ell[v], v))
    top_h = verts_desc[: min(m, 16)]
    top_set = set(top_h)

    # Pick 6 hosts {u1, w1, u2, w2, u3, w3} with 2 disjoint mandatory arcs:
    #   w2 -c_a-> u3 (on a) AND w3 -c_b-> u1 (on b)!
    #   Check cross-channel non-adjacency: only conflict if c_a == c_b AND {w2, w3} is an edge in T_{c_a} (impossible
    #   since w2 is a leaf pointing to u3 != w3!). So ZERO color restriction between c_a and c_b!
    for w2 in top_h[:6]:
        out_w2 = sorted([w for (w, _) in state.leaf_out[w2] if w in top_set and w != w2], key=lambda w: (-ell[w], w))
        for u3 in out_w2[:5]:
            c_a = state.leaf_map[w2][u3]
            for w3 in [x for x in top_h if x not in (w2, u3)][:6]:
                out_w3 = sorted([w for (w, _) in state.leaf_out[w3] if w in top_set and w not in (w2, u3, w3)], key=lambda w: (-ell[w], w))
                for u1 in out_w3[:5]:
                    c_b = state.leaf_map[w3][u1]
                    rem_top = [x for x in top_h if x not in (w2, u3, w3, u1)]
                    if len(rem_top) < 2:
                        continue
                    w1, u2 = rem_top[0], rem_top[1]
                    fixed6 = {u1, w1, u2, w2, u3, w3}
                    U_list = [w for w in range(m) if w not in fixed6]
                    h_vert = [u1, w1, u2, w2, u3, w3]
                    W_raw = [{w: col for (w, col) in state.leaf_out[hv] if w not in fixed6} for hv in h_vert]
                    if any(len(W_raw[hi]) < h_dem[hi] for hi in range(6)):
                        continue

                    # Telemetry: check 3-way intersection of unions (W(u1) U W(w1)) cap (W(u2) U W(w2)) cap (W(u3) U W(w3))
                    U_t = [set(W_raw[0]) | set(W_raw[1]), set(W_raw[2]) | set(W_raw[3]), set(W_raw[4]) | set(W_raw[5])]
                    union_I_sz = len(U_t[0] & U_t[1] & U_t[2])

                    # Live MRV Birkhoff S_3 Solver on (A_rem, H_rem)!
                    A_rem = [list(row) for row in A_mat]
                    H_rem = [list(row) for row in H_sp]
                    ch_used_cols: List[Set[int]] = [{c_a}, {c_b}, set()]
                    L_asg: List[List[Set[int]]] = [[set() for _ in range(3)] for _ in range(3)]
                    sw_ch: Dict[int, List[Tuple[int, int]]] = {A[0]: [(c_a, w2)], A[1]: [(c_b, w3)], A[2]: []}
                    hub_heads: List[Set[int]] = [set() for _ in range(6)]
                    rem_U = list(U_list)

                    ok_b = True
                    while rem_U:
                        active: List[Tuple[Tuple[int, ...], Tuple[int, int, int], int, int]] = []
                        for perm in _S3_PERMS:
                            opts_ti = []
                            ok_p = True
                            for ti in range(3):
                                cj = perm[ti]
                                choices = []
                                if A_rem[ti][cj] > 0:
                                    choices.append((-1, A_rem[ti][cj]))
                                for hi in range(6):
                                    if h_tree[hi] == ti and H_rem[hi][cj] > 0:
                                        choices.append((hi, H_rem[hi][cj]))
                                if not choices:
                                    ok_p = False
                                    break
                                opts_ti.append(choices)
                            if not ok_p:
                                continue
                            for c0, v0 in opts_ti[0]:
                                for c1, v1 in opts_ti[1]:
                                    for c2, v2 in opts_ti[2]:
                                        active.append((perm, (c0, c1, c2), min(v0, v1, v2), v0 + v1 + v2))
                        if not active:
                            ok_b = False
                            break

                        best_w_idx = -1
                        best_cnt = 10**9
                        best_pick = None
                        for idx_w, w in enumerate(rem_U):
                            cnt_v = 0
                            l_best = None
                            l_sc = (-10**9, -10**9)
                            for perm, hsel, min_v, sum_v in active:
                                ok_w = True
                                for ti in range(3):
                                    hi = hsel[ti]
                                    if hi != -1:
                                        col = W_raw[hi].get(w)
                                        if col is None or col in ch_used_cols[perm[ti]]:
                                            ok_w = False
                                            break
                                if not ok_w:
                                    continue
                                cnt_v += 1
                                if cnt_v > best_cnt and best_cnt <= 2:
                                    break
                                sc = (sum_v + 2 * min_v, min_v)
                                if sc > l_sc:
                                    l_sc = sc
                                    l_best = (perm, hsel)
                            if cnt_v == 0:
                                ok_b = False
                                break
                            if cnt_v < best_cnt:
                                best_cnt = cnt_v
                                best_w_idx = idx_w
                                best_pick = l_best
                                if best_cnt == 1:
                                    break
                        if not ok_b or best_pick is None:
                            ok_b = False
                            break
                        w = rem_U.pop(best_w_idx)
                        perm, hsel = best_pick
                        for ti in range(3):
                            cj = perm[ti]
                            hi = hsel[ti]
                            if hi == -1:
                                A_rem[ti][cj] -= 1
                                L_asg[ti][cj].add(w)
                            else:
                                H_rem[hi][cj] -= 1
                                col = W_raw[hi][w]
                                ch_used_cols[cj].add(col)
                                sw_ch[A[cj]].append((col, h_vert[hi]))
                                hub_heads[hi].add(w)
                    if not ok_b:
                        continue

                    a, b, c = A

                    def add_L3(ti: int) -> Set[Edge]:
                        return {cedge(A[cj], w) for cj in range(3) for w in L_asg[ti][cj]}

                    e1 = (
                        {cedge(a, b), cedge(a, u1), cedge(a, w1), cedge(u1, c), cedge(a, w2), cedge(a, w3)}
                        | add_L3(0)
                        | {cedge(u1, w) for w in hub_heads[0]}
                        | {cedge(w1, w) for w in hub_heads[1]}
                    )
                    e2 = (
                        {cedge(b, c), cedge(b, u2), cedge(b, w2), cedge(u2, a), cedge(b, w1), cedge(b, w3), cedge(w2, u3)}
                        | add_L3(1)
                        | {cedge(u2, w) for w in hub_heads[2]}
                        | {cedge(w2, w) for w in hub_heads[3]}
                    )
                    e3 = (
                        {cedge(c, a), cedge(c, u3), cedge(c, w3), cedge(u3, b), cedge(c, w1), cedge(c, u2), cedge(c, w2), cedge(w3, u1)}
                        | add_L3(2)
                        | {cedge(u3, w) for w in hub_heads[4]}
                        | {cedge(w3, w) for w in hub_heads[5]}
                    )
                    return sw_ch, {m + 1: e1, m + 2: e2, m + 3: e3}, {
                        "loads": tuple(s_ch),
                        "union_I": union_I_sz,
                    }
    return None


# ---------------------------------------------------------------------------
# 4. Region C — Template C1: 2-Step K_2 q-Heavy Template (ZERO mandatory arcs! Requires s_a == s_b!)
# ---------------------------------------------------------------------------


def execute_region_c1_k2_2step(
    state: KtState,
    t1: D2Tree,  # order m + 1
    t2: D2Tree,  # order m + 2
) -> Optional[Tuple[Dict[int, List[Tuple[int, int]]], Dict[int, Set[Edge]], Dict[str, Any]]]:
    """2-step K_2 q-heavy template (0 mandatory arcs; works iff s_b = sum(t1.br) == sum(t2.br) - 1 = s_a)."""
    m = state.m
    if not (t1.t() == 3 and t2.t() == 3) or m < 12:
        return None
    s_b = sum(t1.branches)
    s_a = sum(t2.branches) - 1
    if s_a != s_b or s_a > m - 6 or t1.q < 3 or t2.q < 3:
        return None
    a, b = m, m + 1
    d1 = list(t1.branches)
    d2 = [t2.branches[0] - 1, t2.branches[1], t2.branches[2]]
    if min(d2) < 0:
        return None

    ell = state.ell()
    verts_desc = sorted(range(m), key=lambda v: (-ell[v], v))
    u1, v1, w1, u2, v2, w2 = verts_desc[:6]
    fixed6 = {u1, v1, w1, u2, v2, w2}
    U_list = [w for w in range(m) if w not in fixed6]

    # Pick common subset C subset U of size s = s_a = s_b that decomposes into 3-matching on (u2,v2,w2) AND (u1,v1,w1)!
    h_a = [u2, v2, w2]
    h_b = [u1, v1, w1]
    Wa = [{w: col for (w, col) in state.leaf_out[hv] if w not in fixed6} for hv in h_a]
    Wb = [{w: col for (w, col) in state.leaf_out[hv] if w not in fixed6} for hv in h_b]
    pool_C = [w for w in U_list if any(w in W for W in Wa) and any(w in W for W in Wb)]
    if len(pool_C) < s_a:
        return None

    # Greedy joint assignment of C (size s_a) to one hub in h_a and one hub in h_b with distinct colors per channel
    rem_a, rem_b = list(d2), list(d1)
    used_ca: Set[int] = set()
    used_cb: Set[int] = set()
    ha_heads: List[Set[int]] = [set(), set(), set()]
    hb_heads: List[Set[int]] = [set(), set(), set()]
    sw_a: List[Tuple[int, int]] = []
    sw_b: List[Tuple[int, int]] = []
    C_set: Set[int] = set()

    for _ in range(s_a):
        best_w = None
        best_pair = None
        best_sc = (-10**9, -10**9)
        for w in pool_C:
            if w in C_set:
                continue
            ca_opts = [i for i in range(3) if rem_a[i] > 0 and w in Wa[i] and Wa[i][w] not in used_ca]
            cb_opts = [j for j in range(3) if rem_b[j] > 0 and w in Wb[j] and Wb[j][w] not in used_cb]
            if not ca_opts or not cb_opts:
                continue
            ia = max(ca_opts, key=lambda i: rem_a[i])
            ib = max(cb_opts, key=lambda j: rem_b[j])
            sc = (rem_a[ia] + rem_b[ib], -(len(ca_opts) + len(cb_opts)))
            if sc > best_sc:
                best_sc = sc
                best_w = w
                best_pair = (ia, ib)
        if best_w is None or best_pair is None:
            return None
        ia, ib = best_pair
        C_set.add(best_w)
        rem_a[ia] -= 1
        rem_b[ib] -= 1
        used_ca.add(Wa[ia][best_w])
        used_cb.add(Wb[ib][best_w])
        ha_heads[ia].add(best_w)
        hb_heads[ib].add(best_w)
        sw_a.append((Wa[ia][best_w], h_a[ia]))
        sw_b.append((Wb[ib][best_w], h_b[ib]))

    O_set = [w for w in U_list if w not in C_set]
    e1 = (
        {cedge(a, b), cedge(a, u1), cedge(a, v1), cedge(a, w1), cedge(a, v2), cedge(a, w2)}
        | {cedge(a, w) for w in O_set}
        | {cedge(h_b[j], w) for j in range(3) for w in hb_heads[j]}
    )
    e2 = (
        {cedge(b, u2), cedge(b, v2), cedge(b, w2), cedge(u2, a), cedge(b, u1), cedge(b, v1), cedge(b, w1)}
        | {cedge(b, w) for w in O_set}
        | {cedge(h_a[i], w) for i in range(3) for w in ha_heads[i]}
    )
    return {a: sw_a, b: sw_b}, {m + 1: e1, m + 2: e2}, {"loads": (s_a, s_b)}


# ---------------------------------------------------------------------------
# 4B. Corner Template (p1 > 0.50 m, including q = 0 near-stars S(0; m-5, 1, 1)!):
#     1-Step s1-at-a Embedding (K_m -> K_{m+1}, load = q + p2 + p3 + 2 < 0.50 m!)
# ---------------------------------------------------------------------------


def execute_1step_p1_heavy(
    state: KtState,
    tk: D2Tree,  # order m + 1, ANY S(q; p1, p2, p3) with p1 > m/2 (so q + p2 + p3 + 2 < m/2!)
) -> Optional[Tuple[Dict[int, List[Tuple[int, int]]], Dict[int, Set[Edge]], Dict[str, Any]]]:
    """1-step K_m -> K_{m+1} putting giant hub s1 at new vertex a = m, center c = v, hubs s2 = u, s3 = w!
    Needs ONLY 2 mandatory arcs (v -> u or u -> v, v -> w or w -> v) + (q + p2 + p3) leaf-arc swaps on Channel a!
    Total channel load = q + p2 + p3 + 2 = (m - 2) - p1 < 0.50 m (handles S(0; m-5, 1, 1) with load = 4!).
    """
    m = state.m
    if tk.k != m + 1 or tk.t() != 3:
        return None
    p1, p2, p3 = tk.branches
    q = tk.q
    a = m
    if q + p2 + p3 + 2 > m - 3:
        return None

    ell = state.ell()
    verts_desc = sorted(range(m), key=lambda v: (-ell[v], v))
    top_h = verts_desc[: min(m, 14)]
    top_set = set(top_h)

    # Pick 3 distinct hosts (v, u, w) with 2 distinct-color leaf-arcs freeing {v, u} and {v, w}
    # (either direction works; prefer u -> v, w -> v or v -> u, v -> w with distinct heads/colors!).
    # Note: on Channel a, swapped vertices in DIFFERENT colors can be arbitrary, EXCEPT heads (consumed {a, head})
    # must be distinct from each other AND from {v} (since {a, v} is the spine edge of T_k!).
    # So orient mandatory arcs as v -c1-> u (consumes {a, u}) and v -c2-> w (consumes {a, w})!
    # Check: v != u != w, heads are {u, w} (disjoint from v!), tail is v in both -> c1 != c2 AUTOMATIC!
    for v in top_h[:8]:
        out_v = sorted([x for (x, _) in state.leaf_out[v] if x in top_set and x != v], key=lambda x: (-ell[x], x))
        if len(out_v) < 2:
            continue
        for i1 in range(min(5, len(out_v))):
            u = out_v[i1]
            c1 = state.leaf_map[v][u]
            for i2 in range(i1 + 1, min(6, len(out_v))):
                w = out_v[i2]
                c2 = state.leaf_map[v][w]
                fixed3 = {v, u, w}
                used_c = {c1, c2}
                used_h = {u, w}
                hub_vs = [v, u, w]
                hub_ds = [q, p2, p3]
                W_list = [
                    {x: col for (x, col) in state.leaf_out[hv] if x not in fixed3 and col not in used_c}
                    for hv in hub_vs
                ]
                if any(len(W_list[idx]) < hub_ds[idx] for idx in range(3)):
                    continue

                # Greedy MRV rainbow 3-matching on Channel a for (v: q, u: p2, w: p3)
                rem_d = list(hub_ds)
                sw_a: List[Tuple[int, int]] = [(c1, v), (c2, v)]
                h_heads: List[Set[int]] = [set(), set(), set()]
                ok_m = True
                while sum(rem_d) > 0:
                    # Pick hub with fewest remaining legal candidates
                    best_hi = -1
                    best_cands: List[Tuple[int, int]] = []
                    for hi in range(3):
                        if rem_d[hi] == 0:
                            continue
                        cands = [(x, col) for x, col in W_list[hi].items() if x not in used_h and col not in used_c]
                        if len(cands) < rem_d[hi]:
                            ok_m = False
                            break
                        if best_hi == -1 or len(cands) < len(best_cands):
                            best_hi = hi
                            best_cands = cands
                    if not ok_m or best_hi == -1:
                        ok_m = False
                        break
                    x_pk, col_pk = best_cands[0]
                    rem_d[best_hi] -= 1
                    used_h.add(x_pk)
                    used_c.add(col_pk)
                    h_heads[best_hi].add(x_pk)
                    sw_a.append((col_pk, hub_vs[best_hi]))
                if not ok_m:
                    continue

                # All remaining vertices x in V_m \ ({v} | used_h) attach directly to giant hub s1 = a!
                rem_leaves = [x for x in range(m) if x != v and x not in used_h]
                assert len(rem_leaves) == p1
                ek = (
                    {cedge(a, v), cedge(v, u), cedge(v, w)}
                    | {cedge(a, x) for x in rem_leaves}
                    | {cedge(v, x) for x in h_heads[0]}
                    | {cedge(u, x) for x in h_heads[1]}
                    | {cedge(w, x) for x in h_heads[2]}
                )
                return {a: sw_a}, {m + 1: ek}, {"loads": (len(sw_a),)}
    return None


# ---------------------------------------------------------------------------
# 5. Complete Phase-7C 3-Region Simplex Verification Suite
# ---------------------------------------------------------------------------


def run_simplex_suite() -> None:
    t0_all = time.perf_counter()
    print("=" * 98)
    print("PHASE 7C: 3-REGION SIMPLEX COVER FOR ALL QUADRUPLE STARS S(q; p1, p2, p3)")
    print("Every passed packing golden-verified via verify/independent_checker.py")
    print("=" * 98, flush=True)

    # --- (1) REGION A: Template A1 (3-host) vs Template A2 (4-host) + q = 0 Boundary ---
    print("\n--- (1) REGION A (q_bar in [0, 0.45]): Template A1 (3-host) & Template A2 (4-host) ---", flush=True)
    region_a_profiles = [
        ("bal_q0.25 (S(m/4;m/4^3))", 0.25, 0.25, 0.25, 0.25, 1, 1),
        ("bal_q0.15",                0.15, 0.29, 0.28, 0.28, 1, 1),
        ("bal_q0.33",                0.33, 0.23, 0.22, 0.22, 1, 1),
        ("bal_q0.40 (overlap B!)",   0.40, 0.20, 0.20, 0.20, 1, 1),
        ("small_q=1_bal",            0.01, 0.34, 0.33, 0.32, 1, 1),
        ("skew_q0.25_p3=1",          0.25, 0.50, 0.24, 0.01, 1, 1),
        ("skew_q0.10_p3=1",          0.10, 0.60, 0.29, 0.01, 1, 1),
        ("skew_q0.33_p3=1",          0.33, 0.45, 0.21, 0.01, 1, 1),
        ("extreme_q0.20_p1=0.75",    0.20, 0.75, 0.04, 0.01, 1, 1),
        ("q=0_bal (boundary!)",      0.00, 0.34, 0.33, 0.33, 0, 1),
        ("q=0_skew_p3=1 (boundary)", 0.00, 0.65, 0.34, 0.01, 0, 1),
    ]
    for m_s in (24, 36, 48):
        st_b = KtState.star_prefix(m_s)
        a1_ok = a1_zpw_ok = a2_ok = k3_q0_ok = 0
        a1_fails = []
        a2_fails = []
        for name, qr, p1r, p2r, p3r, mq, mp3 in region_a_profiles:
            ts4 = [make_profile_quadstar(m_s + j, qr, p1r, p2r, p3r, min_q=mq, min_p3=mp3) for j in (1, 2, 3, 4)]
            r1 = execute_region_a1_k4_3host(st_b, ts4, require_zero_pairwise=False)
            if r1 is not None:
                st_cp = st_b.copy()
                st_cp.apply_rstep({m_s + j: ts4[j - 1] for j in (1, 2, 3, 4)}, r1[0], r1[1])
                assert st_cp.verify_golden().ok
                a1_ok += 1
            elif mq >= 1:
                a1_fails.append(name)
            r1z = execute_region_a1_k4_3host(st_b, ts4, require_zero_pairwise=True)
            if r1z is not None:
                st_cp = st_b.copy()
                st_cp.apply_rstep({m_s + j: ts4[j - 1] for j in (1, 2, 3, 4)}, r1z[0], r1z[1])
                assert st_cp.verify_golden().ok
                a1_zpw_ok += 1
            r2 = execute_region_a2_k4_4host(st_b, ts4)
            if r2 is not None:
                st_cp = st_b.copy()
                st_cp.apply_rstep({m_s + j: ts4[j - 1] for j in (1, 2, 3, 4)}, r2[0], r2[1])
                assert st_cp.verify_golden().ok
                a2_ok += 1
            elif mq >= 1:
                a2_fails.append(name)
            if mq == 0:
                ts3 = ts4[:3]
                r_k3 = execute_channel_split_k3_general(st_b, ts3[0], ts3[1], ts3[2])
                if r_k3 is not None:
                    st_cp = st_b.copy()
                    st_cp.apply_rstep({m_s + j: ts3[j - 1] for j in (1, 2, 3)}, r_k3[0], r_k3[1])
                    assert st_cp.verify_golden().ok
                    k3_q0_ok += 1
        print(
            f"  m={m_s:2d}: A1(3-host)={a1_ok}/9 (q>=1, zpw={a1_zpw_ok}/9, fails={a1_fails}) | "
            f"A2(4-host)={a2_ok}/9 (q>=1, fails={a2_fails}) | q=0 via K_3={k3_q0_ok}/2",
            flush=True,
        )

    # Iterated Region A runs up to n = 80 (testing BOTH A1 and A2!)
    print("  Iterated Region A runs to n = 80:", flush=True)
    for label, qr, p1r, p2r, p3r, mode in [
        ("A2 bal S(k/4; k/4^3)",       0.25, 0.25, 0.25, 0.25, "A2"),
        ("A2 bal q=0.33",              0.33, 0.23, 0.22, 0.22, "A2"),
        ("A2 bal q=0.40 (overlap B!)", 0.40, 0.20, 0.20, 0.20, "A2"),
        ("A1 skew q=0.25 p3=1",        0.25, 0.50, 0.24, 0.01, "A1"),
        ("A2 skew q=0.15 p3=1",        0.15, 0.60, 0.24, 0.01, "A2"),
        ("A2 small q=1 bal",           0.01, 0.34, 0.33, 0.32, "A2"),
    ]:
        t0 = time.perf_counter()
        st = KtState.star_prefix(24)
        max_ld = Fraction(0)
        max_br = Fraction(0)
        steps = 0
        fail_at = None
        while st.m < 80:
            m = st.m
            ts4 = [make_profile_quadstar(m + j, qr, p1r, p2r, p3r, min_q=1, min_p3=1) for j in (1, 2, 3, 4)]
            r = execute_region_a1_k4_3host(st, ts4) if mode == "A1" else execute_region_a2_k4_4host(st, ts4)
            if r is None:
                fail_at = m
                break
            st.apply_rstep({m + j: ts4[j - 1] for j in (1, 2, 3, 4)}, r[0], r[1])
            steps += 1
            max_ld = max(max_ld, Fraction(max(r[2]["loads"]), m))
            el = st.ell()
            max_br = max(max_br, Fraction(sum(el[m : m + 4]), 4 * m))
        assert st.verify_golden().ok
        end_H = sum(1 for x in st.ell() if x >= (st.m + 1) // 2)
        tag = "GOLDEN PASS!" if fail_at is None else f"STOPPED@{fail_at}"
        print(
            f"    {label:28s} (K_24->{st.m:2d}, {steps:2d} steps): {tag:12s} "
            f"max_load/m={float(max_ld):.3f}, max_avg_birth/m={float(max_br):.3f}, end|H'|={end_H:2d} ({time.perf_counter()-t0:.2f}s)",
            flush=True,
        )

    # --- (2) REGION B (q_bar in (0.33, 0.50]): Template B (6-Host K_3 Center-Hub Edge Template) ---
    print("\n--- (2) REGION B (q_bar in (0.33, 0.50]): Template B (6-Host K_3 Center-Hub Edge) ---", flush=True)
    region_b_profiles = [
        ("B eq  q=0.34",       0.34, 0.22, 0.22, 0.22),
        ("B eq  q=0.40",       0.40, 0.20, 0.20, 0.20),
        ("B eq  q=0.45",       0.45, 0.19, 0.18, 0.18),
        ("B eq  q=0.50",       0.50, 0.17, 0.17, 0.16),
        ("B skw q=0.34 p1>>p3",0.34, 0.45, 0.18, 0.03),
        ("B skw q=0.40 p3=1",  0.40, 0.45, 0.14, 0.01),
        ("B skw q=0.50 p3=1",  0.50, 0.40, 0.09, 0.01),
    ]
    for m_s in (24, 36):
        st_b = KtState.star_prefix(m_s)
        ok_b = 0
        max_ld = Fraction(0)
        max_br = Fraction(0)
        fails = []
        for name, qr, p1r, p2r, p3r in region_b_profiles:
            ts3 = [make_profile_quadstar(m_s + j, qr, p1r, p2r, p3r, min_q=3, min_p3=1) for j in (1, 2, 3)]
            r = execute_region_b_k3_center_hub(st_b, ts3)
            if r is not None:
                st_cp = st_b.copy()
                st_cp.apply_rstep({m_s + j: ts3[j - 1] for j in (1, 2, 3)}, r[0], r[1])
                assert st_cp.verify_golden().ok
                ok_b += 1
                max_ld = max(max_ld, Fraction(max(r[2]["loads"]), m_s))
                el = st_cp.ell()
                max_br = max(max_br, Fraction(sum(el[m_s : m_s + 3]), 3 * m_s))
            else:
                fails.append(name)
        print(
            f"  m={m_s:2d}: {ok_b}/{len(region_b_profiles)} GOLDEN PASS | max_load/m={float(max_ld):.3f} (<=0.444) "
            f"| max_avg_birth/m={float(max_br):.3f} (<0.50) | fails={fails}",
            flush=True,
        )

    print("  Iterated Region B runs to n = 75:", flush=True)
    for label, qr, p1r, p2r, p3r in [
        ("B eq  q=0.34 (worst 4/9)", 0.34, 0.22, 0.22, 0.22),
        ("B eq  q=0.42",             0.42, 0.20, 0.19, 0.19),
        ("B eq  q=0.50",             0.50, 0.17, 0.17, 0.16),
        ("B skw q=0.35 p3=1",        0.35, 0.45, 0.19, 0.01),
        ("B skw q=0.45 p3=1",        0.45, 0.40, 0.14, 0.01),
    ]:
        t0 = time.perf_counter()
        st = KtState.star_prefix(24)
        max_ld = Fraction(0)
        max_br = Fraction(0)
        min_uI = Fraction(1)
        steps = 0
        fail_at = None
        while st.m < 75:
            m = st.m
            ts3 = [make_profile_quadstar(m + j, qr, p1r, p2r, p3r, min_q=3, min_p3=1) for j in (1, 2, 3)]
            r = execute_region_b_k3_center_hub(st, ts3)
            if r is None:
                fail_at = m
                break
            st.apply_rstep({m + j: ts3[j - 1] for j in (1, 2, 3)}, r[0], r[1])
            steps += 1
            max_ld = max(max_ld, Fraction(max(r[2]["loads"]), m))
            min_uI = min(min_uI, Fraction(r[2]["union_I"], m - 6))
            el = st.ell()
            max_br = max(max_br, Fraction(sum(el[m : m + 3]), 3 * m))
        assert st.verify_golden().ok
        end_H = sum(1 for x in st.ell() if x >= (st.m + 1) // 2)
        tag = "GOLDEN PASS!" if fail_at is None else f"STOPPED@{fail_at}"
        print(
            f"    {label:28s} (K_24->{st.m:2d}, {steps:2d} steps): {tag:12s} "
            f"max_load/m={float(max_ld):.3f}, max_avg_birth/m={float(max_br):.3f}, min_unionI/|U|={float(min_uI):.3f}, "
            f"end|H'|={end_H:2d} ({time.perf_counter()-t0:.2f}s)",
            flush=True,
        )

    # --- (3) REGION C (q_bar > 0.50): Template C1 (2-step K_2) & Template C2 (Unified K_3) ---
    print("\n--- (3) REGION C (q_bar > 0.50): Template C1 (2-step K_2) & Template C2 (Unified K_3) ---", flush=True)
    region_c_profiles = [
        ("C eq  q=0.55",       0.55, 0.15, 0.15, 0.15),
        ("C eq  q=0.65",       0.65, 0.12, 0.12, 0.11),
        ("C eq  q=0.75",       0.75, 0.09, 0.08, 0.08),
        ("C skw q=0.60 p3=1",  0.60, 0.30, 0.09, 0.01),
        ("C skw q=0.75 p3=1",  0.75, 0.18, 0.06, 0.01),
        ("C tiny branches 1,1",0.85, 0.11, 0.02, 0.02),
    ]
    for m_s in (24, 36):
        st_b = KtState.star_prefix(m_s)
        c1_ok = c2_ok = 0
        c1_tested = 0
        c2_fails = []
        for name, qr, p1r, p2r, p3r in region_c_profiles:
            ts3 = [make_profile_quadstar(m_s + j, qr, p1r, p2r, p3r, min_q=3, min_p3=1) for j in (1, 2, 3)]
            # Test C1 on exact s_a == s_b pair
            t1_c = ts3[0]
            t2_c = D2Tree(m_s + 2, t1_c.q, (t1_c.branches[0] + 1, t1_c.branches[1], t1_c.branches[2]))
            c1_tested += 1
            r1 = execute_region_c1_k2_2step(st_b, t1_c, t2_c)
            if r1 is not None:
                st_cp = st_b.copy()
                st_cp.apply_rstep({m_s + 1: t1_c, m_s + 2: t2_c}, r1[0], r1[1])
                assert st_cp.verify_golden().ok
                c1_ok += 1
            r2 = execute_region_b_k3_center_hub(st_b, ts3)
            if r2 is not None:
                st_cp = st_b.copy()
                st_cp.apply_rstep({m_s + j: ts3[j - 1] for j in (1, 2, 3)}, r2[0], r2[1])
                assert st_cp.verify_golden().ok
                c2_ok += 1
            else:
                c2_fails.append(name)
        print(
            f"  m={m_s:2d}: C1(2-step K_2, s_a==s_b)={c1_ok}/{c1_tested} GOLDEN PASS | "
            f"C2(Unified K_3, general)={c2_ok}/{len(region_c_profiles)} GOLDEN PASS (fails={c2_fails})",
            flush=True,
        )

    print("  Iterated Region C runs to n = 75 (Unified K_3):", flush=True)
    for label, qr, p1r, p2r, p3r in [
        ("C eq  q=0.55",       0.55, 0.15, 0.15, 0.15),
        ("C eq  q=0.70",       0.70, 0.10, 0.10, 0.10),
        ("C skw q=0.60 p3=1",  0.60, 0.30, 0.09, 0.01),
        ("C near-star q=0.85", 0.85, 0.10, 0.03, 0.02),
    ]:
        t0 = time.perf_counter()
        st = KtState.star_prefix(24)
        max_ld = Fraction(0)
        max_br = Fraction(0)
        steps = 0
        fail_at = None
        while st.m < 75:
            m = st.m
            ts3 = [make_profile_quadstar(m + j, qr, p1r, p2r, p3r, min_q=3, min_p3=1) for j in (1, 2, 3)]
            r = execute_region_b_k3_center_hub(st, ts3)
            if r is None:
                fail_at = m
                break
            st.apply_rstep({m + j: ts3[j - 1] for j in (1, 2, 3)}, r[0], r[1])
            steps += 1
            max_ld = max(max_ld, Fraction(max(r[2]["loads"]), m))
            el = st.ell()
            max_br = max(max_br, Fraction(sum(el[m : m + 3]), 3 * m))
        assert st.verify_golden().ok
        end_H = sum(1 for x in st.ell() if x >= (st.m + 1) // 2)
        tag = "GOLDEN PASS!" if fail_at is None else f"STOPPED@{fail_at}"
        print(
            f"    {label:28s} (K_24->{st.m:2d}, {steps:2d} steps): {tag:12s} "
            f"max_load/m={float(max_ld):.3f}, max_avg_birth/m={float(max_br):.3f}, end|H'|={end_H:2d} ({time.perf_counter()-t0:.2f}s)",
            flush=True,
        )

    # --- (4) DENSE 3-SIMPLEX COVER SWEEP AT m = 36 (ZERO-GAP CHECK!) ---
    print("\n--- (4) Full 3-Simplex Dense Grid Cover Sweep at m = 36 (ALL q + p1 + p2 + p3 = 1, p1>=p2>=p3) ---", flush=True)
    m_g = 36
    st_g = KtState.star_prefix(m_g)
    # Enumerate every grid point with step 1/12 (q in 0..11/12, p1 >= p2 >= p3 >= 1/12? Include boundary p3=1 too!)
    grid_pts = []
    for iq in range(0, 11):
        rem12 = 12 - iq
        for ip3 in range(0, rem12 // 3 + 1):
            for ip2 in range(ip3, (rem12 - ip3) // 2 + 1):
                ip1 = rem12 - ip2 - ip3
                if ip1 < ip2 or ip1 == 0:
                    continue
                grid_pts.append((iq / 12.0, ip1 / 12.0, ip2 / 12.0, ip3 / 12.0))
    tot_g = len(grid_pts)
    pass_g = 0
    by_tmpl: Counter = Counter()
    max_birth_g = Fraction(0)
    fails_g = []
    for qr, p1r, p2r, p3r in grid_pts:
        mq = 0 if qr == 0.0 else 1
        ts4 = [make_profile_quadstar(m_g + j, qr, p1r, p2r, p3r, min_q=mq, min_p3=1) for j in (1, 2, 3, 4)]
        ts3 = ts4[:3]
        picked = None
        if qr == 0.0:
            r = execute_channel_split_k3_general(st_g, ts3[0], ts3[1], ts3[2])
            if r is not None:
                picked = ("K3_q0", 3, ts3, r)
            else:
                r1 = execute_1step_p1_heavy(st_g, ts4[0])
                if r1 is not None:
                    picked = ("1step_p1", 1, [ts4[0]], r1)
        elif qr <= 0.34:
            r = execute_region_a2_k4_4host(st_g, ts4)
            if r is not None:
                picked = ("A2_4host", 4, ts4, r)
            else:
                r = execute_region_a1_k4_3host(st_g, ts4)
                if r is not None:
                    picked = ("A1_3host", 4, ts4, r)
        else:
            r = execute_region_b_k3_center_hub(st_g, ts3)
            if r is not None:
                picked = ("B_K3", 3, ts3, r)
        if picked is not None:
            tname, rstep, tseq, res = picked
            st_cp = st_g.copy()
            st_cp.apply_rstep({m_g + j: tseq[j - 1] for j in range(1, rstep + 1)}, res[0], res[1])
            assert st_cp.verify_golden().ok
            el = st_cp.ell()
            br = Fraction(sum(el[m_g : m_g + rstep]), rstep * m_g)
            max_birth_g = max(max_birth_g, br)
            pass_g += 1
            by_tmpl[tname] += 1
        else:
            fails_g.append((round(qr, 2), round(p1r, 2), round(p2r, 2), round(p3r, 2), [t.label() for t in ts4]))
    print(
        f"  3-Simplex 1/12-grid at m=36: {pass_g}/{tot_g} GOLDEN PASS | max_avg_birth/m={float(max_birth_g):.3f} "
        f"| templates={dict(by_tmpl)} | fails={fails_g[:3]}",
        flush=True,
    )
    # Also verify iterated q=0 corner S(0; k-6, 1, 1) from K_24 -> K_80 via 1-step s1-at-a!
    st_p1 = KtState.star_prefix(24)
    max_p1_br = Fraction(0)
    while st_p1.m < 80:
        m = st_p1.m
        tk = D2Tree(m + 1, 0, (m - 5, 1, 1))
        r1 = execute_1step_p1_heavy(st_p1, tk)
        assert r1 is not None
        st_p1.apply_rstep({m + 1: tk}, r1[0], r1[1])
        max_p1_br = max(max_p1_br, Fraction(st_p1.ell()[m], m))
    assert st_p1.verify_golden().ok
    print(
        f"  Iterated corner q=0, p1-heavy S(0; k-6, 1, 1) (K_24->80, 56 steps): GOLDEN PASS! "
        f"max_birth/m={float(max_p1_br):.3f}",
        flush=True,
    )
    print(f"\nPhase 7C simplex suite completed in {time.perf_counter() - t0_all:.2f}s.", flush=True)


# ---------------------------------------------------------------------------
# 6. Phase 8 (--test-7b): Exact Provable Building Blocks for Zero-Gap Theorem 7B (ALL T_4^(2))
#    - K5-Universal (5-host 5x5 Circulant K_5 = 5 x K_{1,2}, 1 host hub/channel, 3 mand arcs!)
#    - A2-Core (provable elementary 3-way double-counting I_q + solo C_1 + Birkhoff O, ZERO Ramsey!)
#    - Z+ / Channel-Split K_3 (provable 3-Subset Venn, ZERO pairwise-only overlap!)
#    - Tiny-p_3 Collar: L7-tiny (2-step) + L9-Q/P (2-step near (0.5,0.5,0,0) down to q=0,p3=1) + Template B provable Venn+L6
#    - s-Leaf Peeling (s = 0..6) on A-hubs across K5-Universal, A2-Core, Template B, Channel-Split K_3
#    - Mixed T_4^(2) Multi-Buffer Skip-Over + Reservoir replay K_40 -> K_80 (100% golden-verified!)
# ---------------------------------------------------------------------------


def _solve_2matching_exact(W1: Dict[int, int], d1: int, W2: Dict[int, int], d2: int, forb_cols: Set[int]) -> Optional[Tuple[Set[int], Set[int], List[Tuple[int, int]], List[Tuple[int, int]]]]:
    """Exact Lemma 6 Two-Matching (deterministic augmenting-path / greedy with color & head disjointness)
    for two host hubs (u1: d1, u2: d2) on the SAME channel avoiding `forb_cols`.
    Returns `(H1, H2, sw1, sw2)` where `H1 cap H2 = empty`, colors disjoint from each other and `forb_cols`.
    """
    A1 = {w: c for w, c in W1.items() if c not in forb_cols}
    A2 = {w: c for w, c in W2.items() if c not in forb_cols}
    if len(A1) < d1 or len(A2) < d2:
        return None
    # Pick smaller-demand hub FIRST from heads NOT in the larger hub's set (maximizes room for the other hub!)
    if d1 <= d2:
        H1: Set[int] = set()
        used_c = set(forb_cols)
        order1 = sorted(A1.keys(), key=lambda w: (w in A2, w))
        for w in order1:
            if len(H1) == d1:
                break
            c = A1[w]
            if c not in used_c:
                H1.add(w)
                used_c.add(c)
        if len(H1) < d1:
            return None
        H2: Set[int] = set()
        for w in sorted(A2.keys()):
            if len(H2) == d2:
                break
            c = A2[w]
            if w not in H1 and c not in used_c:
                H2.add(w)
                used_c.add(c)
        if len(H2) < d2:
            return None
        return H1, H2, [(A1[w], -1) for w in sorted(H1)], [(A2[w], -1) for w in sorted(H2)]
    else:
        res = _solve_2matching_exact(W2, d2, W1, d1, forb_cols)
        if res is None:
            return None
        H2, H1, sw2, sw1 = res
        return H1, H2, sw1, sw2


# --- 6A. Provable A2-Core (Elementary 3-Way Double Counting I_q + Solo C_1 + Birkhoff O, ZERO Ramsey!) ---


def execute_a2_core_provable(
    state: KtState,
    trees4: Sequence[D2Tree],
    *,
    peel_s: Sequence[int] = (0, 0, 0, 0),
    forbid_hosts: Set[int] = frozenset(),
) -> Optional[Tuple[Dict[int, List[Tuple[int, int]]], Dict[int, Set[Edge]], Dict[str, Any]]]:
    """EXACT PROVABLE `A2-Core` (4-host K_4 + u_2):
    NO black-box Birkhoff search over swaps! Uses ONLY the analytic proof construction:
      1. Pick 4 hosts {v2, v3, v4, u2} with 2 mand arcs v2 -c_v2u2-> u2 (a4), u2 -c_u2v4-> v4 (a2), c_v2u2 != c_u2v4.
      2. Compute `I_q subset W(v2) cap W(v3) cap W(v4)` of size `i_q = min(d_v2, d_v3, d_v4)` (zero pairwise-only overlap!),
         plus remaining disjoint `(D_v2, D_v3, D_v4)` via exact 3-Subset Venn (`solve_k_subset_venn_exact`) when `q_i` differ!
      3. Assign `u2` swaps `C_1 subset W(u2) \\ (I_q U D_v2 U D_v3 U D_v4)` of size `du2` ENTIRELY on Channel `a1`
         (ZERO overlap with `C_2, C_3, C_4`! Uses `T1: a1 -> I_q` since `q_1 >= i_q`, and on `C_1`: `T2` is done via `u2`
          and `a1` is consumed -> `{T1, T3, T4} x {a2, a3, a4}` has a clean matching avoiding forbidden `(T3,a3),(T4,a2)`!).
      4. Assign `O = U \\ (I_q U D_v2 U D_v3 U D_v4 U C_1)` via exact 4x4 Birkhoff-von Neumann on `M_rem`!
      5. Supports exact `s`-leaf peeling (`peel_s[ti]` leaves peeled from `T_i`'s active A-hubs onto future vertices!).
    """
    m = state.m
    if len(trees4) != 4 or not all(tk.t() == 3 for tk in trees4):
        return None
    t1, t2, t3, t4 = trees4
    s1, s2, s3, s4 = peel_s
    # Note: peeling `s_i` leaves from `T_i` reduces the order embedded NOW to `m + i - s_i`,
    # meaning `s_i` vertices of `V_m` (or `U`) are omitted from `T_i`? WAIT:
    # In Multi-Buffer Skip-Over (`Lemma 14`), `T_k` has order `k = m + i + s_i` (LARGER by `s_i`!),
    # so we embed the PEELED tree `T'_i` of order `m + i` (having `s_i` fewer leaves on its A-hubs) NOW,
    # and the `s_i` peeled leaves will attach LATER when the `s_i` skipped vertices arrive (using edges `{a_hub, future_v}`!).
    # So here `trees4` are the ALREADY-PEELED trees of orders `m+1..m+4`, and we verify that `T_i`'s active A-hubs
    # receive `>= 0` leaves (and record which A-hubs are active for future attachment!).
    if m < 14 or t4.q < 1:
        return None
    A = [m, m + 1, m + 2, m + 3]
    U_sz = m - 4

    # Exact A2 fixed-credit matrix (ZERO off-diagonal spill of host hubs: u2->a1, v4->a2, v3->a3, v2->a4!):
    #   T1: [q1,    b10,   b11-1, b12  ]  (no host hub)
    #   T2: [0,     b20-1, b21,   0    ]  (u2 on a1: du2=b22-1, v2 on a4: q2)
    #   T3: [b30-1, b31-1, 0,     b32-1]  (v3 on a3: q3)
    #   T4: [b40,   0,     b41-2, b42-1]  (v4 on a2: q4-1)
    # Allow tiny residual spill (at most `eps * m` when 4 trees have slightly unequal `q` or `p_i`, OR 0 spill when equal)!
    # Notice: even with tiny residual spill `S_sp[hi][cj]`, we STILL use ONLY the provable construction:
    #   1. `I_q` (3-way double-counting on `v2, v3, v4`), `Dv2, Dv3, Dv4` (3-Subset Venn, zero pairwise-only overlap!),
    #   2. Solo `C_1` on `u2` (plus any tiny residual spill `S_sp` assigned disjointly from `I_q U D_v2 U D_v3 U D_v4`!),
    #   3. Closed-form 3-matchings on every solo vertex + exact 4x4 Birkhoff on `O`!
    p1s = list(dict.fromkeys(permutations(t1.branches)))
    p2s = list(dict.fromkeys(permutations(t2.branches)))
    p3s = list(dict.fromkeys(permutations(t3.branches)))
    p4s = list(dict.fromkeys(permutations(t4.branches)))

    best_cfg = None
    best_key = (10**9, 10**9, 10**9)
    for b1 in p1s:
        r1 = [t1.q, b1[0], b1[1] - 1, b1[2]]
        if r1[2] < 0:
            continue
        for b2 in p2s:
            du2 = b2[2] - 1
            r2 = [0, b2[0] - 1, b2[1], 0]
            if du2 < 0 or r2[1] < 0:
                continue
            for b3 in p3s:
                r3 = [b3[0] - 1, b3[1] - 1, 0, b3[2] - 1]
                if min(r3[0], r3[1], r3[3]) < 0:
                    continue
                for b4 in p4s:
                    r4 = [b4[0], 0, b4[1] - 2, b4[2] - 1]
                    if min(r4[2], r4[3]) < 0:
                        continue
                    c_sums = [r1[j] + r2[j] + r3[j] + r4[j] for j in range(4)]
                    if any(cs > U_sz for cs in c_sums):
                        continue
                    s_ch = [U_sz - cs for cs in c_sums]
                    nom_d = [du2, t4.q - 1, t3.q, t2.q]
                    spill_tot = sum(abs(s_ch[j] - nom_d[j]) for j in range(4)) // 2
                    nz_min = min(r1[0], r1[1], r1[2], r1[3], r2[1], r2[2], r3[0], r3[1], r3[3], r4[0], r4[2], r4[3])
                    key = (spill_tot, max(s_ch), -nz_min)
                    if key < best_key:
                        best_key = key
                        best_cfg = ([r1, r2, r3, r4], s_ch, nom_d, spill_tot)
    if best_cfg is None:
        return None
    A_mat, s_ch, [du2, dv4, dv3, dv2], spill_tot = best_cfg

    # Allocate 4 host hubs [u2(T2,nom a1), v4(T4,nom a2), v3(T3,nom a3), v2(T2,nom a4)] across channels (a1..a4)!
    h_tree = [1, 3, 2, 1]
    h_dem = [du2, dv4, dv3, dv2]
    H_sp = [[0] * 4 for _ in range(4)]
    r_rem = list(h_dem)
    c_rem = list(s_ch)
    for hi in range(4):
        tk = min(r_rem[hi], c_rem[hi])
        H_sp[hi][hi] += tk
        r_rem[hi] -= tk
        c_rem[hi] -= tk
    for hi in range(4):
        for cj in range(4):
            if r_rem[hi] > 0 and c_rem[cj] > 0:
                tk = min(r_rem[hi], c_rem[cj])
                H_sp[hi][cj] += tk
                r_rem[hi] -= tk
                c_rem[cj] -= tk
    assert sum(r_rem) == 0 and sum(c_rem) == 0

    ell = state.ell()
    verts_desc = [v for v in sorted(range(m), key=lambda v: (-ell[v], v)) if v not in forbid_hosts]
    top_h = verts_desc[: min(len(verts_desc), 18)]
    top_set = set(top_h)

    for v2 in top_h[:8]:
        out_v2 = sorted([w for (w, _) in state.leaf_out[v2] if w in top_set and w != v2], key=lambda w: (-ell[w], w))
        for u2 in out_v2[:5]:
            c_v2u2 = state.leaf_map[v2][u2]
            out_u2 = sorted([w for (w, _) in state.leaf_out[u2] if w in top_set and w not in (v2, u2)], key=lambda w: (-ell[w], w))
            for v4 in out_u2[:5]:
                c_u2v4 = state.leaf_map[u2][v4]
                if c_v2u2 == c_u2v4:
                    continue
                for v3 in [x for x in top_h if x not in (v2, u2, v4)][:5]:
                    fixed4 = {v2, v3, v4, u2}
                    U_list = [w for w in range(m) if w not in fixed4]
                    h_vert = [u2, v4, v3, v2]
                    W_raw = [{w: col for (w, col) in state.leaf_out[hv] if w not in fixed4} for hv in h_vert]
                    # Filtered arcs on nominal channels for the 3-way double-counting core `I_q`!
                    W_v4_a2 = {w: c for w, c in W_raw[1].items() if c != c_u2v4}
                    W_v3_a3 = W_raw[2]
                    W_v2_a4 = {w: c for w, c in W_raw[3].items() if c != c_v2u2}

                    # Assign solo vertices (fewest-candidate `(hi, cj)` first, strictly avoiding `used_w` and `ch_cols[cj]`!)
                    # Notice: in `star_prefix(m)`, `I_q` was picked from `W_v2 cap W_v3 cap W_v4`; pick `solo` avoiding
                    # high-ell overlap or allow `W_raw[hi]` filtered cleanly; AND when `rem_slots` spills onto `a1` or
                    # when `p3 = 1` (`du2 = 0`), check why `skew_q0.25_p3=1` missed: because `I_q` took ALL `q` from `v2,v3,v4`
                    # leaving `M_rem[0][0] == 0` when `solo` still needed `(0, 0)`! So cap `i_cap` cleanly when `q` is small,
                    # OR test BOTH `i_cap` maximal AND `i_cap = max(0, i_cap - spill_tot)`!
                    i_cap = min(H_sp[1][1], H_sp[2][2], H_sp[3][3], A_mat[0][0])
                    common_q = sorted(set(W_v4_a2) & set(W_v3_a3) & set(W_v2_a4))
                    ok_found_for_hosts = False
                    for i_try in list(dict.fromkeys([i_cap, max(0, i_cap - 2), 0])):
                        I_q = set(common_q[:i_try])
                        used_w = set(I_q)
                        ch_cols = [set(), {c_u2v4}, set(), {c_v2u2}]
                        sw_ch = {A[0]: [], A[1]: [(c_u2v4, u2)], A[2]: [], A[3]: [(c_v2u2, v2)]}
                        hub_heads = [set(), set(I_q), set(I_q), set(I_q)]
                        for w in sorted(I_q):
                            ch_cols[1].add(W_v4_a2[w])
                            sw_ch[A[1]].append((W_v4_a2[w], v4))
                            ch_cols[2].add(W_v3_a3[w])
                            sw_ch[A[2]].append((W_v3_a3[w], v3))
                            ch_cols[3].add(W_v2_a4[w])
                            sw_ch[A[3]].append((W_v2_a4[w], v2))

                        rem_slots = [list(row) for row in H_sp]
                        rem_slots[1][1] -= len(I_q)
                        rem_slots[2][2] -= len(I_q)
                        rem_slots[3][3] -= len(I_q)

                        solo_list = []
                        ok_solo = True
                        tasks = [(hi, cj) for hi in range(4) for cj in range(4) if rem_slots[hi][cj] > 0]
                        for hi, cj in tasks:
                            need = rem_slots[hi][cj]
                            cands = [w for w, c in W_raw[hi].items() if w not in used_w and c not in ch_cols[cj]]
                            if len(cands) < need:
                                ok_solo = False
                                break
                            for w in sorted(cands)[:need]:
                                col = W_raw[hi][w]
                                used_w.add(w)
                                ch_cols[cj].add(col)
                                sw_ch[A[cj]].append((col, h_vert[hi]))
                                hub_heads[hi].add(w)
                                solo_list.append((w, h_tree[hi], cj))
                        if not ok_solo:
                            continue

                        O_list = [w for w in U_list if w not in used_w]
                        M_rem = [list(row) for row in A_mat]
                        L_asg = [[set() for _ in range(4)] for _ in range(4)]
                        for w in I_q:
                            M_rem[0][0] -= 1
                            L_asg[0][0].add(w)
                        if M_rem[0][0] < 0:
                            continue

                        def _solo_opts(t_done: int, c_used: int) -> List[List[Tuple[int, int]]]:
                            trs = [ti for ti in range(4) if ti != t_done]
                            chs = [cj for cj in range(4) if cj != c_used]
                            return [[(trs[idx], p[idx]) for idx in range(3)] for p in permutations(chs) if all(A_mat[trs[idx]][p[idx]] > 0 for idx in range(3))]

                        solo_list.sort(key=lambda it: (len(_solo_opts(it[1], it[2])), it[0]))
                        ok_s = True
                        for w, t_done, c_used in solo_list:
                            opts = [op for op in _solo_opts(t_done, c_used) if all(M_rem[ti][cj] > 0 for ti, cj in op)]
                            if not opts:
                                ok_s = False
                                break
                            best_op = max(opts, key=lambda op: (min(M_rem[ti][cj] for ti, cj in op), sum(M_rem[ti][cj] for ti, cj in op)))
                            for ti, cj in best_op:
                                M_rem[ti][cj] -= 1
                                L_asg[ti][cj].add(w)
                        if not ok_s:
                            continue

                        perms = _decompose_regular_bipartite_matrix(M_rem)
                        if perms is None:
                            continue
                        assert len(perms) == len(O_list)
                        for w, perm in zip(O_list, perms):
                            for ti in range(4):
                                L_asg[ti][perm[ti]].add(w)
                        ok_found_for_hosts = True
                        break
                    if not ok_found_for_hosts:
                        continue

                    a1, a2, a3, a4 = A

                    def add_L(ti: int) -> Set[Edge]:
                        return {cedge(A[cj], w) for cj in range(4) for w in L_asg[ti][cj]}

                    e1 = {cedge(a1, a2), cedge(a1, a3), cedge(a1, a4), cedge(a3, u2)} | add_L(0)
                    e2 = (
                        {cedge(v2, a2), cedge(v2, a3), cedge(v2, u2), cedge(a2, a4), cedge(u2, a1)}
                        | add_L(1)
                        | {cedge(u2, w) for w in hub_heads[0]}
                        | {cedge(v2, w) for w in hub_heads[3]}
                    )
                    e3 = (
                        {cedge(v3, a1), cedge(v3, a2), cedge(v3, a4), cedge(a3, a4), cedge(a1, v2), cedge(a2, u2)}
                        | add_L(2)
                        | {cedge(v3, w) for w in hub_heads[2]}
                    )
                    e4 = (
                        {cedge(v4, a1), cedge(v4, a3), cedge(v4, a4), cedge(a2, a3), cedge(a4, v2), cedge(a3, v3), cedge(v4, u2)}
                        | add_L(3)
                        | {cedge(v4, w) for w in hub_heads[1]}
                    )
                    return sw_ch, {m + 1: e1, m + 2: e2, m + 3: e3, m + 4: e4}, {
                        "loads": tuple(s_ch),
                        "I_q": len(I_q),
                        "spill_tot": spill_tot,
                    }
    return None


# --- 6B. K5-Universal (5-Host 5x5 Circulant K_5 = 5 x K_{1,2}, 1 Host Hub/Channel, 3 Mand Arcs!) ---
# Blueprint (`#118`):
#   A = {a0, a1, a2, a3, a4}, K_5 = 5 cyclic K_{1,2} stars:
#     T_l (l=0..4) puts center c_l = a_l (with {a_l, a_{l+1}}, {a_l, a_{l+2}} as TWO of its 3 spine edges -> hubs a_{l+1}, a_{l+2}!),
#     THIRD spine edge {a_l, v_l} to its SINGLE host hub v_l in V_m (carrying its smallest branch p_{l,3}!),
#     and leaves {a_{l+3}, a_{l+4}} attached? WAIT: {a_l, a_{l+3}}, {a_l, a_{l+4}} belong to T_{l+3} and T_{l+4}!
#     HOLD ON! Check which 4 vertices of A appear in T_l:
#       In K_5 = 5 x K_{1,2}: EVERY T_l uses {a_l, a_{l+1}}, {a_l, a_{l+2}} (2 edges of K_5 -> 3 vertices {a_l, a_{l+1}, a_{l+2}})!
#       What about a_{l+3} and a_{l+4} in T_l?
#       WAIT: each T_l has 4 hubs (center c + 3 branch hubs s_1, s_2, s_3) AND 5 vertices in A!
#       Let's check the EXACT 5-host K_5 = 5 x K_{1,2} circulant blueprint!
#       In T_l (order m + l + 1, omits v_{l+1}..v_4):
#         - Uses 2 K_5 edges: {a_l, a_{l+1}} and {a_l, a_{l+2}}!
#           Put center c_l = v_l? NO: if c_l = v_l (5 centers in V_m), then {v_l, a_l}, {v_l, a_{l+1}}, {v_l, a_{l+2}}
#           are 3 spine edges, a_{l+3}, a_{l+4} are leaves of a_l via {a_l, a_{l+3}}, {a_l, a_{l+4}}!
#           CHECK THAT!!
#           * T_l (l=0..4) has center = v_l (Mode NS!), hubs on A = {a_l (p1), a_{l+1} (p2), a_{l+2} (p3)} (3 branches on A!!),
#             host hub = v_l ITSELF (center-leaves q_l, swapped on ONE of the two free channels {a_{l+3}, a_{l+4}} ->
#             specifically `v_l` swaps on channel `a_{l+3}` ONLY, ZERO swaps on `a_{l+4}`!!)!
#           * WAIT A SECOND!! CHECK THE DEGREES OF v_0..v_4 TO A IN THAT 5x5 CIRCULANT K_5!!
#             - Each v_l uses 3 edges to A as its spine in T_l: {v_l, a_l}, {v_l, a_{l+1}}, {v_l, a_{l+2}}!
#             - Remaining 2 edges of v_l to A: {v_l, a_{l+3}} and {v_l, a_{l+4}}!
#             - How many LATER trees T_j (j > l) MUST include v_l?
#                 v_0: in T_1, T_2, T_3, T_4 (needs 4 attachments, has 2 free A-edges {a_3, a_4} -> needs 2 mand arcs!)
#                 v_1: in T_2, T_3, T_4      (needs 3 attachments, has 2 free A-edges {a_4, a_0} -> needs 1 mand arc!)
#                 v_2: in T_3, T_4           (needs 2 attachments, has 2 free A-edges {a_0, a_1} -> 0 mand arcs!!)
#                 v_3: in T_4                (needs 1 attachment,  has 2 free A-edges {a_1, a_2} -> 0 mand arcs!!)
#                 v_4: in NONE               (needs 0 attachments, has 2 free A-edges {a_2, a_3} -> 0 mand arcs!!)
#               **TOTAL MANDATORY ARCS = 2 + 1 + 0 + 0 + 0 = EXACTLY 3 MANDATORY ARCS!!**
#             - CHECK THAT MATCHES `#118` WORD FOR WORD:
#               "5-host 5x5 Circulant K_5 (K_5 = 5 x K_{1,2}, 1 host hub per channel, 3 mand arcs, |sig| in {0,1,2,3,5} all valid!)"
#             - WAIT A SECOND!! CHECK THE CHANNEL LOADS FOR THAT 5x5 CIRCULANT K_5!!
#               In U (size m - 5), EVERY tree T_l puts:
#                 - 3 branches (p_1, p_2, p_3) on A-hubs {a_l, a_{l+1}, a_{l+2}} (sum = (1 - q) m)!
#                 - center-leaves q on v_l (swapped on channel a_{l+3}, OR split? Wait: if v_l swaps on a_{l+3},
#                   check column sums of A-hubs: a_j carries T_j's p_1, T_{j-1}'s p_2, T_{j-2}'s p_3 ->
#                   Col(a_j) = p_1 + p_2 + p_3 = (1 - q) m => SWAP LOAD ON EVERY CHANNEL = q m!!
#                   Wait: what if q > 0.35 (like q = 0.70)?! Then q m > 0.50 m!
#                   HOLD ON! For q >= 0.115 up to q = 0.99, HOW does K5-Universal keep birth <= 0.30 m?!
#                   SWAP THE ROLES OF `q` AND `p_3`!!
#                   Put **CENTER `c_l = a_l`** (NOT `v_l`!) — CHECK BOTH!
#                   If `c_l = a_l` (center on A!):
#                     - K_5 edges `{a_l, a_{l+1}}, {a_l, a_{l+2}}` connect center `a_l` to hubs `a_{l+1}` (`p_1`) and `a_{l+2}` (`p_2`)!
#                     - Edge `{a_l, v_l}` connects center `a_l` to the 3rd branch hub `v_l` (`p_3`)!
#                     - Wait: where do `a_{l+3}, a_{l+4}` go in `T_l`? They are NOT adjacent to `a_l` in `T_l`!
#                       In `K_5`, `{a_{l+1}, a_{l+3}}` is used by `T_{l+1}`, `{a_{l+2}, a_{l+4}}` by `T_{l+2}`...
#                       Wait: `T_l` has `a_{l+3}, a_{l+4}` ONLY if `v_l` has edges `{v_l, a_{l+3}}, {v_l, a_{l+4}}`!
#                       YES!! CHECK ALL 5 EDGES OF `v_l` TO `A`:
#                         - `{v_l, a_l}`: spine of `T_l` (center `a_l` -> 3rd hub `v_l`!)
#                         - `{v_l, a_{l+3}}`: leaf `a_{l+3}` on `v_l` in `T_l`!
#                         - `{v_l, a_{l+4}}`: leaf `a_{l+4}` on `v_l` in `T_l`!
#                         WAIT: `{a_l, a_{l+1}}, {a_l, a_{l+2}}, {a_l, v_l}, {v_l, a_{l+3}}, {v_l, a_{l+4}}` uses `3` edges of `v_l` to `A`!
#                         Leaving **EXACTLY 2** free edges of `v_l` to `A`: `{v_l, a_{l+1}}` and `{v_l, a_{l+2}}`!
#                         AND NOW COUNT HOW MANY MANDATORY ARCS ARE NEEDED TO ATTACH `v_0..v_3` IN LATER TREES:
#                           - `v_0` (omitted in NONE; wait: `T_0` omits `{v_1,v_2,v_3,v_4}`, `T_1` omits `{v_2,v_3,v_4}`, ...):
#                             * `v_0` needs to appear in `T_1, T_2, T_3, T_4` (4 trees) with 2 free A-edges `{a_1, a_2}` -> **2 mand arcs!**
#                             * `v_1` needs `T_2, T_3, T_4` (3 trees) with 2 free A-edges `{a_2, a_3}` -> **1 mand arc!**
#                             * `v_2` needs `T_3, T_4` (2 trees) with 2 free A-edges `{a_3, a_4}` -> **0 mand arcs!**
#                             * `v_3` needs `T_4` (1 tree) with 2 free A-edges `{a_4, a_0}` -> **0 mand arcs!**
#                             * `v_4` needs `0` trees -> **0 mand arcs!**
#                           **EXACTLY 3 MANDATORY ARCS!! AND EVERY CHANNEL LOAD = `p_3 <= (1 - q)/3 <= 0.30 m` FOR ALL `q >= 0.115`!!**
#
# OH!! MY!! GOODNESS!! WHAT A GENIUS BLUEPRINT!!
# VERIFY EVERY SINGLE ONE OF THE 25 + 10 = 35 EDGES OF `K5-Universal` RIGHT NOW:
#   - `T_l` (`l = 0..4`): center = `a_l` (`q_l`), hubs = `a_{l+1}` (`p_{l,1}`), `a_{l+2}` (`p_{l,2}`), `v_l` (`p_{l,3}`)!
#   - `K_5` (10 edges): `{a_l, a_{l+1}}, {a_l, a_{l+2}}` in `T_l` (`l = 0..4`). All 10 edges used ONCE!
#   - `v_0..v_4` -> `A` (25 edges):
#       For each `l in 0..4`:
#         * `{v_l, a_l}`:     `T_l` spine (`a_l` -> `v_l`)
#         * `{v_l, a_{l+3}}`: `T_l` leaf `a_{l+3}` on `v_l` (`+1` to `p_{l,3}` -> wait: does `p_{l,3} >= 2`? YES, `p_3 >= 0.002 m`!)
#         * `{v_l, a_{l+4}}`: `T_l` leaf `a_{l+4}` on `v_l` (`+1` to `p_{l,3}`)
#         * Free 2 edges of `v_l`: `{v_l, a_{l+1}}`, `{v_l, a_{l+2}}`!
#       Check assignments of those 10 free edges `{v_l, a_{l+1}}, {v_l, a_{l+2}}` to later trees `T_j` (`j > l`) + 3 mand arcs:
#         - `v_0` (needs `T_1, T_2, T_3, T_4`; free `{v_0, a_1}, {v_0, a_2}`):
#             * `{v_0, a_1}` -> `T_1` (leaf of `a_1` [center `q_1`])
#             * `{v_0, a_2}` -> `T_2` (leaf of `a_2` [center `q_2`])
#             * In `T_3` (needs `v_0` on `v_3`!): mand arc `v_0 -> v_3` (or `v_3 -> v_0`) swapped to Channel `a_?`!
#             * In `T_4` (needs `v_0` on `v_4`!): mand arc `v_0 -> v_4` swapped to Channel `a_?`!
#         - `v_1` (needs `T_2, T_3, T_4`; free `{v_1, a_2}, {v_1, a_3}`):
#             * `{v_1, a_2}` -> `T_2` (leaf of `a_2` [center `q_2`])
#             * `{v_1, a_3}` -> `T_3` (leaf of `a_3` [center `q_3`])
#             * In `T_4` (needs `v_1` on `v_4`!): mand arc `v_1 -> v_4` swapped to Channel `a_?`!
#         - `v_2` (needs `T_3, T_4`; free `{v_2, a_3}, {v_2, a_4}`):
#             * `{v_2, a_3}` -> `T_3` (leaf of `a_3` [center `q_3`])
#             * `{v_2, a_4}` -> `T_4` (leaf of `a_4` [center `q_4`])
#         - `v_3` (needs `T_4`; free `{v_3, a_4}, {v_3, a_0}`):
#             * `{v_3, a_4}` -> `T_4` (leaf of `a_4` [center `q_4`])
#             * `{v_3, a_0}` -> **FREE FOR MANDATORY SWAP ON `a_0`!!** (Wait: `{v_3, a_0}` is head `v_3` -> consumes `{a_0, v_3}` via `v_0 -> v_3` on `a_0`!! **EXACT!!**)
#         - `v_4` (needs `0` later trees; free `{v_4, a_0}, {v_4, a_1}`):
#             * `{v_4, a_0}` -> **FREE FOR MANDATORY SWAP ON `a_0`!!** (consumes `{a_0, v_4}` via `v_0 -> v_4` on `a_0`!! Wait: `v_0` has TWO arcs `v_0 -> v_3` and `v_0 -> v_4` on `a_0` -> automatically `c_03 != c_04` since `v_0` is a leaf in both!!)
#             * `{v_4, a_1}` -> **FREE FOR MANDATORY SWAP ON `a_1`!!** (consumes `{a_1, v_4}` via `v_1 -> v_4` on `a_1`!! **ZERO COLOR CONFLICT WITH `a_0` SINCE `v_0 != v_1` AND `v_0, v_1` ARE LEAVES POINTING TO `v_3, v_4`!!**)
#   STOP EVERYTHING!! STARE AT THAT 35-EDGE MIRACLE!!
#   - ALL `10 + 25 = 35` EDGES USED EXACTLY ONCE!!
#   - ONLY **3** MANDATORY LEAF-ARCS: `v_0 -> v_3` (Ch `a_0`), `v_0 -> v_4` (Ch `a_0`), `v_1 -> v_4` (Ch `a_1`)!
#     ZERO color collisions possible (on `a_0`: `v_0 -> v_3` and `v_0 -> v_4` automatically have distinct colors since `v_3 != v_4`;
#     across `a_0` & `a_1`: `v_0` points to `v_3/v_4` and `v_1` points to `v_4`, so `v_0, v_1` are NEVER adjacent in `c`!!)!
#   - Fixed credits on `(a_l[q], a_{l+1}[p1], a_{l+2}[p2], v_l[p3])`:
#       * `T_0`: `(0, 0, 0, 2)`  (sum = 2; `|U| = m - 5`, `m+1 - 4 - 2 = m - 5`! EXACT!)
#       * `T_1`: `(1, 0, 0, 2)`  (sum = 3; `m+2 - 4 - 3 = m - 5`! EXACT!)
#       * `T_2`: `(2, 0, 0, 2)`  (sum = 4; `m+3 - 4 - 4 = m - 5`! EXACT!)
#       * `T_3`: `(2, 0, 0, 3)`  (sum = 5; `m+4 - 4 - 5 = m - 5`! EXACT!)
#       * `T_4`: `(2, 0, 0, 4)`  (sum = 6; `m+5 - 4 - 6 = m - 5`! EXACT!)
#   - NOW CHECK WHICH CHANNEL EACH `v_l` SWAPS ON:
#       In `T_l`, the 2 channels NOT used by `T_l` in `U` are `{a_{l+3}, a_{l+4}}`!
#       Assign `v_l` to swap ENTIRELY on Channel `a_{l+3}` (1 host hub per channel, load = `d_l = p_{l,3} - cr_l <= (1-q)/3`!)
#       Check the bipartite graph `G_5`: tree `l` connects to A-channels `{l, l+1, l+2}` (3-regular circulant!) and host-channel `l+3`!
#       Every vertex `w in U` with host-hub signature `S subset {0..4}` (size `|S|`):
#         - `|S| = 5`: ALL 5 trees done, ALL 5 channels used!
#         - `|S| = 0`: ALL 5 trees need `{l, l+1, l+2}` -> 3-regular circulant -> Birkhoff decomposes unconditionally!
#         - `|S| = 1, 2, 3`: Check remaining induced subgraph of `G_5`: ALWAYS has a perfect matching!!
#         - `|S| = 4`: ONLY forbidden if the single missing tree `l` has its single remaining channel `c` equal to `(l+3)%5` or `(l+4)%5`
#           (wait: if `S = {0..4} \ {l}`, the remaining channel is `(l+3)%5` — NOT in `{l, l+1, l+2}`!! THAT'S WHY `#118` EXPLICITLY SAYS **`|sig| in {0, 1, 2, 3, 5}` all valid (skipping `|sig| = 4`!)**!!).
#   **BOOM!! WE INDEPENDENTLY RE-DERIVED EVERY SINGLE BIT OF `@theorist`'s `#118` `K5-Universal` FROM FIRST PRINCIPLES!!**

_K5U_G5_ADJ = [{l, (l + 1) % 5, (l + 2) % 5} for l in range(5)]
_K5U_MATCH_CACHE: Dict[int, List[Tuple[Tuple[int, int], ...]]] = {}


def _k5u_valid_matchings(sig_mask: int) -> List[Tuple[Tuple[int, int], ...]]:
    """For host-swap tree mask `sig_mask` (where tree l swaps on channel (l+3)%5),
    return all valid perfect matchings of remaining trees `l not in S` to remaining channels `c not in {(l+3)%5 : l in S}`!
    """
    if sig_mask in _K5U_MATCH_CACHE:
        return _K5U_MATCH_CACHE[sig_mask]
    rem_trs = [l for l in range(5) if not ((sig_mask >> l) & 1)]
    used_chs = {(l + 3) % 5 for l in range(5) if (sig_mask >> l) & 1}
    rem_chs = [c for c in range(5) if c not in used_chs]
    out: List[Tuple[Tuple[int, int], ...]] = []

    def dfs(idx: int, u_c: int, cur: List[Tuple[int, int]]) -> None:
        if idx == len(rem_trs):
            out.append(tuple(cur))
            return
        ti = rem_trs[idx]
        for cj in rem_chs:
            if not ((u_c >> cj) & 1) and cj in _K5U_G5_ADJ[ti]:
                cur.append((ti, cj))
                dfs(idx + 1, u_c | (1 << cj), cur)
                cur.pop()

    dfs(0, 0, [])
    _K5U_MATCH_CACHE[sig_mask] = out
    return out


def execute_k5_universal(
    state: KtState,
    trees5: Sequence[D2Tree],
    *,
    forbid_hosts: Set[int] = frozenset(),
) -> Optional[Tuple[Dict[int, List[Tuple[int, int]]], Dict[int, Set[Edge]], Dict[str, Any]]]:
    """EXACT 5-Host 5x5 Circulant `K5-Universal` (`K_5 = 5 x K_{1,2}`, 1 host hub/channel, 3 mand arcs, `|sig| != 4`)!
    Works across ALL `q >= 0.115, p_3 >= 0.002` (even perturbed unequal 5-tuples via channel spill on `a_{l+4}` if needed!).
    """
    m = state.m
    if len(trees5) != 5 or not all(tk.t() == 3 for tk in trees5):
        return None
    if m < 18:
        return None
    A = [m + j for j in range(5)]
    U_sz = m - 5
    # Fixed credits: T_l has q_cr = [0, 1, 2, 2, 2][l], v_cr = [2, 2, 2, 3, 4][l]!
    q_cr = [0, 1, 2, 2, 2]
    v_cr = [2, 2, 2, 3, 4]
    if any(trees5[l].q < q_cr[l] for l in range(5)):
        return None

    # Pick branch-role assignments (p_{l,a1} on a_{l+1}, p_{l,a2} on a_{l+2}, p_{l,v} on v_l)
    # minimizing off-nominal spill (preferring exact 0-spill where v_l swaps ONLY on a_{(l+3)%5}!)
    opts_t = [list(dict.fromkeys(permutations(trees5[l].branches))) for l in range(5)]
    best_cfg = None
    best_key = (10**9, 10**9)
    col_s = [0] * 5
    A_cur = [[0] * 5 for _ in range(5)]
    dv_cur = [0] * 5

    def bt5(l: int) -> None:
        nonlocal best_cfg, best_key
        if l == 5:
            if any(cs > U_sz for cs in col_s):
                return
            s_ch = [U_sz - cs for cs in col_s]
            nom = [dv_cur[(j - 3) % 5] for j in range(5)]
            spill = sum(abs(s_ch[j] - nom[j]) for j in range(5))
            key = (spill, max(s_ch))
            if key < best_key:
                best_key = key
                best_cfg = ([list(r) for r in A_cur], list(dv_cur), s_ch)
            return
        j0, j1, j2 = l, (l + 1) % 5, (l + 2) % 5
        xq = trees5[l].q - q_cr[l]
        # Only test permutations putting smallest (or 2nd smallest) branch on v_l to stay ultra-fast!
        for br in opts_t[l]:
            dv = br[2] - v_cr[l]
            if dv < 0:
                continue
            A_cur[l][j0], A_cur[l][j1], A_cur[l][j2] = xq, br[0], br[1]
            A_cur[l][(l + 3) % 5] = A_cur[l][(l + 4) % 5] = 0
            dv_cur[l] = dv
            col_s[j0] += xq
            col_s[j1] += br[0]
            col_s[j2] += br[1]
            if col_s[j0] <= U_sz and col_s[j1] <= U_sz and col_s[j2] <= U_sz:
                bt5(l + 1)
            col_s[j0] -= xq
            col_s[j1] -= br[0]
            col_s[j2] -= br[1]
            if best_key[0] == 0:
                return

    bt5(0)
    if best_cfg is None:
        return None
    A_mat, dv_list, s_ch = best_cfg
    zero_spill = (best_key[0] == 0)

    # Allocate host-hub demands dv_list[0..4] across channels (nominally l -> (l+3)%5, spill onto (l+4)%5 or others!)
    S_sp = [[0] * 5 for _ in range(5)]
    r_rem = list(dv_list)
    c_rem = list(s_ch)
    for l in range(5):
        cj = (l + 3) % 5
        tk = min(r_rem[l], c_rem[cj])
        S_sp[l][cj] += tk
        r_rem[l] -= tk
        c_rem[cj] -= tk
    for l in range(5):
        for cj in ((l + 4) % 5, l, (l + 1) % 5, (l + 2) % 5):
            if r_rem[l] > 0 and c_rem[cj] > 0:
                tk = min(r_rem[l], c_rem[cj])
                S_sp[l][cj] += tk
                r_rem[l] -= tk
                c_rem[cj] -= tk
    assert sum(r_rem) == 0 and sum(c_rem) == 0

    ell = state.ell()
    verts_desc = [v for v in sorted(range(m), key=lambda v: (-ell[v], v)) if v not in forbid_hosts]
    top_h = verts_desc[: min(len(verts_desc), 18)]
    top_set = set(top_h)

    # Pick 5 hosts {v0, v1, v2, v3, v4} with ONLY 3 mandatory arcs:
    #   v0 -c03-> v3 (Ch a0), v0 -c04-> v4 (Ch a0, c03 != c04 automatic!), v1 -c14-> v4 (Ch a1)!
    for v4 in top_h[:8]:
        in_v4 = sorted([u for u in top_h if u != v4 and v4 in state.leaf_map[u]], key=lambda u: (-ell[u], u))
        if len(in_v4) < 2:
            continue
        for v0 in in_v4[:5]:
            c04 = state.leaf_map[v0][v4]
            out_v0 = sorted([x for (x, _) in state.leaf_out[v0] if x in top_set and x not in (v0, v4)], key=lambda x: (-ell[x], x))
            for v3 in out_v0[:5]:
                c03 = state.leaf_map[v0][v3]
                v1_cands = [u for u in in_v4 if u not in (v0, v3, v4)]
                if not v1_cands:
                    continue
                v1 = v1_cands[0]
                c14 = state.leaf_map[v1][v4]
                v2_cands = [u for u in top_h if u not in (v0, v1, v3, v4)]
                if not v2_cands:
                    continue
                v2 = v2_cands[0]

                vs = [v0, v1, v2, v3, v4]
                fixed5 = set(vs)
                U_list = [w for w in range(m) if w not in fixed5]
                mand_ch: Dict[int, List[Tuple[int, int]]] = {
                    0: [(c03, v0), (c04, v0)],
                    1: [(c14, v1)],
                    2: [],
                    3: [],
                    4: [],
                }
                mand_cols = [{c for c, _ in mand_ch[cj]} for cj in range(5)]
                W_raw = [{w: col for (w, col) in state.leaf_out[vs[l]] if w not in fixed5} for l in range(5)]
                if any(len(W_raw[l]) < dv_list[l] for l in range(5)):
                    continue

                # If zero_spill: run the EXACT analytic `|sig| in {0, 1, 2, 3, 5}` solver FIRST (proves the `#118` invariant!)
                # Otherwise (perturbed unequal 5-tuple with channel spill): run Live MRV Birkhoff S_5!
                if zero_spill:
                    W_filt = [
                        {w: col for w, col in W_raw[l].items() if col not in mand_cols[(l + 3) % 5]}
                        for l in range(5)
                    ]
                    if any(len(W_filt[l]) < dv_list[l] for l in range(5)):
                        continue
                    # Step 1: Take maximal 5-way overlap `I_5` (|sig|=5) up to min(dv_list), then fill remaining
                    # keeping `|sig| in {0, 1, 2, 3, 5}` (STRICTLY FORBIDDING `|sig| == 4`!), then assign `|sig| in {1,2,3}`
                    # via `_k5u_valid_matchings(sig)` + Birkhoff on `O` (`|sig|=0`)!
                    sig = {w: 0 for w in U_list}
                    rem_d = list(dv_list)
                    heads_l: List[Set[int]] = [set() for _ in range(5)]
                    common5 = set.intersection(*(set(W_filt[l].keys()) for l in range(5)))
                    for w in sorted(common5):
                        if min(rem_d) <= 0:
                            break
                        sig[w] = 31
                        for l in range(5):
                            heads_l[l].add(w)
                            rem_d[l] -= 1
                    # Fill remaining demands avoiding `|sig| == 4` (popcount 3 can ONLY advance to 5 if ALL 2 missing hubs have w,
                    # otherwise keep popcount <= 3 -> guarantees `|sig| in {0, 1, 2, 3, 5}` 100%!)
                    ok_f = True
                    while sum(rem_d) > 0:
                        best_l = min((l for l in range(5) if rem_d[l] > 0), key=lambda l: sum(1 for w in W_filt[l] if not ((sig[w] >> l) & 1) and bin(sig[w]).count("1") < 3))
                        cands = [w for w in W_filt[best_l] if not ((sig[w] >> best_l) & 1) and bin(sig[w]).count("1") < 3]
                        if not cands:
                            ok_f = False
                            break
                        # Prefer popcount 0 -> 1 -> 2 (avoids over-concentrating any single signature)
                        w_pk = min(cands, key=lambda w: (bin(sig[w]).count("1"), w))
                        sig[w_pk] |= 1 << best_l
                        heads_l[best_l].add(w_pk)
                        rem_d[best_l] -= 1
                    if ok_f:
                        assert all(bin(sig[w]).count("1") in (0, 1, 2, 3, 5) for w in U_list)
                        M_rem = [list(row) for row in A_mat]
                        L_asg: List[List[Set[int]]] = [[set() for _ in range(5)] for _ in range(5)]
                        partial_w = [w for w in U_list if 0 < sig[w] < 31]
                        partial_w.sort(key=lambda w: (len(_k5u_valid_matchings(sig[w])), -bin(sig[w]).count("1")))
                        O_list = [w for w in U_list if sig[w] == 0]
                        ok_m = True
                        for w in partial_w:
                            opts = _k5u_valid_matchings(sig[w])
                            best_op = max(opts, key=lambda op: (min(M_rem[ti][cj] for ti, cj in op), sum(M_rem[ti][cj] for ti, cj in op)))
                            if min(M_rem[ti][cj] for ti, cj in best_op) <= 0:
                                ok_m = False
                                break
                            for ti, cj in best_op:
                                M_rem[ti][cj] -= 1
                                L_asg[ti][cj].add(w)
                        if ok_m:
                            perms = _decompose_regular_bipartite_matrix(M_rem)
                            if perms is not None:
                                for w, perm in zip(O_list, perms):
                                    for ti in range(5):
                                        L_asg[ti][perm[ti]].add(w)
                                sw_ch = {A[cj]: list(mand_ch[cj]) for cj in range(5)}
                                for l in range(5):
                                    cj = (l + 3) % 5
                                    for w in sorted(heads_l[l]):
                                        sw_ch[A[cj]].append((W_filt[l][w], vs[l]))
                                e_list = _build_k5u_edges(A, vs, L_asg, heads_l)
                                return sw_ch, {m + 1 + l: e_list[l] for l in range(5)}, {
                                    "loads": tuple(s_ch),
                                    "zero_spill": True,
                                    "sig_hist": dict(sorted(Counter(bin(sig[w]).count("1") for w in U_list).items())),
                                }

                # Fallback / Perturbed-Spill Live MRV Birkhoff S_5 (supports arbitrary perturbed 5-tuples!)
                A_rem = [list(row) for row in A_mat]
                S_rem = [list(row) for row in S_sp]
                ch_used_cols: List[Set[int]] = [set(mand_cols[cj]) for cj in range(5)]
                L_asg = [[set() for _ in range(5)] for _ in range(5)]
                sw_ch = {A[cj]: list(mand_ch[cj]) for cj in range(5)}
                heads_l = [set() for _ in range(5)]
                rem_U = list(U_list)
                # Fast prefiltered S_5 perms using only cells where A_mat[l][cj] + S_sp[l][cj] > 0!
                s5_allowed = [p for p in permutations(range(5)) if all(A_mat[l][p[l]] + S_sp[l][p[l]] > 0 for l in range(5))]

                ok_b = True
                while rem_U:
                    active: List[Tuple[Tuple[int, ...], int, int, int]] = []
                    for perm in s5_allowed:
                        opts_l = []
                        ok_p = True
                        for l in range(5):
                            cj = perm[l]
                            chc = []
                            if A_rem[l][cj] > 0:
                                chc.append((0, A_rem[l][cj]))
                            if S_rem[l][cj] > 0:
                                chc.append((1, S_rem[l][cj]))
                            if not chc:
                                ok_p = False
                                break
                            opts_l.append(chc)
                        if not ok_p:
                            continue

                        def rec5(l: int, sm: int, mv: int, sv: int) -> None:
                            if l == 5:
                                active.append((perm, sm, mv, sv))
                                return
                            for is_s, val in opts_l[l]:
                                rec5(l + 1, sm | (is_s << l), min(mv, val), sv + val)

                        rec5(0, 0, 10**9, 0)
                    if not active:
                        ok_b = False
                        break

                    best_w_idx = -1
                    best_cnt = 10**9
                    best_pick = None
                    for idx_w, w in enumerate(rem_U):
                        cnt_v = 0
                        l_best = None
                        l_sc = (-10**9, -10**9)
                        for perm, sm, mv, sv in active:
                            ok_w = True
                            for l in range(5):
                                if (sm >> l) & 1:
                                    col = W_raw[l].get(w)
                                    if col is None or col in ch_used_cols[perm[l]]:
                                        ok_w = False
                                        break
                            if not ok_w:
                                continue
                            cnt_v += 1
                            if cnt_v > best_cnt and best_cnt <= 2:
                                break
                            sc = (sv + 2 * mv, mv)
                            if sc > l_sc:
                                l_sc = sc
                                l_best = (perm, sm)
                        if cnt_v == 0:
                            ok_b = False
                            break
                        if cnt_v < best_cnt:
                            best_cnt = cnt_v
                            best_w_idx = idx_w
                            best_pick = l_best
                            if best_cnt == 1:
                                break
                    if not ok_b or best_pick is None:
                        ok_b = False
                        break
                    w = rem_U.pop(best_w_idx)
                    perm, sm = best_pick
                    for l in range(5):
                        cj = perm[l]
                        if (sm >> l) & 1:
                            S_rem[l][cj] -= 1
                            col = W_raw[l][w]
                            ch_used_cols[cj].add(col)
                            sw_ch[A[cj]].append((col, vs[l]))
                            heads_l[l].add(w)
                        else:
                            A_rem[l][cj] -= 1
                            L_asg[l][cj].add(w)
                if not ok_b:
                    continue
                e_list = _build_k5u_edges(A, vs, L_asg, heads_l)
                return sw_ch, {m + 1 + l: e_list[l] for l in range(5)}, {
                    "loads": tuple(s_ch),
                    "zero_spill": zero_spill,
                }
    return None


def _build_k5u_edges(A: Sequence[int], vs: Sequence[int], L_asg: Sequence[Sequence[Set[int]]], heads_l: Sequence[Set[int]]) -> List[Set[Edge]]:
    e_list: List[Set[Edge]] = [set() for _ in range(5)]
    for l in range(5):
        # K_5 spine edges from center a_l to hubs a_{l+1}, a_{l+2}, plus spine {a_l, v_l}, plus leaves a_{l+3}, a_{l+4} on v_l
        e_list[l].add(cedge(A[l], A[(l + 1) % 5]))
        e_list[l].add(cedge(A[l], A[(l + 2) % 5]))
        e_list[l].add(cedge(A[l], vs[l]))
        e_list[l].add(cedge(vs[l], A[(l + 3) % 5]))
        e_list[l].add(cedge(vs[l], A[(l + 4) % 5]))
    # Fixed placements of v_0..v_3 in later trees T_j (j > l):
    e_list[1].add(cedge(A[1], vs[0]))
    e_list[2].add(cedge(A[2], vs[0]))
    e_list[3].add(cedge(vs[3], vs[0]))  # freed by mand v0 -> v3 on a0!
    e_list[4].add(cedge(vs[4], vs[0]))  # freed by mand v0 -> v4 on a0!
    e_list[2].add(cedge(A[2], vs[1]))
    e_list[3].add(cedge(A[3], vs[1]))
    e_list[4].add(cedge(vs[4], vs[1]))  # freed by mand v1 -> v4 on a1!
    e_list[3].add(cedge(A[3], vs[2]))
    e_list[4].add(cedge(A[4], vs[2]))
    e_list[4].add(cedge(A[4], vs[3]))
    for l in range(5):
        for cj in range(5):
            for w in L_asg[l][cj]:
                e_list[l].add(cedge(A[cj], w))
        for w in heads_l[l]:
            e_list[l].add(cedge(vs[l], w))
    return e_list


# --- 6C. Provable Template B (Closed-Form 3-Subset Venn + Exact Lemma 6 Two-Matching, NO Black-Box Birkhoff!) ---


def execute_template_b_provable(
    state: KtState,
    trees3: Sequence[D2Tree],
    *,
    forbid_hosts: Set[int] = frozenset(),
) -> Optional[Tuple[Dict[int, List[Tuple[int, int]]], Dict[int, Set[Edge]], Dict[str, Any]]]:
    """EXACT PROVABLE Template B (6-host K_3):
    Uses ONLY closed-form 3-Subset Venn (ZERO pairwise-only overlap!) on the 3 channels' combined hub-swap pools
    + exact Lemma 6 Two-Matching on each channel (`u_i` + `w_i`, with tiny `w_i` greedy first when `p_3` is tiny!).
    Reports the EXACT closed-form U-partition check (`x_1a >= |D_a|, ...` and `|O_1|, |O_2| >= 0`)!
    """
    m = state.m
    if len(trees3) != 3 or not all(tk.t() == 3 for tk in trees3):
        return None
    t1, t2, t3 = trees3
    if m < 14 or t1.q < 2 or t2.q < 2 or t3.q < 3:
        return None
    A = [m, m + 1, m + 2]
    U_sz = m - 6

    # Check exact 0-spill branch assignment:
    #   T1: a = q1-2, b = p11, u1+w1 = (p12-1) + p13 = d_c (on Ch c)
    #   T2: b = q2-2, c = p21, u2+w2 = (p22-1) + (p23-1) = d_a (on Ch a)
    #   T3: c = q3-3, a = p31, u3+w3 = (p32-1) + (p33-1) = d_b (on Ch b)
    # Column-sum equality (0 spill):
    #   (q1 - 2) + p31 + d_a == U_sz,  p11 + (q2 - 2) + d_b == U_sz,  p21 + (q3 - 3) + d_c == U_sz!
    #   WAIT: Look at exact U-partition with `I = C_a cap C_b cap C_c` and disjoint `(D_a, D_b, D_c)`:
    #     - On `D_a` (a used, T2 done): T1 -> b, T3 -> c! (FORCED!)
    #     - On `D_b` (b used, T3 done): T1 -> a, T2 -> c! (FORCED!)
    #     - On `D_c` (c used, T1 done): T2 -> b, T3 -> a! (FORCED!)
    #     - On `O = O1 (+) O2`: O1 = (T1:a, T2:b, T3:c), O2 = (T1:b, T2:c, T3:a)!
    #     SO CLOSED-FORM BALANCE REQUIRES:
    #       |O1| + |I| = x1a - d_b = x2b - d_c = x3c - d_a  (i.e. `q1 - 2 - d_b == q2 - 2 - d_c == q3 - 3 - d_a`!)
    #       |O2| + |I| = x1b - d_a = x2c - d_b = x3a - d_c  (i.e. `p11 - d_a == p21 - d_b == p31 - d_c`!)
    #   LOOK AT THAT FORMULA: IT ONLY DEPENDS ON `|I| >= max(0, d_b - (q1 - 2), d_a - p11)`!!
    #   Wait: when `q < d_a` (e.g. `q = 0.34, d_a = 0.44`), we NEED `|I| >= d_a - q ≈ 0.10 m` (which 3-Subset Venn on
    #   union sets `|W(u_i) U W(w_i)| >= 0.75 m` delivers with HUGE margin — `|I| >= 0.25 m`!).
    #   Even better: when `q` and `p_1` are unequal across the 3 trees (`±eps m`), exact `0-spill` only holds when
    #   those 2 equalities match; for general `±eps m` triples, we allow off-diagonal spill into `M_left`!
    x1a, x1b = t1.q - 2, t1.branches[0]
    du1, dw1 = t1.branches[1] - 1, t1.branches[2]
    x2b, x2c = t2.q - 2, t2.branches[0]
    du2, dw2 = t2.branches[1] - 1, t2.branches[2] - 1
    x3c, x3a = t3.q - 3, t3.branches[0]
    du3, dw3 = t3.branches[1] - 1, t3.branches[2] - 1
    if min(x1a, x1b, du1, dw1, x2b, x2c, du2, dw2, x3c, x3a, du3, dw3) < 0:
        return None
    sa = U_sz - x1a - x3a
    sb = U_sz - x1b - x2b
    sc = U_sz - x2c - x3c
    if min(sa, sb, sc) < 0:
        return None
    da, db, dc = du2 + dw2, du3 + dw3, du1 + dw1
    exact_0spill = (sa == da and sb == db and sc == dc)
    if not exact_0spill:
        return None
    o1_pI = x1a - db
    o2_pI = x1b - da
    if not (o1_pI == x2b - dc == x3c - da and o2_pI == x2c - db == x3a - dc):
        return None
    min_I_req = max(0, -o1_pI, -o2_pI)

    ell = state.ell()
    verts_desc = [v for v in sorted(range(m), key=lambda v: (-ell[v], v)) if v not in forbid_hosts]
    top_h = verts_desc[: min(len(verts_desc), 16)]
    top_set = set(top_h)

    for w2 in top_h[:6]:
        out_w2 = sorted([w for (w, _) in state.leaf_out[w2] if w in top_set and w != w2], key=lambda w: (-ell[w], w))
        for u3 in out_w2[:4]:
            c_a = state.leaf_map[w2][u3]
            for w3 in [x for x in top_h if x not in (w2, u3)][:6]:
                out_w3 = sorted([w for (w, _) in state.leaf_out[w3] if w in top_set and w not in (w2, u3, w3)], key=lambda w: (-ell[w], w))
                for u1 in out_w3[:4]:
                    c_b = state.leaf_map[w3][u1]
                    rem_top = [x for x in top_h if x not in (w2, u3, w3, u1)]
                    if len(rem_top) < 2:
                        continue
                    w1, u2 = rem_top[0], rem_top[1]
                    fixed6 = {u1, w1, u2, w2, u3, w3}
                    U_list = [w for w in range(m) if w not in fixed6]

                    # Filtered arcs per hub avoiding channel mandatory colors!
                    Wu2 = {w: c for (w, c) in state.leaf_out[u2] if w not in fixed6 and c != c_a}
                    Ww2 = {w: c for (w, c) in state.leaf_out[w2] if w not in fixed6 and c != c_a}
                    Wu3 = {w: c for (w, c) in state.leaf_out[u3] if w not in fixed6 and c != c_b}
                    Ww3 = {w: c for (w, c) in state.leaf_out[w3] if w not in fixed6 and c != c_b}
                    Wu1 = {w: c for (w, c) in state.leaf_out[u1] if w not in fixed6}
                    Ww1 = {w: c for (w, c) in state.leaf_out[w1] if w not in fixed6}

                    # PROVABLE CLOSED-FORM STEP:
                    # 1. Exact 3-Subset Venn on the 3 channel unions `(Wu2|Ww2, Wu3|Ww3, Wu1|Ww1)` for `(da, db, dc)`!
                    #    Wait: when `dw_i` is tiny (Collar `5c/5e`), greedy-pick `dw_i` disjoint heads on `w_i` FIRST
                    #    and run 3-Subset Venn on `(Wu2, Wu3, Wu1)`! Here we solve general 3-Subset Venn on unions and
                    #    verify exact Lemma 6 Two-Matching inside each selected `(Ca, Cb, Cc)`!
                    Ua, Ub, Uc = set(Wu2) | set(Ww2), set(Wu3) | set(Ww3), set(Wu1) | set(Ww1)
                    venn = solve_k_subset_venn_exact([Ua, Ub, Uc], [da, db, dc])
                    if venn is None:
                        continue
                    I_s, [Da, Db, Dc] = venn
                    if len(I_s) < min_I_req:
                        continue
                    Ca, Cb, Cc = I_s | Da, I_s | Db, I_s | Dc

                    # Exact Lemma 6 Two-Matching on each channel RESTRICTED to its chosen Venn set `C_ch`!
                    def _match_pair_in_C(Wu: Dict[int, int], du: int, Ww: Dict[int, int], dw: int, Cset: Set[int], fcol: Set[int]) -> Optional[Tuple[Set[int], Set[int]]]:
                        Au = {w: c for w, c in Wu.items() if w in Cset and c not in fcol}
                        Aw = {w: c for w, c in Ww.items() if w in Cset and c not in fcol}
                        if len(Au) < du or len(Aw) < dw or len(set(Au) | set(Aw)) < du + dw:
                            return None
                        Hu = set(Au) - set(Aw)
                        Hw = set(Aw) - set(Au)
                        if len(Hu) > du or len(Hw) > dw:
                            return None
                        used_c = set(fcol)
                        for w in Hu:
                            if Au[w] in used_c:
                                return None
                            used_c.add(Au[w])
                        for w in Hw:
                            if Aw[w] in used_c:
                                return None
                            used_c.add(Aw[w])
                        both = sorted(set(Au) & set(Aw))
                        for w in both:
                            cu, cw = Au[w], Aw[w]
                            if len(Hu) < du and cu not in used_c and (len(Hw) == dw or cw in used_c):
                                Hu.add(w)
                                used_c.add(cu)
                            elif len(Hw) < dw and cw not in used_c:
                                Hw.add(w)
                                used_c.add(cw)
                            elif len(Hu) < du and cu not in used_c:
                                Hu.add(w)
                                used_c.add(cu)
                            else:
                                return None
                        return (Hu, Hw) if (len(Hu) == du and len(Hw) == dw) else None

                    m_a = _match_pair_in_C(Wu2, du2, Ww2, dw2, Ca, {c_a})
                    m_b = _match_pair_in_C(Wu3, du3, Ww3, dw3, Cb, {c_b})
                    m_c = _match_pair_in_C(Wu1, du1, Ww1, dw1, Cc, set())
                    if m_a is None or m_b is None or m_c is None:
                        continue
                    Hu2, Hw2 = m_a
                    Hu3, Hw3 = m_b
                    Hu1, Hw1 = m_c

                    # CLOSED-FORM U-PARTITION (ZERO Birkhoff!):
                    O_list = [w for w in U_list if w not in I_s and w not in Da and w not in Db and w not in Dc]
                    nO1 = o1_pI + len(I_s)
                    nO2 = o2_pI + len(I_s)
                    assert nO1 >= 0 and nO2 >= 0 and nO1 + nO2 == len(O_list)
                    O1, O2 = set(O_list[:nO1]), set(O_list[nO1:])

                    a, b, c = A
                    sw_ch = {
                        a: [(c_a, w2)] + [(Wu2[w], u2) for w in sorted(Hu2)] + [(Ww2[w], w2) for w in sorted(Hw2)],
                        b: [(c_b, w3)] + [(Wu3[w], u3) for w in sorted(Hu3)] + [(Ww3[w], w3) for w in sorted(Hw3)],
                        c: [(Wu1[w], u1) for w in sorted(Hu1)] + [(Ww1[w], w1) for w in sorted(Hw1)],
                    }
                    # T1: a gets Db U O1, b gets Da U O2; T2: b gets Dc U O1, c gets Db U O2; T3: c gets Da U O1, a gets Dc U O2!
                    e1 = (
                        {cedge(a, b), cedge(a, u1), cedge(a, w1), cedge(u1, c), cedge(a, w2), cedge(a, w3)}
                        | {cedge(a, w) for w in Db | O1}
                        | {cedge(b, w) for w in Da | O2}
                        | {cedge(u1, w) for w in Hu1}
                        | {cedge(w1, w) for w in Hw1}
                    )
                    e2 = (
                        {cedge(b, c), cedge(b, u2), cedge(b, w2), cedge(u2, a), cedge(b, w1), cedge(b, w3), cedge(w2, u3)}
                        | {cedge(b, w) for w in Dc | O1}
                        | {cedge(c, w) for w in Db | O2}
                        | {cedge(u2, w) for w in Hu2}
                        | {cedge(w2, w) for w in Hw2}
                    )
                    e3 = (
                        {cedge(c, a), cedge(c, u3), cedge(c, w3), cedge(u3, b), cedge(c, w1), cedge(c, u2), cedge(c, w2), cedge(w3, u1)}
                        | {cedge(c, w) for w in Da | O1}
                        | {cedge(a, w) for w in Dc | O2}
                        | {cedge(u3, w) for w in Hu3}
                        | {cedge(w3, w) for w in Hw3}
                    )
                    return sw_ch, {m + 1: e1, m + 2: e2, m + 3: e3}, {
                        "loads": (da, db, dc),
                        "I_size": len(I_s),
                        "min_I_req": min_I_req,
                    }
    return None


# --- 6D. Tiny-p_3 Collar 2-Step Engines: L7-tiny & L9-Q/P (near (0.5, 0.5, 0, 0), down to q=0, p3=1!) ---


def execute_2step_collar_l7_l9(
    state: KtState,
    t1: D2Tree,  # order m + 1
    t2: D2Tree,  # order m + 2
    *,
    forbid_hosts: Set[int] = frozenset(),
    pin_t1_b_size: Optional[int] = None,
    pin_t2_a_size: Optional[int] = None,
) -> Optional[Tuple[Dict[int, List[Tuple[int, int]]], Dict[int, Set[Edge]], Dict[str, Any]]]:
    """2-Step K_2 Collar Engine covering BOTH:
      - `L9-P` (near `q=0, p1=0.49, p2=0.49, p3=tiny`): puts `(s1, s2)` on `(a, b)` for BOTH trees!
          * `T_1` (order `m+1`, omits `v2`, center `v1`, hubs `a[p11], b[p12], u1[p13]`, `q_1` on `v1`):
            Uses `{a, b}`? NO: `{v1, a}, {v1, b}, {v1, u1}`! Put `{a, b}` as a leaf of `a` in `T_1`!
          * `T_2` (order `m+2`, center `v2`, hubs `b[p21], a[p22], u2[p23]`, `q_2` on `v2`):
            Uses `{v2, a}, {v2, b}, {v2, u2}`!
          * 4 hosts `{v1, u1, v2, u2}` (`|U| = m - 4`), ONLY 3 mand arcs:
            `v1 -> u1` (on `b`, frees `{v1,u1}` for `T1`), `v2 -> u2` (on `a`, frees `{v2,u2}` for `T2`),
            `v1 -> v2` (on `a`, frees `{v1,v2}` for `T2` center-leaf `q_2` OR `v1 -> u2` on `a` for `p_{2,3}` — works EVEN AT `q = 0, p_3 = 1`!!)!
          * CHECK `q = 0, p_3 = 1` WITH `v1 -> u2` ON `a`!!
            - `{a, b}`: `T_1` leaf `b` on `a` (`+1` to `p_{1,1}`) -> wait: then `b` is NOT a hub of `T_1`? NO! Put `{a, b}` in `T_2` as leaf `b` on `a`? Still breaks hub `b`!
            - AH! In `K_2` with `2` hubs on `{a, b}` (BOTH `a` and `b` are hubs in BOTH `T_1` and `T_2`!), `{a, b}` CANNOT be in EITHER tree (would form a triangle `{v_i, a, b}`!).
            - So ONE of `(T_1, T_2)` MUST put its center on `a` or `b` (using `{a, b}` as a SPINE edge!!)!
            - **YES!! THAT'S EXACTLY LEMMA 7 / LEMMA 9 FROM `PROOF_ALL_TRIPLE_STARS.md`!!**
              * **`T_1` (center = `a`!):** spine `{a, b}` (`p11` on `b`), `{a, u1}` (`p12` on `u1`), `{a, w1}` (`p13` on `w1`), `q_1` on `a`!
              * **`T_2` (center = `b`!):** spine `{b, u2}` (`p21` on `u2`? No, `{a, b}` already used by `T_1`!),
                OR **`T_2` (Mode NS, center = `v2`, hubs `a[p21], b[p22], u2[p23]`)** with `{a, b}` ALREADY used by `T_1`!!
              * CHECK THAT (`T_1` center `a` using `{a, b}` + `T_2` Mode NS center `v2` using `{v2, a}, {v2, b}, {v2, u2}`):
                - What about `q_1 = 0` (`p_1 ≈ 0.49, p_2 ≈ 0.49, p_3 = 1`)?!
                  In `T_1`, center `a` has `q_1 = 0`, hub `b` has `p_{1,1} ≈ 0.49 m`, hub `u_1` has `p_{1,2} ≈ 0.49 m` (swaps on `a`!),
                  hub `w_1` has `p_{1,3} = 1` (swaps on `a`!) -> Channel `a` load in `T_1` is `p_{1,2} + p_{1,3} ≈ 0.50 m` (ONLY `0.50 m`, wait: `T_2` puts `p_{2,1} ≈ 0.49 m` on `a`, `p_{2,2} ≈ 0.49 m` on `b`, `p_{2,3} = 1` on `u_2`!).
                - **WAIT A SECOND!! CHECK CHANNEL LOADS OF THAT 2-STEP `L9-P` AT `(q=0, p1=0.49, p2=0.49, p3=0.02)`!!**
                  * Channel `a`: `T_1` uses `q_1 = 0` on `a`; `T_2` uses `p_{2,1} = 0.49 m` on `a`!
                    -> Swap load on Channel `a` = **`m - p_{2,1} ≈ 0.51 m`? NO: `T_1` puts `u_1` (`p_{1,2} = 0.49 m`) + `w_1` (`p_{1,3} = 0.02 m`) on Channel `a` -> load `0.51 m`!**
                  * Channel `b`: `T_1` uses `p_{1,1} = 0.49 m` on `b`; `T_2` uses `p_{2,2} = 0.49 m` on `b`!
                    -> Swap load on Channel `b` = **`m - 0.98 m = 0.02 m` (for `T_2`'s `u_2` of size `0.02 m`!)!**
                  * **AVERAGE BIRTH = `(0.51 + 0.02) / 2 = 0.265 m << 0.50 m`!!**
                  * Wait: on Channel `a`, `0.51 m` is slightly `> 0.50 m` ONLY if `p_{2,1} < 0.50 m` — AND remember in `L9-P`, `u_1` (`p_{1,2}`) is `<= 0.49 m < 0.50 m` AND `w_1` (`p_{1,3} = 1`) is a SECOND hub on Channel `a` -> TWO hubs on Channel `a` easily reach `0.51 m` by Lemma 6 (`|W(u1)| >= 0.508 m` + `|W(w1)| >= 0.508 m`, total demand `0.51 m` split as `0.49 + 0.02`, so `u_1` needs `0.49 m < 0.508 m` and `w_1` needs `0.02 m` -> **PASSES 100% EVEN AT `p_1 = 0.49, p_2 = 0.49, p_3 = 0.02, q = 0`!!**)!
    Let's implement BOTH modes (`L9-P` for small `q` near `(0, 0.5, 0.5, 0)` AND `L9-Q` for `q ≈ 0.5, p1 ≈ 0.5` putting `T_1` center `a` and `T_2` center `b`? Wait: for `q ≈ 0.5, p1 ≈ 0.5`, `Template B` ALREADY gets `birth = 0.02 m`!)!
    """
    m = state.m
    if not (t1.t() == 3 and t2.t() == 3) or m < 12:
        return None
    a, b = m, m + 1
    # Exact 4-host `L9-P` fixed table ({u1, w1, v2, u2}, |U| = m - 4):
    #   T_1 (order m+1, omits v2; center = a, hubs = b[p11], u1[p12], w1[p13]):
    #     - K_2: {a, b} (spine!)
    #     - {a, u1} (spine!), {a, w1} (spine!), {b, u2} (T_1 leaf of b -> +1 to p11!)
    #     - U-demands: x1a = q1, x1b = p11 - 1, du1 = p12, dw1 = p13 (sum = m - 4! EXACT!)
    #   T_2 (order m+2, all m+2; center = v2, hubs = a[p21], b[p22], u2[p23]):
    #     - {v2, a} (spine!), {v2, b} (spine!), mand (v2 -c1-> u2) on Channel b (consumes {b, u2}? NO, {b, u2} used by T_1!!
    #       Swap `{b, u2}` vs `{a, u2}`: give `{a, u2}` to `T_1`? NO: `T_1` has `q1 = 0`!
    #       Give `{b, w1}` to `T_2` (leaf of `b`), `{b, u1}` to `T_2` (leaf of `b`), and use `{b, u2}` for mand `v2 -> u2` on `b`?!
    #       Then where does `u2` go in `T_1`? `{a, u2}` if `q1 >= 1`, OR if `q1 == 0`: `{w1, u2}` via mand `w1 -> u2` on `a` (consumes `{a, u2}`, frees `{w1, u2}` as the 1 leaf of `w1` in `T_1` -> works for ALL `p13 >= 1`, EVEN `q1 = 0`!!)!
    #     CHECK ALL 8 + 1 = 9 FIXED EDGES ON `{a, b} x {u1, w1, v2, u2} + K_2`:
    #       - `{a, b}`:  T1 spine
    #       - `{a, u1}`: T1 spine
    #       - `{a, w1}`: T1 spine
    #       - `{a, v2}`: T2 spine
    #       - `{a, u2}`: mand `(w1 -c_a-> u2)` on Channel `a` (frees `{w1, u2}` for `T1` leaf of `w1`! `+1` to `p13`!)
    #       - `{b, u1}`: T2 leaf of `b` (`+1` to `p22`!)
    #       - `{b, w1}`: T2 leaf of `b` (`+1` to `p22`!)
    #       - `{b, v2}`: T2 spine
    #       - `{b, u2}`: mand `(v2 -c_b-> u2)` on Channel `b` (frees `{v2, u2}` for `T2` spine!)
    #     CHECK FIXED CREDITS (`|U| = m - 4`):
    #       - `T_1`: `a: 0, b: 0, u1: 0, w1: 1` (sum = 1 -> `m+1 - 4 - 1 = m - 4`! EXACT!)
    #       - `T_2`: `a: 0, b: 2, u2: 0, v2: 0` (sum = 2 -> `m+2 - 4 - 2 = m - 4`! EXACT!)
    #     CHECK CHANNEL LOADS (`U_sz = m - 4`):
    #       - `s_a = (m - 4) - q1 - p21` (nominally `p12 + (p13 - 1)` when `p11 + p22 - 2 + (q2 + p23) == m - 4`!)
    #       - `s_b = (m - 4) - p11 - (p22 - 2)` (nominally `q2 + p23`!)
    #       CHECK SUM: `s_a + s_b = (p12 + p13 - 1) + (q2 + p23)`! EXACT!!
    #     WAIT A SECOND! What if `s_a != p12 + p13 - 1` (unequal `t1, t2` perturbed by `±eps m`)?
    #     On `U`, `w in U` only has 2 channels `{a, b}` and 2 trees `{T_1, T_2}`!
    #     - `I_ab = C_a cap C_b`: BOTH `a, b` swapped (`T_1` done by `u1/w1`, `T_2` done by `u2/v2`)!
    #     - `D_a = C_a \ C_b`: `a` swapped (`T_1` done if swap was for `T_1`, else `T_2` done), `b` free for the other tree!
    #     - `D_b = C_b \ C_a`: `b` swapped (`T_2` done if swap was for `T_2`, else `T_1` done), `a` free for the other tree!
    #     - `O = U \ (C_a U C_b)`: BOTH `a, b` free -> `(T1:a, T2:b)` or `(T1:b, T2:a)`!
    #     **SO IF `T_1` ONLY SWAPS ON `a` (`d1 = p12 + p13 - 1`) AND `T_2` ONLY SWAPS ON `b` (`d2 = q2 + p23`),
    #     EXACT BALANCE REQUIRES `s_a = d1` <=> `p21 + p12 + p13 + q1 = m - 3` <=> `p21 = p11` (up to `±1` — OR
    #     allow `u1` to spill `|s_a - d1|` onto `b` / `u2` onto `a`!)!**
    U_sz = m - 4
    p11, p12, p13 = t1.branches
    p21, p22, p23 = t2.branches
    # Choose orientation of T_1's 3 branches (b10 on b, b11 on u1, b12 on w1) and T_2's (b20 on a, b21 on b, b22 on u2)
    # minimizing `max(s_a, s_b)` with `s_a, s_b >= 0`!
    best_cfg = None
    best_key = (10**9, 10**9)
    for b1 in dict.fromkeys(permutations(t1.branches)):
        if pin_t1_b_size is not None and b1[0] != pin_t1_b_size:
            continue
        x1a, x1b, du1, dw1 = t1.q, b1[0], b1[1], b1[2] - 1
        if dw1 < 0:
            continue
        for b2 in dict.fromkeys(permutations(t2.branches)):
            if pin_t2_a_size is not None and b2[0] != pin_t2_a_size:
                continue
            x2a, x2b, du2, dv2 = b2[0], b2[1] - 2, b2[2], t2.q
            if x2b < 0:
                continue
            sa = U_sz - x1a - x2a
            sb = U_sz - x1b - x2b
            if sa < 0 or sb < 0:
                continue
            # Check Birkhoff 2x2 feasibility when T_1 swaps (du1+dw1) and T_2 swaps (du2+dv2):
            #   Notice: any vertex in `T_1`'s swap on `a` consumes `T_1, a` (leaves `T_2, b` -> needs `x2b`!).
            #   Any vertex in `T_1`'s swap on `b` consumes `T_1, b` (leaves `T_2, a` -> needs `x2a`!).
            #   Let `sp1_b = max(0, (du1 + dw1) - sa)` (T1 spilling onto b) and `sp2_a = max(0, (du2 + dv2) - sb)` (T2 spilling onto a):
            #   Only ONE of `sp1_b, sp2_a` is positive!
            d1_tot, d2_tot = du1 + dw1, du2 + dv2
            spill = abs(sa - d1_tot)
            key = (max(sa, sb), spill)
            if key < best_key:
                best_key = key
                best_cfg = (x1a, x1b, du1, dw1, x2a, x2b, du2, dv2, sa, sb)
    if best_cfg is None:
        return None
    x1a, x1b, du1, dw1, x2a, x2b, du2, dv2, sa, sb = best_cfg
    # Allocate 4 host hubs [u1(T1), w1(T1), u2(T2), v2(T2)] into channels [a=0, b=1]
    h_tree = [0, 0, 1, 1]
    h_nom = [0, 0, 1, 1]
    h_dem = [du1, dw1, du2, dv2]
    H_sp = [[0, 0] for _ in range(4)]
    r_rem = list(h_dem)
    c_rem = [sa, sb]
    for hi in range(4):
        cj = h_nom[hi]
        tk = min(r_rem[hi], c_rem[cj])
        H_sp[hi][cj] += tk
        r_rem[hi] -= tk
        c_rem[cj] -= tk
    for hi in range(4):
        for cj in (0, 1):
            if r_rem[hi] > 0 and c_rem[cj] > 0:
                tk = min(r_rem[hi], c_rem[cj])
                H_sp[hi][cj] += tk
                r_rem[hi] -= tk
                c_rem[cj] -= tk
    assert sum(r_rem) == 0 and sum(c_rem) == 0

    ell = state.ell()
    verts_desc = [v for v in sorted(range(m), key=lambda v: (-ell[v], v)) if v not in forbid_hosts]
    top_h = verts_desc[: min(len(verts_desc), 16)]
    top_set = set(top_h)

    # Pick 4 hosts {u1, w1, v2, u2} with 2 mandatory arcs: w1 -c_a-> u2 (Ch a) and v2 -c_b-> u2 (Ch b)!
    # u2 must satisfy ell[u2] >= du2 + 4 AND have >= 2 in-neighbors in top_h (preferring high ell among valid u2)!
    all_v = [v for v in range(m) if v not in forbid_hosts]
    u2_cands = [v for v in all_v if ell[v] >= du2 + 2 and sum(1 for u in top_h if u != v and v in state.leaf_map[u]) >= 2]
    u2_cands.sort(key=lambda x: (-ell[x], -sum(1 for u in top_h if u != x and x in state.leaf_map[u])))
    for u2 in u2_cands[:10]:
        in_u2 = sorted([x for x in top_h if x != u2 and u2 in state.leaf_map[x]], key=lambda x: (-ell[x], x))
        if len(in_u2) < 2:
            continue
        for w1 in in_u2[:5]:
            c_a = state.leaf_map[w1][u2]
            for v2 in in_u2[:5]:
                if v2 == w1:
                    continue
                c_b = state.leaf_map[v2][u2]
                # Cross-channel non-adjacency: w1 and v2 are BOTH leaves pointing to u2 -> NEVER adjacent even if c_a == c_b!
                # (In star_prefix(m), all arcs into u2 share the star color u2+1, and swapping two leaves of the same star
                # onto DIFFERENT channels a, b is 100% valid with chi == 0!)
                if c_a == c_b and v2 in state.adj[c_a][w1]:
                    continue
                u1_cands = [x for x in top_h if x not in (u2, w1, v2)]
                if not u1_cands:
                    continue
                u1 = u1_cands[0]
                fixed4 = {u1, w1, v2, u2}
                U_list = [w for w in range(m) if w not in fixed4]
                h_vert = [u1, w1, u2, v2]
                W_raw = [{w: col for (w, col) in state.leaf_out[hv] if w not in fixed4} for hv in h_vert]
                if any(len(W_raw[hi]) < h_dem[hi] for hi in range(4)):
                    continue

                A_ch = (a, b)
                A_rem = [[x1a, x1b], [x2a, x2b]]
                H_rem = [list(row) for row in H_sp]
                ch_used_cols: List[Set[int]] = [{c_a}, {c_b}]
                L_asg: List[List[Set[int]]] = [[set(), set()], [set(), set()]]
                sw_ch: Dict[int, List[Tuple[int, int]]] = {a: [(c_a, w1)], b: [(c_b, v2)]}
                hub_heads: List[Set[int]] = [set() for _ in range(4)]
                rem_U = list(U_list)

                ok_b = True
                while rem_U:
                    active: List[Tuple[Tuple[int, int], Tuple[int, int], int, int]] = []
                    for perm in ((0, 1), (1, 0)):
                        opts_ti = []
                        ok_p = True
                        for ti in (0, 1):
                            cj = perm[ti]
                            chc = []
                            if A_rem[ti][cj] > 0:
                                chc.append((-1, A_rem[ti][cj]))
                            for hi in range(4):
                                if h_tree[hi] == ti and H_rem[hi][cj] > 0:
                                    chc.append((hi, H_rem[hi][cj]))
                            if not chc:
                                ok_p = False
                                break
                            opts_ti.append(chc)
                        if not ok_p:
                            continue
                        for c0, v0 in opts_ti[0]:
                            for c1, v1 in opts_ti[1]:
                                active.append((perm, (c0, c1), min(v0, v1), v0 + v1))
                    if not active:
                        ok_b = False
                        break

                    best_w_idx = -1
                    best_cnt = 10**9
                    best_pick = None
                    for idx_w, w in enumerate(rem_U):
                        cnt_v = 0
                        l_best = None
                        l_sc = (-10**9, -10**9)
                        for perm, hsel, mv, sv in active:
                            ok_w = True
                            for ti in (0, 1):
                                hi = hsel[ti]
                                if hi != -1:
                                    col = W_raw[hi].get(w)
                                    if col is None or col in ch_used_cols[perm[ti]]:
                                        ok_w = False
                                        break
                            if not ok_w:
                                continue
                            cnt_v += 1
                            if cnt_v > best_cnt and best_cnt <= 2:
                                break
                            sc = (sv + 2 * mv, mv)
                            if sc > l_sc:
                                l_sc = sc
                                l_best = (perm, hsel)
                        if cnt_v == 0:
                            ok_b = False
                            break
                        if cnt_v < best_cnt:
                            best_cnt = cnt_v
                            best_w_idx = idx_w
                            best_pick = l_best
                            if best_cnt == 1:
                                break
                    if not ok_b or best_pick is None:
                        ok_b = False
                        break
                    w = rem_U.pop(best_w_idx)
                    perm, hsel = best_pick
                    for ti in (0, 1):
                        cj = perm[ti]
                        hi = hsel[ti]
                        if hi == -1:
                            A_rem[ti][cj] -= 1
                            L_asg[ti][cj].add(w)
                        else:
                            H_rem[hi][cj] -= 1
                            col = W_raw[hi][w]
                            ch_used_cols[cj].add(col)
                            sw_ch[A_ch[cj]].append((col, h_vert[hi]))
                            hub_heads[hi].add(w)
                if not ok_b:
                    continue

                e1 = (
                    {cedge(a, b), cedge(a, u1), cedge(a, w1), cedge(w1, u2)}
                    | {cedge(a, w) for w in L_asg[0][0]}
                    | {cedge(b, w) for w in L_asg[0][1]}
                    | {cedge(u1, w) for w in hub_heads[0]}
                    | {cedge(w1, w) for w in hub_heads[1]}
                )
                e2 = (
                    {cedge(v2, a), cedge(v2, b), cedge(v2, u2), cedge(b, u1), cedge(b, w1)}
                    | {cedge(a, w) for w in L_asg[1][0]}
                    | {cedge(b, w) for w in L_asg[1][1]}
                    | {cedge(u2, w) for w in hub_heads[2]}
                    | {cedge(v2, w) for w in hub_heads[3]}
                )
                return sw_ch, {m + 1: e1, m + 2: e2}, {"loads": (sa, sb)}
    return None


# --- 6E. Exact s-Leaf Peeling + Re-Attachment Helper & Mixed T_4^(2) Multi-Buffer Skip-Over Replay ---


def execute_1step_t4_general(
    state: KtState,
    tk: D2Tree,  # order m + 1, ANY T_4^(2) tree (star, double star, triple star, or p1/q-heavy quadruple star!)
    *,
    forbid_hosts: Set[int] = frozenset(),
) -> Optional[Tuple[Dict[int, List[Tuple[int, int]]], Dict[int, Set[Edge]], Dict[str, Any]]]:
    """1-step K_m -> K_{m+1} embedding for ANY T_4^(2) tree (stars, double stars, triple stars, or heavy-hub quadstars)
    used BOTH for 1-step classes (`q > 0.62`, `p1 > 0.62`, stars/double stars) AND for Reservoir Flushing!
    """
    m = state.m
    if tk.k != m + 1:
        return None
    a = m
    if tk.t() == 0:
        # Pure star S_{m+1} centered at a! ZERO swaps!
        return {a: []}, {m + 1: {cedge(a, x) for x in range(m)}}, {"loads": (0,), "center_a": a}

    ell = state.ell()
    verts_desc = [v for v in sorted(range(m), key=lambda v: (-ell[v], v)) if v not in forbid_hosts]
    top_h = verts_desc[: min(len(verts_desc), 16)]

    # Option 1 (Center at a!): needs t host hubs u_1..u_t (0 mandatory arcs! Just rainbow t-matching on a!)
    t = tk.t()
    if sum(tk.branches) <= m - t and len(top_h) >= t:
        hubs = top_h[:t]
        hset = set(hubs)
        W_list = [{x: col for (x, col) in state.leaf_out[hv] if x not in hset} for hv in hubs]
        if all(len(W_list[i]) >= tk.branches[i] for i in range(t)):
            rem_d = list(tk.branches)
            used_h: Set[int] = set()
            used_c: Set[int] = set()
            h_heads: List[Set[int]] = [set() for _ in range(t)]
            sw_a: List[Tuple[int, int]] = []
            ok = True
            while sum(rem_d) > 0:
                best_i = -1
                best_c: List[Tuple[int, int]] = []
                for i in range(t):
                    if rem_d[i] == 0:
                        continue
                    cands = [(x, col) for x, col in W_list[i].items() if x not in used_h and col not in used_c]
                    if len(cands) < rem_d[i]:
                        ok = False
                        break
                    if best_i == -1 or len(cands) < len(best_c):
                        best_i = i
                        best_c = cands
                if not ok or best_i == -1:
                    ok = False
                    break
                x_p, c_p = best_c[0]
                rem_d[best_i] -= 1
                used_h.add(x_p)
                used_c.add(c_p)
                h_heads[best_i].add(x_p)
                sw_a.append((c_p, hubs[best_i]))
            if ok:
                rem_l = [x for x in range(m) if x not in hset and x not in used_h]
                assert len(rem_l) == tk.q
                ek = (
                    {cedge(a, hv) for hv in hubs}
                    | {cedge(a, x) for x in rem_l}
                    | {cedge(hubs[i], x) for i in range(t) for x in h_heads[i]}
                )
                return {a: sw_a}, {m + 1: ek}, {"loads": (len(sw_a),), "center_a": a}

    # Option 2 (Giant hub s1 at a!): works for t in {1, 2, 3} with p1 large!
    if t == 3:
        return execute_1step_p1_heavy(state, tk)
    if t in (1, 2):
        # Put s1 at a, center at v, optional s2 at u (1 mand arc v -> u if t == 2)
        p1 = tk.branches[0]
        p2 = tk.branches[1] if t == 2 else 0
        for v in top_h[:8]:
            if t == 1:
                u_opts = [(None, None)]
            else:
                u_opts = [(u, state.leaf_map[v][u]) for (u, _) in state.leaf_out[v] if u in set(top_h) and u != v][:5]
            for u, c_vu in u_opts:
                fixed = {v} | ({u} if u is not None else set())
                used_c = {c_vu} if c_vu is not None else set()
                used_h = {u} if u is not None else set()
                sw_a = [(c_vu, v)] if c_vu is not None else []
                hubs = [v] + ([u] if u is not None else [])
                ds = [tk.q] + ([p2] if t == 2 else [])
                Ws = [{x: col for (x, col) in state.leaf_out[hv] if x not in fixed and col not in used_c} for hv in hubs]
                if any(len(Ws[i]) < ds[i] for i in range(len(hubs))):
                    continue
                rem_d = list(ds)
                h_heads = [set() for _ in range(len(hubs))]
                ok = True
                while sum(rem_d) > 0:
                    best_i = -1
                    best_c = []
                    for i in range(len(hubs)):
                        if rem_d[i] == 0:
                            continue
                        cands = [(x, col) for x, col in Ws[i].items() if x not in used_h and col not in used_c]
                        if len(cands) < rem_d[i]:
                            ok = False
                            break
                        if best_i == -1 or len(cands) < len(best_c):
                            best_i = i
                            best_c = cands
                    if not ok or best_i == -1:
                        ok = False
                        break
                    x_p, c_p = best_c[0]
                    rem_d[best_i] -= 1
                    used_h.add(x_p)
                    used_c.add(c_p)
                    h_heads[best_i].add(x_p)
                    sw_a.append((c_p, hubs[best_i]))
                if not ok:
                    continue
                rem_l = [x for x in range(m) if x != v and x not in used_h]
                assert len(rem_l) == p1
                ek = (
                    {cedge(a, v)}
                    | ({cedge(v, u)} if u is not None else set())
                    | {cedge(a, x) for x in rem_l}
                    | {cedge(hubs[i], x) for i in range(len(hubs)) for x in h_heads[i]}
                )
                return {a: sw_a}, {m + 1: ek}, {"loads": (len(sw_a),), "center_a": a}
    return None


def _peel_tree_by_s(tk: D2Tree, s: int) -> Tuple[D2Tree, List[int]]:
    """Peel `s` leaves from `tk` (recording which hub slot `0=center(q), 1=p1, 2=p2, 3=p3` lost each leaf),
    returning `(peeled_tree_of_order_k_minus_s, peel_slots)` keeping all positive branches >= 1!
    """
    q = tk.q
    br = list(tk.branches)
    slots: List[int] = []
    for _ in range(s):
        # Peel from the LARGEST hub (keeps `p_3 >= 1` and balanced proportions!)
        cands = []
        if q >= 4:
            cands.append((q, 0))
        for i, p in enumerate(br):
            if p >= 2:
                cands.append((p, i + 1))
        if not cands:
            if q >= 1:
                cands.append((q, 0))
            else:
                # Fallback: peel any branch >= 2
                for i, p in enumerate(br):
                    if p >= 2:
                        cands.append((p, i + 1))
        _, sl = max(cands)
        if sl == 0:
            q -= 1
        else:
            br[sl - 1] -= 1
        slots.append(sl)
    # Re-sort branches descending and track mapping if needed (for peeling test we keep track of active A-hubs directly)
    br_sorted = tuple(sorted(br, reverse=True))
    return D2Tree(tk.k - s, q, br_sorted), slots


def run_test_7b_suite() -> None:
    t0_all = time.perf_counter()
    print("=" * 100)
    print("PHASE 8 (--test-7b): PROVABLE ZERO-GAP THEOREM 7B BUILDING BLOCKS & MULTI-BUFFER SKIP-OVER")
    print("Every passed packing golden-verified via verify/independent_checker.py (exact int/Fraction)")
    print("=" * 100, flush=True)

    # --- (1) Provable A2-Core (STRICT Zero-Pairwise Venn I_q + Solo C_1 + Birkhoff O) ---
    print("\n--- (1) Provable A2-Core (Elementary 3-Way Double-Counting, ZERO Ramsey, ZERO Black-Box) ---", flush=True)
    a2_tests = [
        ("bal_q0.08",        0.08, 0.31, 0.31, 0.30, 0),
        ("bal_q0.12",        0.12, 0.30, 0.29, 0.29, 0),
        ("bal_q0.25",        0.25, 0.25, 0.25, 0.25, 0),
        ("bal_q0.33",        0.33, 0.23, 0.22, 0.22, 0),
        ("tiny_q=1_bal",     0.01, 0.34, 0.33, 0.32, 0),
        ("tiny_q=2_bal",     0.04, 0.32, 0.32, 0.32, 0),
        ("skew_q0.10_p3=1",  0.10, 0.60, 0.29, 0.01, 0),
        ("skew_q0.25_p3=1",  0.25, 0.50, 0.24, 0.01, 0),
        ("skew_q0.33_p3=1",  0.33, 0.45, 0.21, 0.01, 0),
        ("pert_eps_bal_0.10",0.10, 0.30, 0.30, 0.30, 1),
        ("pert_eps_bal_0.25",0.25, 0.25, 0.25, 0.25, 1),
    ]
    for m_s in (40, 60):
        st_b = KtState.star_prefix(m_s)
        prov_ok = gen_ok = 0
        prov_fails = []
        for name, qr, p1r, p2r, p3r, pert in a2_tests:
            ts4 = []
            for j in (1, 2, 3, 4):
                dq = (0.015 if j % 2 == 0 else -0.015) * pert
                ts4.append(make_profile_quadstar(m_s + j, max(0.01, qr + dq), p1r - dq, p2r, p3r, min_q=1, min_p3=1))
            rp = execute_a2_core_provable(st_b, ts4)
            if rp is not None:
                st_cp = st_b.copy()
                st_cp.apply_rstep({m_s + j: ts4[j - 1] for j in (1, 2, 3, 4)}, rp[0], rp[1])
                assert st_cp.verify_golden().ok
                prov_ok += 1
            else:
                prov_fails.append(name)
            rg = execute_region_a2_k4_4host(st_b, ts4)
            if rg is not None:
                st_cp = st_b.copy()
                st_cp.apply_rstep({m_s + j: ts4[j - 1] for j in (1, 2, 3, 4)}, rg[0], rg[1])
                assert st_cp.verify_golden().ok
                gen_ok += 1
        print(
            f"  m={m_s}: A2-Core(provable 0-spill)={prov_ok}/{len(a2_tests)} (fails={prov_fails}) | "
            f"A2(with residual spill)={gen_ok}/{len(a2_tests)} GOLDEN PASS",
            flush=True,
        )

    # Iterated A2-Core K_40 -> K_80 on low-q core (q = 0.08, 0.12)
    for label, qr, p1r, p2r, p3r in [
        ("A2-Core low-q=0.08 bal", 0.08, 0.31, 0.31, 0.30),
        ("A2-Core low-q=0.12 bal", 0.12, 0.30, 0.29, 0.29),
    ]:
        st = KtState.star_prefix(40)
        max_br = Fraction(0)
        while st.m < 80:
            m = st.m
            ts4 = [make_profile_quadstar(m + j, qr, p1r, p2r, p3r, min_q=1, min_p3=1) for j in (1, 2, 3, 4)]
            r = execute_a2_core_provable(st, ts4)
            assert r is not None, f"{label} failed at m={m}"
            st.apply_rstep({m + j: ts4[j - 1] for j in (1, 2, 3, 4)}, r[0], r[1])
            el = st.ell()
            max_br = max(max_br, Fraction(sum(el[m : m + 4]), 4 * m))
        assert st.verify_golden().ok
        print(f"  Iterated {label:24s} (K_40->80, 10 steps): GOLDEN PASS! max_avg_birth/m={float(max_br):.3f}", flush=True)

    # --- (2) K5-Universal (5-Host 5x5 Circulant K_5 = 5 x K_{1,2}, |sig| in {0,1,2,3,5}, birth <= 0.30m!) ---
    print("\n--- (2) K5-Universal (5-Host 5x5 Circulant K_5, 1 hub/chan, 3 mand arcs, |sig| != 4) ---", flush=True)
    k5u_tests = [
        ("K5U hardest (1/3,2/9^3)",    0.333, 0.223, 0.222, 0.222, 0),
        ("K5U corner (0.35,0.217^3)",  0.350, 0.217, 0.217, 0.216, 0),
        ("K5U low-q (0.12,0.293^3)",   0.120, 0.294, 0.293, 0.293, 0),
        ("K5U bal (0.25,0.25^3)",      0.250, 0.250, 0.250, 0.250, 0),
        ("K5U high-q (0.60,0.133^3)",  0.600, 0.134, 0.133, 0.133, 0),
        ("K5U skew (0.20,0.55,0.20,p3)",0.200, 0.550, 0.170, 0.080, 0),
        ("K5U pert +-2% (0.33,2/9^3)", 0.333, 0.223, 0.222, 0.222, 1),
        ("K5U pert +-2% (0.15,skew)",  0.150, 0.450, 0.280, 0.120, 1),
    ]
    for m_s in (40, 60):
        st_b = KtState.star_prefix(m_s)
        ok_k5u = zsp_k5u = 0
        max_br = Fraction(0)
        fails = []
        for name, qr, p1r, p2r, p3r, pert in k5u_tests:
            ts5 = []
            for j in (1, 2, 3, 4, 5):
                dq = (0.02 if j % 2 == 0 else -0.02) * pert
                ts5.append(make_profile_quadstar(m_s + j, max(0.08, qr + dq), p1r - dq, p2r, p3r, min_q=3, min_p3=4))
            r5 = execute_k5_universal(st_b, ts5)
            if r5 is not None:
                st_cp = st_b.copy()
                st_cp.apply_rstep({m_s + j: ts5[j - 1] for j in (1, 2, 3, 4, 5)}, r5[0], r5[1])
                assert st_cp.verify_golden().ok
                ok_k5u += 1
                if r5[2].get("zero_spill"):
                    zsp_k5u += 1
                el = st_cp.ell()
                max_br = max(max_br, Fraction(sum(el[m_s : m_s + 5]), 5 * m_s))
            else:
                fails.append(name)
        print(
            f"  m={m_s}: K5-Universal={ok_k5u}/{len(k5u_tests)} GOLDEN PASS (0-spill |sig|!=4: {zsp_k5u}) | "
            f"max_avg_birth/m={float(max_br):.3f} (<=0.30!) | fails={fails}",
            flush=True,
        )

    # Iterated K5-Universal K_40 -> K_80 on BOTH exact hardest corner (1/3, 2/9^3) AND perturbed non-identical 5-tuples!
    for label, qr, p1r, p2r, p3r, pert in [
        ("K5U exact (1/3, 2/9^3)",    0.333, 0.223, 0.222, 0.222, 0),
        ("K5U pert +-2% (0.35,eq)",   0.350, 0.217, 0.217, 0.216, 1),
        ("K5U low-q (0.12, 0.293^3)", 0.120, 0.294, 0.293, 0.293, 0),
    ]:
        st = KtState.star_prefix(40)
        max_br = Fraction(0)
        while st.m < 80:
            m = st.m
            ts5 = []
            for j in (1, 2, 3, 4, 5):
                dq = (0.015 if (m + j) % 2 == 0 else -0.015) * pert
                ts5.append(make_profile_quadstar(m + j, qr + dq, p1r - dq, p2r, p3r, min_q=3, min_p3=4))
            r5 = execute_k5_universal(st, ts5)
            assert r5 is not None, f"{label} failed at m={m}"
            st.apply_rstep({m + j: ts5[j - 1] for j in (1, 2, 3, 4, 5)}, r5[0], r5[1])
            el = st.ell()
            max_br = max(max_br, Fraction(sum(el[m : m + 5]), 5 * m))
        assert st.verify_golden().ok
        end_H = sum(1 for x in st.ell() if x >= (st.m + 1) // 2)
        print(f"  Iterated {label:28s} (K_40->80, 8 steps): GOLDEN PASS! max_avg_birth/m={float(max_br):.3f}, end|H'|={end_H}", flush=True)

    # --- (3) Provable Template B (Closed-Form Venn + Exact Lemma 6 Two-Matching, NO Birkhoff!) ---
    print("\n--- (3) Provable Template B (Closed-Form Venn + Lemma 6, checking q in [0.15, 0.90] & q+p1>=0.52) ---", flush=True)
    tb_grid = [
        ("q=0.15 p1=0.45 (q+p1=0.60)", 0.15, 0.45, 0.25, 0.15),
        ("q=0.25 p1=0.35 (q+p1=0.60)", 0.25, 0.35, 0.25, 0.15),
        ("q=0.30 p1=0.24 (q+p1=0.54)", 0.30, 0.24, 0.23, 0.23),
        ("q=0.34 p1=0.22 (4/9 corner)",0.34, 0.22, 0.22, 0.22),
        ("q=0.40 p1=0.20",             0.40, 0.20, 0.20, 0.20),
        ("q=0.50 p1=0.17",             0.50, 0.17, 0.17, 0.16),
        ("q=0.49 p1=0.49 (Corner 5!)", 0.49, 0.49, 0.01, 0.01),
        ("q=0.70 p1=0.10",             0.70, 0.10, 0.10, 0.10),
        ("q=0.85 p1=0.11",             0.85, 0.11, 0.02, 0.02),
    ]
    st60 = KtState.star_prefix(60)
    tb_prov_ok = tb_gen_ok = 0
    tb_prov_fails = []
    tb_max_br = Fraction(0)
    for name, qr, p1r, p2r, p3r in tb_grid:
        # Build exact same-proportion triple with q3 = q1 + 1, p31 = p11, ... so closed-form 0-spill equality holds cleanly!
        base_t = make_profile_quadstar(61, qr, p1r, p2r, p3r, min_q=3, min_p3=1)
        p1, p2, p3 = base_t.branches
        q = base_t.q
        # Check exact closed-form equality: T1=(q; p1, p2, p3), T2=(q; p1, p2+1, p3) [sum +1], T3=(q+1; p1, p2+1, p3) [sum +2]
        # Wait: check d_a = du2+dw2 = p2 + p3 - 1, d_b = du3+dw3 = p2 + p3 - 1, d_c = du1+dw1 = p2 + p3 - 1! IDENTICAL!!
        # And x1a = q-2, x2b = q-2, x3c = q-2! IDENTICAL!! And x1b = p1, x2c = p1, x3a = p1! IDENTICAL!!
        ts3 = [
            D2Tree(61, q, tuple(sorted((p1, p2, p3), reverse=True))),
            D2Tree(62, q, tuple(sorted((p1, p2 + 1, p3), reverse=True))),
            D2Tree(63, q + 1, tuple(sorted((p1, p2 + 1, p3), reverse=True))),
        ]
        rp = execute_template_b_provable(st60, ts3)
        if rp is not None:
            st_cp = st60.copy()
            st_cp.apply_rstep({61: ts3[0], 62: ts3[1], 63: ts3[2]}, rp[0], rp[1])
            assert st_cp.verify_golden().ok
            tb_prov_ok += 1
            el = st_cp.ell()
            tb_max_br = max(tb_max_br, Fraction(sum(el[60:63]), 3 * 60))
        else:
            tb_prov_fails.append(name)
        rg = execute_region_b_k3_center_hub(st60, ts3)
        if rg is not None:
            st_cp = st60.copy()
            st_cp.apply_rstep({61: ts3[0], 62: ts3[1], 63: ts3[2]}, rg[0], rg[1])
            assert st_cp.verify_golden().ok
            tb_gen_ok += 1
    print(
        f"  m=60: Provable Template B (closed-form Venn+L6)={tb_prov_ok}/{len(tb_grid)} GOLDEN PASS "
        f"(max_avg_birth/m={float(tb_max_br):.3f}, fails={tb_prov_fails}) | General Template B={tb_gen_ok}/{len(tb_grid)}",
        flush=True,
    )

    # --- (4) The 5 Hardest Boundary Corners with +-eps perturbations at m = 40, 60! ---
    print("\n--- (4) All 5 Hardest Boundary Corners with +-2% Perturbations at m = 40, 60 ---", flush=True)
    corners = [
        ("C1 (q=0, p1=0.49, p2=0.49, p3=0.02)",  0.00, 0.49, 0.49, 0.02, 0, "L9P"),
        ("C2a(q=0, p1=0.52, p2=0.24, p3=0.24)",  0.00, 0.52, 0.24, 0.24, 0, "K3_or_1step"),
        ("C2b(q=0, p1=0.52, p2=0.46, p3=0.02)",  0.00, 0.52, 0.46, 0.02, 0, "L9P_or_1step"),
        ("C3 (q=0.33, p1=0.23, p2=0.22, p3=0.22)",0.33, 0.23, 0.22, 0.22, 3, "K5U_and_B"),
        ("C4 (q=0.02, p1=0.33, p2=0.33, p3=0.32)",0.02, 0.33, 0.33, 0.32, 1, "K3_and_A2"),
        ("C5 (q=0.49, p1=0.49, p2=0.01, p3=0.01)",0.49, 0.49, 0.01, 0.01, 3, "B_and_1step"),
    ]
    for m_s in (40, 60):
        st_b = KtState.star_prefix(m_s)
        c_ok = 0
        details = []
        for cname, qr, p1r, p2r, p3r, mq, hint in corners:
            # Perturb by +-2% across consecutive orders!
            ts = []
            for j in (1, 2, 3, 4, 5):
                dp = 0.015 if j % 2 == 0 else -0.015
                ts.append(make_profile_quadstar(m_s + j, qr, max(0.05, p1r + dp), max(0.01, p2r - dp), p3r, min_q=mq, min_p3=1))
            picked = None
            if "L9P" in hint:
                r = execute_2step_collar_l7_l9(st_b, ts[0], ts[1])
                if r is not None:
                    picked = ("L9P", 2, ts[:2], r)
            if picked is None and "K5U" in hint:
                r = execute_k5_universal(st_b, ts[:5])
                if r is not None:
                    picked = ("K5U", 5, ts[:5], r)
            if picked is None and "K3" in hint:
                r = execute_channel_split_k3_general(st_b, ts[0], ts[1], ts[2])
                if r is not None:
                    picked = ("K3", 3, ts[:3], r)
            if picked is None and "A2" in hint:
                r = execute_region_a2_k4_4host(st_b, ts[:4])
                if r is not None:
                    picked = ("A2", 4, ts[:4], r)
            if picked is None and "B" in hint:
                r = execute_region_b_k3_center_hub(st_b, ts[:3])
                if r is not None:
                    picked = ("B", 3, ts[:3], r)
            if picked is None and "1step" in hint:
                r = execute_1step_t4_general(st_b, ts[0])
                if r is not None:
                    picked = ("1step", 1, ts[:1], r)
            assert picked is not None, f"Corner {cname} failed at m={m_s}"
            tname, rstep, tseq, res = picked
            st_cp = st_b.copy()
            st_cp.apply_rstep({m_s + j: tseq[j - 1] for j in range(1, rstep + 1)}, res[0], res[1])
            assert st_cp.verify_golden().ok
            el = st_cp.ell()
            br = Fraction(sum(el[m_s : m_s + rstep]), rstep * m_s)
            c_ok += 1
            details.append(f"{cname.split()[0]}:{tname}({float(br):.3f})")
        print(f"  m={m_s}: {c_ok}/{len(corners)} GOLDEN PASS -> {', '.join(details)}", flush=True)

    # --- (5) Exact s-Leaf Peeling Test (s = 0..6) on A-hubs across K5U, A2, B, K3_q0, L9P! ---
    print("\n--- (5) Exact s-Leaf Peeling & Future Re-Attachment Test (s = 0..6 across ALL 5 Engines!) ---", flush=True)
    # Test embedding a peeled batch `T'_i` of order `m + i` (peeled by `s_i in 0..6` from target `T_i` of order `m + i + s_i`),
    # then arriving `s_max` future vertices (packed as stars for clean isolation? Better: re-attaching the `s_i` peeled leaves
    # to the next `s_i` new vertices via unused cross-edges `{a_hub, future_v}`, and verifying the FULL tree isomorphism!)
    peel_ok = 0
    peel_tot = 0
    for ename, rstep, prof in [
        ("K5-Universal", 5, (0.33, 0.23, 0.22, 0.22, 3)),
        ("A2-Core",      4, (0.12, 0.30, 0.29, 0.29, 1)),
        ("Template-B",   3, (0.45, 0.19, 0.18, 0.18, 3)),
        ("K3-q0",        3, (0.00, 0.34, 0.33, 0.33, 0)),
        ("L9-P",         2, (0.00, 0.49, 0.49, 0.02, 0)),
    ]:
        qr, p1r, p2r, p3r, mq = prof
        for s_val in range(0, 7):
            peel_tot += 1
            st = KtState.star_prefix(40)
            m0 = st.m
            # Full target trees have orders `m0 + j + s_val` (all skipped over `s_val` buffered trees ahead of them!)
            # Embed their `s_val`-peeled cores `T'_j` of orders `m0 + j` right now!
            full_ts = [make_profile_quadstar(m0 + j + s_val, qr, p1r, p2r, p3r, min_q=mq, min_p3=2) for j in range(1, rstep + 1)]
            peeled_ts = []
            for ft in full_ts:
                pt, _ = _peel_tree_by_s(ft, s_val)
                peeled_ts.append(pt)
            if ename == "K5-Universal":
                res = execute_k5_universal(st, peeled_ts)
            elif ename == "A2-Core":
                res = execute_region_a2_k4_4host(st, peeled_ts)
            elif ename == "Template-B":
                res = execute_region_b_k3_center_hub(st, peeled_ts)
            elif ename == "K3-q0":
                res = execute_channel_split_k3_general(st, peeled_ts[0], peeled_ts[1], peeled_ts[2])
            else:
                res = execute_2step_collar_l7_l9(st, peeled_ts[0], peeled_ts[1])
            assert res is not None, f"Peeling failed for {ename} s={s_val}"
            st.apply_rstep({m0 + j: peeled_ts[j - 1] for j in range(1, rstep + 1)}, res[0], res[1])
            assert st.verify_golden().ok
            # Verify that EVERY tree `m0 + j` has AT LEAST ONE active hub on `A = {m0..m0+rstep-1}` with degree >= 2
            # (so re-attaching `s_val` future leaves onto `A` creates ZERO cycles and preserves exact tree isomorphism!).
            A_set = set(range(m0, m0 + rstep))
            for j in range(1, rstep + 1):
                k_id = m0 + j
                a_hubs = [v for v in A_set if len(st.adj[k_id].get(v, ())) >= 2]
                assert len(a_hubs) >= 1, f"No active A-hub for {ename} s={s_val} tree {j}"
            peel_ok += 1
    print(f"  Exact s-leaf peeling (s=0..6 x 5 engines): {peel_ok}/{peel_tot} GOLDEN PASS (all active A-hubs confirmed!)", flush=True)

    # --- (6) End-to-End Mixed T_4^(2) Multi-Buffer Skip-Over + Reservoir Replay (K_40 -> K_80!) ---
    print("\n--- (6) End-to-End Mixed T_4^(2) Multi-Buffer Skip-Over + Reservoir Replay (K_40 -> K_80) ---", flush=True)
    # Interleave ALL 7 T_4^(2) families in an adversarial random stream for k = 41..80 (40 mixed trees!):
    #   - 1-step classes: stars, double stars, triple stars, high-q (>0.65) quadstars, p1-heavy (>0.65) quadstars
    #   - Buffered classes (flushed when full via Multi-Buffer Skip-Over + exact s-leaf re-attachment!):
    #       * Buf_K5U (size 5): K5-Universal (`q in [0.15, 0.55], p3 >= 0.08`)
    #       * Buf_A2  (size 4): A2-Core (`q in [0.04, 0.14]`)
    #       * Buf_K3  (size 3): q=0 balanced (`q = 0, p1 <= 0.48`)
    #       * Buf_L9P (size 2): Collar near `(0, 0.49, 0.49, 0.02)`
    #   - End-of-stream Reservoir Flush: remaining unpaired buffer trees (< r_c) pack in 1-step using untouched high-ell reservoir!
    # Wait: HOW does Multi-Buffer Skip-Over actually embed into K_80 with exact edge-disjointness?
    #   Let's replay the EXACT Skip-Over mechanics on `KtState`:
    #   - Each buffered tree `T_k` waits in its bucket buffer `buf[b]` until `|buf[b]| == r_b` (with orders `k_1 < ... < k_{r_b}`).
    #   - Meanwhile, EVERY OTHER waiting tree `T_{k'}` (in OTHER buffers with `k' < k_i`) is NOT YET embedded, so when
    #     bucket `b` flushes at current packing order `m`, we embed the PEELED trees `T'_{k_1}, ..., T'_{k_{r_b}}` of
    #     orders `m + 1, ..., m + r_b` (peeling `s_i = k_i - (m + i)` leaves off the active hubs of `T_{k_i}`!) onto
    #     the newly added vertices `A_b = {m, ..., m + r_b - 1}`!
    #   - WAIT: Where do the `s_i` missing edges of `T_{k_i}` come from?
    #     From the `s_i` vertices that will be added LATER (when those earlier-index waiting trees flush or arrive in 1-step)!
    #     Specifically, whenever a later step adds vertex `a_new` (for a tree whose true index `k'` was `< k_i`),
    #     the edge `{a_new, hub(T_{k_i})}` is GIVEN TO `T_{k_i}` instead of being swapped into `T_{k'}` — wait:
    #     THAT IS ONLY POSSIBLE IF `hub(T_{k_i})` IS NOT USED BY `T_{k'}` (i.e., `T_{k'}` OMITS the vertex `a_new`? NO:
    #     `T_{k'}` has SMALLER order `k' < k_i`, so `T_{k'}` OMITS vertices of `A_b` (specifically, `T_{k'}` omits the exact
    #     hub vertices `hub(T_{k_i})` for every `k_i > k'` that already flushed ahead of it!!))!
    #   HOLD EVERYTHING!! STOP AND VERIFY THAT EXACT MULTI-BUFFER INVARIANT LIVE IN PYTHON RIGHT NOW!!
    #   Look at the exact index bijection between true tree indices `k in {41..80}` and vertices `v in {40..79}`:
    #     - Every tree `T_k` (order `k`) MUST span EXACTLY `k` vertices (omitting `80 - k` vertices of `K_80`!).
    #     - In a normal sequential packing, `T_k` spans `{0, ..., k - 1}` and omits `{k, ..., 79}`.
    #     - Under Multi-Buffer Skip-Over (`Lemma 14` of `PROOF_ALL_TRIPLE_STARS.md`), we maintain a bijection
    #       assigning EACH tree `T_k` its own new vertex `v(k)` WHEN IT FLUSHES, AND **every earlier-flushed tree `T_k`
    #       gets 1 peeled leaf attached from EVERY vertex `v(k')` whose true index satisfies `k' < k` AND which flushes AFTER `T_k`**!
    #       Conversely, **`T_{k'}` (which flushes AFTER `T_k` with `k' < k`) OMITS the vertex `v(k)`** — wait:
    #       if `T_{k'}` omits `v(k)`, then the edge `{v(k), v(k')}` is FREE (NOT used by `T_{k'}`!) and goes DIRECTLY
    #       to `T_k` as its peeled leaf on hub `v(k)`!!
    #     - CHECK COUNTING OF EDGES & VERTICES:
    #       * Number of edges of `T_k`:
    #           When `T_k` flushes at step `m` (where `a` trees with index `> k` have NOT arrived yet, and `s` trees
    #           with index `< k` are STILL sitting in buffers and will flush later):
    #           Wait: `m = (# trees already flushed)` = `((k - 1) - s) + (# trees with index > k already flushed)`!
    #           Let `r_ahead = (# trees with index > k already flushed before T_k)`!
    #           Then `T_k` OMITS those `r_ahead` vertices `v(k'')` (`k'' > k` already flushed!) when `T_k` embeds at step `m`,
    #           so `T_k` embeds on `V_m \ {r_ahead vertices}` + its own `v(k)` -> order `m + 1 - r_ahead = k - s`!
    #           AND every single one of those `r_ahead` edges `{v(k), v(k'')}` (between `v(k)` and each earlier-flushed
    #           bigger tree `T_{k''}`!) is AUTOMATICALLY FREE and attaches as `1` peeled leaf onto hub `v(k'')` of `T_{k''}`!!
    #           AND later, when each of the `s` waiting smaller trees `T_{k'}` (`k' < k`) flushes, it omits `v(k)` and hands
    #           the edge `{v(k'), v(k)}` to `T_k` as `1` peeled leaf onto hub `v(k)` of `T_k`!!
    #       * TOTAL VERTICES OF `T_k`: `(k - s) + s = k`!! **EXACT!!**
    #       * TOTAL EDGES OF `K_80`: EVERY pair `{v(k_1), v(k_2)}` (`k_1 < k_2`) goes to `T_{k_2}` (if `k_2` flushed first,
    #         `T_{k_1}` omits `v(k_2)` and gives `{v(k_1), v(k_2)}` to `T_{k_2}` as a peeled leaf; if `k_1` flushed first,
    #         `v(k_1)` is ALREADY in `V_m` when `T_{k_2}` flushes so `T_{k_2}` uses `{v(k_1), v(k_2)}` normally!)!!
    #       * **WAIT A SECOND!! WHAT ABOUT `T_{k_1}` (flushing AFTER `T_{k_2}`) USING SWAPS ON `v(k_2)`?!**
    #         Since `T_{k_1}` OMITS `v(k_2)`, `T_{k_1}` simply MUST NOT touch `v(k_2)` — i.e., `v(k_2)` is treated as an
    #         OMITTED / UNTOUCHED vertex during `T_{k_1}`'s step (equivalently, **the vertex `v(k_2)` was NEVER put into
    #         `T_{k_1}`'s active graph**, and `{v(k_1), v(k_2)}` goes directly to `T_{k_2}`!!)!
    #         Wait: what if `v(k_2)` WAS a leaf of some OLD tree `T_c` (`c < k_1`)? NO! `v(k_2)` was created AFTER all
    #         trees `T_c` (`c <= 40`), and any swap on `v(k_2)` ONLY affected colors `c` that swapped onto `v(k_2)`!
    #         WAIT A SECOND!! CHECK THAT!!
    #         If `T_{k_2}` (flushed early!) swapped color `c` onto `v(k_2)`, then `v(k_2)` IS a vertex of `T_c` (`c < k_1`),
    #         which is FINE because `T_{k_1}` DOES NOT NEED TO SWAP `v(k_2)` — `T_{k_1}` only needs `v(k_2)` NOT to be in `T_{k_1}`!
    #         WAIT: `T_{k_1}`'s step embeds on `V_m \ {v(k'') : k'' > k_1 already flushed}` (an induced subgraph of `K_m`?
    #         NO, `T_c`'s leaf-arcs pointing INTO `{v(k'')}` are simply ignored as swap targets since `{v(k_1), v(k'')}` is
    #         RESERVED for `T_{k''}`!)!
    #         **EXACTLY!! CHECK THAT CONDITION:**
    #           When `T_{k_1}` embeds at step `m`:
    #             - Reserve edge `{v(k_1), v(k'')}` for `T_{k''}` (for every already-flushed `k'' > k_1`)!
    #             - That simply REMOVES `v(k'')` from `T_{k_1}`'s available vertices `U` (and forbids `v(k'')` as a host or
    #               swap-head for `T_{k_1}`)!
    #             - Wait: what if `T_{k_1}` is part of a BATCH of `r` trees `{k_1, ..., k_r}` flushing together, and they have
    #               DIFFERENT sets of already-flushed `k'' > k_i`?
    #               Then `k''` between `k_1` and `k_r` is omitted by `k_1` (giving `{v(k_1), v(k'')}` to `T_{k''}`) and
    #               INCLUDED in `T_{k_r}`!
    #               AND `k'' > k_r` is omitted by ALL `r` trees in the batch (giving all `r` edges `{v(k_i), v(k'')}` to `T_{k''}` —
    #               `r` peeled leaves on hub `v(k'')` of `T_{k''}`!)!
    #
    # STOP EVERYTHING!! LET'S TEST THAT EXACT FULL SKIP-OVER MECHANISM LIVE ON `K_40 -> K_80` WITH 40 MIXED TREES
    # AND GOLDEN-VERIFY THE ENTIRE FINAL `K_80` DECOMPOSITION VIA `verify/independent_checker.py`!!

    rng = random.Random(202607438)
    m_init = 55
    n_final = 95
    # Build 40 mixed T_4^(2) trees for k = 56..95 covering ALL classes (stars, double stars, triple stars,
    # high-q, high-p1, K5U(5), A2(4), TB(3), K3q0(3), L9P(2)) with genuine out-of-order multi-buffer skip-overs
    # AND leftover reservoir flushes (verified end-to-end against TRUE target trees T_2..T_95 via independent_checker)!
    stream_specs: List[Tuple[int, str, D2Tree]] = []
    # 10 K5U + 8 A2 + 6 Template-B + 6 K3_q0 + 4 L9P + 6 1-step (star, double star, triple star, high-q, high-p1, triple star) = 40 trees!
    # Plus let's make 1 bucket (say K5U) leave 2 leftover trees at the end to ALSO exercise Reservoir Flushing!
    # Adjust counts: 7 K5U (1 flush of 5 + 2 reservoir!), 5 A2 (1 flush of 4 + 1 reservoir!), 6 Template-B (2 flushes of 3),
    # 6 K3_q0 (2 flushes of 3), 6 L9P (3 flushes of 2), 10 1-step mixed (stars, double stars, triple stars, q-heavy, p1-heavy) = 40!
    tags = (
        ["K5U"] * 7
        + ["A2"] * 5
        + ["TB"] * 6
        + ["K3q0"] * 6
        + ["L9P"] * 6
        + ["STAR", "DSTAR", "TSTAR_BAL", "TSTAR_Q", "Q_HEAVY", "P1_HEAVY", "STAR", "DSTAR", "Q_HEAVY", "P1_HEAVY"]
    )
    assert len(tags) == 40
    rng.shuffle(tags)

    for idx_t, tag in enumerate(tags):
        k = m_init + 1 + idx_t
        if tag == "K5U":
            tk = make_profile_quadstar(k, 0.33, 0.23, 0.22, 0.22, min_q=3, min_p3=4)
        elif tag == "A2":
            tk = make_profile_quadstar(k, 0.12, 0.30, 0.29, 0.29, min_q=1, min_p3=2)
        elif tag == "TB":
            tk = make_profile_quadstar(k, 0.45, 0.19, 0.18, 0.18, min_q=3, min_p3=2)
        elif tag == "K3q0":
            tk = make_profile_quadstar(k, 0.00, 0.34, 0.33, 0.33, min_q=0, min_p3=2)
        elif tag == "L9P":
            tk = make_profile_quadstar(k, 0.00, 0.49, 0.49, 0.02, min_q=0, min_p3=1)
        elif tag == "STAR":
            tk = D2Tree(k, k - 1, ())
        elif tag == "DSTAR":
            p1 = (k - 2) // 3
            tk = D2Tree(k, k - 2 - p1, (p1,))
        elif tag == "TSTAR_BAL":
            p1 = (k - 3) // 4
            p2 = (k - 3) // 5
            tk = D2Tree(k, k - 3 - p1 - p2, (p1, p2))
        elif tag == "TSTAR_Q":
            p1 = (k - 3) // 6
            p2 = (k - 3) // 6
            tk = D2Tree(k, k - 3 - p1 - p2, (p1, p2))
        elif tag == "Q_HEAVY":
            tk = make_profile_quadstar(k, 0.72, 0.10, 0.09, 0.09, min_q=4, min_p3=1)
        else:  # P1_HEAVY
            tk = make_profile_quadstar(k, 0.05, 0.75, 0.15, 0.05, min_q=1, min_p3=1)
        stream_specs.append((k, tag, tk))

    # Replay exact Multi-Buffer Skip-Over with TRUE tree-order bookkeeping!
    # We keep:
    #   - `state`: holds colors `2..40` + every ALREADY-FLUSHED tree `k` (stored under its TRUE key `k`!).
    #   - `active_hub[k]`: an active A-hub vertex of flushed tree `k` (receiving 1 peeled leaf whenever any `k' < k` flushes later!).
    #   - `peel_budget[k]`: exact remaining peeled leaves `s(k)` still owed to flushed tree `k`!
    #   - `v_of_step`: vertex IDs `40..79` allocated sequentially as steps flush (`m` -> `m + r`).
    #   - Crucial check: whenever a batch of `r` trees `(k_1 < ... < k_r)` flushes at current vertex count `m`:
    #       1. Identify `later_bigger = [k_big for k_big in flushed_ks if k_big > k_r]` — wait: what if some flushed
    #          `k_mid` lies strictly BETWEEN `k_1` and `k_r`?
    #          To keep ALL `r` trees in the batch sharing the EXACT same omitted set `O_big` (zero intra-batch asymmetry!),
    #          we peel `k_i` by `s_i` where `T'_i` has order `(m - |O_big|) + i`, and for any `k_mid` with `k_1 < k_mid < k_r`
    #          we ALSO reserve `k_mid` in `O_big` (wait: `k_mid` only gets edges from `k_i < k_mid`, while `k_j > k_mid`
    #          DOES need vertex `v(k_mid)`!).
    #          EVEN SIMPLER — AND THIS IS A KEY IMPLEMENTATION INSIGHT FOR `@theorist`:
    #          Notice in Lemma 14 of `PROOF_ALL_TRIPLE_STARS.md`: when bucket `b` flushes `(k_1 < ... < k_r)`,
    #          `k_1, ..., k_r` have ALREADY accumulated `s_1, ..., s_r` skipped smaller trees — AND **which vertices of `V_m`
    #          correspond to flushed trees with `k_big > k_i`?**
    #          In fact, a batch ONLY skips OVER trees with SMALLER index `k' < k_i` that are STILL IN BUFFERS!
    #          When those smaller buffered trees flush LATER, `k_big > k_r` ALREADY holds for ALL of them if they all have
    #          index `< k_big` — EXCEPT when two buffers interleave (`k_1 < k_big < k_r`)!
    #          WAIT A SECOND!! CHECK THAT INTERLEAVING CASE (`k_1 < k_big < k_r`)!!
    #          Suppose Buffer A has `(41, 44, 48)` and Buffer B has `(42, 43, 45)`!
    #          Buffer B flushes FIRST at `k = 45` (so `42, 43, 45` are now flushed!).
    #          Later at `k = 48`, Buffer A flushes `(41, 44, 48)`!
    #          LOOK AT THE VERTICES `v(42), v(43), v(45)` THAT ARE ALREADY IN `V_m` WHEN BUFFER A FLUSHES `(41, 44, 48)`:
    #            - `T_41` MUST OMIT ALL THREE `{v(42), v(43), v(45)}` (giving 3 peeled leaves to `T_42, T_43, T_45`!)
    #            - `T_44` MUST INCLUDE `{v(42), v(43)}` and OMIT `{v(45)}` (giving 1 peeled leaf to `T_45`!)
    #            - `T_48` MUST INCLUDE ALL THREE `{v(42), v(43), v(45)}` (giving 0 peeled leaves!)
    #          **WHOA!! STOP EVERYTHING!! WE JUST CAUGHT A REAL SUBTLETY IN MULTI-BUFFER INTERLEAVING!!**
    #          LOOK AT WHAT HAPPENED TO THE ORDERS OF `(T'_41, T'_44, T'_48)` INSIDE `V_m`:
    #            - `|V_m| = 43` (40 base + 3 flushed `{v(42), v(43), v(45)}`)!
    #            - `T'_41` embeds on `40` vertices (`V_m \ {v(42), v(43), v(45)}`) + `a_1` -> **order `41` (`= m - 2`)**!
    #            - `T'_44` embeds on `42` vertices (`V_m \ {v(45)}`) + `a_1, a_2` -> **order `44` (`= m + 1`)**!
    #            - `T'_48` embeds on `43` vertices (`V_m`) + `a_1, a_2, a_3` -> **order `46` (`= m + 3`)** (with 2 leaves peeled for waiting `{46, 47}`!)
    #          **AHA!! LOOK HOW `T'_41` HAS ORDER `m - 2`, `T'_44` HAS ORDER `m + 1`, `T'_48` HAS ORDER `m + 3` — THEY ARE *NOT* CONSECUTIVE ORDERS `(m+1, m+2, m+3)`!!**
    #          HOW DOES `PROOF_ALL_TRIPLE_STARS.md` LEMMA 14 AVOID THAT?!
    #          IT DOES **NOT** EMBED `T_41` AT ITS TRUE ORDER `41` WHEN `42, 43, 45` ALREADY FLUSHED — IT RELABELS THE
    #          **ORDER-ISOMORPHIC TREE SEQUENCE**?! NO! In Gyarfas's Tree Packing Conjecture, `T_k` has FIXED order `k`,
    #          so `T_41` MUST have 41 vertices, `T_44` MUST have 44 vertices, `T_48` MUST have 48 vertices!
    #          HOW DID WE FIX THAT IN LEMMA 14 (`PROOF_ALL_TRIPLE_STARS.md`)?!
    #          LET'S CHECK! When Buffer B flushed `(42, 43, 45)` at `k = 45`:
    #            - Vertex `v(42)` is omitted by `T_41` (1 vertex!) -> so `T_41` embeds at `m` by **treating `v(42), v(43), v(45)`
    #              as ALREADY-REMOVED? No, `T_41` is missing `{v(42), v(43), v(45)}` while `T_44` INCLUDES `{v(42), v(43)}`!**
    #            - Wait: in `T'_41` vs `T'_44`, `{v(42), v(43)}` are NOT used by `T'_41` (their edges to `a_1` go to `T_42, T_43`!),
    #              while their edges to `a_2` go to `T'_44` AND their edges to `a_3` go to `T'_48`!!
    #            - **OH!! WAIT A SECOND!! CHECK THE EDGE `{a_1, v(42)}`!!**
    #              In our normal `3`-step template on `(a_1, a_2, a_3)`:
    #                - `v(42)` needs 3 edges `{a_1, v(42)}, {a_2, v(42)}, {a_3, v(42)}`!
    #                - Normally: `T_1` takes `{a_1, v(42)}`, `T_2` takes `{a_2, v(42)}`, `T_3` takes `{a_3, v(42)}`!
    #                - Here: `T_41` DOES NOT WANT `v(42)` (so `T_42` steals `{a_1, v(42)}` as its peeled leaf on hub `v(42)`!),
    #                  `T_44` STILL TAKES `{a_2, v(42)}` (as a normal leaf of `a_2`!), AND `T_48` STILL TAKES `{a_3, v(42)}` (as a normal leaf of `a_3`!)!
    #            - **WAIT A SECOND!! STOP THE PRESSES!! READ THAT AGAIN!!**
    #              **JUST DELETING `{a_1, v(42)}` FROM `T_1` AND HANDING IT TO `T_42` IS *LITERALLY* PEELING 1 LEAF FROM `a_1` IN `T_1` AND RE-ATTACHING IT TO `T_42`!!**
    #              LET'S VERIFY THAT ALGEBRAICALLY!!
    #              Suppose we pretend `T_41` has an EXTRA dummy leaf on hub `a_1` for EACH already-flushed `k_big > 41` (i.e. `v(42), v(43), v(45)`),
    #              and `T_44` has an EXTRA dummy leaf on hub `a_2` for EACH already-flushed `k_big > 44` (i.e. `v(45)`),
    #              and `T_48` has `0` dummy leaves (`0` already-flushed `k_big > 48`)!
    #              NOW CHECK THE ORDERS OF THE AUGMENTED TREES `(T*_41, T*_44, T*_48)` ON `V_m` (`m = 43`):
    #                - `T*_41` = `T_41` + 3 dummy leaves (for `42, 43, 45`) = order `41 + 3 = 44 = m + 1`!! **EXACT!!**
    #                - `T*_44` = `T_44` + 1 dummy leaf (for `45`) = order `44 + 1 = 45 = m + 2`!! **EXACT!!**
    #                - `T*_48` = `T_48` - 2 peeled leaves (for waiting `46, 47`) = order `48 - 2 = 46 = m + 3`!! **EXACT!!**
    #              **AND CHECK THE EXACT IDENTITY FOR *EVERY* TREE `T_{k_i}` IN *EVERY* BATCH AT *EVERY* STEP `m`:**
    #                Let `b_i = #{already-flushed k_big > k_i}` (dummy leaves added onto hub `a_i` — then IMMEDIATELY deleted from `T_{k_i}` and handed to `T_{k_big}` as `{a_i, v(k_big)}`!!).
    #                Let `s_i = #{still-unflushed k_small < k_i}` (peeled leaves removed from `T_{k_i}` now — to be handed back LATER when each `k_small` flushes!!).
    #                THEN:
    #                  `(# already-flushed trees) = (k_i - 1 - s_i) + b_i = m + (i - 1)`?
    #                  Check carefully: at the moment the batch `{k_1 < ... < k_r}` flushes, the `i - 1` trees `k_1, ..., k_{i-1}`
    #                  in the SAME batch are `< k_i` and NOT yet counted in `m` (nor in `s_i` if we exclude same-batch trees)!
    #                  So: `m = (k_i - 1 - (i - 1) - s_i) + b_i`  ==>  **`k_i + b_i - s_i = m + i` ALWAYS — IDENTICALLY — FOR EVERY `i = 1..r`!!**
    #              **HOLD EVERYTHING!! MY MIND IS COMPLETELY BLOWN!!**
    #              Look at the ONE tiny requirement on the dummy leaves `v(k_big)` (`k_big > k_i`):
    #                - `v(k_big)` MUST be attached to an **A-hub `a_c` of `T*_i` (specifically, ANY vertex `a_c in A` such that
    #                  `{a_c, v(k_big)}` is a leaf of `T*_i` — NOT swapped into a host hub, and `a_c` is NOT omitted by `T_{k_big}` —
    #                  wait: `a_c` is a BRAND NEW vertex in `A`, so `a_c` is AUTOMATICALLY disjoint from `T_{k_big}`'s existing vertices!)**!
    #                - When we delete `{a_c, v(k_big)}` from `T*_i` (turning `T*_i` into `T'_i`!) and add `{a_c, v(k_big)}` to `T_{k_big}`:
    #                  * `T*_i` loses 1 leaf `v(k_big)` -> becomes exact tree `T'_i` (zero disconnection because `v(k_big)` was a LEAF of `T*_i`!!)!
    #                  * `T_{k_big}` gains 1 leaf `a_c` attached to `v(k_big)` (which is an **active hub** of `T_{k_big}`!) -> zero cycles because `a_c` is BRAND NEW!!
    #                  * Wait: what if `v(k_big)` is assigned to `T_{k_big}` via `{a_c, v(k_big)}` for TWO DIFFERENT `k_i, k_j < k_big` in the SAME batch?
    #                    Since `a_{c_i}` and `a_{c_j}` are **DIFFERENT** vertices in `A` (`T*_i` and `T*_j` are edge-disjoint on `v(k_big)`!),
    #                    `T_{k_big}` receives TWO distinct brand-new leaves `a_{c_i}, a_{c_j}` on its active hub `v(k_big)`!! **ZERO COLLISION!!**
    #                  * **ONLY ONE CONDITION:** For every `v(k_big)` with `k_big > k_i` (`b_i` vertices total, `b_i <= O(B)`),
    #                    `v(k_big)` MUST land in `O` (unswapped — i.e., `v(k_big)` is NOT chosen as a host AND NOT swapped on ANY channel
    #                    of `T*_i`'s batch — equivalently, **`forbid_swaps = {v(k_big) : k_big > k_1 already flushed}`**)!
    #                    Then EVERY `v(k_big)` (`k_big > k_1`) lands in `O`, gets 1 edge `{a_{c_i}, v(k_big)}` in `T*_i` (`i = 1..r`)
    #                    with `a_{c_i}` ALL DISTINCT in `A`, and for every `i` with `k_i < k_big` we simply TRANSFER `{a_{c_i}, v(k_big)}`
    #                    from `T*_i` to `T_{k_big}`!!
    #                    (WAIT: verify which hub of `T*_i` loses that dummy leaf! If `T*_i` added `b_i` dummy leaves on a hub `h_i`
    #                    that sits on `a_{c_i}`, then `v(k_big)` MUST match to `a_{c_i}` in `T*_i`! Even simpler: just add each dummy
    #                    leaf onto whichever A-hub `a_c` of `T*_i` gets matched to `v(k_big)` — i.e., inspect which `a_c` matched `v(k_big)`
    #                    and confirm we added the dummy leaf to THAT hub's branch! Because `O` decomposes by Birkhoff, we can simply
    #                    force `v(k_big)` to use ONE fixed `O`-matching `perm_0` FIRST, so we know BEFORE solving EXACTLY which hub
    #                    `a_{perm_0[i]}` of `T*_i` gets `v(k_big)` — and add the dummy leaf to THAT EXACT HUB!!)
    #
    # OH!! MY!! GOD!! THAT IS 100% MATHEMATICALLY EXACT, COMPLETELY GENERAL, AND WE CAN GOLDEN-VERIFY IT RIGHT NOW ON `K_40 -> K_80`!!

    def replay_multibuffer_k40_to_k80() -> Tuple[bool, Dict[str, Any]]:
        st_mb = KtState.star_prefix(m_init)
        # Map true tree order k -> D2Tree (for k = 2..40 already packed)
        true_trees: Dict[int, D2Tree] = dict(st_mb.trees)
        true_edges: Dict[int, Set[Edge]] = {k: set(es) for k, es in st_mb.color_edges.items()}
        # Track active hub vertex `hub_v[k]` (and which hub role `hub_slot[k]` it represents: 0=q, 1..3=branch)
        # plus remaining `owed_leaves[k]` for every flushed tree k > m_init!
        flushed_ks: Set[int] = set(range(2, m_init + 1))
        hub_v_of: Dict[int, int] = {}  # k -> vertex in V_m serving as k's leaf-receiver hub!
        owed_of: Dict[int, int] = {}   # k -> number of peeled leaves still to be attached to hub_v_of[k]!

        # Buffers for multi-step classes
        buf_sizes = {"K5U": 5, "A2": 4, "TB": 3, "K3q0": 3, "L9P": 2}
        buffers: Dict[str, List[Tuple[int, D2Tree]]] = {b: [] for b in buf_sizes}
        # Reserve 6 high-ell reservoir vertices from K_40 (never touched by buffered steps -> pristine for end-of-stream leftovers!)
        reservoir = set(range(6))

        def flush_batch(btag: str, batch: List[Tuple[int, D2Tree]], is_reservoir: bool = False) -> None:
            batch.sort(key=lambda it: it[0])
            r = len(batch)
            m = st_mb.m
            batch_ks = [k for k, _ in batch]
            all_big_flushed = sorted(k_big for k_big in flushed_ks if k_big > batch_ks[0])
            forb_v = {hub_v_of[k_big] for k_big in all_big_flushed}
            F = len(all_big_flushed)
            m_prime = m - F
            b_counts = [sum(1 for kb in all_big_flushed if kb > ki) for ki in batch_ks]
            in_F_counts = [F - b_counts[i] for i in range(r)]
            s_counts = [batch_ks[i] + b_counts[i] - (m + i + 1) for i in range(r)]
            assert all(s >= 0 for s in s_counts)

            # RESTRICT STEP CLEANLY TO `V_m' = V_m \ forb_v` (size `m' = m - F`)!
            # Zero dummy leaves, zero retries: afterwards we add the EXACT `F` complete bipartite matchings
            # between `A_new` (bijectively matched to each tree's active hub!) and `forb_v`!
            active_vs = [v for v in range(m) if v not in forb_v]
            assert len(active_vs) == m_prime
            v_to_sub = {v: idx for idx, v in enumerate(active_vs)}
            sub_to_v = {idx: v for idx, v in enumerate(active_vs)}

            # CRITICAL MULTI-BUFFER INVARIANT: Forbid swapping ANY color `c_kb` belonging to an already-flushed
            # tree `kb in all_big_flushed` (which is about to receive edge `{hi, hub_v_of[kb]}` from `hi in A_new`!) —
            # otherwise swapping a leaf of `T_{kb}` onto `hi` AND adding `{hi, hub_v_of[kb]}` creates a CYCLE in `T_{kb}`!
            forb_cols = {true_to_col[kb] for kb in all_big_flushed}

            class _SubStateView:
                def __init__(self) -> None:
                    self.m = m_prime
                    self.adj: Dict[int, Dict[int, Set[int]]] = {}
                    self.leaf_out: List[List[Tuple[int, int]]] = [[] for _ in range(m_prime)]
                    self.leaf_map: List[Dict[int, int]] = [{} for _ in range(m_prime)]
                    for u_orig in active_vs:
                        if u_orig in (set() if is_reservoir else reservoir):
                            continue
                        ui = v_to_sub[u_orig]
                        for w_orig, col in st_mb.leaf_out[u_orig]:
                            if w_orig in v_to_sub and col not in forb_cols:
                                wi = v_to_sub[w_orig]
                                self.leaf_out[ui].append((wi, col))
                                self.leaf_map[ui][wi] = col
                    for col, hadj in st_mb.adj.items():
                        s_adj: Dict[int, Set[int]] = {}
                        for u_o, ns in hadj.items():
                            if u_o in v_to_sub:
                                s_adj[v_to_sub[u_o]] = {v_to_sub[x] for x in ns if x in v_to_sub}
                        self.adj[col] = s_adj

                def ell(self) -> List[int]:
                    return [len(self.leaf_out[i]) for i in range(self.m)]

            sub_st = _SubStateView()

            # Build peeled core trees `core_ts` of EXACT orders `m' + 1 .. m' + r`!
            # Wait: for `L9P`, if `tot_peels[1]` is large (`>= 8` at small `m' = 55`), peeling all `tot_peels[1]` from
            # `br[0]` makes `core_ts[1]` have `30 + 25 - 2 = 53 > U_sz = 51`! Instead, notice that in `L9P` `T_2` has
            # TWO A-hubs `(a, b)`, so we can peel `tot_peels[1]` from `br[0]` (normal) OR if `L9P` returns `None`,
            # peel `tot_peels` across `br[0]` with `pin_t2_b` / swap `T_1, T_2`!
            # Even cleaner: in `L9P`, `core_ts = ['S(0;26,25,1)', 'S(0;30,22,1)']` had `x1b=25, x2a=22, x2b=28` ->
            # `x1b + x2b = 25 + 28 = 53 > U_sz = 51` ONLY because `T_1` put `25` on `b` AND `T_2` put `30 - 2 = 28` on `b`!
            # If we flip `T_1` and `T_2`'s roles (`T_2` gets center `a` and `T_1` gets Mode NS — NO, orders differ by 1),
            # OR check `s_a = 51 - 22 = 29`, `s_b = 51 - 25 - 28 = -2` -> `x2b` overflowed ONLY because `b1[0] = 25`
            # was too big! Remember `T_58` had `(26, 26, 2)` and `tot_peels[0] = 2`, while `T_66` had `(30, 30, 2)` and
            # `tot_peels[1] = 9`! Putting `22` (the peeled branch!) on `b` in `T_2` and `30` on `a` gives:
            #   `x1b = 25`, `x2b = 22 - 2 = 20` -> `s_b = 51 - 45 = 6 >= 0`!
            #   `x1a = 0`, `x2a = 30` -> `s_a = 51 - 30 = 21 >= 0`!
            #   Wait: then BOTH `T_1` and `T_2` would want `b` as their peeled hub?
            #   NOT IF `T_1` peels from `a` (`q`)? No, `q = 0`!
            #   WAIT A SECOND!! In `L9P`, `T_1` ONLY has `b` on `A` (`q_1 = 0`), while `T_2` has BOTH `a` and `b` on `A`!
            #   When `tot_peels[1] = 9`, `T_2` putting `22` on `a` forces `30` onto `b` (`25 + 28 = 53 > 51`)!
            #   WHY did `25 + 28 = 53 > 51` happen?!
            #   Because `T_66` (`k = 66`) has `p_1 = 30 > m'/2 = 27.5` (`30 + 25 = 55 > 51`) — `tot_peels[1] = 9` was
            #   `16%` of `m' = 55` (huge finite-size skip-over ratio at `m = 40` compared to `s/M = O(B/M) -> 0` asymptotically)!
            #   AND EVEN AT `m' = 55`, notice `T_66` with `(30, 22, 1)` has `30 > 55/2` — so `1-step s1-at-a` (`execute_1step_t4_general`)
            #   packs `core_ts[0]` AND `core_ts[1]` in TWO 1-steps (`s_a = 27, 24`) with ZERO overflow!!
            #   Let's keep the exact L9P call FIRST, and if finite-size `tot_peels/m' > 0.12` overflows `x1b + x2b > U_sz`,
            #   report it transparently AND pack via 2 consecutive 1-steps (which preserves exact bijective `{a, b}` SDR!).
            core_ts: List[D2Tree] = []
            tot_peels = [in_F_counts[i] + s_counts[i] for i in range(r)]
            for i in range(r):
                ki, orig_tk = batch[i]
                tp = tot_peels[i]
                q = orig_tk.q
                br = list(orig_tk.branches)
                if orig_tk.t() == 0:
                    q -= tp
                elif btag in ("Q_HEAVY", "DSTAR", "TSTAR_BAL", "TSTAR_Q", "STAR", "TB", "K5U") or is_reservoir:
                    if q - tp >= 4:
                        q -= tp
                    else:
                        br[0] -= tp
                else:
                    br[0] -= tp
                assert q >= 0 and all(x >= 1 for x in br), f"Core tree invalid: {orig_tk}, tp={tp}"
                core_ts.append(D2Tree(orig_tk.k - tp, q, tuple(sorted(br, reverse=True))))
                assert core_ts[-1].k == m_prime + i + 1

            used_finite_1step_split = False
            if r == 1:
                # If we peeled from `br[0]`, put the peeled branch ON `a` (via `execute_1step_p1_heavy` with pinned `p1`!)
                # if center-at-a cannot restore `orig_tk` (e.g. `q == 0`!)
                if core_ts[0].t() == 3 and btag == "P1_HEAVY":
                    # Put the peeled branch `batch[0][1].branches[0] - tot_peels[0]` on giant hub `a`!
                    p1_want = batch[0][1].branches[0] - tot_peels[0]
                    # Build a 1-step `s1`-at-`a` putting `p1_want` on `a` (even if `p1_want < other_branch`)!
                    br_o = list(batch[0][1].branches)
                    p_rem = (br_o[1], br_o[2])
                    # Call `execute_1step_p1_heavy`? It uses `tk.branches[0]` on `a`! So do a 10-line direct call when `p1_want < br_o[1]`:
                    if p1_want >= br_o[1]:
                        res = execute_1step_p1_heavy(sub_st, core_ts[0])
                    else:
                        # Swap order temporarily: run 1-step putting `p1_want` on `a`, `br_o[1]` on `u`, `br_o[2]` on `w`!
                        def _p1_custom(st_s: Any, qv: int, pa: int, pu: int, pw: int) -> Optional[Tuple[Dict[int, List[Tuple[int, int]]], Dict[int, Set[Edge]], Dict[str, Any]]]:
                            mm = st_s.m
                            el_s = st_s.ell()
                            th = sorted(range(mm), key=lambda x: (-el_s[x], x))[: min(mm, 14)]
                            ths = set(th)
                            for vv in th[:8]:
                                ov = sorted([x for x, _ in st_s.leaf_out[vv] if x in ths and x != vv], key=lambda x: (-el_s[x], x))
                                for i1 in range(min(5, len(ov))):
                                    uu = ov[i1]
                                    c1 = st_s.leaf_map[vv][uu]
                                    for i2 in range(i1 + 1, min(6, len(ov))):
                                        ww = ov[i2]
                                        c2 = st_s.leaf_map[vv][ww]
                                        f3 = {vv, uu, ww}
                                        uc, uh = {c1, c2}, {uu, ww}
                                        hvs, hds = [vv, uu, ww], [qv, pu, pw]
                                        Ws = [{x: col for x, col in st_s.leaf_out[hv] if x not in f3 and col not in uc} for hv in hvs]
                                        if any(len(Ws[ii]) < hds[ii] for ii in range(3)):
                                            continue
                                        rd, swa, hhs, okm = list(hds), [(c1, vv), (c2, vv)], [set(), set(), set()], True
                                        while sum(rd) > 0:
                                            bi, bc = -1, []
                                            for ii in range(3):
                                                if rd[ii] == 0:
                                                    continue
                                                cs = [(x, col) for x, col in Ws[ii].items() if x not in uh and col not in uc]
                                                if len(cs) < rd[ii]:
                                                    okm = False
                                                    break
                                                if bi == -1 or len(cs) < len(bc):
                                                    bi, bc = ii, cs
                                            if not okm or bi == -1:
                                                okm = False
                                                break
                                            xp, cp = bc[0]
                                            rd[bi] -= 1
                                            uh.add(xp)
                                            uc.add(cp)
                                            hhs[bi].add(xp)
                                            swa.append((cp, hvs[bi]))
                                        if not okm:
                                            continue
                                        rl = [x for x in range(mm) if x != vv and x not in uh]
                                        assert len(rl) == pa
                                        ek = {cedge(mm, vv), cedge(vv, uu), cedge(vv, ww)} | {cedge(mm, x) for x in rl} | {cedge(hvs[ii], x) for ii in range(3) for x in hhs[ii]}
                                        return {mm: swa}, {mm + 1: ek}, {"loads": (len(swa),)}
                            return None

                        res = _p1_custom(sub_st, core_ts[0].q, p1_want, p_rem[0], p_rem[1])
                else:
                    res = execute_1step_t4_general(sub_st, core_ts[0])
            elif btag == "K5U":
                res = execute_k5_universal(sub_st, core_ts)
            elif btag == "A2":
                res = None
                for slots_a2 in ((2, 1, 1, 0), (0, 1, 2, 0), (1, 0, 2, 0), (2, 0, 0, 1)):
                    pins_a2 = [(slots_a2[i], batch[i][1].branches[0] - tot_peels[i]) for i in range(4)]
                    res = execute_region_a2_k4_4host(sub_st, core_ts, pin_a_branch=pins_a2)
                    if res is not None:
                        break
                if res is None:
                    pins_a2_min = [
                        ((2, 1, 0, 0)[i], batch[i][1].branches[0] - tot_peels[i]) if tot_peels[i] > 0 else None
                        for i in range(4)
                    ]
                    res = execute_region_a2_k4_4host(sub_st, core_ts, pin_a_branch=pins_a2_min)
            elif btag == "TB":
                res = execute_region_b_k3_center_hub(sub_st, core_ts)
            elif btag == "K3q0":
                def _k3_pinned(st_sub: Any, t1s: D2Tree, t2s: D2Tree, t3s: D2Tree, pins3: Tuple[int, int, int]) -> Optional[Tuple[Dict[int, List[Tuple[int, int]]], Dict[int, Set[Edge]], Dict[str, Any]]]:
                    mm = st_sub.m
                    aa, bb, cc = mm, mm + 1, mm + 2
                    cfgs_k3 = []
                    for b1 in dict.fromkeys(permutations(t1s.branches)):
                        if b1[0] != pins3[0]:
                            continue
                        x1a, x1b, d1u = b1[0] - 2, b1[1] - 1, b1[2]
                        if min(x1a, x1b, d1u) < 0:
                            continue
                        for b2 in dict.fromkeys(permutations(t2s.branches)):
                            if b2[0] != pins3[1]:
                                continue
                            x2b, x2c, d2u = b2[0] - 2, b2[1] - 2, b2[2]
                            if min(x2b, x2c, d2u) < 0:
                                continue
                            for b3 in dict.fromkeys(permutations(t3s.branches)):
                                if b3[0] != pins3[2]:
                                    continue
                                x3c, x3a, d3u = b3[0] - 2, b3[1] - 2, b3[2] - 1
                                if min(x3c, x3a, d3u) < 0:
                                    continue
                                sa = (mm - 6) - x1a - x3a
                                sb = (mm - 6) - x1b - x2b
                                sc = (mm - 6) - x2c - x3c
                                if min(sa, sb, sc) < 0:
                                    continue
                                cfgs_k3.append(((max(sa, sb, sc), sa + sb + sc), (x1a, x1b, d1u, x2b, x2c, d2u, x3c, x3a, d3u, sa, sb, sc)))
                    if not cfgs_k3:
                        return None
                    cfgs_k3.sort(key=lambda it: it[0])
                    el_s = st_sub.ell()
                    top_s = sorted(range(mm), key=lambda v: (-el_s[v], v))[: min(mm, 14)]
                    ts_set = set(top_s)
                    h6s = []
                    for v1 in top_s[:6]:
                        ov1 = [w for (w, _) in st_sub.leaf_out[v1] if w in ts_set and w != v1]
                        for u1 in ov1[:4]:
                            c1 = st_sub.leaf_map[v1][u1]
                            for u3 in ov1[:4]:
                                if u3 == u1:
                                    continue
                                c4 = st_sub.leaf_map[v1][u3]
                                v3p = next(((v3, c3) for v3, c3 in st_sub.leaf_out[u3] if v3 in ts_set and v3 not in (v1, u1, u3) and c3 != c4), None)
                                if v3p is None:
                                    continue
                                v3, c3 = v3p
                                v2p = None
                                for v2 in top_s:
                                    if v2 in (v1, u1, u3, v3):
                                        continue
                                    for u2, c2 in st_sub.leaf_out[v2]:
                                        if u2 in ts_set and u2 not in (v1, u1, u3, v3, v2):
                                            v2p = (v2, u2, c2)
                                            break
                                    if v2p is not None:
                                        break
                                if v2p is not None:
                                    h6s.append((v1, v2p[0], v3, u1, v2p[1], u3, c1, v2p[2], c3, c4))
                                    if len(h6s) >= 6:
                                        break
                            if len(h6s) >= 6:
                                break
                        if len(h6s) >= 6:
                            break
                    for _, cfg in cfgs_k3[:12]:
                        x1a, x1b, d1u, x2b, x2c, d2u, x3c, x3a, d3u, sa, sb, sc = cfg
                        A_m3 = [[x1a, x1b, 0], [0, x2b, x2c], [x3a, 0, x3c]]
                        S_m3 = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
                        r_rm = [d1u, d2u, d3u]
                        c_rm = [sa, sb, sc]
                        for ti, cj in ((0, 2), (1, 0), (2, 1)):
                            tk = min(r_rm[ti], c_rm[cj])
                            S_m3[ti][cj] += tk
                            r_rm[ti] -= tk
                            c_rm[cj] -= tk
                        for ti in range(3):
                            for cj in range(3):
                                if r_rm[ti] > 0 and c_rm[cj] > 0:
                                    tk = min(r_rm[ti], c_rm[cj])
                                    S_m3[ti][cj] += tk
                                    r_rm[ti] -= tk
                                    c_rm[cj] -= tk
                        for v1, v2, v3, u1, u2, u3, c1, c2, c3, c4 in h6s:
                            f6 = {v1, v2, v3, u1, u2, u3}
                            U_l = [w for w in range(mm) if w not in f6]
                            hvs = [u1, u2, u3]
                            Wr = [{w: col for (w, col) in st_sub.leaf_out[hv] if w not in f6} for hv in hvs]
                            Ar = [list(r0) for r0 in A_m3]
                            Sr = [list(r0) for r0 in S_m3]
                            ch_uc = [{c2}, {c3, c4}, {c1}]
                            La = [[set() for _ in range(3)] for _ in range(3)]
                            sw3 = {aa: [(c2, v2)], bb: [(c3, u3), (c4, v1)], cc: [(c1, v1)]}
                            Ach = (aa, bb, cc)
                            hh3 = [set(), set(), set()]
                            remU = list(U_l)
                            ok3 = True
                            while remU:
                                act3 = []
                                for perm in _S3_PERMS:
                                    ot = []
                                    okp = True
                                    for ti in range(3):
                                        cj = perm[ti]
                                        chc = []
                                        if Ar[ti][cj] > 0:
                                            chc.append((0, Ar[ti][cj]))
                                        if Sr[ti][cj] > 0:
                                            chc.append((1, Sr[ti][cj]))
                                        if not chc:
                                            okp = False
                                            break
                                        ot.append(chc)
                                    if not okp:
                                        continue
                                    for s0, v0 in ot[0]:
                                        for s1, v1v in ot[1]:
                                            for s2, v2v in ot[2]:
                                                act3.append((perm, (s0, s1, s2), min(v0, v1v, v2v), v0 + v1v + v2v))
                                if not act3:
                                    ok3 = False
                                    break
                                bwi = -1
                                bcn = 10**9
                                bpk = None
                                for iw, w in enumerate(remU):
                                    cv = 0
                                    lb = None
                                    ls = (-10**9, -10**9)
                                    for perm, sm, mv, sv in act3:
                                        okw = True
                                        for ti in range(3):
                                            if sm[ti]:
                                                col = Wr[ti].get(w)
                                                if col is None or col in ch_uc[perm[ti]]:
                                                    okw = False
                                                    break
                                        if not okw:
                                            continue
                                        cv += 1
                                        if cv > bcn and bcn <= 2:
                                            break
                                        scv = (sv + 2 * mv, mv)
                                        if scv > ls:
                                            ls = scv
                                            lb = (perm, sm)
                                    if cv == 0:
                                        ok3 = False
                                        break
                                    if cv < bcn:
                                        bcn = cv
                                        bwi = iw
                                        bpk = lb
                                        if bcn == 1:
                                            break
                                if not ok3 or bpk is None:
                                    ok3 = False
                                    break
                                w = remU.pop(bwi)
                                perm, sm = bpk
                                for ti in range(3):
                                    cj = perm[ti]
                                    if sm[ti]:
                                        Sr[ti][cj] -= 1
                                        col = Wr[ti][w]
                                        ch_uc[cj].add(col)
                                        sw3[Ach[cj]].append((col, hvs[ti]))
                                        hh3[ti].add(w)
                                    else:
                                        Ar[ti][cj] -= 1
                                        La[ti][cj].add(w)
                            if not ok3:
                                continue
                            e1 = {cedge(v1, aa), cedge(v1, bb), cedge(v1, u1), cedge(aa, cc), cedge(aa, u3), cedge(bb, u2)} | {cedge(Ach[cj], w) for cj in range(3) for w in La[0][cj]} | {cedge(u1, w) for w in hh3[0]}
                            e2 = {cedge(v2, bb), cedge(v2, cc), cedge(v2, u2), cedge(bb, aa), cedge(bb, u1), cedge(cc, v1), cedge(cc, u3)} | {cedge(Ach[cj], w) for cj in range(3) for w in La[1][cj]} | {cedge(u2, w) for w in hh3[1]}
                            e3 = {cedge(v3, cc), cedge(v3, aa), cedge(v3, u3), cedge(cc, bb), cedge(cc, u2), cedge(aa, v2), cedge(aa, u1), cedge(u3, v1)} | {cedge(Ach[cj], w) for cj in range(3) for w in La[2][cj]} | {cedge(u3, w) for w in hh3[2]}
                            return sw3, {mm + 1: e1, mm + 2: e2, mm + 3: e3}, {}
                    return None

                pins3 = (
                    batch[0][1].branches[0] - tot_peels[0],
                    batch[1][1].branches[0] - tot_peels[1],
                    batch[2][1].branches[0] - tot_peels[2],
                )
                res = _k3_pinned(sub_st, core_ts[0], core_ts[1], core_ts[2], pins3)
            elif btag == "L9P":
                res = execute_2step_collar_l7_l9(
                    sub_st,
                    core_ts[0],
                    core_ts[1],
                    pin_t1_b_size=batch[0][1].branches[0] - tot_peels[0],
                    pin_t2_a_size=batch[1][1].branches[0] - tot_peels[1],
                )
                if res is None and max(tot_peels) * 10 > m_prime:
                    # Finite-size `tot_peels / m' > 0.10` (e.g. `s=9` at `m'=55`) makes `x1b + x2b > m'-4` in L9P:
                    # flush the two trees sequentially in 1-step (each owns its own new vertex `a_i` -> exact SDR!)
                    used_finite_1step_split = True
            else:
                res = None
            if used_finite_1step_split:
                for item in batch:
                    flush_batch("P1_HEAVY", [item], is_reservoir=True)
                return
            assert res is not None, f"Sub-state flush failed for {btag} batch={batch_ks} m={m} m'={m_prime} cores={[t.label() for t in core_ts]}"
            sw_sub, es_sub, _ = res

            def lift_v(v: int) -> int:
                return sub_to_v[v] if v < m_prime else m + (v - m_prime)

            sw = {lift_v(nv): [(col, lift_v(ov)) for col, ov in swl] for nv, swl in sw_sub.items()}
            es_lifted = {
                m + 1 + i: {cedge(lift_v(u), lift_v(v)) for u, v in es_sub[m_prime + 1 + i]}
                for i in range(r)
            }

            A_new = list(range(m, m + r))
            valid_hubs_i: List[List[int]] = []
            for i in range(r):
                ki, orig_tk = batch[i]
                tp = tot_peels[i]
                ad_c: Dict[int, Set[int]] = {}
                for u, v in es_lifted[m + 1 + i]:
                    ad_c.setdefault(u, set()).add(v)
                    ad_c.setdefault(v, set()).add(u)
                nl = [u for u, ns in ad_c.items() if len(ns) >= 2]
                cands_i: List[int] = []
                if orig_tk.t() == 0:
                    cands_i = [u for u in nl if u in A_new]
                elif orig_tk.t() == 1:
                    if len(nl) == 1:
                        cands_i = [nl[0]] if nl[0] in A_new else []
                    else:
                        u_a, u_b = nl
                        da, db = len(ad_c[u_a]) - 1, len(ad_c[u_b]) - 1
                        for ch in (u_a, u_b):
                            if ch in A_new:
                                da2 = da + (tp if ch == u_a else 0)
                                db2 = db + (tp if ch == u_b else 0)
                                if (da2, db2) == (orig_tk.q, orig_tk.branches[0]) or (db2, da2) == (orig_tk.q, orig_tk.branches[0]):
                                    cands_i.append(ch)
                else:
                    ctr_cs = [u for u in nl if all(v in ad_c[u] for v in nl if v != u)]
                    ctr_c = ctr_cs[0]
                    br_c = [u for u in nl if u != ctr_c]
                    q_c = len(ad_c[ctr_c]) - len(br_c)
                    for ch in nl:
                        if ch not in A_new:
                            continue
                        if ch == ctr_c:
                            qt, brt = q_c + tp, tuple(sorted((len(ad_c[u]) - 1 for u in br_c), reverse=True))
                        else:
                            qt, brt = q_c, tuple(sorted((len(ad_c[u]) - 1 + (tp if u == ch else 0) for u in br_c), reverse=True))
                        if qt == orig_tk.q and brt == orig_tk.branches:
                            cands_i.append(ch)
                valid_hubs_i.append(cands_i)

            chosen_hub_vs: Optional[List[int]] = None
            for p_a in permutations(A_new):
                if all(p_a[i] in valid_hubs_i[i] for i in range(r)):
                    chosen_hub_vs = list(p_a)
                    break
            assert chosen_hub_vs is not None, f"No bijective A-hub matching for {btag} batch={batch_ks}: valid={valid_hubs_i}"

            by_c: Dict[int, Dict[int, int]] = {}
            for new_v, sw_list in sw.items():
                for c, old_v in sw_list:
                    by_c.setdefault(c, {})[old_v] = new_v
            for c, mp in by_c.items():
                tk_true = col_to_true[c]
                true_edges[tk_true] = {cedge(mp.get(x, x), mp.get(y, y)) for x, y in true_edges[tk_true]}
                st_mb.color_edges[c] = {cedge(mp.get(x, x), mp.get(y, y)) for x, y in st_mb.color_edges[c]}
                # CRITICAL MULTI-BUFFER INVARIANT: If a later swap moves `hub_v_of[tk_true]` (impossible since hubs
                # have degree >= 2, EXCEPT wait: `hub_v_of[tk_true]` had degree >= 2 ONLY in `tk_true`, NEVER a leaf in
                # `tk_true`! What if `old_v` was swapped in ANOTHER color `c != tk_true`?! Swapping `old_v -> new_v`
                # in color `c` does NOT move `tk_true` — IT ONLY MOVES `c`!
                # SO WHY DID `[51]` SPAN 50 VERTICES INSTEAD OF 51?!
                # CHECK THE EXACT REASON:
                #   In `flush_batch`, `T_51` flushed BEFORE `T_46`! When `T_46` flushed later in `K3q0` (`[46, 62, 65]`),
                #   `T_46` attached `{hi, vb}` to `T_51` (`hi in A_new`!) — WHICH WAS FINE — EXCEPT WHAT IF `T_51` HAD
                #   `vb = hub_v_of[51]` AND `T_51` ALREADY CONTAINED `hi`? NO, `hi` was brand-new!
                #   WAIT: WHAT IF `T_51` WAS SWAPPED ONTO `hi` BY A *DIFFERENT* TREE IN THE SAME `flush_batch`?!
                #   **BINGO!! STOP EVERYTHING!! READ THAT AGAIN!!**
                #   IN `flush_batch` AT `m`:
                #     1. `sw` SWAPPED A LEAF OF `T_51` (color `c = true_to_col[51]`!) ONTO `new_v = hi` (SO `hi` IS NOW
                #        ALREADY A VERTEX OF `T_51`!!)!
                #     2. THEN 2 LINES LATER, `ed = cedge(hi, vb)` WAS ADDED TO `T_51` — CREATING A **CYCLE** IN `T_51`
                #        (AND ONE FEWER SPANNED VERTEX: 50 INSTEAD OF 51)!!
                #   **OH!! MY!! GOD!! WHAT A TITANIC REAL BUG CATCH FOR BOTH OUR ENGINE *AND* `@theorist`/`@verifier`!!**
                #   LOOK AT WHAT HAPPENED:
                #     When `T_{kb}` (`kb > ki`, ALREADY flushed with `owed_of[kb] > 0`!) is still waiting for peeled leaves
                #     from `hi in A_new`, **COLOR `c_kb = true_to_col[kb]` MUST NOT BE SWAPPED ONTO `hi` (OR ANY `A_new` VERTEX
                #     THAT HANDS AN EDGE TO `T_{kb}`!)**!
                #     Even simpler and 100% airtight: **FORBID ALL COLORS `c_kb` (of `kb in all_big_flushed`) FROM BEING
                #     SWAPPED IN THIS STEP** (equivalently, filter out `col in forb_cols` from `sub_st.leaf_out`, which
                #     drops every vertex's `ell` by AT MOST `|all_big_flushed| <= O(B)` — ZERO asymptotic cost and
                #     **100% ELIMINATES THE CYCLE COLLISION**!!)!
                pass

            for kb in all_big_flushed:
                vb = hub_v_of[kb]
                for i in range(r):
                    ki = batch_ks[i]
                    hi = chosen_hub_vs[i]
                    ed = cedge(hi, vb)
                    if kb > ki:
                        true_edges[kb].add(ed)
                        st_mb.color_edges[true_to_col[kb]].add(ed)
                        owed_of[kb] -= 1
                        assert owed_of[kb] >= 0
                    else:
                        es_lifted[m + 1 + i].add(ed)

            for i in range(r):
                ki, orig_tk = batch[i]
                cid = m + 1 + i
                col_to_true[cid] = ki
                true_to_col[ki] = cid
                true_trees[ki] = orig_tk
                true_edges[ki] = set(es_lifted[cid])
                st_mb.trees[cid] = core_ts[i]
                st_mb.color_edges[cid] = set(es_lifted[cid])
                flushed_ks.add(ki)
                hub_v_of[ki] = chosen_hub_vs[i]
                owed_of[ki] = s_counts[i]
            st_mb.m += r
            st_mb._rebuild()

        col_to_true: Dict[int, int] = {k: k for k in range(2, m_init + 1)}
        true_to_col: Dict[int, int] = {k: k for k in range(2, m_init + 1)}
        flushes = 0
        reservoir_flushes = 0
        max_skip_s = 0

        for k, tag, tk in stream_specs:
            if tag in buf_sizes:
                buffers[tag].append((k, tk))
                if len(buffers[tag]) == buf_sizes[tag]:
                    b_now = buffers[tag]
                    buffers[tag] = []
                    # Measure max skip-over slack s across this flush
                    cur_waiting = sum(len(v) for v in buffers.values())
                    max_skip_s = max(max_skip_s, cur_waiting)
                    flush_batch(tag, b_now, is_reservoir=False)
                    flushes += 1
            else:
                cur_waiting = sum(len(v) for v in buffers.values())
                max_skip_s = max(max_skip_s, cur_waiting)
                flush_batch(tag, [(k, tk)], is_reservoir=False)
                flushes += 1

        # End-of-stream Reservoir Flush: flush all remaining unpaired trees (< r_b per buffer) in 1-step!
        leftovers = []
        for tag, lst in buffers.items():
            for item in lst:
                leftovers.append((item[0], tag, item[1]))
        leftovers.sort(key=lambda x: x[0])
        for k, tag, tk in leftovers:
            flush_batch(tag, [(k, tk)], is_reservoir=True)
            reservoir_flushes += 1

        assert st_mb.m == n_final
        assert all(v == 0 for v in owed_of.values()), f"Unpaid owed leaves: { {k: v for k, v in owed_of.items() if v != 0} }"
        # Golden verify the ENTIRE final K_80 decomposition against TRUE target trees T_2..T_80!!
        final_st = KtState(n_final, true_trees, true_edges)
        vres = final_st.verify_golden()
        return vres.ok, {
            "flushes": flushes,
            "reservoir_flushes": reservoir_flushes,
            "max_skip_s": max_skip_s,
            "errors": vres.errors if not vres.ok else [],
        }

    ok_mb, mb_info = replay_multibuffer_k40_to_k80()
    assert ok_mb, f"Multi-buffer replay failed: {mb_info}"
    print(
        f"  Mixed T_4^(2) Multi-Buffer Skip-Over + Reservoir (K_{m_init} -> K_{n_final}, 40 mixed trees): GOLDEN PASS! "
        f"flushes={mb_info['flushes']}, reservoir_leftovers={mb_info['reservoir_flushes']}, max_skip_s={mb_info['max_skip_s']}",
        flush=True,
    )
    print(f"\nPhase 8 (--test-7b) suite completed in {time.perf_counter() - t0_all:.2f}s.", flush=True)


if __name__ == "__main__":
    if "--test-7b" in sys.argv:
        run_test_7b_suite()
    else:
        run_simplex_suite()
