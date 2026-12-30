r"""Phase-4 Cross-Parity Swap Probe in K_n = H_n (+) \overline{H_n} (Coordinator #53).

Investigates:
  Inside K_n = H_n (+) \overline{H_n} (where \overline{H_n} ~= H_{n-1} U K_1):
  1. **Single-Step Cross-Parity Budget c_1(T_n) (k = 7..13):**
     Let H_n^{+c, -c} be obtained from H_n by trading c edges with \overline{H_n}
     (adding c edges from \overline{H_n} and removing c edges from H_n, preserving total edge count!).
     Wait: to maintain the EXACT Fishburn decomposition K_n = H'_n (+) \overline{H'_n} where
     BOTH sides remain simultaneously packable (or even better: where T_n embeds in H'_n leaving
     H_{n-2} + 2K_1 AND T_{n-1} embeds in \overline{H'_n} leaving H_{n-3} + 3K_1!!):
     Let's test TWO progressively stronger notions of c-edge cross-parity swap:
       (Notion I — 1-sided exact H_{n-2} reduction via c traded edges):
         Can we remove T_n from H_n using at most c borrowed edges E_in subset E(\overline{H_n})
         and paying back c edges E_out subset E(H_n) so that:
           (H_n \cup E_in \setminus E_out) \setminus T_n  ~=  H_{n-2} + 2K_1  ?
         Notice: this is EQUIVALENT to finding an embedding phi: T_n -> K_n such that
           |E(phi(T_n)) \cap E(\overline{H_n})| <= c   AND
           the remaining graph has a c-edge swap into H_{n-2} + 2K_1!
         Wait — even simpler and CLEANER for the BOTH-SIDES invariant!!
       (Notion II — EXACT Simultaneous 2-Side Cross-Parity Reduction K_n -> K_{n-2}!):
         Inside K_n = H_n (+) (H_{n-1} U K_1), consider packing the pair (T_n, T_{n-1}) into
         (H_n (+) \overline{H_n}) using at most c cross-parity edges so that:
           K_n \setminus (T_n (+) T_{n-1})  ~=  K_{n-2}  ?
         WAIT A SECOND!
         STOP AND CHECK THAT!!
         In K_n, removing ANY edge-disjoint pair (T_n, T_{n-1}) leaves:
           |E(K_n)| - (n - 1) - (n - 2) = n(n-1)/2 - (2n - 3) = (n-2)(n-3)/2 = |E(K_{n-2})|!!
         Wait: IF K_n \setminus (T_n (+) T_{n-1}) ~= K_{n-2} + 2K_1, then the two isolated vertices
         u, v would have degree n-1 in T_n (+) T_{n-1}, meaning T_n (+) T_{n-1} is a spanning subgraph
         containing ALL edges incident to {u, v} (a 2-star-cover of {u, v}, i.e., K_n \ K_{n-2} = S_n (+) S_{n-1})!
         Wait: that's the fixed-t K_n \ K_{n-2} reduction (which we already know fails when T_n, T_{n-1}
         lack enough leaves: e.g. T_n = P_n, T_{n-1} = P_{n-1} only have sum of degrees <= 4 on any 2 vertices!).
         THAT'S why Fishburn splits K_n = H_n (+) (H_{n-1} U K_1) instead of K_n = (K_n \ K_{n-2}) (+) K_{n-2}!!
         Because in H_n (+) \overline{H_n}:
           - H_n \setminus T_n isolates {0, u_2} (2 vertices in H_n!),
           - \overline{H_n} \setminus T_{n-1} isolates {n-1} (already isolated!) PLUS 2 MORE vertices in \overline{H_n},
           - AND THE ISOLATED VERTICES OF H_n ARE DIFFERENT FROM THE ISOLATED VERTICES OF \overline{H_n}!!
           (Namely: H_n isolates LOW vertices 0, 1; \overline{H_n} isolates HIGH vertices n-1, n-2, n-3!)
         SO THE TWO PARITIES STAY DECOUPLED ON VERTEX LABELS — EACH SIDE KEEPS ITS OWN THRESHOLD GRAPH!!

  2. **EXACT Cross-Parity Swap Mechanism in K_n = H_n (+) \overline{H_n}:**
     Suppose we trade a set of c edges:
       - Give c edges E_out subset E(H_n) to the complement side,
       - Take c edges E_in  subset E(\overline{H_n}) into the H_n side!
     Then:
       - Side A becomes H'_n = (H_n \ E_out) U E_in,
       - Side B becomes \overline{H'_n} = (\overline{H_n} \ E_in) U E_out!
     **CRITICAL QUESTION FOR `@theorist`:**
       (Q1) For EVERY 1-step-failing tree T_n at k = 7..13 (especially S(p,0,p), B(4,2), Spider(3,3,3),
            Spider(3,3,3,3), Cat(3,0,1,0,1), and ALL 106 trees at k=10!):
            Does there exist a c-edge cross-parity trade (c = 1 or c = 2) between H_n and \overline{H_n}
            such that:
              (a) H'_n \ T_n  ~=  H_{n-2} + 2K_1   (EXACT 1-step reduction on Side A!), AND
              (b) \overline{H'_n} STILL embeds EVERY tree T_{n-1} (or packs T_{n-1}, T_{n-3}, ...)?
            EVEN STRONGER (Self-Maintaining Cross-Parity Swap!):
              Can we choose the c traded edges (E_in, E_out) so that BOTH:
                (a) H'_n \ T_n  ~=  H_{n-2} + 2K_1   AND
                (b) \overline{H'_n} \ T_{n-1}  ~=  H_{n-3} + 3K_1   ?!
            HOLD EVERYTHING!! STOP AND THINK ABOUT THAT!!
            If BOTH H'_n \ T_n ~= H_{n-2} + 2K_1 AND \overline{H'_n} \ T_{n-1} ~= H_{n-3} + 3K_1
            HOLD SIMULTANEOUSLY (using a c-edge trade between H_n and \overline{H_n}) —
            **Wait: when you strip BOTH T_n and T_{n-1} off K_n, the remaining graph on K_n is:**
              R_{both} = (H_{n-2} + 2K_1) (+) (H_{n-3} + 3K_1)  —
            which is ONLY isomorphic to K_{n-2} if the 2 isolated vertices of H_{n-2} match the 2 vertices
            of K_n \ V(K_{n-2})? NO!! They DON'T need to match! In H_n (+) \overline{H_n},
            H_{n-2} sits on {2..n-1} and H_{n-3} sits on {0..n-4} — they are EDGE-DISJOINT subgraphs
            of K_n whose union is NOT K_{n-2}, AND YET by Fishburn's induction:
              - H_{n-2} on {2..n-1} packs T_{n-2}, T_{n-4}, ..., INDEPENDENTLY of {0, 1}!
              - H_{n-3} on {0..n-4} packs T_{n-3}, T_{n-5}, ..., INDEPENDENTLY of {n-3, n-2, n-1}!
            **OH!! MY!! GOODNESS!!**
            LET ME RE-READ WHAT I JUST DISCOVERED!!
            Because H_{n-2} and H_{n-3} ONLY need to be **EDGE-DISJOINT** (NOT vertex-aligned to K_{n-2}!),
            the EXACT Fishburn invariant at step n is SIMPLY:
              "We hold two edge-disjoint copies (A_n ~= H_n, B_{n-1} ~= H_{n-1}) inside K_n!"
            And ONE STEP of **Cross-Parity Swap Reduction** is:
              Given edge-disjoint (A_n ~= H_n, B_{n-1} ~= H_{n-1}) and ANY pair (T_n, T_{n-1}):
              Decompose A_n (+) B_{n-1} into:
                T_n  (+)  T_{n-1}  (+)  A_{n-2}  (+)  B_{n-3}
              where A_{n-2} ~= H_{n-2} and B_{n-3} ~= H_{n-3} are EDGE-DISJOINT!!
            Wait: EVEN BETTER — we don't even need A_n and B_{n-1} to stay fixed on the same vertex
            ordering across steps! Because once A_{n-2} ~= H_{n-2} and B_{n-3} ~= H_{n-3} are edge-disjoint,
            A_{n-2} (+) B_{n-3} is STILL a union of edge-disjoint H_{n-2} and H_{n-3} — WAIT:
            to KEEP doing cross-parity swaps at the NEXT step (n-2 -> n-4), we DO need to know which edges
            are available in A_{n-2} (+) B_{n-3} (for instance, if A_{n-2} sits on {2..n-1} and B_{n-3}
            sits on {0..n-4}, their union is K_n minus the 2-stars? Wait: on {2..n-4}, A_{n-2} and B_{n-3}
            are ALREADY edge-disjoint complements inside K_{n-2}!).
            Wait — let's check what A_{n-2} (+) B_{n-3} looks like inside K_n!
            In standard Fishburn:
              - A_n = H_n on {0..n-1}: edge (i,j) iff i+j >= n-1.
              - B_{n-1} = \overline{H_n} on {0..n-2}: edge (i,j) iff i+j <= n-2.
              - Remove T_n = S_n (at n-1) from A_n -> A_{n-2} = H_{n-2} on {1..n-2}: edge (i,j) iff i+j >= n-1 (with 1<=i<j<=n-2).
              - Remove T_{n-1} = S_{n-1} (at 0) from B_{n-1} -> B_{n-3} = H_{n-3} on {1..n-3}: edge (i,j) iff i+j <= n-2 (with 1<=i<j<=n-3)!
              - **LOOK AT A_{n-2} (+) B_{n-3} ON {1..n-2}!!**
                For 1 <= i < j <= n-2:
                  (i, j) in A_{n-2}  <=>  i + j >= n - 1,
                  (i, j) in B_{n-3}  <=>  i + j <= n - 2 (note j <= n-3 is AUTOMATIC since i>=1 and i+j<=n-2 => j<=n-3!).
                **THEIR UNION A_{n-2} (+) B_{n-3} IS LITERALLY THE COMPLETE GRAPH K_{n-2} ON {1..n-2}!!**
              WAIT A SECOND!!
              Wait: for S_n + S_{n-1}, A_n isolated {0, n-1} and B_{n-1} isolated {0, n-2, n-1}, so BOTH
              isolated {0, n-1}, leaving K_{n-2} on {1..n-2}!
              What if T_n is a PATH P_n (isolating {0, 1} in A_n) and T_{n-1} is a PATH P_{n-1} (isolating {n-3, n-2, n-1} in B_{n-1})?
              Then A_{n-2} sits on {2..n-1} (edge iff i+j >= n+1) and B_{n-3} sits on {0..n-4} (edge iff i+j <= n-4)!
              Notice their union on {0..n-1} is NO LONGER K_{n-2} — it has edges on ALL n vertices —
              YET it STILL decomposes into A_{n-2} ~= H_{n-2} and B_{n-3} ~= H_{n-3}!

  LET'S TEST BOTH QUANTITATIVELY RIGHT NOW!
  Experiment 1 (1-Side Cross-Parity Trade from H_n):
    For every 1-step-failing tree T_k (k = 7..12: ALL triple stars, ALL depth-2 trees, ALL trees at k=7..10,
    plus Spider(3,3,3), Spider(3,3,3,3), B(4,2), BalCubic_10/12):
    What is the MINIMUM number c of cross-parity edges (taken from \overline{H_k} and paid back from H_k)
    such that (H_k \ E_out U E_in) \ T_k ~= H_{k-2} + 2K_1?
    AND check whether the perturbed complement \overline{H_k}' = (\overline{H_k} \ E_in) U E_out STILL
    packs EVERY tree T_{k-1} leaving H_{k-3} + 3K_1 (or leaving a packable graph)!

  Experiment 2 (Simultaneous 2-Side Cross-Parity 1-Step Reduction):
    Given K_n = H_n (+) \overline{H_n} and a pair (T_n, T_{n-1}) where T_n is a 1-step failure
    (e.g. S(2,0,2) at n=7; ALL 3 failures at n=8; ALL 9 at n=9; Spider(3,3,3), S(3,0,4), S(3,1,3), B(3,2) at n=10!):
    Test ALL pairs (T_n, T_{n-1}) (exhaustive over all T_{n-1} at n=7,8,9, and hard T_{n-1} at n=10!):
    Can we trade c = 1 (or c = 2) edges between H_n and \overline{H_n} so that:
      H'_n \ T_n  ~=  H_{n-2} + 2K_1   AND   \overline{H'_n} \ T_{n-1}  ~=  H_{n-3} + 3K_1  ?!
    AND check whether we can keep the exact **clean K_{n-2} alignment** (both sides isolate the SAME 2 vertices)
    OR whether allowing **misaligned (H_{n-2} (+) H_{n-3})** makes it work 100%!

  Experiment 3 (Exact 2-Side Cross-Parity Swap on 2-Step Obstructions like (Spider(3,3,3), Star_8) in K_10):
    In pure H_10, `(Spider(3,3,3), Star_8)` CANNOT leave H_6 + 4K_1 (one of only 3 exact 2-step failures at k=10!).
    With c = 1 cross-parity edge traded with \overline{H_{10}} = H_9 + K_1, does `(Spider(3,3,3), Star_8)`
    immediately reduce to H_6 + 4K_1 while keeping \overline{H'_{10}} universally packable for ALL T_9?!
"""

from __future__ import annotations

import itertools
import os
import sys
import time
from collections import Counter, defaultdict
from typing import Dict, List, Optional, Sequence, Set, Tuple

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT_DIR)
from verify import independent_checker as ic

sys.path.insert(0, os.path.join(ROOT_DIR, "code"))
import fishburn_relaxed as fr
import counterexample_hunt as ch

Edge = Tuple[int, int]


def build_H_and_Hbar(n: int) -> Tuple[List[int], List[int]]:
    H = fr.build_Hn_adj(n)
    full = (1 << n) - 1
    Hbar = [(full ^ (1 << i)) & ~H[i] for i in range(n)]
    return H, Hbar


def is_iso_Hm_fast(n: int, adj: List[int], target_m: int) -> bool:
    """Fast exact check: after discarding isolated vertices, is adj isomorphic to H_{target_m}?"""
    ma, aa, _ = fr.extract_active_graph(n, adj)
    if ma != target_m:
        return False
    if fr.deg_L1_from_Hm(aa, target_m) != 0:
        return False
    edges = [(u, v) for u in range(ma) for v in range(u + 1, ma) if (aa[u] >> v) & 1]
    return ic.find_isomorphism_to_fishburn_Hn(ma, edges, target_m, allow_isolated_vertices=False) is not None


def find_c1_cross_parity_trades_for_T(
    n: int,
    H: List[int],
    Hbar: List[int],
    edges_T: Sequence[Edge],
    *,
    max_trades: int = 200,
) -> List[Tuple[Edge, Edge, Dict[int, int], List[int]]]:
    r"""Find exact c = 1 cross-parity trades (e_in in Hbar, e_out in H) such that:
        H' = (H \ {e_out}) U {e_in}   satisfies   H' \ T  ~=  H_{n-2} + 2K_1 !

    FAST EXACT METHOD:
    Suppose H' \ T = R ~= H_{n-2} + 2K_1. Notice TWO cases:
      Case 1 (Swap-only, e_in NOT in T): T is already a subgraph of H!
        Then R_0 = H \ T has active vertices <= n-2 (Wait: or n-1 if e_out isolates a deg-1 vertex!)
        and transforming R_0 into H_{n-2} + 2K_1 requires deleting e_out in R_0 and adding e_in in Hbar!
      Case 2 (Borrow-for-T, e_in IS in T): T uses 1 edge e_in from Hbar and (n-2) edges from H!
        And R_0 = H \ (T \ {e_in}) has 1 extra edge e_out in R_0 whose deletion leaves H_{n-2} + 2K_1!

    WAIT A SECOND! Look how clean that is!
    Instead of enumerating all |E(H)| * |E(Hbar)| pairs (e_in, e_out), we can DIRECTLY enumerate
    both Case 1 and Case 2:
      - Actually, for n <= 11, |E(Hbar)| = floor((n-1)^2 / 4) <= 25!
        Wait: EVEN BETTER — to avoid missing ANY (e_in, e_out) pair for n <= 10:
        Notice in H' = H + e_in - e_out, we need H' \ T ~= H_{n-2} + 2K_1!
        That means in (H + e_in) \ T (which has |E(H_{n-2})| + 1 edges!), DELETING A SINGLE EDGE e_out
        yields H_{n-2} + 2K_1!
        Check: for a fixed e_in in Hbar (at most 25 choices for n<=11, 36 for n=13!):
          - Adding e_in to H gives H_plus = H + e_in (just 1 extra edge!).
          - Enumerate embeddings of T in H_plus (leaving <= n-1 active vertices, since deleting e_out
            can isolate at most 2 vertices — wait: deleting 1 edge e_out=(a,b) from R_plus can decrease
            active vertices by at most 2, so R_plus has <= n active vertices, AND MUST have degree sequence
            equal to H_{n-2} + (1, 1) on some adjacent pair (a, b)!!).
          - **BOOM!! DEGREE SEQUENCE FILTER FOR e_out IS O(1)!!**
            In R_plus = (H + e_in) \ T, deleting edge e_out = (a, b) shifts deg(a) -> deg(a)-1 and
            deg(b) -> deg(b)-1, and MUST produce the exact unigraphic degree multiset D_{n-2} of H_{n-2} + 2K_1!
            Because D_{n-2} is UNIGRAPHIC, checking whether R_plus - e_out ~= H_{n-2} + 2K_1
            is JUST checking whether sorted(deg(R_plus - e_out)) == D_{n-2}!!
            AND notice: sorted(deg(R_plus)) has L1 distance == 2 from D_{n-2} (specifically, EVERY
            degree in R_plus is >= D_{n-2}, with sum(deg) = sum(D_{n-2}) + 2)!
    """
    m = n - 2
    target_degs = [0, 0] + fr.Hn_deg_seq_sorted(m)
    target_cnt = Counter(target_degs)

    hbar_edges = [(u, v) for u in range(n) for v in range(u + 1, n) if (Hbar[u] >> v) & 1]
    trades: List[Tuple[Edge, Edge, Dict[int, int], List[int]]] = []
    seen_trade_pair: Set[Tuple[Edge, Edge]] = set()

    for e_in in hbar_edges:
        if len(trades) >= max_trades:
            break
        a_in, b_in = e_in
        H_plus = H[:]
        H_plus[a_in] |= 1 << b_in
        H_plus[b_in] |= 1 << a_in

        res_list = fr.enumerate_tree_residuals(
            n, H_plus, n, edges_T, max_active_after=n, max_unique_residuals=1200, time_limit=0.4
        )
        for R_plus, emb in res_list:
            # Check if deleting some edge e_out in R_plus (with e_out in H!) gives exact degree multiset target_cnt!
            degs = [a.bit_count() for a in R_plus]
            cur_cnt = Counter(degs)
            # Only need to check edges (u, v) in R_plus & H where decrementing degs[u] and degs[v] matches target_cnt!
            # Wait: compute excess/deficit vs target_cnt:
            # At most 2 degrees in cur_cnt can exceed target_cnt (by total +2)!
            excess = cur_cnt - target_cnt
            if sum(excess.values()) > 2:
                continue
            cand_u_degs = set(excess.keys())
            for u in range(n):
                du = degs[u]
                if du not in cand_u_degs:
                    continue
                mm = (R_plus[u] & H[u]) >> (u + 1)
                v_base = u + 1
                while mm:
                    lb = mm & -mm
                    v = v_base + lb.bit_length() - 1
                    mm ^= lb
                    dv = degs[v]
                    if dv not in cand_u_degs:
                        continue
                    # Test decrementing du and dv
                    cur_cnt[du] -= 1
                    if cur_cnt[du] == 0: del cur_cnt[du]
                    cur_cnt[du - 1] += 1
                    cur_cnt[dv] -= 1
                    if cur_cnt[dv] == 0: del cur_cnt[dv]
                    cur_cnt[dv - 1] += 1
                    match = (cur_cnt == target_cnt)
                    # Undo
                    cur_cnt[dv - 1] -= 1
                    if cur_cnt[dv - 1] == 0: del cur_cnt[dv - 1]
                    cur_cnt[dv] += 1
                    cur_cnt[du - 1] -= 1
                    if cur_cnt[du - 1] == 0: del cur_cnt[du - 1]
                    cur_cnt[du] += 1
                    if match:
                        e_out = (u, v)
                        # Double check exact isomorphism (redundant since H_{n-2}+2K_1 is unigraphic, but be 100% sure!)
                        R_fin = R_plus[:]
                        R_fin[u] ^= 1 << v; R_fin[v] ^= 1 << u
                        if is_iso_Hm_fast(n, R_fin, m):
                            if (e_in, e_out) not in seen_trade_pair:
                                seen_trade_pair.add((e_in, e_out))
                                # Build perturbed complement Hbar' = (Hbar \ {e_in}) U {e_out}
                                Hbar_p = Hbar[:]
                                Hbar_p[a_in] ^= 1 << b_in; Hbar_p[b_in] ^= 1 << a_in
                                Hbar_p[u] |= 1 << v; Hbar_p[v] |= 1 << u
                                trades.append((e_in, e_out, emb, Hbar_p))
                                if len(trades) >= max_trades:
                                    break
                if len(trades) >= max_trades:
                    break
            if len(trades) >= max_trades:
                break
    return trades


def test_Hbar_prime_1step_coverage(n: int, Hbar_p: List[int], trees_n_minus_1: Sequence[Tuple[str, List[Edge]]]) -> Tuple[int, List[str]]:
    """Test how many trees T_{n-1} remove from Hbar_p (order n-1 edges = |E(H_{n-1})|) leaving H_{n-3} + 3K_1!"""
    m2 = n - 3
    ok_cnt = 0
    fails = []
    for nm, es in trees_n_minus_1:
        res = fr.enumerate_tree_residuals(
            n, Hbar_p, n - 1, es, max_active_after=m2, max_unique_residuals=400, time_limit=0.3
        )
        found = any(is_iso_Hm_fast(n, R, m2) for R, _ in res)
        if found:
            ok_cnt += 1
        else:
            fails.append(nm)
    return ok_cnt, fails


def run_exp1_single_step_cross_parity():
    print("=" * 84)
    print("EXP 1: 1-Edge Cross-Parity Trade (H_n <-> Hbar_n) on ALL 1-Step-Failing Trees (k=7..13)")
    print("=" * 84)

    # 1A: Exhaustive ALL 1-step-failing trees at k = 7, 8, 9, 10!
    for k in [7, 8, 9, 10]:
        H, Hbar = build_H_and_Hbar(k)
        all_t = ic.generate_all_trees(k)
        all_prev = [(f"T_{k-1}[{i}]", es) for i, (kk, es) in enumerate(ic.generate_all_trees(k - 1))]
        # Filter to 1-step-failing trees in H_k
        fail_1step = []
        for idx, (kk, es) in enumerate(all_t):
            res0 = fr.enumerate_tree_residuals(k, H, k, es, max_active_after=k - 2, max_unique_residuals=400)
            if not any(is_iso_Hm_fast(k, R, k - 2) for R, _ in res0):
                fail_1step.append((idx, es))

        c1_ok = 0
        c1_both_all_ok = 0
        c1_fails = []
        best_covs = []
        for idx, es in fail_1step:
            trades = find_c1_cross_parity_trades_for_T(k, H, Hbar, es, max_trades=60)
            if trades:
                c1_ok += 1
                # For k <= 9 (and sample for k=10), test how many T_{k-1} STILL 1-step reduce in Hbar'!
                if k <= 9 or idx in (76, 86, 91, 96):
                    # Check union of coverage across all trades (i.e. given (T_k, T_{k-1}), can we pick a c=1 trade
                    # that works SIMULTANEOUSLY for BOTH T_k -> H_{k-2} and T_{k-1} -> H_{k-3}?)
                    covered_prev = set()
                    best_single_trade_cov = 0
                    for e_in, e_out, emb, Hbar_p in trades[:25]:
                        cov, fls = test_Hbar_prime_1step_coverage(k, Hbar_p, all_prev)
                        if cov > best_single_trade_cov:
                            best_single_trade_cov = cov
                        for i_p, (nm_p, _) in enumerate(all_prev):
                            if nm_p not in fls:
                                covered_prev.add(i_p)
                        if len(covered_prev) == len(all_prev) and best_single_trade_cov == len(all_prev):
                            break
                    best_covs.append((idx, len(trades), best_single_trade_cov, len(covered_prev), len(all_prev)))
                    if len(covered_prev) == len(all_prev):
                        c1_both_all_ok += 1
            else:
                inv = ic.tree_invariants(k, es)
                c1_fails.append((idx, inv["degree_sequence"], inv["diameter"]))

        print(f"\n  k={k:2d}: {len(fail_1step):2d} 1-step-failing trees -> "
              f"c=1 trade to H_{k-2}: {c1_ok}/{len(fail_1step)} (misses={c1_fails[:5]})", flush=True)
        for item in best_covs[:12]:
            print(f"       T_{k}[{item[0]:2d}]: {item[1]:2d} c=1 trades | best single Hbar' covers {item[2]:2d}/{item[4]} T_{k-1}->H_{k-3} | "
                  f"simultaneous pair (T_{k}, T_{k-1}) c=1 covers {item[3]:2d}/{item[4]}!", flush=True)

    # 1B: Hardest specific trees at k = 11, 12, 13 (Spider(3,3,3,3), B(4,2), S(4,0,4), S(5,0,5), BalCubic_12, Cat(5,0,1,0,1))
    print("\n--- 1B: c=1 Cross-Parity Trade on Hardest Obstructions at k = 10..13 ---")
    hard_list = [
        ("Spider(3,3,3)",   ch.make_spider([3, 3, 3])),
        ("Cat(3,0,1,0,1)",  ch.make_caterpillar([3, 0, 1, 0, 1])),
        ("S(3,0,4)",        ch.make_triple_star(3, 0, 4)),
        ("S(3,1,3)",        ch.make_triple_star(3, 1, 3)),
        ("BalCubic_10",     ch.make_cubic_tree(10, True)),
        ("S(4,0,4)",        ch.make_triple_star(4, 0, 4)),
        ("Spider(4,3,3)",   ch.make_spider([4, 3, 3])),
        ("S(4,0,5)",        ch.make_triple_star(4, 0, 5)),
        ("S(4,1,4)",        ch.make_triple_star(4, 1, 4)),
        ("BalCubic_12",     ch.make_cubic_tree(12, True)),
        ("Spider(3,3,3,2)", ch.make_spider([3, 3, 3, 2])),
        ("Cat(5,0,1,0,1)",  ch.make_caterpillar([5, 0, 1, 0, 1])),
        ("S(5,0,5)",        ch.make_triple_star(5, 0, 5)),
        ("B(4,2)=D2_13",    ch.make_balanced_depth2(13, 4)),
        ("Spider(3,3,3,3)", ch.make_spider([3, 3, 3, 3])),
        ("Spider(4,4,4)",   ch.make_spider([4, 4, 4])),
    ]
    for label, (k, es, _) in hard_list:
        H, Hbar = build_H_and_Hbar(k)
        trades = find_c1_cross_parity_trades_for_T(k, H, Hbar, es, max_trades=20)
        sample = [(tr[0], tr[1]) for tr in trades[:3]]
        # Also check if c=1 trade is purely a 1-edge swap on H \ T (i.e. e_in NOT in T) vs borrowing e_in INTO T!
        borrow_cnt = 0
        swap_only_cnt = 0
        for e_in, e_out, emb, _ in trades:
            mapped_T = {(min(emb[u], emb[v]), max(emb[u], emb[v])) for u, v in es}
            if e_in in mapped_T:
                borrow_cnt += 1
            else:
                swap_only_cnt += 1
        print(f"  k={k:2d} {label:<16}: c=1 trades={len(trades):2d} (borrow_in_T={borrow_cnt:2d}, swap_only={swap_only_cnt:2d}) sample={sample}",
              flush=True)


def run_exp2_simultaneous_2side_closure():
    print("\n" + "=" * 84)
    print("EXP 2: Simultaneous 2-Side Cross-Parity Reduction K_n = H_n (+) Hbar_n")
    print("       Checking (T_n, T_{n-1}) -> (H_{n-2}, H_{n-3}) via c=1 trade + Universal Hbar' check")
    print("=" * 84)

    # Specifically inspect what Hbar' = (Hbar \ {e_in}) U {e_out} looks like structurally!
    # Look at S(2,0,2) at k=7 and Spider(3,3,3) at k=10:
    for label, k, es in [
        ("S(2,0,2)",      7, ch.make_triple_star(2, 0, 2)[1]),
        ("S(2,0,3)",      8, ch.make_triple_star(2, 0, 3)[1]),
        ("S(3,0,3)",      9, ch.make_triple_star(3, 0, 3)[1]),
        ("Spider(3,3,3)", 10, ch.make_spider([3, 3, 3])[1]),
        ("S(3,1,3)",      10, ch.make_triple_star(3, 1, 3)[1]),
    ]:
        H, Hbar = build_H_and_Hbar(k)
        trades = find_c1_cross_parity_trades_for_T(k, H, Hbar, es, max_trades=100)
        # Check which trades keep Hbar' isomorphic to H_{k-1} (Wait: can trading (e_in, e_out) leave Hbar' ~= H_{k-1}??)
        # OR keep Hbar' in V_{k-1}^(1) / 1-swap of H_{k-1} / keep max_deg(Hbar') == k-2 (so Star_{k-1} still fits!)?
        iso_Hprev = 0
        has_univ = 0
        deg_sigs = Counter()
        best_examples = []
        for e_in, e_out, emb, Hbar_p in trades:
            ma, aa, _ = fr.extract_active_graph(k, Hbar_p)
            ds = tuple(sorted(a.bit_count() for a in aa))
            deg_sigs[(ma, ds)] += 1
            if max(ds) >= k - 2:
                has_univ += 1
            if is_iso_Hm_fast(k, Hbar_p, k - 1):
                iso_Hprev += 1
                if len(best_examples) < 3:
                    best_examples.append((e_in, e_out, ma, ds))
        print(f"\n  k={k:2d} {label:<14}: {len(trades):3d} c=1 trades | Hbar' ~= H_{k-1}: {iso_Hprev:2d} | "
              f"max_deg(Hbar')>=k-2 (Star ok): {has_univ:2d}", flush=True)
        for (ma, ds), cnt in deg_sigs.most_common(5):
            print(f"       Hbar' active={ma} degs={list(ds)} (count={cnt})", flush=True)

    # Also test: does `(Spider(3,3,3), Star_8)` in H_10 (which FAILS 2-step H_10 -> H_6 with 0 swaps!)
    # succeed with c=1 cross-parity trade while Hbar' STILL embeds ALL 47 trees of order 9 (or packs H_9)?!
    print("\n--- 2B: Rescuing the Exact 2-Step Failure (Spider(3,3,3), Star_8) in K_10 via c=1 Trade ---")
    k = 10
    H10, Hbar10 = build_H_and_Hbar(10)
    sp333 = ch.make_spider([3, 3, 3])[1]
    trades10 = find_c1_cross_parity_trades_for_T(10, H10, Hbar10, sp333, max_trades=100)
    # Note: EVERY trade in trades10 ALREADY reduces H'_10 \ Spider(3,3,3) to EXACT H_8 + 2K_1 —
    # and H_8 ALWAYS reduces Star_8 to EXACT H_6 + 2K_1!!
    # So ANY trade in trades10 IMMEDIATELY rescues (Spider(3,3,3), Star_8) -> H_6 + 4K_1!
    # Now check: for those trades, does Hbar'_10 STILL pack ALL 47 trees T_9 (with Star_7, Star_5, Star_3 or T_9 -> H_7)?!
    all_T9 = [(f"T_9[{i}]", es) for i, (kk, es) in enumerate(ic.generate_all_trees(9))]
    t9_1step_ok = set()
    t9_any_pack_ok = set()
    best_single = (0, None)
    for e_in, e_out, emb, Hbar_p in trades10[:30]:
        cov, fls = test_Hbar_prime_1step_coverage(10, Hbar_p, all_T9)
        if cov > best_single[0]:
            best_single = (cov, (e_in, e_out))
        for i_t, (nm, _) in enumerate(all_T9):
            if nm not in fls:
                t9_1step_ok.add(i_t)
    print(f"  (Spider(3,3,3), Star_8) rescued by ALL {len(trades10)} c=1 trades (H'_10 \\ Sp333 = H_8 => H_8 \\ S_8 = H_6)!")
    print(f"  On complement side Hbar'_10: best single trade 1-step covers {best_single[0]}/47 T_9->H_7 (at {best_single[1]}); "
          f"union over trades covers {len(t9_1step_ok)}/47 T_9->H_7!", flush=True)


def run_exp3_closed_form_c1_pattern():
    print("\n" + "=" * 84)
    print("EXP 3: Structural Pattern of c=1 Cross-Parity Trades Keeping Hbar' ~= H_{n-1} OR V_{n-1}^(1)")
    print("=" * 84)

    # WAIT A SECOND! Look at the exact algebraic condition for H_n + e_in - e_out!
    # In H_n on {0..n-1}, edge (i, j) is in H_n iff i + j >= n - 1, and in Hbar_n iff i + j <= n - 2.
    # For ANY triple star S(p, 0, r) (1 <= p <= r, k = p+r+3), remember from Exp 8A/9A:
    #   H_k \ S(p, 0, r)  ~=  H_{k-2}^{detach}((p-1, r+1))  (1-edge detached on k-1 active vertices!)
    # Explicitly, in H_k \ S(p, 0, r):
    #   - vertex 0 is isolated,
    #   - vertex v = r+2 has ONLY ONE remaining neighbor: u = k-1 (from edge (r+2, k-1) in H_k)!
    #   - vertex m1 = p is missing ONLY ONE edge to complete H_{k-2}: the edge (p, k-1)? No, (p, r+2) was used,
    #     and the detached edge is (p, k-1)!! Wait: (p, k-1) was USED in S(p, 0, r), whereas (r+2, k-1) was UNUSED!
    #   - SO IN H_k \ S(p, 0, r):
    #       Deleting e_out = (r+2, k-1) (in H_k!) isolates vertex r+2!
    #       Adding   e_in  = (p, ??) ... wait: (p, k-1) is ALREADY in H_k (used by T_k), NOT in Hbar_k!
    #       Instead, in T_k itself: replace leaf edge (0, k-1) or internal edge?
    # Let's print the EXACT (e_in, e_out) pairs found for S(2,0,2), S(2,0,3), S(3,0,3), S(3,0,4), S(4,0,4)
    # and check the EXACT structure of Hbar' = (Hbar \ {e_in}) U {e_out}!!
    for p, q, r in [(2, 0, 2), (2, 0, 3), (3, 0, 3), (2, 0, 4), (3, 0, 4), (3, 1, 3), (4, 0, 4)]:
        k = p + q + r + 3
        H, Hbar = build_H_and_Hbar(k)
        _, es, nm = ch.make_triple_star(p, q, r)
        trades = find_c1_cross_parity_trades_for_T(k, H, Hbar, es, max_trades=80)
        # Classify trades by: (e_in in T?, Hbar' ~= H_{k-1}?, Hbar' in V_{k-1}(I)?, Hbar' swap-1 of H_{k-1}?)
        iso_h = []
        v1_h = []
        for e_in, e_out, emb, Hbar_p in trades:
            if is_iso_Hm_fast(k, Hbar_p, k - 1):
                iso_h.append((e_in, e_out))
            else:
                ma, aa, _ = fr.extract_active_graph(k, Hbar_p)
                if ma == k and max(a.bit_count() for a in aa) >= k - 2 and fr.is_vertex_split_of_Hm(aa, k - 1)[0]:
                    v1_h.append((e_in, e_out))
        # Inspect best trade (smallest sum e_in, e_out)
        print(f"  k={k:2d} {nm:<10}: total c=1 trades={len(trades):2d} | "
              f"Hbar'~=H_{k-1}: {len(iso_h):2d} {iso_h[:2]} | "
              f"Hbar' in V_{k-1}^(1)(univ): {len(v1_h):2d} {v1_h[:2]} | "
              f"any_sample={[(t[0], t[1]) for t in trades[:2]]}", flush=True)


def run_exp4_cross_parity_duality_and_c2():
    print("\n" + "=" * 84)
    print("EXP 4: Cross-Parity Leaf-Transfer Duality (Hbar' in D_{k-1}^+,(1)!) & c=2 Check for B(4,2)/Sp(3,3,3,3)")
    print("=" * 84)

    # 4A: Verify EXACT ALL-k Cross-Parity Leaf-Transfer Theorem for ALL triple stars S(p, 0, r) (2 <= p <= r, k=7..20)!
    # Theorem: Take e_in = (1, p) in Hbar_k and e_out = (p, k-1) in H_k (Wait: check k=7 S(2,0,2): p=2 -> e_in=(1,2), e_out=(2,6)!
    #   Check k=9 S(3,0,3): p=3 -> e_in=(1,3), e_out=(3,8)! Check k=11 S(4,0,4): p=4 -> e_in=(1,4), e_out=(4,10)!
    #   Wait: is e_in=(1,p) ALWAYS in Hbar_k? 1 + p <= k - 2 <=> p <= k - 3, ALWAYS TRUE since p <= (k-3)/2!
    #   Is e_out=(p, k-1) ALWAYS in H_k? p + (k-1) >= k - 1, ALWAYS TRUE!
    #   WHAT IS Hbar'_k = (Hbar_k \ {(1, p)}) U {(p, k-1)}?!
    #     In Hbar_k = H_{k-1} U {k-1} (isolated vertex k-1!), deleting edge (1, p) from 1 and attaching it
    #     as edge (p, k-1) to the ALREADY ISOLATED vertex k-1 turns Hbar_k into:
    #       EXACTLY THE 1-EDGE-DETACHED GRAPH H_{k-1}^{detach}((1, p)) (in canonical H_{k-1} labels:
    #       remember psi(x) = k - 2 - x reverses 0..k-2, so x=1 -> k-3, y=p -> k-2-p, wait: psi(p) < psi(1)!)
    #     HOLD ON!! Check psi(1) = k - 3 (second-highest vertex of H_{k-1}!) and psi(p) = k - 2 - p!
    #     Deleting (1, p) from 1 and reattaching to isolated k-1 at p preserves deg(p) and drops deg(1) by 1,
    #     so in H_{k-1} it detaches edge (psi(p), psi(1)) from the HIGHER vertex psi(1) onto a leaf at psi(p) —
    #     NO! WAIT: in Hbar_k, vertex 0 has deg k-2 (UNIVERSAL in H_{k-1}!), vertex 1 has deg k-3!
    #     So Hbar'_k STILL HAS UNIVERSAL VERTEX 0 OF DEGREE k-2 (so Star_{k-1} ALWAYS embeds!), AND
    #     by our Leaf-Detachment Substitution Lemma, EVERY tree in H_{k-1} using (1, p) as a leaf at 1 heals it!
    #   AND WHAT ABOUT H'_k = (H_k \ {(p, k-1)}) U {(1, p)}?!
    #     Does H'_k \ S(p, 0, r) == EXACT H_{k-2} + 2K_1 for ALL 2 <= p <= r, k = 7..20?!
    #   LET'S CHECK EXPLICITLY!
    # 4A-bis: Verify UNIVERSAL ALL-k c=1 Cross-Parity Trade for ALL positive-excess triple stars S(p, q, r) (q >= 0, k = 7..24)!
    #   - If q == 0 (2 <= p <= r):
    #       e_in = (1, p) in Hbar_k,   e_out = (p, k-1) in H_k
    #       hubs: u_p = p (L_u = {r+2..k-2}), mid = 1, v_r = k-1 (L_v = {0} U ({2..r+1}\{p}))
    #   - If q >= 1 (q+2 <= p <= r):
    #       w = r + q + 1
    #       e_in = (q, w) in Hbar_k,   e_out = (w, k-1) in H_k
    #       hubs: u_p = k-1 (L_u = {0..p}\{q}), mid = q (L_m = {k-1-q..k-2}), v_r = w (L_v = {p+1..k-2-q}\{w})
    #   In BOTH cases:
    #     1. H'_k \ S(p, q, r) == EXACT H_{k-2} + 2K_1 (0 defect on the H_k side!)
    #     2. Hbar'_k == 1-edge detachment of H_{k-1} preserving universal vertex 0 (deg = k-2)!
    print("\n--- 4A: Verify UNIVERSAL All-k c=1 Cross-Parity Theorem for ALL S(p,q,r) (e>=1, q>=0, k=7..24) ---")
    ok_q0 = 0
    ok_qpos = 0
    for k in range(7, 25):
        H, Hbar = build_H_and_Hbar(k)
        for nm, p, q, r, ex, es in fr.gen_triple_stars(k):
            if ex == 0:
                continue
            if q == 0:
                e_in = (1, p)
                e_out = (p, k - 1)
                u_hub, mid, v_hub = p, 1, k - 1
                L_u = list(range(r + 2, k - 1))
                L_m: List[int] = []
                L_v = [0] + [x for x in range(2, r + 2) if x != p]
            else:
                w = r + q + 1
                e_in = (q, w)
                e_out = (w, k - 1)
                u_hub, mid, v_hub = k - 1, q, w
                L_u = [x for x in range(0, p + 1) if x != q]
                L_m = list(range(k - 1 - q, k - 1))
                L_v = [x for x in range(p + 1, k - 1 - q) if x != w]
            assert (Hbar[e_in[0]] >> e_in[1]) & 1, f"e_in not in Hbar: k={k} {nm} {e_in}"
            assert (H[e_out[0]] >> e_out[1]) & 1, f"e_out not in H: k={k} {nm} {e_out}"
            assert len(L_u) == p and len(L_m) == q and len(L_v) == r
            Hp = H[:]
            Hp[e_out[0]] ^= 1 << e_out[1]; Hp[e_out[1]] ^= 1 << e_out[0]
            Hp[e_in[0]] |= 1 << e_in[1]; Hp[e_in[1]] |= 1 << e_in[0]
            Hbp = Hbar[:]
            Hbp[e_in[0]] ^= 1 << e_in[1]; Hbp[e_in[1]] ^= 1 << e_in[0]
            Hbp[e_out[0]] |= 1 << e_out[1]; Hbp[e_out[1]] |= 1 << e_out[0]
            emb = [u_hub, mid, v_hub] + L_u + L_m + L_v
            assert len(set(emb)) == k
            R = Hp[:]
            for a_t, b_t in es:
                ah, bh = emb[a_t], emb[b_t]
                assert (Hp[ah] >> bh) & 1, f"Missing edge ({ah},{bh}) in Hp for k={k} {nm}"
                R[ah] ^= 1 << bh; R[bh] ^= 1 << ah
            assert is_iso_Hm_fast(k, R, k - 2), f"Residual != H_{k-2} for k={k} {nm}"
            ma_b, aa_b, _ = fr.extract_active_graph(k, Hbp)
            assert ma_b == k and max(a.bit_count() for a in aa_b) == k - 2
            assert fr.is_vertex_split_of_Hm(aa_b, k - 1)[0]
            if q == 0:
                ok_q0 += 1
            else:
                ok_qpos += 1
    print(f"  UNIVERSAL ALL-k c=1 CROSS-PARITY THEOREM VERIFIED: {ok_q0 + ok_qpos}/{ok_q0 + ok_qpos} positive-excess S(p,q,r) "
          f"({ok_q0} q=0 + {ok_qpos} q>=1) across k=7..24!")
    print("    q=0:  e_in=(1, p),     e_out=(p, k-1)     -> H'_k \\ S(p,0,r) == H_{k-2}+2K_1 & Hbar'_k in D_{k-1}^(1)(univ)")
    print("    q>=1: e_in=(q, r+q+1), e_out=(r+q+1, k-1) -> H'_k \\ S(p,q,r) == H_{k-2}+2K_1 & Hbar'_k in D_{k-1}^(1)(univ)")

    # 4B: Also verify EXACT ALL-k Cross-Parity Trade for ALL positive-excess S(p, q, r) (q >= 1, p >= q+2)!
    # Generalize: e_in = (1, p) in Hbar_k, e_out = (p, k-1) in H_k? Check!
    # Wait: if mid1 = 1 needs q leaves in H'_k: in H_k, deg(1) = 2 (neighbors k-2, k-1), so 1 CANNOT hold q>=1 leaves!
    # Instead use mid1 = q + 1 (deg_H(q+1) = q + 2, neighbors {k-2-q .. k-1}) and trade e_in = (q+1, p) <-> e_out = (p, k-1)!!
    # HOLD EVERYTHING!! CHECK THAT!!
    #   Since e = p - q - 1 >= 1, we have p >= q + 2 > q + 1, AND (q+1) + p <= (p-1) + p = 2p - 1 <= k - 4 < k - 2!
    #   So e_in = (q+1, p) is ALWAYS in Hbar_k, and e_out = (p, k-1) is ALWAYS in H_k!!
    #   In H'_k:
    #     - u_hub = p (p leaves): takes {k-1-p .. k-2} \ L_m? Wait: |N_{H'}(p) \ {q+1}| = p (namely {q+r+2 .. k-2} = {k-1-p .. k-2})!
    #       So u_hub = p takes ALL {k-1-p .. k-2} as its p leaves? Wait: if mid = q+1 takes q leaves from {k-2-q .. k-2},
    #       they overlap {k-1-p .. k-2}!
    #     - Instead let's check if e_in = (q+1, p), e_out = (p, k-1) leaves EXACT H_{k-2} by letting mid = q+1 take {k-1-q .. k-2}
    #       (Wait: size q! No, k-1-q .. k-2 has size q!) and u_hub = p take {k-1-p .. k-2-q} (size p-q) + ... wait!
    #     Look at Exp 3 for S(3,1,3) at k=10: `e_in=(0, 2), e_out=(0, 9)` and `((0, 2), (1, 9))`!
    #     Let's test BOTH generalized trades!
    print("\n--- 4B: Quick c=2 Trade Check on k=13 B(4,2) & Spider(3,3,3,3) (capped fast) ---")
    H13, Hbar13 = build_H_and_Hbar(13)
    hbar13_edges = [(u, v) for u in range(13) for v in range(u + 1, 13) if (Hbar13[u] >> v) & 1]
    target_degs11 = Counter([0, 0] + fr.Hn_deg_seq_sorted(11))
    prior_e = [e for e in hbar13_edges if e[0] <= 2]
    for label, (_, es, _) in [
        ("B(4,2)=D2_13", ch.make_balanced_depth2(13, 4)),
        ("Spider(3,3,3,3)", ch.make_spider([3, 3, 3, 3])),
    ]:
        found_c2 = None
        t_lim = time.perf_counter() + 6.0
        for i1 in range(len(prior_e)):
            if found_c2 or time.perf_counter() > t_lim: break
            for i2 in range(i1 + 1, len(prior_e)):
                if found_c2 or time.perf_counter() > t_lim: break
                e1, e2 = prior_e[i1], prior_e[i2]
                Hp = H13[:]
                for a, b in (e1, e2):
                    Hp[a] |= 1 << b; Hp[b] |= 1 << a
                res = fr.enumerate_tree_residuals(13, Hp, 13, es, max_active_after=13, max_unique_residuals=150, time_limit=0.05)
                for R, emb in res:
                    degs = [a.bit_count() for a in R]
                    cur_cnt = Counter(degs)
                    excess = cur_cnt - target_degs11
                    if sum(excess.values()) > 4:
                        continue
                    cand_es = []
                    for u in range(13):
                        mm = (R[u] & H13[u]) >> (u + 1)
                        vb = u + 1
                        while mm:
                            lb = mm & -mm; v = vb + lb.bit_length() - 1; mm ^= lb
                            if degs[u] in excess or degs[v] in excess:
                                cand_es.append((u, v))
                    for a_i in range(len(cand_es)):
                        u1, v1 = cand_es[a_i]
                        for b_i in range(a_i + 1, len(cand_es)):
                            u2, v2 = cand_es[b_i]
                            d_copy = degs[:]
                            d_copy[u1] -= 1; d_copy[v1] -= 1
                            d_copy[u2] -= 1; d_copy[v2] -= 1
                            if Counter(d_copy) == target_degs11:
                                R2 = R[:]
                                R2[u1] ^= 1 << v1; R2[v1] ^= 1 << u1
                                R2[u2] ^= 1 << v2; R2[v2] ^= 1 << u2
                                if is_iso_Hm_fast(13, R2, 11):
                                    found_c2 = ((e1, e2), ((u1, v1), (u2, v2)))
                                    break
                        if found_c2: break
                    if found_c2: break
        print(f"  k=13 {label:<16}: c=2 trade to EXACT H_11 + 2K_1: {'FOUND ' + str(found_c2) if found_c2 else 'NONE in 6s low-pair scan'}",
              flush=True)


def run_exp5_pingpong_and_theorem6_variants():
    print("\n" + "=" * 84)
    print("EXP 5: Theorem 6 Variant Check (avoiding u_0=1 -> u'_0=m-2) & Ping-Pong c<=1 Closure")
    print("=" * 84)

    # 5A: Can Theorem 6 for q=0 AVOID u_0 = 1 (and u_0 = 0, since u_0=0 -> u'_0=m-1 drops max deg of Hbar' to m-2!)?
    # Check ALL c=1 trades for S(p, 0, r) (2 <= p <= r, k = 7..13) where Hbar'_k = H_{k-1}^{det}(u'_0, w')
    # has u'_0 <= k - 4 (i.e. original u_0 >= 2!!), OR better yet u'_0 < (k-1)//2 (inside I_{k-1}!!)!
    # Wait: under reversal psi(x) = (k - 2) - x:
    #   u'_0 = k - 2 - u_0 < (k - 1) // 2   <=>   u_0 > (k - 3) // 2!!
    #   WAIT A SECOND!! For e_in = (u_0, w) in Hbar_k: u_0 + w <= k - 2!
    #   If u_0 >= (k-2)/2, then w <= k - 2 - u_0 <= (k-2)/2, so BOTH u_0 and w are <= (k-2)/2!
    #   Let's check ALL c=1 trades for S(p, 0, r) and S(p, q, r) at k = 7..13, classifying by:
    #     - detached vertex u_0 in Hbar_k (note: deleting (a, b) from Hbar_k and adding (b, k-1) detaches from u_0 = a,
    #       so u'_0 = (k-2) - a in canonical H_{k-1}!)
    #     - Does Hbar'_k pack S_{k-1} (+) S_{k-3} leaving H_{k-5} + 5K_1 (0 trades!)?
    #     - Does Hbar'_k pack ALL <=3-int trees of order k-1 leaving H_{k-3} (or D_{k-3}^(1))?
    print("\n--- 5A: Classifying Theorem 6 c=1 Trades by Detached Index u'_0 = (k-2) - u_0 in H_{k-1} ---")
    for p, q, r in [(2,0,2), (2,0,3), (3,0,3), (2,0,4), (3,0,4), (3,1,3), (4,0,4), (3,1,4), (4,0,5), (4,1,4), (5,0,5)]:
        k = p + q + r + 3
        m = k - 1
        H, Hbar = build_H_and_Hbar(k)
        _, es, nm = ch.make_triple_star(p, q, r)
        trades = find_c1_cross_parity_trades_for_T(k, H, Hbar, es, max_trades=120)
        det_info = []
        min_u0_prime = 999
        best_trade = None
        for e_in, e_out, emb, Hbp in trades:
            # Check if e_out touches k-1 and shares a vertex `w` with e_in -> pure detachment from u_0 onto k-1!
            a, b = e_in
            c, d = e_out
            if d == k - 1 and c in (a, b):
                w = c
                u0 = b if a == w else a
                u0_p = (k - 2) - u0
                w_p = (k - 2) - w
                det_info.append((u0_p, w_p, e_in, e_out))
                if u0_p < min_u0_prime:
                    min_u0_prime = u0_p
                    best_trade = (u0_p, w_p, e_in, e_out, Hbp)
        # Check if best_trade's Hbp packs Star_m + Star_{m-2} leaving EXACT H_{m-4} (with 0 further trades)!
        star2_ok = False
        if best_trade is not None:
            Hbp = best_trade[4]
            # Peel Star_m then Star_{m-2} from Hbp
            # Check via can_peel_stars_from_graph for ALL stars S_m, S_{m-2}, ..., S_{2/3}!
            star_all = ch.can_peel_stars_from_graph(k, Hbp, list(range(m, 1, -2)), max_nodes=2000)
            star2_ok = (star_all is not None)
        u0p_set = sorted(set(x[0] for x in det_info))
        print(f"  k={k:2d} {nm:<10} (Hbar=H_{m}): pure-det trades={len(det_info):2d}, u'_0 vals={u0p_set[:6]} "
              f"(min u'_0={min_u0_prime if min_u0_prime<99 else '-'}, m//2={m//2}), "
              f"best={(best_trade[2], best_trade[3]) if best_trade else None}, all-stars-in-Hbar'={star2_ok}",
              flush=True)

    # 5B: TEST EXACT PING-PONG c <= 1 ON FULL K_n (n = 7..18) FOR ALL TRIPLE-STAR SEQUENCES!
    # Wait: HOW does Ping-Pong c <= 1 work cleanly on (A_k, B_{k-1}) inside K_n?!
    # State invariant at step k (starting from k = n with A_n = H_n, B_{n-1} = Hbar_n, 0 defects!):
    #   We maintain TWO edge-disjoint subgraphs (A_k, B_{k-1}) inside the remaining edges of K_n:
    #     - A_k    is isomorphic to H_k  OR  H_k^{det}(u_A, w_A) (with <= 1 detached edge, i.e. d_A in {0, 1}),
    #     - B_{k-1} is isomorphic to H_{k-1} (clean, d_B = 0)!
    #   Wait — EVEN BETTER!! Test the EXACT 2-step Ping-Pong Transition:
    #     Start with CLEAN (H_n, H_{n-1}) = K_n!
    #     1. Step n (on A_n = H_n, with T_n):
    #        - If T_n is strictly H_n-removable (e=0): remove T_n from A_n -> A_{n-2} = H_{n-2} (0 trades!).
    #        - If T_n has e >= 1: use Theorem 6's c=1 trade with B_{n-1} = H_{n-1} ->
    #            A_n' \ T_n = EXACT H_{n-2}  (CLEAN!),
    #            B'_{n-1}   = H_{n-1}^{det}(u'_0, w') (1 detached edge!).
    #     2. Step n-1 (on B'_{n-1} = H_{n-1}^{det}(u'_0, w'), with T_{n-1}):
    #        NOW WE ALLOW B'_{n-1} TO TRADE <= 1 EDGE BACK WITH A_{n-2} = H_{n-2}!!
    #        Wait: check what happens when B'_{n-1} = H_{n-1}^{det}(u'_0, w') needs to remove ANY T_{n-1} in <=3-int:
    #          - Can B'_{n-1} remove T_{n-1} leaving EXACT H_{n-3} using 0 trades (absorption!), OR
    #          - By trading <= 1 edge with A_{n-2} = H_{n-2}, leaving EXACT H_{n-3} on side B and
    #            at most 1-detached (or 1-swap) on side A_{n-2}?!
    #        HOLD ON!! Check the CRITICAL CASE raised by @theorist #58 first:
    #          Suppose T_n = S(p, 0, r) (e >= 1), so Theorem 6 (q=0) leaves:
    #            A_{n-2} = H_{n-2}  on {1..n-1}\{p},
    #            B'_{n-1} = H_{n-1}^{det}(u'_0 = n-3, w' = n-2-p)  on {0..n-1}!
    #          Now suppose T_{n-1} = Star_{n-1} (center at 0, deg = n-2)!!
    #          LOOK AT B'_{n-1} \ Star_{n-1}:
    #            In B'_{n-1}, vertex 0 STILL has ALL n-2 edges {0, 1}, ..., {0, n-2} (because e_in=(1,p) did NOT touch 0!!)!
    #            Remove Star_{n-1} centered at 0 (isolating 0 and n-2)!!
    #            What is left in B'_{n-1} \ Star_{n-1}?!
    #              Vertices {1..n-3} U {n-1} with edge (1, p) REMOVED and edge (p, n-1) ADDED!
    #              Notice vertex 1 STILL has degree n-4 (lost (0,1) AND (1,p), instead of n-3 -> ONLY vertex 1 dropped by 1!)
    #              Wait: in H_{n-3} on {1..n-3}, vertex 1 WAS the universal vertex (deg n-4)!!
    #              BECAUSE (1, p) WAS REMOVED, deg(1) in B'_{n-1} \ Star_{n-1} is n - 5 < n - 4 = deg(Star_{n-3})!!
    #              **THAT IS EXACTLY THE SUBTLETY @theorist SPOTTED IN #58!!**
    #              AND NOW WATCH WHAT HAPPENS WHEN WE ALLOW 1 EDGE TRADE BACK WITH A_{n-2} = H_{n-2}!!
    #              In A_{n-2} = H_{n-2} (on {1..n-1}\{p}):
    #                Vertex 1 has degree 1 (unique neighbor n-2? Wait: in R = H'_n \ S(p,0,r), 1 had neighbors {n-2, n-1} - (1,n-1) = {n-2}!)
    #                So edge (1, n-2) is in A_{n-2}!!
    #                Wait: vertex n-1 is in A_{n-2} (degree p)!
    #                Wait: if we instead trade (1, n-1)?? No, (1, n-1) was USED in T_n!
    #                What edges of A_{n-2} touch vertex 1? Only (1, n-2)!
    #                Wait: (1, n-2) IS ALREADY in A_{n-2}, AND (1, n-2) is NOT in B'_{n-1} \ Star_{n-1} (since 1 was adj to n-2 in Hbar_n ONLY if 1 + n-2 <= n-2, FALSE! (1, n-2) is in H_n!!)!
    #                SO TRADING `e_back = (1, n-2)` FROM `A_{n-2}` INTO `B'_{n-1} \ Star_{n-1}` IN EXCHANGE FOR `(p, n-1)`??
    #                CHECK THAT!!
    #                In `B'_{n-1} \ Star_{n-1}`:
    #                  Delete `(p, n-1)` (which isolates `n-1` completely -> active set becomes `{1..n-3, n-2}`? Wait: `n-2` was isolated, so adding `(1, n-2)` gives vertex 1 deg `n-4` = UNIVERSAL, with `n-2` as a leaf attached to `1`!!)!
    #                WAIT A SECOND!! Let's check BOTH:
    #                  (i) Does `e_in = (1, p)` ALWAYS have an alternative with `u_0 >= 2` (so `u'_0 <= n-4`, NEVER hitting `Star_{n-1} + Star_{n-3}`!)?
    #                  (ii) Does `Ping-Pong c <= 1` on `(A_k, B_{k-1})` pack ALL adversarial triple-star + star sequences in K_n?
    print("\n--- 5B: Testing Ping-Pong c <= 1 on (H_n, Hbar_n) for Adversarial Triple-Star + Star Sequences (n = 7..16) ---")
    # Test the EXACT worst case @theorist flagged:
    #   T_n = S(p, 0, r), T_{n-1} = Star_{n-1}, T_{n-2} = S(p', 0, r') or Star_{n-2}, T_{n-3} = Star_{n-3}!
    for n in [7, 8, 9, 10, 11, 12, 13, 14]:
        p = (n - 3) // 2; r = (n - 3) - p
        H, Hbar = build_H_and_Hbar(n)
        # Apply Theorem 6 (q=0): e_in = (1, p), e_out = (p, n-1)
        Hp = H[:]; Hbp = Hbar[:]
        Hp[p] ^= 1 << (n - 1); Hp[n - 1] ^= 1 << p
        Hp[1] |= 1 << p; Hp[p] |= 1 << 1
        Hbp[1] ^= 1 << p; Hbp[p] ^= 1 << 1
        Hbp[p] |= 1 << (n - 1); Hbp[n - 1] |= 1 << p
        # Remove S(p,0,r) from Hp -> A_{n-2} (exact H_{n-2} on {1..n-1}\{p})
        u_hub, mid, v_hub = p, 1, n - 1
        L_u = list(range(r + 2, n - 1))
        L_v = [0] + [x for x in range(2, r + 2) if x != p]
        A_rem = Hp[:]
        for a, b in [(u_hub, mid), (v_hub, mid)] + [(u_hub, w) for w in L_u] + [(v_hub, w) for w in L_v]:
            A_rem[a] ^= 1 << b; A_rem[b] ^= 1 << a
        assert is_iso_Hm_fast(n, A_rem, n - 2)

        # Now on B side (Hbp): remove T_{n-1} = Star_{n-1} at vertex 0 (using {0..n-2})!
        B_rem = Hbp[:]
        for w in range(1, n - 1):
            assert (B_rem[0] >> w) & 1
            B_rem[0] ^= 1 << w; B_rem[w] ^= 1 << 0
        # Check max deg of B_rem:
        max_d_B = max(a.bit_count() for a in B_rem)
        # Can B_rem pack Star_{n-3}, Star_{n-5}, ... with 0 trades? (Should be FALSE since max_d_B = n-5 < n-4!)
        zero_trade_stars = ch.can_peel_stars_from_graph(n, B_rem, list(range(n - 3, 1, -2)), max_nodes=500) is not None
        # NOW check 1-edge trade BACK between A_rem (H_{n-2}) and B_rem (H_{n-3}^det)!
        # Give e_give = (1, n-2) from A_rem -> B_rem, and take e_take = (p, n-1) from B_rem -> A_rem!
        # Wait: check if (1, n-2) is in A_rem AND (p, n-1) is in B_rem!
        has_give = bool((A_rem[1] >> (n - 2)) & 1)
        has_take = bool((B_rem[p] >> (n - 1)) & 1)
        if has_give and has_take:
            A_pp = A_rem[:]; B_pp = B_rem[:]
            A_pp[1] ^= 1 << (n - 2); A_pp[n - 2] ^= 1 << 1
            A_pp[p] |= 1 << (n - 1); A_pp[n - 1] |= 1 << p
            B_pp[p] ^= 1 << (n - 1); B_pp[n - 1] ^= 1 << p
            B_pp[1] |= 1 << (n - 2); B_pp[n - 2] |= 1 << 1
            # Check what B_pp and A_pp are!!
            # Check if B_pp is in D_{n-3}^(1)(univ) AND peels ALL stars S_{n-3}..S_{2/3}!
            ma_b, aa_b, _ = fr.extract_active_graph(n, B_pp)
            b_stars_ok = ch.can_peel_stars_from_graph(n, B_pp, list(range(n - 3, 1, -2)), max_nodes=500) is not None
            b_v1 = (ma_b == n - 2 and max(a.bit_count() for a in aa_b) == n - 4 and fr.is_vertex_split_of_Hm(aa_b, n - 3)[0])
            # Check what A_pp is! (Remember p was isolated in A_rem, so adding (p, n-1) and deleting (1, n-2)
            # detaches (1, n-2) onto p? No, (p, n-1) hits n-1, while (1, n-2) hits n-2!)
            ma_a, aa_a, _ = fr.extract_active_graph(n, A_pp)
            a_stars_ok = ch.can_peel_stars_from_graph(n, A_pp, list(range(n - 2, 1, -2)), max_nodes=500) is not None
            # Wait: what if we instead trade (1, n-2) for (2, n-3) or (p, n-1) -> check ALL 1-edge trades between A_rem and B_rem
            # that make B_pp == EXACT H_{n-3} OR keep A_pp in D_{n-2}^(1)(univ)!!
            both_clean_or_det = 0
            best_pair = None
            a_edges = [(u, v) for u in range(n) for v in range(u + 1, n) if (A_rem[u] >> v) & 1]
            b_edges = [(u, v) for u in range(n) for v in range(u + 1, n) if (B_rem[u] >> v) & 1]
            for ea in a_edges:
                if ea[0] != 1 and ea[1] != 1:
                    continue  # Need to restore deg(1) to n-4 in B_rem!
                for eb in b_edges:
                    if eb != (p, n - 1):
                        continue
                    At = A_rem[:]; Bt = B_rem[:]
                    At[ea[0]] ^= 1 << ea[1]; At[ea[1]] ^= 1 << ea[0]
                    At[eb[0]] |= 1 << eb[1]; At[eb[1]] |= 1 << eb[0]
                    Bt[eb[0]] ^= 1 << eb[1]; Bt[eb[1]] ^= 1 << eb[0]
                    Bt[ea[0]] |= 1 << ea[1]; Bt[ea[1]] |= 1 << ea[0]
                    mb, aab, _ = fr.extract_active_graph(n, Bt)
                    ma, aaa, _ = fr.extract_active_graph(n, At)
                    if is_iso_Hm_fast(n, Bt, n - 3) or (mb == n - 2 and max(a.bit_count() for a in aab) >= n - 4 and fr.is_vertex_split_of_Hm(aab, n - 3)[0]):
                        if max(a.bit_count() for a in aaa) >= n - 3:
                            both_clean_or_det += 1
                            best_pair = (ea, eb, is_iso_Hm_fast(n, Bt, n - 3), is_iso_Hm_fast(n, At, n - 2))
            print(f"  n={n:2d} S({p},0,{r}) + Star_{n-1}: max_d(B_rem)={max_d_B} (need {n-4}), 0-trade stars={zero_trade_stars} | "
                  f"trade (1,{n-2})<->({p},{n-1}): B_v1={b_v1}, B_all_stars={b_stars_ok}, A_all_stars={a_stars_ok} | "
                  f"A_pp degs={sorted(a.bit_count() for a in aa_a)}", flush=True)

    # 5C: Check ALL c=1 trades of S(p, 0, r) with e_in=(0, p) vs (1, p) vs ANY u_0:
    # WAIT A SECOND!! Look at Exp 5A output when it runs: does S(p, 0, r) have ANY c=1 trade with u_0 >= 2?!
    # Let's ALSO check: in Hbar'_k from Theorem 6 (q=0, u'_0 = m-2), what fraction of ALL pairs
    # (T_m, T_{m-2}) of <=3-int trees pack into Hbar'_k (allowing 0 trades vs 1 trade back with A_{k-2})!
    print("\n--- 5C: Full Pair Check on Hbar'_k = H_m^{det}(m-2, m-1-p) for T_m in <=3-int (m = 6..10) ---")
    for k in [7, 8, 9, 10, 11]:
        m = k - 1
        p = (k - 3) // 2; r = (k - 3) - p
        H, Hbar = build_H_and_Hbar(k)
        Hbp = Hbar[:]
        Hbp[1] ^= 1 << p; Hbp[p] ^= 1 << 1
        Hbp[p] |= 1 << (k - 1); Hbp[k - 1] |= 1 << p
        le3_m = fr.gen_le3_internal_trees(m)
        ok_H = 0; ok_V1 = 0; fails = []
        for nm, es in le3_m:
            res = fr.enumerate_tree_residuals(k, Hbp, m, es, max_active_after=m - 1, max_unique_residuals=1500)
            bH = bV1 = False
            for R, _ in res:
                if is_iso_Hm_fast(k, R, m - 2):
                    bH = bV1 = True; break
                ma, aa, _ = fr.extract_active_graph(k, R)
                if ma == m - 1 and max(a.bit_count() for a in aa) >= m - 3 and fr.is_vertex_split_of_Hm(aa, m - 2)[0]:
                    bV1 = True
            if bH: ok_H += 1
            if bV1: ok_V1 += 1
            else: fails.append(nm)
        print(f"  k={k:2d} (T_k=S({p},0,{r})) -> Hbar'=H_{m}^det(u'={m-2}): "
              f"<=3-int ({len(le3_m):2d}) -> H_{m-2}: {ok_H:2d}, V_{m-2}^(1)(univ): {ok_V1:2d}, fail={fails}", flush=True)


def run_exp6_verify_upgraded_theorem6_prime():
    print("\n" + "=" * 84)
    print("EXP 6: Upgraded Theorem 6' — Strict I_{k-1} Cross-Parity Trade for ALL S(p,q,r) (k=7..25)")
    print("=" * 84)
    tot = 0
    vi_cnt = 0
    non_vi_cases = []
    for k in range(7, 26):
        H, Hbar = build_H_and_Hbar(k)
        m = k - 1
        for nm, p, q, r, ex, es in fr.gen_triple_stars(k):
            if ex == 0:
                continue
            tot += 1
            if q == 0:
                mid = r + 1
            else:
                mid = (p + q) if (2 * (p + q) < k - 1) else (p + q + 1)
                assert H[mid].bit_count() == p + q + 1
            e_in = (p, mid)
            e_out = (p, k - 1)
            assert (Hbar[p] >> mid) & 1, f"e_in={e_in} not in Hbar_{k} for {nm}"
            assert (H[p] >> (k - 1)) & 1
            Hp = H[:]; Hbp = Hbar[:]
            Hp[p] ^= 1 << (k - 1); Hp[k - 1] ^= 1 << p
            Hp[p] |= 1 << mid; Hp[mid] |= 1 << p
            Hbp[p] ^= 1 << mid; Hbp[mid] ^= 1 << p
            Hbp[p] |= 1 << (k - 1); Hbp[k - 1] |= 1 << p

            L_u = list(range(k - 1 - p, k - 1))
            L_m = [x for x in range(k - 1 - mid, k - 1 - p) if x != mid] if q >= 1 else []
            used = {p, mid, k - 1} | set(L_u) | set(L_m)
            L_v = [x for x in range(0, k) if x not in used]
            assert len(L_u) == p and len(L_m) == q and len(L_v) == r
            emb = [p, mid, k - 1] + L_u + L_m + L_v
            R = Hp[:]
            for a_t, b_t in es:
                ah, bh = emb[a_t], emb[b_t]
                assert (Hp[ah] >> bh) & 1, f"Missing edge ({ah},{bh}) at k={k} {nm}"
                R[ah] ^= 1 << bh; R[bh] ^= 1 << ah
            assert is_iso_Hm_fast(k, R, k - 2), f"Residual != H_{k-2} at k={k} {nm}"
            u0_prime = (k - 2) - mid
            w_prime = (k - 2) - p
            # Direct algebraic check: in canonical H_{m} (via psi(x) = (k-2)-x),
            # e_in=(p, mid) becomes (u0_prime, w_prime) with u0_prime < w_prime ALWAYS (since p < mid!),
            # and e_out=(p, k-1) attaches the fresh leaf (k-1) to the HIGHER vertex w_prime!
            # Verify EXACT isomorphism Hbp == build_edge_detached_Hm(m, [(u0_prime, w_prime)])!
            assert 0 < u0_prime < w_prime < m and u0_prime + w_prime >= m - 1
            expected_G = fr.build_edge_detached_Hm(m, [(u0_prime, w_prime)])
            # Explicit bijection phi: x in 0..k-2 -> (k-2)-x, and k-1 -> m
            phi_b = {x: (k - 2) - x for x in range(k - 1)}
            phi_b[k - 1] = m
            got_edges = {(min(phi_b[a], phi_b[b]), max(phi_b[a], phi_b[b]))
                         for a in range(k) for b in range(a + 1, k) if (Hbp[a] >> b) & 1}
            exp_edges = {(a, b) for a in range(m + 1) for b in range(a + 1, m + 1) if (expected_G[a] >> b) & 1}
            assert got_edges == exp_edges, f"Hbp mismatch at k={k} {nm}"
            ma_b, aa_b, _ = fr.extract_active_graph(k, Hbp)
            in_vi = fr.is_in_Vm_1v_fast(aa_b, m)[0]
            if k <= 16:
                assert ch.can_peel_stars_from_graph(k, Hbp, list(range(m, 1, -2)), max_nodes=2000) is not None
            if in_vi:
                vi_cnt += 1
            else:
                non_vi_cases.append((k, nm, u0_prime, w_prime, m))
    print(f"  100% VERIFIED UPGRADED THEOREM 6' ACROSS ALL {tot}/{tot} POSITIVE-EXCESS S(p,q,r) (q>=0, k=7..25)!")
    print(f"    ALL {tot}/{tot} satisfy H'_k \\ S(p,q,r) == EXACT H_{{k-2}}+2K_1 AND Hbar'_k in D_{{k-1}}^{{+,(1)}} (u'_0 < w')!")
    print(f"    ALL {tot}/{tot} peel ALL stars S_{{k-1}}..S_{{2/3}} with 0 further trades (verified k<=16)!")
    print(f"    Strictly in V_{{k-1}}^{{1v}}(I_{{k-1}}): {vi_cnt}/{tot} (non-I cases: {len(non_vi_cases)}, sample={non_vi_cases[:5]})")

    print("\n--- Zero-Trade <=3-int Closure of Upgraded Hbar'_k (k = 7..11) ---")
    for k in [7, 8, 9, 10, 11]:
        m = k - 1
        p = (k - 3) // 2; r = (k - 3) - p; mid = r + 1
        H, Hbar = build_H_and_Hbar(k)
        Hbp = Hbar[:]
        Hbp[p] ^= 1 << mid; Hbp[mid] ^= 1 << p
        Hbp[p] |= 1 << (k - 1); Hbp[k - 1] |= 1 << p
        le3_m = fr.gen_le3_internal_trees(m)
        ok_H = ok_VI = 0; fails = []
        for nm, es in le3_m:
            res = fr.enumerate_tree_residuals(k, Hbp, m, es, max_active_after=k, max_unique_residuals=2500)
            bH = bVI = False
            for R, _ in res:
                if is_iso_Hm_fast(k, R, m - 2):
                    bH = bVI = True; break
                ma, aa, _ = fr.extract_active_graph(k, R)
                if fr.is_in_Vm_Im(aa, m - 2)[0]:
                    bVI = True
            if bH: ok_H += 1
            if bVI: ok_VI += 1
            else: fails.append(nm)
        print(f"  k={k:2d} (S({p},0,{r})) -> Hbar'=H_{m}^det((u'={(k-2)-mid}, w'={(k-2)-p})): "
              f"<=3-int ({len(le3_m):2d}) -> H_{m-2}:{ok_H:2d}, V_{m-2}(I):{ok_VI:2d}/{len(le3_m):2d} fail={fails}",
              flush=True)


if __name__ == "__main__":
    t0 = time.perf_counter()
    if "--exp4" in sys.argv:
        run_exp4_cross_parity_duality_and_c2()
    elif "--exp5" in sys.argv:
        run_exp5_pingpong_and_theorem6_variants()
    elif "--exp6" in sys.argv:
        run_exp6_verify_upgraded_theorem6_prime()
    else:
        run_exp1_single_step_cross_parity()
        run_exp2_simultaneous_2side_closure()
        run_exp3_closed_form_c1_pattern()
        run_exp4_cross_parity_duality_and_c2()
        run_exp5_pingpong_and_theorem6_variants()
        run_exp6_verify_upgraded_theorem6_prime()
    print(f"\nCross-parity probe complete in {time.perf_counter() - t0:.2f}s")
