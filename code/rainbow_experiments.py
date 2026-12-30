"""Systematic Experimental Suite for Rainbow Leaf-Arc & Multi-Degree Vertex-Swap (Erdős #743).

Runs three structured phases (all packings verified via `verify/independent_checker.py`):
  - Phase A: Triple stars S(p,q,r) — stacked balanced n=3..40, random, and adversarial mixes.
  - Phase B: Diameter <= 4 (depth-2) trees — balanced m-way (d(r)=2, 3, 4, floor(sqrt(n))),
             random, and adversarial mixes for n=4..30.
  - Phase C: Exhaustive ALL trees / caterpillars / spiders / diam<=4 / triple stars for n <= 8,
             plus adversarial & random sequences up to n=20 (paths, alt stars/paths, spiders,
             caterpillars, binary/ternary trees, high-excess mixes), comparing Rainbow vs
             Multi-Degree Vertex-Swap and classifying exact failure causes.

Usage:
  python code/rainbow_experiments.py --phase ab
  python code/rainbow_experiments.py --phase c
  python code/rainbow_experiments.py --phase all
"""

from __future__ import annotations

import argparse
from collections import Counter
import math
import os
import random
import sys
import time
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Tuple

_CODE_DIR = os.path.dirname(os.path.abspath(__file__))
_REPO_ROOT = os.path.dirname(_CODE_DIR)
for _p in (_CODE_DIR, _REPO_ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from verify import independent_checker as ic
import rainbow_engine as re_eng


# ---------------------------------------------------------------------------
# Helpers for Reporting & Independent Checking
# ---------------------------------------------------------------------------


def _fmt_seq_brief(trees: Mapping[int, List[re_eng.Edge]]) -> str:
    ks = sorted(trees.keys())
    return ", ".join(re_eng.tree_summary_label(k, trees[k]) for k in ks)


def _check_with_multidegree(
    trees: Mapping[int, List[re_eng.Edge]],
    *,
    node_limit_per_root: int = 100_000,
    max_restarts: int = 8,
) -> re_eng.SequencePackResult:
    return re_eng.pack_sequence_forward(
        trees,
        mode="multidegree",
        verify_final=True,
        collect_diagnostics=True,
        node_limit_per_root=node_limit_per_root,
        max_restarts=max_restarts,
    )


def _test_incremental_family(
    name: str,
    tree_fn: Callable[[int], List[re_eng.Edge]],
    n_max: int,
    *,
    verify_every_n: bool = True,
    heuristic: str = "balanced",
    max_restarts: int = 6,
    print_table_ns: Optional[Sequence[int]] = None,
) -> Dict[str, Any]:
    """Run Rainbow Leaf-Arc incrementally from n=2 to n_max for a deterministic family T_k = tree_fn(k)."""
    t0 = time.perf_counter()
    state = re_eng.PackingState.initial_k2()
    trees: Dict[int, List[re_eng.Edge]] = {2: [(0, 1)]}
    telemetry: List[Dict[str, Any]] = []
    first_rainbow_fail: Optional[int] = None
    first_rainbow_fail_diag: Optional[Dict[str, Any]] = None
    verified_count = 0

    for k in range(3, n_max + 1):
        tk = tree_fn(k)
        trees[k] = tk
        prev_diag = state.diagnostics()
        res = re_eng.solve_rainbow_step(
            state, tk, node_limit_per_root=150_000, heuristic=heuristic
        )
        if not res.ok or res.step is None:
            # Retry full sequence from scratch with restarts before calling it a Rainbow failure
            retry = re_eng.pack_sequence_forward(
                trees,
                mode="rainbow",
                verify_final=True,
                node_limit_per_root=150_000,
                max_restarts=max_restarts,
            )
            if retry.ok and retry.state is not None:
                state = retry.state
                verified_count += 1
                step = retry.steps[-1]
                post_diag = state.diagnostics()
                telemetry.append({
                    "n": k,
                    "root_deg": len([e for e in tk if step.root in e]),
                    "forest_edges": (k - 1) - len([e for e in tk if step.root in e]),
                    "prev_out_top3": prev_diag["out_degs_sorted"][:3],
                    "prev_out_min": prev_diag["out_min"],
                    "prev_out_zeros": prev_diag["out_zeros"],
                    "prev_in_min": prev_diag["in_min"],
                    "prev_in_max": prev_diag["in_max"],
                    "post_out_top3": post_diag["out_degs_sorted"][:3],
                    "post_out_min": post_diag["out_min"],
                    "restarted": True,
                })
                continue
            first_rainbow_fail = k
            first_rainbow_fail_diag = re_eng.diagnose_rainbow_failure(state, tk)
            break

        state = state.apply_step(tk, res.step, inplace=True)
        if verify_every_n:
            vres = state.verify()
            assert vres.ok, f"[{name}] VERIFIER REJECTED n={k}: {vres.errors}"
            state.verify_digraph_invariants()
            verified_count += 1
        post_diag = state.diagnostics()
        r_deg = sum(1 for u, v in tk if u == res.step.root or v == res.step.root)
        telemetry.append({
            "n": k,
            "root_deg": r_deg,
            "forest_edges": (k - 1) - r_deg,
            "prev_out_top3": prev_diag["out_degs_sorted"][:3],
            "prev_out_min": prev_diag["out_min"],
            "prev_out_zeros": prev_diag["out_zeros"],
            "prev_in_min": prev_diag["in_min"],
            "prev_in_max": prev_diag["in_max"],
            "post_out_top3": post_diag["out_degs_sorted"][:3],
            "post_out_min": post_diag["out_min"],
            "restarted": False,
        })

    if not verify_every_n and first_rainbow_fail is None:
        vres = state.verify()
        assert vres.ok, f"[{name}] VERIFIER REJECTED final n={n_max}: {vres.errors}"
        state.verify_digraph_invariants()
        verified_count += 1

    # If Rainbow failed, test Multi-Degree Vertex-Swap at first_rainbow_fail and up to n_max
    multideg_info: Optional[Dict[str, Any]] = None
    if first_rainbow_fail is not None:
        md_res_at_fail = _check_with_multidegree(trees, max_restarts=max_restarts)
        # Also see how far multidegree reaches up to min(n_max, 25)
        md_max_ok = first_rainbow_fail - 1
        md_fail_at: Optional[int] = None
        if md_res_at_fail.ok:
            md_max_ok = first_rainbow_fail
            md_state = md_res_at_fail.state
            assert md_state is not None
            md_trees = dict(trees)
            for k in range(first_rainbow_fail + 1, min(n_max, 25) + 1):
                md_trees[k] = tree_fn(k)
                r2 = re_eng.solve_multidegree_step(md_state, md_trees[k], node_limit_per_root=150_000)
                if r2.ok and r2.step is not None:
                    md_state = md_state.apply_step(md_trees[k], r2.step, inplace=True)
                    vres = md_state.verify()
                    assert vres.ok
                    md_max_ok = k
                else:
                    r_full = _check_with_multidegree(md_trees, max_restarts=max_restarts)
                    if r_full.ok and r_full.state is not None:
                        md_state = r_full.state
                        md_max_ok = k
                    else:
                        md_fail_at = k
                        break
        else:
            md_fail_at = md_res_at_fail.failed_at
        multideg_info = {
            "passed_at_rainbow_fail": md_res_at_fail.ok,
            "md_max_ok": md_max_ok,
            "md_fail_at": md_fail_at,
        }

    elapsed = time.perf_counter() - t0
    status = (
        f"PASS n=3..{n_max} (verified={verified_count}, {elapsed:.2f}s)"
        if first_rainbow_fail is None
        else f"RAINBOW FAIL at n={first_rainbow_fail} (cause={first_rainbow_fail_diag['primary_cause'] if first_rainbow_fail_diag else '?'}) | MultiDeg={multideg_info} ({elapsed:.2f}s)"
    )
    print(f"  [{name}] {status}")

    if print_table_ns and telemetry:
        sel = [t for t in telemetry if t["n"] in print_table_ns]
        if sel:
            print("    n | d(r) | |E(F)| | prev l(v) top3     | prev l_min(zeros) | prev in[min,max]")
            for t in sel:
                print(
                    f"   {t['n']:2d} |  {t['root_deg']:2d}  |   {t['forest_edges']:2d}   | "
                    f"{str(t['prev_out_top3']):18s} | {t['prev_out_min']:2d} ({t['prev_out_zeros']:2d} zeros)     | "
                    f"[{t['prev_in_min']:2d}, {t['prev_in_max']:2d}]"
                )
    if first_rainbow_fail is not None and first_rainbow_fail_diag is not None:
        ld = first_rainbow_fail_diag["L_diag"]
        bd = first_rainbow_fail_diag["best_root_detail"]
        print(
            f"    -> Fail diag n={first_rainbow_fail}: best_root={bd['root']}(d={bd['root_deg']},|F|={bd['forest_edges']},req={bd['req_out_degs'][:6]}) "
            f"| L_{first_rainbow_fail-1} out={ld['out_degs_sorted']} in={ld['in_degs_sorted']} total_arcs={ld['total_leaf_arcs']}"
        )

    return {
        "name": name,
        "n_max": n_max,
        "rainbow_pass_all": first_rainbow_fail is None,
        "first_rainbow_fail": first_rainbow_fail,
        "fail_diag": first_rainbow_fail_diag,
        "multideg_info": multideg_info,
        "telemetry": telemetry,
        "elapsed": elapsed,
    }


# ---------------------------------------------------------------------------
# Phase A: Triple Stars S(p, q, r)
# ---------------------------------------------------------------------------


def run_phase_a() -> Dict[str, Any]:
    print("\n" + "=" * 78)
    print("PHASE A: TRIPLE STARS S(p, q, r) (n = 3..40)")
    print("=" * 78)
    results: Dict[str, Any] = {}

    # (a1) Stacked balanced triple stars n=3..40
    print("\n--- (a1) Stacked Balanced Triple Stars T_k = S(ceil((k-3)/2), 0, floor((k-3)/2)) ---")
    for heur in ("balanced", "min_fit", "max_out"):
        key = f"stacked_bal_ts_{heur}"
        results[key] = _test_incremental_family(
            f"stacked_balanced_triple_stars [{heur}]",
            re_eng.make_balanced_triple_star,
            n_max=40,
            verify_every_n=True,
            heuristic=heur,
            print_table_ns=[5, 7, 10, 15, 20, 25, 30, 35, 40] if heur == "balanced" else None,
        )

    # Check slack trajectory for stacked balanced triple stars
    bal_tel = results["stacked_bal_ts_balanced"]["telemetry"]
    if bal_tel:
        slacks = [(t["n"], t["prev_out_top3"][0] - ((t["n"] - 3) // 2)) for t in bal_tel if t["n"] >= 5]
        min_slack = min(slacks, key=lambda x: x[1])
        print(f"    -> Slack max(l(v)) - floor((n-3)/2) over n=5..40: min={min_slack[1]} at n={min_slack[0]}, at n=40: {slacks[-1][1]}")
        min_out_overall = min((t["prev_out_min"], t["n"]) for t in bal_tel if t["n"] >= 4)
        print(f"    -> Minimum vertex out-degree min_v l(v) over n=4..40: {min_out_overall[0]} (at n={min_out_overall[1]})")

    # (a2) Adversarial deterministic triple star mixes (n=3..30)
    print("\n--- (a2) Adversarial Triple Star Mixes (n = 3..30) ---")
    adv_families: List[Tuple[str, Callable[[int], List[re_eng.Edge]], int]] = [
        ("alt_bal_ts_and_star (odd=TS, even=S)", lambda k: re_eng.make_balanced_triple_star(k) if k % 2 == 1 else re_eng.make_star(k), 30),
        ("alt_bal_ts_and_star (even=TS, odd=S)", lambda k: re_eng.make_balanced_triple_star(k) if k % 2 == 0 else re_eng.make_star(k), 30),
        ("alt_bal_ts_and_path (odd=TS, even=P)", lambda k: re_eng.make_balanced_triple_star(k) if k % 2 == 1 else re_eng.make_path(k), 30),
        ("alt_bal_ts_and_path (even=TS, odd=P)", lambda k: re_eng.make_balanced_triple_star(k) if k % 2 == 0 else re_eng.make_path(k), 30),
        ("2paths_1bal_ts_cycle (k%3==0 -> TS else P)", lambda k: re_eng.make_balanced_triple_star(k) if k % 3 == 0 else re_eng.make_path(k), 25),
        ("3paths_1bal_ts_cycle (k%4==0 -> TS else P)", lambda k: re_eng.make_balanced_triple_star(k) if k % 4 == 0 else re_eng.make_path(k), 25),
        ("unbalanced_ts S(k-4,0,1) -> bal_ts", lambda k: re_eng.make_triple_star(k - 4, 0, 1) if k >= 5 and k % 2 == 0 else re_eng.make_balanced_triple_star(k), 30),
        ("symmetric_with_mid S(a,a,a)", lambda k: re_eng.make_triple_star((k - 3) // 3, (k - 3) - 2 * ((k - 3) // 3), (k - 3) // 3) if k >= 4 else re_eng.make_star(k), 30),
    ]
    for name, fn, nmax in adv_families:
        results[name] = _test_incremental_family(name, fn, n_max=nmax, verify_every_n=True)

    # Also test: prefix of ALL PATHS P_2..P_{n-1} + balanced triple star T_n (for n=5..10)
    print("\n--- (a2b) All-Paths Prefix P_2..P_{n-1} + Balanced Triple Star T_n (n = 5..10) ---")
    for n in range(5, 11):
        seq = {k: (re_eng.make_path(k) if k < n else re_eng.make_balanced_triple_star(k)) for k in range(2, n + 1)}
        r_rb = re_eng.pack_sequence_forward(seq, mode="rainbow", verify_final=True, max_restarts=10)
        if r_rb.ok:
            print(f"  n={n}: Rainbow PASS (restarts={r_rb.restarts_used})")
        else:
            r_md = _check_with_multidegree(seq, max_restarts=10)
            exact_ok = None
            if n <= 8:
                exact_ok, _, _ = re_eng.exact_multistep_rainbow_search(seq)
            cause = r_rb.failure_diagnosis["primary_cause"] if r_rb.failure_diagnosis else "?"
            print(
                f"  n={n}: Rainbow FAIL@{r_rb.failed_at} ({cause}) | exact_rb={exact_ok} | MultiDeg={'PASS' if r_md.ok else f'FAIL@{r_md.failed_at}'}"
            )

    # (a3) Random triple stars S(p, q, r)
    print("\n--- (a3) Random Triple Star Sequences S(p, q, r) ---")
    rng = random.Random(74301)
    for n, trials in [(15, 50), (25, 25), (35, 10)]:
        rb_pass = 0
        md_rescued = 0
        fails = []
        t0 = time.perf_counter()
        for tr in range(trials):
            zero_mid = 0.8 if tr % 2 == 0 else 0.2
            seq = {k: re_eng.make_random_triple_star(k, rng, zero_mid_prob=zero_mid) for k in range(2, n + 1)}
            r = re_eng.pack_sequence_forward(seq, mode="rainbow", verify_final=True, max_restarts=6)
            if r.ok:
                rb_pass += 1
            else:
                rm = _check_with_multidegree(seq, max_restarts=6)
                if rm.ok:
                    md_rescued += 1
                fails.append((tr, r.failed_at, r.failure_diagnosis["primary_cause"] if r.failure_diagnosis else "?", rm.ok))
        dt = time.perf_counter() - t0
        print(f"  Random S(p,q,r) n={n:2d} ({trials} trials): Rainbow {rb_pass}/{trials} PASS, MultiDeg rescued {md_rescued}/{len(fails)} ({dt:.2f}s)")
        results[f"rand_ts_n{n}"] = {"trials": trials, "rb_pass": rb_pass, "md_rescued": md_rescued, "fails": fails}

    return results


# ---------------------------------------------------------------------------
# Phase B: Diameter <= 4 (Depth-2) Trees
# ---------------------------------------------------------------------------


def run_phase_b() -> Dict[str, Any]:
    print("\n" + "=" * 78)
    print("PHASE B: DIAMETER <= 4 (DEPTH-2) TREES (n = 4..30)")
    print("=" * 78)
    results: Dict[str, Any] = {}

    # (b1) Balanced m-way depth-2 trees with 0 direct root leaves (hardest: tiny root degree!)
    print("\n--- (b1) Stacked Balanced m-way Depth-2 Trees (0 direct root leaves, n = 4..30) ---")
    d2_families: List[Tuple[str, Callable[[int], List[re_eng.Edge]], int]] = [
        ("depth2_3way_zero_root_leaves", lambda k: re_eng.make_balanced_depth2(k, 3, 0), 30),
        ("depth2_4way_zero_root_leaves", lambda k: re_eng.make_balanced_depth2(k, 4, 0), 30),
        ("depth2_5way_zero_root_leaves", lambda k: re_eng.make_balanced_depth2(k, 5, 0), 30),
        ("depth2_sqrt_way_zero_root_leaves", lambda k: re_eng.make_balanced_depth2(k, max(2, math.isqrt(k)), 0), 30),
        ("depth2_2spider_zero_root_leaves (d=(k-1)//2)", lambda k: re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0), 30),
        ("depth2_third_way (d=max(2,k//3))", lambda k: re_eng.make_balanced_depth2(k, max(2, k // 3), 0), 30),
    ]
    for name, fn, nmax in d2_families:
        results[name] = _test_incremental_family(
            name,
            fn,
            n_max=nmax,
            verify_every_n=True,
            print_table_ns=[6, 10, 15, 20, 25, 30] if ("3way" in name or "sqrt" in name) else None,
        )

    # (b2) Adversarial diameter <= 4 mixes with stars, paths, 2-spiders
    print("\n--- (b2) Adversarial Depth-2 Mixes (Stars, Paths, 2-Spiders, n = 4..25) ---")
    d2_adv: List[Tuple[str, Callable[[int], List[re_eng.Edge]], int]] = [
        ("alt_3way_d2_and_star (odd=3way, even=S)", lambda k: re_eng.make_balanced_depth2(k, 3, 0) if k % 2 == 1 else re_eng.make_star(k), 25),
        ("alt_sqrt_d2_and_star (odd=sqrt, even=S)", lambda k: re_eng.make_balanced_depth2(k, max(2, math.isqrt(k)), 0) if k % 2 == 1 else re_eng.make_star(k), 25),
        ("alt_3way_d2_and_path (odd=3way, even=P)", lambda k: re_eng.make_balanced_depth2(k, 3, 0) if k % 2 == 1 else re_eng.make_path(k), 25),
        ("alt_sqrt_d2_and_path (odd=sqrt, even=P)", lambda k: re_eng.make_balanced_depth2(k, max(2, math.isqrt(k)), 0) if k % 2 == 1 else re_eng.make_path(k), 25),
        ("alt_2spider_and_3way_d2", lambda k: re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0) if k % 2 == 0 else re_eng.make_balanced_depth2(k, 3, 0), 25),
        ("alt_2spider_and_sqrt_d2", lambda k: re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0) if k % 2 == 0 else re_eng.make_balanced_depth2(k, max(2, math.isqrt(k)), 0), 25),
        ("cycle_2way_3way_sqrt_d2", lambda k: [re_eng.make_balanced_triple_star(k), re_eng.make_balanced_depth2(k, 3, 0), re_eng.make_balanced_depth2(k, max(2, math.isqrt(k)), 0)][k % 3], 25),
    ]
    for name, fn, nmax in d2_adv:
        results[name] = _test_incremental_family(name, fn, n_max=nmax, verify_every_n=True)

    # All-paths prefix + balanced 3-way / sqrt-way depth-2 final tree (n = 5..10)
    print("\n--- (b2b) All-Paths Prefix P_2..P_{n-1} + Balanced 3-way / sqrt-way Depth-2 T_n (n = 5..10) ---")
    for label, last_fn in [
        ("3way_d2", lambda k: re_eng.make_balanced_depth2(k, 3, 0)),
        ("sqrt_d2", lambda k: re_eng.make_balanced_depth2(k, max(2, math.isqrt(k)), 0)),
    ]:
        for n in range(6, 11):
            seq = {k: (re_eng.make_path(k) if k < n else last_fn(k)) for k in range(2, n + 1)}
            r_rb = re_eng.pack_sequence_forward(seq, mode="rainbow", verify_final=True, max_restarts=10)
            if r_rb.ok:
                print(f"  [{label}] n={n}: Rainbow PASS (restarts={r_rb.restarts_used})")
            else:
                r_md = _check_with_multidegree(seq, max_restarts=10)
                exact_ok = None
                if n <= 8:
                    exact_ok, _, _ = re_eng.exact_multistep_rainbow_search(seq)
                cause = r_rb.failure_diagnosis["primary_cause"] if r_rb.failure_diagnosis else "?"
                print(
                    f"  [{label}] n={n}: Rainbow FAIL@{r_rb.failed_at} ({cause}) | exact_rb={exact_ok} | MultiDeg={'PASS' if r_md.ok else f'FAIL@{r_md.failed_at}'}"
                )

    # (b3) Random depth-2 trees (focusing on tiny root degree d(r) in [2, sqrt(k)] + general depth-2)
    print("\n--- (b3) Random Diameter <= 4 (Depth-2) Tree Sequences ---")
    rng = random.Random(74302)
    for n, trials, tag, max_d_fn in [
        (15, 50, "tiny_root_d<=sqrt(k)", lambda k: max(2, math.isqrt(k))),
        (15, 50, "general_depth2", lambda k: k - 1),
        (25, 25, "tiny_root_d<=sqrt(k)", lambda k: max(2, math.isqrt(k))),
        (25, 25, "general_depth2", lambda k: k - 1),
        (30, 10, "tiny_root_d<=sqrt(k)", lambda k: max(2, math.isqrt(k))),
    ]:
        rb_pass = 0
        md_rescued = 0
        fails = []
        t0 = time.perf_counter()
        for tr in range(trials):
            seq = {
                k: re_eng.make_random_depth2(
                    k, rng, min_root_deg=2, max_root_deg=max_d_fn(k), zero_root_leaves_prob=0.7
                )
                for k in range(2, n + 1)
            }
            r = re_eng.pack_sequence_forward(seq, mode="rainbow", verify_final=True, max_restarts=6)
            if r.ok:
                rb_pass += 1
            else:
                rm = _check_with_multidegree(seq, max_restarts=6)
                if rm.ok:
                    md_rescued += 1
                fails.append((tr, r.failed_at, r.failure_diagnosis["primary_cause"] if r.failure_diagnosis else "?", rm.ok))
        dt = time.perf_counter() - t0
        print(f"  Random depth2 [{tag:20s}] n={n:2d} ({trials} trials): Rainbow {rb_pass}/{trials} PASS, MultiDeg rescued {md_rescued}/{len(fails)} ({dt:.2f}s)")
        results[f"rand_d2_{tag}_n{n}"] = {"trials": trials, "rb_pass": rb_pass, "md_rescued": md_rescued, "fails": fails}

    return results


# ---------------------------------------------------------------------------
# Phase C: Exhaustive n <= 8 (All Trees / Classes) & Adversarial n <= 20
# ---------------------------------------------------------------------------


def _classify_tree(k: int, edges: List[re_eng.Edge]) -> Dict[str, bool]:
    inv = ic.tree_invariants(k, edges)
    return {
        "triple_star": inv["num_non_leaves"] <= 3,
        "diam4": inv["diameter"] <= 4,
        "caterpillar": inv["is_caterpillar"],
        "spider": inv["is_spider"],
        "all": True,
    }


def run_phase_c1() -> Dict[str, Any]:
    results: Dict[str, Any] = {}
    # (c1) Exhaustive over ALL tree sequences for n = 4..7 (396 at n=7) AND n = 8 (9,108 at n=8!)
    print("\n--- (c1) Exhaustive Tree Sequence Census (n = 4, 5, 6, 7, 8) ---")
    t0 = time.perf_counter()
    all_trees: Dict[int, List[Tuple[int, List[re_eng.Edge], Dict[str, bool]]]] = {}
    for k in range(2, 9):
        tlist = ic.generate_all_trees(k)
        all_trees[k] = [(idx, es, _classify_tree(k, es)) for idx, (_, es) in enumerate(tlist)]

    # Build prefix tree incrementally: at level k, store (seq_indices, PackingState, class_flags)
    # Using ONE verified Rainbow state per prefix, and only falling back to exact multistep /
    # multidegree when a step fails!
    prefixes: List[Tuple[Tuple[int, ...], re_eng.PackingState, Dict[str, bool]]] = [
        ((0,), re_eng.PackingState.initial_k2(), {"triple_star": True, "diam4": True, "caterpillar": True, "spider": True, "all": True})
    ]

    classes = ["triple_star", "diam4", "caterpillar", "spider", "all"]
    exhaustive_stats: Dict[int, Dict[str, Any]] = {}

    for k in range(3, 9):
        tk0 = time.perf_counter()
        next_prefixes: List[Tuple[Tuple[int, ...], re_eng.PackingState, Dict[str, bool]]] = []
        tot_by_cls: Counter[str] = Counter()
        rb_fast_ok_by_cls: Counter[str] = Counter()
        rb_exact_ok_by_cls: Counter[str] = Counter()
        rb_exact_fail_by_cls: Counter[str] = Counter()
        md_ok_on_rb_fail_by_cls: Counter[str] = Counter()
        true_rb_failures: List[Dict[str, Any]] = []
        true_md_failures: List[Dict[str, Any]] = []
        verified_n = 0

        for seq_idx, prev_st, prev_cls in prefixes:
            for tidx, edges_k, tcls in all_trees[k]:
                new_cls = {c: (prev_cls[c] and tcls[c]) for c in classes}
                for c in classes:
                    if new_cls[c]:
                        tot_by_cls[c] += 1

                # Try fast Rainbow step from cached prefix state first
                step_res = re_eng.solve_rainbow_step(prev_st, edges_k, node_limit_per_root=50_000, heuristic="balanced")
                new_st: Optional[re_eng.PackingState] = None
                if step_res.ok and step_res.step is not None:
                    new_st = prev_st.apply_step(edges_k, step_res.step, inplace=False)
                    # Verify every sequence for k <= 7, and sample/all for k == 8
                    vres = new_st.verify()
                    assert vres.ok, f"VERIFIER FAILED exhaustive k={k}, seq={seq_idx + (tidx,)}: {vres.errors}"
                    verified_n += 1
                    for c in classes:
                        if new_cls[c]:
                            rb_fast_ok_by_cls[c] += 1
                            rb_exact_ok_by_cls[c] += 1
                else:
                    # Build full tree sequence and try restarts + EXACT multi-step Rainbow search!
                    full_idx = seq_idx + (tidx,)
                    full_seq = {m: all_trees[m][full_idx[m - 2]][1] for m in range(2, k + 1)}
                    retry = re_eng.pack_sequence_forward(full_seq, mode="rainbow", verify_final=True, max_restarts=10)
                    if retry.ok and retry.state is not None:
                        new_st = retry.state
                        verified_n += 1
                        for c in classes:
                            if new_cls[c]:
                                rb_exact_ok_by_cls[c] += 1
                    else:
                        ex_ok, ex_st, ex_meta = re_eng.exact_multistep_rainbow_search(
                            full_seq, max_states_per_level=5000, verify_solution=True
                        )
                        if ex_ok and ex_st is not None:
                            new_st = ex_st
                            verified_n += 1
                            for c in classes:
                                if new_cls[c]:
                                    rb_exact_ok_by_cls[c] += 1
                        else:
                            # TRUE (or truncated-exact) Rainbow failure!
                            for c in classes:
                                if new_cls[c]:
                                    rb_exact_fail_by_cls[c] += 1
                            md_res = _check_with_multidegree(full_seq, max_restarts=12)
                            if md_res.ok:
                                for c in classes:
                                    if new_cls[c]:
                                        md_ok_on_rb_fail_by_cls[c] += 1
                            fail_rec = {
                                "n": k,
                                "seq_idx": full_idx,
                                "seq_desc": _fmt_seq_brief(full_seq),
                                "classes": [c for c in classes if new_cls[c]],
                                "exact_truncated": ex_meta.get("truncated", False),
                                "num_prev_states": ex_meta.get("num_prev_states", 0),
                                "diag": ex_meta.get("sample_failure_diagnosis"),
                                "multideg_ok": md_res.ok,
                            }
                            true_rb_failures.append(fail_rec)
                            if not md_res.ok:
                                true_md_failures.append(fail_rec)
                            # Keep multideg state for k < 8 only if we want, wait: for exact Rainbow prefix
                            # extension to k+1, we ONLY extend prefixes that succeeded in Rainbow!

                if k < 8 and new_st is not None:
                    next_prefixes.append((seq_idx + (tidx,), new_st, new_cls))

        dt_k = time.perf_counter() - tk0
        print(f"  n={k} ({tot_by_cls['all']} total seqs, {verified_n} independently verified, {dt_k:.2f}s):")
        for c in classes:
            print(
                f"    {c:12s}: total={tot_by_cls[c]:5d} | Rainbow exact PASS={rb_exact_ok_by_cls[c]:5d} "
                f"(fast={rb_fast_ok_by_cls[c]:5d}), FAIL={rb_exact_fail_by_cls[c]:3d} | MultiDeg rescued={md_ok_on_rb_fail_by_cls[c]:3d}"
            )
        if true_rb_failures:
            print(f"    -> Sample Rainbow failures at n={k} (total {len(true_rb_failures)}, MultiDeg fails {len(true_md_failures)}):")
            for fr in true_rb_failures[:5]:
                cause = fr["diag"]["primary_cause"] if fr["diag"] else "?"
                print(
                    f"       classes={fr['classes']} trunc={fr['exact_truncated']} prev_states={fr['num_prev_states']} "
                    f"cause={cause} md_ok={fr['multideg_ok']} | {fr['seq_desc']}"
                )

        exhaustive_stats[k] = {
            "total": dict(tot_by_cls),
            "rb_fast_ok": dict(rb_fast_ok_by_cls),
            "rb_exact_ok": dict(rb_exact_ok_by_cls),
            "rb_exact_fail": dict(rb_exact_fail_by_cls),
            "md_rescued": dict(md_ok_on_rb_fail_by_cls),
            "true_rb_failures": true_rb_failures,
            "true_md_failures": true_md_failures,
        }
        if k < 8:
            prefixes = next_prefixes

    results["exhaustive_n4_to_n8"] = exhaustive_stats
    print(f"  Exhaustive n=3..8 total time: {time.perf_counter() - t0:.2f}s")
    return results


def run_phase_c23() -> Dict[str, Any]:
    results: Dict[str, Any] = {}
    # (c2) Adversarial sequences up to n = 20 across Caterpillars, Spiders, Binary/Ternary, General Trees
    print("\n--- (c2) Adversarial Sequences up to n = 20 (Paths, Spiders, Caterpillars, Binary/Ternary) ---")
    adv_c: List[Tuple[str, Callable[[int], List[re_eng.Edge]], int]] = [
        ("all_paths P_k", re_eng.make_path, 20),
        ("alt_star_path (odd=P, even=S)", lambda k: re_eng.make_path(k) if k % 2 == 1 else re_eng.make_star(k), 20),
        ("alt_star_path (even=P, odd=S)", lambda k: re_eng.make_path(k) if k % 2 == 0 else re_eng.make_star(k), 20),
        ("2paths_1star (k%3==0 -> S else P)", lambda k: re_eng.make_star(k) if k % 3 == 0 else re_eng.make_path(k), 20),
        ("balanced_3spiders", lambda k: re_eng.make_balanced_spider(k, 3), 20),
        ("balanced_4spiders", lambda k: re_eng.make_balanced_spider(k, 4), 20),
        ("balanced_5spiders", lambda k: re_eng.make_balanced_spider(k, 5), 20),
        ("balanced_sqrt_spiders", lambda k: re_eng.make_balanced_spider(k, max(3, math.isqrt(k))), 20),
        ("min_leaf_3leaf_caterpillar (broom 1,0..0,2)", lambda k: re_eng.make_caterpillar([1] + [0] * (k - 5) + [2]) if k >= 5 else re_eng.make_path(k), 20),
        ("min_leaf_4leaf_caterpillar (2,0..0,2)", lambda k: re_eng.make_caterpillar([2] + [0] * (k - 6) + [2]) if k >= 6 else re_eng.make_path(k), 20),
        ("zero_mid_caterpillar (spine=k//2, equal ends)", lambda k: re_eng.make_caterpillar([(k - max(3, k // 2)) // 2] + [0] * (max(3, k // 2) - 2) + [(k - max(3, k // 2)) - (k - max(3, k // 2)) // 2]) if k >= 5 else re_eng.make_path(k), 20),
        ("balanced_caterpillar (spine=sqrt(k), uniform)", lambda k: re_eng.make_caterpillar([((k - max(2, math.isqrt(k))) // max(2, math.isqrt(k))) + (1 if i < (k - max(2, math.isqrt(k))) % max(2, math.isqrt(k)) else 0) for i in range(max(2, math.isqrt(k)))]) if k >= 4 else re_eng.make_star(k), 20),
        ("balanced_binary_trees (arity=2)", lambda k: re_eng.make_balanced_kary_tree(k, 2), 20),
        ("balanced_ternary_trees (arity=3)", lambda k: re_eng.make_balanced_kary_tree(k, 3), 20),
        ("balanced_4ary_trees (arity=4)", lambda k: re_eng.make_balanced_kary_tree(k, 4), 20),
    ]
    for name, fn, nmax in adv_c:
        results[name] = _test_incremental_family(
            name,
            fn,
            n_max=nmax,
            verify_every_n=True,
            max_restarts=10,
            print_table_ns=[6, 8, 9, 10, 12, 15, 20] if name in ("all_paths P_k", "balanced_3spiders", "balanced_binary_trees (arity=2)") else None,
        )

    # (c3) Random Caterpillars, Random Spiders, Random General Trees (Prüfer) up to n = 20
    print("\n--- (c3) Random Caterpillars, Spiders, and General Prüfer Trees (n = 12, 16, 20) ---")
    rng = random.Random(74303)
    for cls_name, gen_fn in [
        ("random_caterpillars", lambda k, r: re_eng.make_random_caterpillar(k, r)),
        ("random_spiders", lambda k, r: re_eng.make_random_spider(k, r, min_legs=3)),
        ("random_prufer_trees", lambda k, r: re_eng.make_random_prufer_tree(k, r)),
    ]:
        for n, trials in [(12, 50), (16, 30), (20, 20)]:
            rb_pass = 0
            md_rescued = 0
            fail_causes: Counter[str] = Counter()
            fail_ns: List[int] = []
            t0 = time.perf_counter()
            for _ in range(trials):
                seq = {k: gen_fn(k, rng) for k in range(2, n + 1)}
                r = re_eng.pack_sequence_forward(seq, mode="rainbow", verify_final=True, max_restarts=6)
                if r.ok:
                    rb_pass += 1
                else:
                    if r.failed_at is not None:
                        fail_ns.append(r.failed_at)
                    if r.failure_diagnosis:
                        fail_causes[r.failure_diagnosis["primary_cause"]] += 1
                    rm = _check_with_multidegree(seq, max_restarts=6)
                    if rm.ok:
                        md_rescued += 1
            dt = time.perf_counter() - t0
            fail_info = f"min_fail_n={min(fail_ns)}, causes={dict(fail_causes)}" if fail_ns else "0 fails"
            print(
                f"  {cls_name:20s} n={n:2d} ({trials} trials): Rainbow {rb_pass}/{trials} PASS, "
                f"MultiDeg rescued {md_rescued}/{trials - rb_pass} | {fail_info} ({dt:.2f}s)"
            )
            results[f"{cls_name}_n{n}"] = {
                "trials": trials,
                "rb_pass": rb_pass,
                "md_rescued": md_rescued,
                "fail_ns": fail_ns,
                "fail_causes": dict(fail_causes),
            }

    return results


def run_phase_c() -> Dict[str, Any]:
    print("\n" + "=" * 78)
    print("PHASE C: EXHAUSTIVE SMALL n (n <= 8) & ADVERSARIAL ALL-TREE / CATERPILLAR / SPIDER (n <= 20)")
    print("=" * 78)
    res: Dict[str, Any] = {}
    res.update(run_phase_c1())
    res.update(run_phase_c23())
    return res


def run_phase_d() -> Dict[str, Any]:
    """Deep-dive verification of exact failure boundaries & pile-up predictions:
      1. balanced_5spiders (n=3..25) & balanced_binary_trees (n=3..30)
      2. alt_star_path deep inspection (n=13, including non-center star roots!)
      3. Targeted n=9 hunt:
         (a) ALL 9,108 n=8 prefixes + P_9
         (b) ALL low-leaf (L<=3) n=8 prefixes x ALL 47 trees T_9
         (c) Exact verification of (P_2..P_10) failure & smallest failure in spiders/caterpillars.
      4. Detailed L_{n-1} invariant telemetry across pure triple stars & pure depth-2 trees.
    """
    print("\n" + "=" * 78)
    print("PHASE D: DEEP-DIVE BOUNDARY HUNT (n=9, alt_star_path, pile-up checks)")
    print("=" * 78)
    results: Dict[str, Any] = {}

    # 1. Pile-up prediction checks (already confirmed balanced_5spiders fails Rainbow@21, MultiDeg@22!)
    print("\n--- (d1) Pile-Up Boundary Checks: Balanced Binary (n<=25) & Ternary (n<=28) ---", flush=True)
    for name, fn, nmax in [
        ("balanced_binary_trees", lambda k: re_eng.make_balanced_kary_tree(k, 2), 25),
        ("balanced_ternary_trees", lambda k: re_eng.make_balanced_kary_tree(k, 3), 28),
    ]:
        results[name] = _test_incremental_family(
            name, fn, n_max=nmax, verify_every_n=True, max_restarts=4
        )

    # 2. Deep dive on alt_star_path (n=13..18): why does it fail, and does allowing leaf-rooted stars help?
    print("\n--- (d2) Deep Dive on alt_star_path (odd=P, even=S) at n=13..18 ---", flush=True)
    seq13 = {k: (re_eng.make_path(k) if k % 2 == 1 else re_eng.make_star(k)) for k in range(2, 14)}
    r13 = re_eng.pack_sequence_forward(seq13, mode="rainbow", verify_final=True, max_restarts=10, node_limit_per_root=30_000)
    print(f"  alt_star_path n=13 (10 restarts, center-first stars): ok={r13.ok}, restarts={r13.restarts_used}", flush=True)
    if not r13.ok and r13.state is not None:
        st = r13.state
        print("  L_12 arcs per color (when center-rooted stars used):")
        for c in range(2, 13):
            arcs = [(u, w) for u in range(12) for w, ck in st.leaf_out[u] if ck == c]
            heads = sorted(set(w for _, w in arcs))
            print(f"    color {c:2d} (L={len(arcs):2d}, heads={heads[:4]}{'...' if len(heads)>4 else ''}): sample={arcs[:4]}")
        for inf in re_eng.distinct_rootings(13, seq13[13]):
            sr = re_eng.solve_rainbow_for_root(st, inf, node_limit=80_000)
            print(f"    P_13 root={inf.root} d={inf.root_deg} ok={sr.ok} nodes={sr.nodes_explored} budget_hit={sr.budget_hit}", flush=True)

    # Test alt_star_path when stars S_k are allowed to root at a LEAF (so S_k also performs swaps!)
    rng = random.Random(99913)
    for n_target in (13, 14, 15, 16, 18, 20):
        seq = {k: (re_eng.make_path(k) if k % 2 == 1 else re_eng.make_star(k)) for k in range(2, n_target + 1)}
        passed = False
        for trial in range(15):
            st = re_eng.PackingState.initial_k2()
            ok_tr = True
            for k in range(3, n_target + 1):
                roots = re_eng.distinct_rootings(k, seq[k])
                # On even star steps, randomly try leaf-rooting first half the time!
                if k % 2 == 0 and len(roots) >= 2 and (trial % 2 == 1 or rng.random() < 0.5):
                    roots = [roots[1], roots[0]]
                step_ok = False
                for inf in roots:
                    sr = re_eng.solve_rainbow_for_root(st, inf, node_limit=20_000, rng=rng)
                    if sr.ok and sr.step is not None:
                        st = st.apply_step(seq[k], sr.step, inplace=True)
                        step_ok = True
                        break
                if not step_ok:
                    ok_tr = False
                    break
            if ok_tr:
                assert st.verify().ok
                passed = True
                break
        print(f"  alt_star_path n={n_target} (allowing leaf-rooted stars, 15 trials): PASS={passed}", flush=True)

    # 3. Targeted n=9 Boundary Hunt
    print("\n--- (d3) Targeted n=9 Exact Boundary Hunt ---", flush=True)
    t0 = time.perf_counter()
    all_t: Dict[int, List[List[re_eng.Edge]]] = {k: [es for _, es in ic.generate_all_trees(k)] for k in range(2, 10)}
    prefixes: List[Tuple[Tuple[int, ...], re_eng.PackingState]] = [((0,), re_eng.PackingState.initial_k2())]
    for k in range(3, 9):
        nxt: List[Tuple[Tuple[int, ...], re_eng.PackingState]] = []
        for sidx, st in prefixes:
            for tidx, es in enumerate(all_t[k]):
                sr = re_eng.solve_rainbow_step(st, es, node_limit_per_root=30_000)
                if sr.ok and sr.step is not None:
                    nxt.append((sidx + (tidx,), st.apply_step(es, sr.step, inplace=False)))
                else:
                    fidx = sidx + (tidx,)
                    fseq = {m: all_t[m][fidx[m - 2]] for m in range(2, k + 1)}
                    rr = re_eng.pack_sequence_forward(fseq, mode="rainbow", verify_final=False, max_restarts=10)
                    assert rr.ok and rr.state is not None
                    nxt.append((fidx, rr.state))
        prefixes = nxt
    print(f"  Built all {len(prefixes)} n=8 prefix states in {time.perf_counter() - t0:.2f}s")

    # (3a) ALL 9,108 n=8 prefixes + P_9
    p9 = re_eng.make_path(9)
    fail_p9: List[Tuple[Tuple[int, ...], Dict[str, Any]]] = []
    fast_p9 = 0
    for fidx, st in prefixes:
        sr = re_eng.solve_rainbow_step(st, p9, node_limit_per_root=30_000)
        if sr.ok and sr.step is not None:
            fast_p9 += 1
            continue
        fseq = {m: all_t[m][fidx[m - 2]] for m in range(2, 9)}
        fseq[9] = p9
        rr = re_eng.pack_sequence_forward(fseq, mode="rainbow", verify_final=True, max_restarts=15)
        if rr.ok:
            continue
        ex_ok, _, ex_meta = re_eng.exact_multistep_rainbow_search(fseq, max_states_per_level=3000, verify_solution=True)
        if not ex_ok:
            fail_p9.append((fidx, ex_meta))
    print(f"  ALL 9,108 prefixes + P_9: PASS={len(prefixes) - len(fail_p9)}/{len(prefixes)} (fast={fast_p9}), exact fails={len(fail_p9)}")
    for fidx, meta in fail_p9[:5]:
        fseq = {m: all_t[m][fidx[m - 2]] for m in range(2, 9)}
        fseq[9] = p9
        print(f"    FAIL P_9: {_fmt_seq_brief(fseq)} | trunc={meta.get('truncated')} diag={meta.get('sample_failure_diagnosis', {}).get('primary_cause')}")

    # (3b) ALL low-leaf (L <= 3) n=8 prefixes x ALL 47 trees T_9
    low_leaf_idx = {
        k: {i for i, es in enumerate(all_t[k]) if ic.tree_invariants(k, es)["num_leaves"] <= 3}
        for k in range(2, 9)
    }
    low_prefixes = [(fidx, st) for fidx, st in prefixes if all(fidx[k - 2] in low_leaf_idx[k] for k in range(2, 9))]
    print(f"  Low-leaf (L<=3) prefixes at n=8: {len(low_prefixes)} (x 47 T_9 = {len(low_prefixes) * 47} seqs)")
    fail_low9: List[Tuple[Tuple[int, ...], Dict[str, Any]]] = []
    fast_low9 = 0
    for fidx, st in low_prefixes:
        for t9i, t9 in enumerate(all_t[9]):
            sr = re_eng.solve_rainbow_step(st, t9, node_limit_per_root=30_000)
            if sr.ok and sr.step is not None:
                fast_low9 += 1
                continue
            fseq = {m: all_t[m][fidx[m - 2]] for m in range(2, 9)}
            fseq[9] = t9
            rr = re_eng.pack_sequence_forward(fseq, mode="rainbow", verify_final=True, max_restarts=15)
            if rr.ok:
                continue
            ex_ok, _, ex_meta = re_eng.exact_multistep_rainbow_search(fseq, max_states_per_level=3000, verify_solution=True)
            if not ex_ok:
                fail_low9.append((fidx + (t9i,), ex_meta))
    print(f"  Low-leaf (L<=3) prefixes x ALL 47 T_9: PASS={len(low_prefixes) * 47 - len(fail_low9)}/{len(low_prefixes) * 47} (fast={fast_low9}), exact fails={len(fail_low9)}")
    for fidx, meta in fail_low9[:5]:
        fseq = {m: all_t[m][fidx[m - 2]] for m in range(2, 10)}
        print(f"    FAIL low9: {_fmt_seq_brief(fseq)} | trunc={meta.get('truncated')} diag={meta.get('sample_failure_diagnosis', {}).get('primary_cause')}")

    results["fail_p9"] = len(fail_p9)
    results["fail_low9"] = len(fail_low9)
    return results


# ---------------------------------------------------------------------------
# Phase Z: Zero-Backtracking Deterministic Rules & Sharpest Invariants (#14)
# ---------------------------------------------------------------------------


def _make_lopsided_depth2(k: int, big_frac: float = 0.5) -> List[re_eng.Edge]:
    """One huge branch ~ big_frac*k plus many 2-legs (size-1 branches), 0 root leaves."""
    if k <= 4:
        return re_eng.make_star(k) if k <= 3 else re_eng.make_path(4)
    a1 = max(1, min(k - 4, int(k * big_frac)))
    rem = k - 1 - (a1 + 1)
    # Fill remaining with size-1 branches (each uses 2 vertices)
    n_twos = rem // 2
    leftover = rem - 2 * n_twos
    if leftover == 1:
        a1 += 1
    branches = [a1] + [1] * n_twos
    return re_eng.make_depth2_tree(branches, root_leaves=0)


def _make_two_big_plus_legs_depth2(k: int) -> List[re_eng.Edge]:
    """Two big branches ~ k/3 each + remaining 2-legs, 0 root leaves."""
    if k <= 5:
        return re_eng.make_balanced_triple_star(k)
    a = max(1, (k - 3) // 3)
    rem = k - 1 - 2 * (a + 1)
    n_twos = max(0, rem // 2)
    leftover = rem - 2 * n_twos
    b1 = a + leftover
    branches = [b1, a] + [1] * n_twos
    return re_eng.make_depth2_tree(branches, root_leaves=0)


def _build_adversarial_corpus() -> Tuple[List[Tuple[str, Dict[int, List[re_eng.Edge]]]], List[Tuple[str, Dict[int, List[re_eng.Edge]]]]]:
    """Build 650+ adversarial & random sequences (320 triple stars + 330 depth-2, up to n=40)."""
    ts_corpus: List[Tuple[str, Dict[int, List[re_eng.Edge]]]] = []
    d2_corpus: List[Tuple[str, Dict[int, List[re_eng.Edge]]]] = []

    # --- A. Deterministic Extreme Triple-Star Sequences (n=40) ---
    ts_det: List[Tuple[str, Callable[[int], List[re_eng.Edge]], int]] = [
        ("ts_stacked_balanced", re_eng.make_balanced_triple_star, 40),
        ("ts_stacked_S(a,a,a)", lambda k: re_eng.make_triple_star((k - 3) // 3, (k - 3) - 2 * ((k - 3) // 3), (k - 3) // 3) if k >= 4 else re_eng.make_star(k), 40),
        ("ts_alt_bal_and_star_odd", lambda k: re_eng.make_balanced_triple_star(k) if k % 2 == 1 else re_eng.make_star(k), 40),
        ("ts_alt_bal_and_star_even", lambda k: re_eng.make_balanced_triple_star(k) if k % 2 == 0 else re_eng.make_star(k), 40),
        ("ts_alt_bal_and_almoststar", lambda k: re_eng.make_triple_star(k - 4, 0, 1) if k >= 5 and k % 2 == 0 else re_eng.make_balanced_triple_star(k), 40),
        ("ts_starburst_20_then_bal", lambda k: re_eng.make_star(k) if k <= 20 else re_eng.make_balanced_triple_star(k), 40),
        ("ts_almoststar_20_then_bal", lambda k: (re_eng.make_triple_star(k - 4, 0, 1) if k >= 5 else re_eng.make_star(k)) if k <= 20 else re_eng.make_balanced_triple_star(k), 40),
        ("ts_bal_25_then_almoststar", lambda k: re_eng.make_balanced_triple_star(k) if k <= 25 else re_eng.make_triple_star(k - 4, 0, 1), 40),
        ("ts_alt_bal_and_midheavy", lambda k: re_eng.make_triple_star(1, k - 5, 1) if k >= 5 and k % 2 == 0 else re_eng.make_balanced_triple_star(k), 40),
        ("ts_sawtooth_q0", lambda k: re_eng.make_triple_star((k - 3) - ((k % 5) * (k - 3) // 8), 0, (k % 5) * (k - 3) // 8) if k >= 5 else re_eng.make_balanced_triple_star(k), 40),
        ("ts_blocks_5stars_5bal", lambda k: re_eng.make_star(k) if (k // 5) % 2 == 0 else re_eng.make_balanced_triple_star(k), 40),
        ("ts_double_stars_bal", lambda k: re_eng.make_triple_star((k - 3) // 2, (k - 3) - (k - 3) // 2, 0) if k >= 4 else re_eng.make_star(k), 40),
        ("ts_alt_bal_and_doublestar", lambda k: (re_eng.make_triple_star((k - 3) // 2, (k - 3) - (k - 3) // 2, 0) if k >= 4 else re_eng.make_star(k)) if k % 2 == 0 else re_eng.make_balanced_triple_star(k), 40),
        ("ts_S(k-5,0,2)_stacked", lambda k: re_eng.make_triple_star(k - 5, 0, 2) if k >= 6 else re_eng.make_balanced_triple_star(k), 40),
        ("ts_S(k-6,0,3)_stacked", lambda k: re_eng.make_triple_star(k - 6, 0, 3) if k >= 7 else re_eng.make_balanced_triple_star(k), 40),
        ("ts_S(p,1,p)_stacked", lambda k: re_eng.make_triple_star((k - 4) // 2, 1, (k - 4) - (k - 4) // 2) if k >= 5 else re_eng.make_balanced_triple_star(k), 40),
        ("ts_S(p,2,p)_stacked", lambda k: re_eng.make_triple_star((k - 5) // 2, 2, (k - 5) - (k - 5) // 2) if k >= 6 else re_eng.make_balanced_triple_star(k), 40),
        ("ts_cycle_4extremes", lambda k: [re_eng.make_star(k), re_eng.make_balanced_triple_star(k), re_eng.make_triple_star(k - 4, 0, 1) if k >= 5 else re_eng.make_star(k), re_eng.make_triple_star(1, k - 5, 1) if k >= 5 else re_eng.make_star(k)][k % 4], 40),
        ("ts_star_then_S(p,0,p)_at_end", lambda k: re_eng.make_star(k) if k < 40 else re_eng.make_balanced_triple_star(k), 40),
        ("ts_almost_star_stacked", lambda k: re_eng.make_triple_star(k - 4, 0, 1) if k >= 5 else re_eng.make_balanced_triple_star(k), 40),
    ]
    for name, fn, nmax in ts_det:
        ts_corpus.append((name, {k: fn(k) for k in range(2, nmax + 1)}))

    # --- B. Random & Adversarial-Random Triple Stars (300 sequences) ---
    rng = random.Random(20261401)
    for n, count in [(25, 100), (35, 100), (40, 100)]:
        for i in range(count):
            mode = i % 4
            seq: Dict[int, List[re_eng.Edge]] = {2: [(0, 1)], 3: [(0, 1), (0, 2)]}
            for k in range(4, n + 1):
                if mode == 0:  # heavy q=0 high-excess
                    seq[k] = re_eng.make_random_triple_star(k, rng, zero_mid_prob=0.9)
                elif mode == 1:  # uniform S(p,q,r)
                    seq[k] = re_eng.make_random_triple_star(k, rng, zero_mid_prob=0.1)
                elif mode == 2:  # adversarial random mix of extremes
                    pick = rng.randrange(5)
                    if pick == 0:
                        seq[k] = re_eng.make_star(k)
                    elif pick == 1:
                        seq[k] = re_eng.make_balanced_triple_star(k)
                    elif pick == 2 and k >= 5:
                        seq[k] = re_eng.make_triple_star(k - 4, 0, 1)
                    elif pick == 3 and k >= 5:
                        seq[k] = re_eng.make_triple_star(1, k - 5, 1)
                    else:
                        seq[k] = re_eng.make_random_triple_star(k, rng, zero_mid_prob=0.6)
                else:  # alternating q=0 balanced + random star/TS
                    seq[k] = re_eng.make_balanced_triple_star(k) if rng.random() < 0.5 else re_eng.make_random_triple_star(k, rng, zero_mid_prob=0.5)
            ts_corpus.append((f"rand_ts_n{n}_m{mode}_{i}", seq))

    # --- C. Deterministic Extreme Depth-2 Sequences (n=40) ---
    d2_det: List[Tuple[str, Callable[[int], List[re_eng.Edge]], int]] = [
        ("d2_stacked_3way_0rl", lambda k: re_eng.make_balanced_depth2(k, 3, 0), 40),
        ("d2_stacked_4way_0rl", lambda k: re_eng.make_balanced_depth2(k, 4, 0), 40),
        ("d2_stacked_5way_0rl", lambda k: re_eng.make_balanced_depth2(k, 5, 0), 40),
        ("d2_stacked_sqrt_0rl", lambda k: re_eng.make_balanced_depth2(k, max(2, math.isqrt(k)), 0), 40),
        ("d2_stacked_k3_0rl", lambda k: re_eng.make_balanced_depth2(k, max(2, k // 3), 0), 40),
        ("d2_stacked_2spider_0rl", lambda k: re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0), 40),
        ("d2_2sp20_then_balTS", lambda k: re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0) if k <= 20 else re_eng.make_balanced_triple_star(k), 40),
        ("d2_2sp20_then_3way", lambda k: re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0) if k <= 20 else re_eng.make_balanced_depth2(k, 3, 0), 40),
        ("d2_2sp20_then_sqrt", lambda k: re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0) if k <= 20 else re_eng.make_balanced_depth2(k, max(2, math.isqrt(k)), 0), 40),
        ("d2_2sp20_then_almoststar", lambda k: re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0) if k <= 20 else re_eng.make_triple_star(k - 4, 0, 1), 40),
        ("d2_2sp35_then_lopsided50", lambda k: re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0) if k <= 35 else _make_lopsided_depth2(k, 0.5), 40),
        ("d2_alt_2sp_and_sqrt", lambda k: re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0) if k % 2 == 0 else re_eng.make_balanced_depth2(k, max(2, math.isqrt(k)), 0), 40),
        ("d2_alt_2sp_and_balTS", lambda k: re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0) if k % 2 == 0 else re_eng.make_balanced_triple_star(k), 40),
        ("d2_alt_2sp_and_3way", lambda k: re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0) if k % 2 == 0 else re_eng.make_balanced_depth2(k, 3, 0), 40),
        ("d2_alt_star_and_sqrt", lambda k: re_eng.make_star(k) if k % 2 == 0 else re_eng.make_balanced_depth2(k, max(2, math.isqrt(k)), 0), 40),
        ("d2_alt_star_and_3way", lambda k: re_eng.make_star(k) if k % 2 == 0 else re_eng.make_balanced_depth2(k, 3, 0), 40),
        ("d2_alt_star_and_2sp", lambda k: re_eng.make_star(k) if k % 2 == 0 else re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0), 40),
        ("d2_starburst10_sqrt10_TS10", lambda k: re_eng.make_star(k) if k <= 12 else (re_eng.make_balanced_depth2(k, max(2, math.isqrt(k)), 0) if k <= 24 else re_eng.make_balanced_triple_star(k)), 36),
        ("d2_lopsided_50_stacked", lambda k: _make_lopsided_depth2(k, 0.5), 40),
        ("d2_lopsided_70_stacked", lambda k: _make_lopsided_depth2(k, 0.7), 40),
        ("d2_two_big_plus_legs_stacked", _make_two_big_plus_legs_depth2, 40),
        ("d2_alt_lopsided50_and_2sp", lambda k: _make_lopsided_depth2(k, 0.5) if k % 2 == 1 else re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0), 40),
        ("d2_alt_twobig_and_2sp", lambda k: _make_two_big_plus_legs_depth2(k) if k % 2 == 1 else re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0), 40),
        ("d2_shock_cycle_6", lambda k: [
            re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0),
            re_eng.make_star(k),
            re_eng.make_balanced_triple_star(k),
            re_eng.make_balanced_depth2(k, 3, 0),
            re_eng.make_balanced_depth2(k, max(2, math.isqrt(k)), 0),
            _make_lopsided_depth2(k, 0.5),
        ][k % 6], 40),
        ("d2_blocks_5_2sp_5_3way", lambda k: re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0) if (k // 5) % 2 == 0 else re_eng.make_balanced_depth2(k, 3, 0), 40),
        ("d2_blocks_5_star_5_sqrt", lambda k: re_eng.make_star(k) if (k // 5) % 2 == 0 else re_eng.make_balanced_depth2(k, max(2, math.isqrt(k)), 0), 40),
        ("d2_2sp_then_2sp_with_1big", lambda k: re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0) if k % 4 != 0 else _make_lopsided_depth2(k, 0.45), 40),
        ("d2_1rootleaf_sqrt", lambda k: re_eng.make_balanced_depth2(k, max(2, math.isqrt(k)), 1), 40),
        ("d2_half_rootleaves_3way", lambda k: re_eng.make_balanced_depth2(k, 3, max(0, k // 4)), 40),
        ("d2_2sp39_then_3way40", lambda k: re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0) if k < 40 else re_eng.make_balanced_depth2(k, 3, 0), 40),
    ]
    for name, fn, nmax in d2_det:
        d2_corpus.append((name, {k: fn(k) for k in range(2, nmax + 1)}))

    # --- D. Random & Adversarial-Random Depth-2 Trees (300 sequences) ---
    rng2 = random.Random(20261402)
    for n, count in [(25, 100), (35, 100), (40, 100)]:
        for i in range(count):
            mode = i % 4
            seq = {2: [(0, 1)], 3: [(0, 1), (0, 2)]}
            for k in range(4, n + 1):
                if mode == 0:  # tiny root deg d <= sqrt(k), 0 root leaves heavy
                    seq[k] = re_eng.make_random_depth2(k, rng2, min_root_deg=2, max_root_deg=max(2, math.isqrt(k)), zero_root_leaves_prob=0.85)
                elif mode == 1:  # adversarial mix: 2-spiders, lopsided, bal TS, 3-way, stars
                    pick = rng2.randrange(6)
                    if pick == 0:
                        seq[k] = re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0)
                    elif pick == 1:
                        seq[k] = _make_lopsided_depth2(k, rng2.uniform(0.35, 0.75))
                    elif pick == 2:
                        seq[k] = re_eng.make_balanced_triple_star(k)
                    elif pick == 3:
                        seq[k] = re_eng.make_balanced_depth2(k, 3, 0)
                    elif pick == 4:
                        seq[k] = re_eng.make_star(k)
                    else:
                        seq[k] = _make_two_big_plus_legs_depth2(k)
                elif mode == 2:  # mostly 2-spiders (min-leaf starvation!) + occasional hard depth-2 shock
                    if rng2.random() < 0.7:
                        seq[k] = re_eng.make_balanced_depth2(k, max(2, (k - 1) // 2), 0)
                    else:
                        seq[k] = re_eng.make_random_depth2(k, rng2, min_root_deg=2, max_root_deg=max(2, math.isqrt(k)), zero_root_leaves_prob=0.9)
                else:  # general uniform depth-2
                    seq[k] = re_eng.make_random_depth2(k, rng2, min_root_deg=2, max_root_deg=k - 1, zero_root_leaves_prob=0.5)
            d2_corpus.append((f"rand_d2_n{n}_m{mode}_{i}", seq))

    return ts_corpus, d2_corpus


def _eval_zero_backtrack_policy(
    corpus: List[Tuple[str, Dict[int, List[re_eng.Edge]]]],
    rooting: str,
    center_pol: str,
    arc_pol: str,
    *,
    verify_every: bool = True,
    collect_detailed_telemetry: bool = False,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    passes = 0
    fails: List[Tuple[str, int, str, Dict[str, Any]]] = []

    # Worst-case invariant accumulators (across all steps k >= 5 with >= 1 swap)
    worst_dom_margin = (10**9, "", 0)
    worst_init_slack = (10**9, "", 0)
    worst_greedy_slack = (10**9, "", 0)
    worst_l1_ratio = (1e9, "", 0)  # l_{(1)} / (k-1)
    worst_l2_ratio = (1e9, "", 0)  # l_{(2)} / (k-1)
    worst_lmin_ratio = (1e9, "", 0)  # l_min / (k-1) for k >= 10
    worst_head_ov_ratio = (-1.0, "", 0, 0)  # (ratio, name, k, raw)
    worst_color_ov_ratio = (-1.0, "", 0, 0)
    worst_blocked_ratio = (-1.0, "", 0, 0)
    total_steps = 0
    center_root_steps = 0
    hub_root_steps = 0

    for name, seq in corpus:
        ok, st, fail_k, tels = re_eng.pack_depth2_zero_backtrack(
            seq,
            rooting_policy=rooting,
            center_policy=center_pol,
            arc_policy=arc_pol,
            verify_final=verify_every,
        )
        if ok:
            passes += 1
        else:
            last_tel = tels[-1] if tels else {}
            fails.append((name, fail_k or -1, str(last_tel.get("fail_stage")), last_tel))

        if collect_detailed_telemetry and ok:
            for tel in tels:
                k = tel["k"]
                total_steps += 1
                if tel.get("root_is_center"):
                    center_root_steps += 1
                else:
                    hub_root_steps += 1
                if not tel.get("req_out_degs"):
                    continue  # star step
                dm = tel["min_dom_margin"]
                if dm < worst_dom_margin[0]:
                    worst_dom_margin = (dm, name, k)
                isl = tel["min_init_slack"]
                if isl < worst_init_slack[0]:
                    worst_init_slack = (isl, name, k)
                gsl = tel["min_greedy_slack"]
                if gsl < worst_greedy_slack[0]:
                    worst_greedy_slack = (gsl, name, k)
                outs = tel["out_sorted"]
                m = k - 1
                if m >= 6:
                    r1 = outs[0] / m
                    if r1 < worst_l1_ratio[0]:
                        worst_l1_ratio = (r1, name, k)
                    r2 = outs[1] / m
                    if r2 < worst_l2_ratio[0]:
                        worst_l2_ratio = (r2, name, k)
                if m >= 10:
                    rmin = outs[-1] / m
                    if rmin < worst_lmin_ratio[0]:
                        worst_lmin_ratio = (rmin, name, k)
                if tel.get("num_active_stars", 0) >= 2:
                    hr = tel["max_pair_head_overlap_ratio"]
                    if hr > worst_head_ov_ratio[0]:
                        worst_head_ov_ratio = (hr, name, k, tel["max_pair_head_overlap"])
                    cr = tel["max_pair_color_overlap_ratio"]
                    if cr > worst_color_ov_ratio[0]:
                        worst_color_ov_ratio = (cr, name, k, tel["max_pair_color_overlap"])
                    br = tel["max_blocked_ratio"]
                    if br > worst_blocked_ratio[0]:
                        worst_blocked_ratio = (br, name, k, tel["max_blocked_arcs"])

    dt = time.perf_counter() - t0
    return {
        "policy": (rooting, center_pol, arc_pol),
        "passes": passes,
        "total": len(corpus),
        "fails": fails,
        "elapsed": dt,
        "telemetry": {
            "total_steps": total_steps,
            "center_root_steps": center_root_steps,
            "hub_root_steps": hub_root_steps,
            "worst_dom_margin": worst_dom_margin,
            "worst_init_slack": worst_init_slack,
            "worst_greedy_slack": worst_greedy_slack,
            "worst_l1_ratio": worst_l1_ratio,
            "worst_l2_ratio": worst_l2_ratio,
            "worst_lmin_ratio": worst_lmin_ratio,
            "worst_head_ov_ratio": worst_head_ov_ratio,
            "worst_color_ov_ratio": worst_color_ov_ratio,
            "worst_blocked_ratio": worst_blocked_ratio,
        },
    }


def run_phase_z() -> Dict[str, Any]:
    print("\n" + "=" * 78)
    print("PHASE Z: ZERO-BACKTRACKING DETERMINISTIC RULES & SHARPEST INVARIANTS (n <= 40)")
    print("=" * 78, flush=True)

    ts_corpus, d2_corpus = _build_adversarial_corpus()
    print(f"Built corpus: {len(ts_corpus)} triple-star seqs + {len(d2_corpus)} depth-2 seqs = {len(ts_corpus) + len(d2_corpus)} total (up to n=40)\n", flush=True)

    # 1. Systematic Grid of Zero-Backtracking Policies
    policies = [
        # (rooting, center_policy, arc_policy)
        # Center-rooting baselines vs smarter arc selectors
        ("center", "max_out", "plain"),
        ("center", "max_out", "low_conflict"),
        ("center", "max_out", "arc_mrv_low_conflict"),
        ("center", "min_fit", "arc_mrv_low_conflict"),
        ("center", "recent_first", "arc_mrv_low_conflict"),
        # Max-degree rooting (c vs s_1) across all center & arc policies!
        ("max_deg", "max_out", "plain"),
        ("max_deg", "max_out", "plentiful_color"),
        ("max_deg", "max_out", "low_conflict"),
        ("max_deg", "max_out", "mrv_low_conflict"),
        ("max_deg", "max_out", "arc_mrv_low_conflict"),
        ("max_deg", "min_fit", "plain"),
        ("max_deg", "min_fit", "mrv_low_conflict"),
        ("max_deg", "min_fit", "arc_mrv_low_conflict"),
        ("max_deg", "min_fit_margin", "arc_mrv_low_conflict"),
        ("max_deg", "recent_first", "plain"),
        ("max_deg", "recent_first", "arc_mrv_low_conflict"),
        ("max_deg", "oldest_fit", "arc_mrv_low_conflict"),
        # Max-degree tie-broken to hub s_1 & hybrid_half & hub_always
        ("max_deg_hub_tie", "max_out", "plain"),
        ("max_deg_hub_tie", "max_out", "arc_mrv_low_conflict"),
        ("hybrid_half", "max_out", "plain"),
        ("hybrid_half", "max_out", "mrv_low_conflict"),
        ("hybrid_half", "max_out", "arc_mrv_low_conflict"),
        ("hybrid_half", "min_fit", "arc_mrv_low_conflict"),
        ("hybrid_half", "recent_first", "arc_mrv_low_conflict"),
        ("hub_always", "max_out", "arc_mrv_low_conflict"),
    ]

    print(f"{'Rooting':16s} | {'CenterPol':14s} | {'ArcPol':20s} | {'TripleStars':13s} | {'Depth-2':13s} | {'Total':13s} | Time")
    print("-" * 108, flush=True)

    winners: List[Tuple[str, str, str]] = []
    all_evals: Dict[Tuple[str, str, str], Tuple[Dict[str, Any], Dict[str, Any]]] = {}

    for r_pol, c_pol, a_pol in policies:
        res_ts = _eval_zero_backtrack_policy(ts_corpus, r_pol, c_pol, a_pol, verify_every=True)
        res_d2 = _eval_zero_backtrack_policy(d2_corpus, r_pol, c_pol, a_pol, verify_every=True)
        all_evals[(r_pol, c_pol, a_pol)] = (res_ts, res_d2)
        tot_p = res_ts["passes"] + res_d2["passes"]
        tot_n = res_ts["total"] + res_d2["total"]
        dt = res_ts["elapsed"] + res_d2["elapsed"]
        mark = " <-- 100%!" if tot_p == tot_n else ""
        print(
            f"{r_pol:16s} | {c_pol:14s} | {a_pol:20s} | "
            f"{res_ts['passes']:3d}/{res_ts['total']:3d} ({100*res_ts['passes']/res_ts['total']:5.1f}%) | "
            f"{res_d2['passes']:3d}/{res_d2['total']:3d} ({100*res_d2['passes']/res_d2['total']:5.1f}%) | "
            f"{tot_p:3d}/{tot_n:3d} ({100*tot_p/tot_n:5.1f}%) | {dt:4.2f}s{mark}",
            flush=True,
        )
        if tot_p == tot_n:
            winners.append((r_pol, c_pol, a_pol))

    # Print sample failures for key losing rules (like center-rooting vs max_deg plain)
    print("\n--- Failure Cause Breakdown for Selected Non-100% Policies ---", flush=True)
    for pol in [("center", "max_out", "arc_mrv_low_conflict"), ("max_deg", "max_out", "plain"), ("max_deg", "recent_first", "arc_mrv_low_conflict"), ("hub_always", "max_out", "arc_mrv_low_conflict")]:
        if pol in all_evals:
            rts, rd2 = all_evals[pol]
            all_f = rts["fails"] + rd2["fails"]
            if all_f:
                stages = Counter(st for _, _, st, _ in all_f)
                sample = [(nm, fk, st) for nm, fk, st, _ in all_f[:4]]
                print(f"  {pol}: {len(all_f)} fails, stages={dict(stages)}, sample={sample}")

    # 2. Detailed Invariant Telemetry on the Simplest & Strongest 100% Winning Policies
    print("\n--- Detailed Invariant Telemetry on Top Zero-Backtracking Policies (650 seqs, up to n=40) ---", flush=True)
    inspect_pols = winners[:4] if winners else [
        max(all_evals.keys(), key=lambda p: all_evals[p][0]["passes"] + all_evals[p][1]["passes"])
    ]
    for pol in inspect_pols:
        r_pol, c_pol, a_pol = pol
        print(f"\n  Policy = ({r_pol}, {c_pol}, {a_pol}):")
        for label, corp in [("TripleStars (320 seqs)", ts_corpus), ("Depth-2 (330 seqs)", d2_corpus)]:
            ev = _eval_zero_backtrack_policy(corp, r_pol, c_pol, a_pol, verify_every=False, collect_detailed_telemetry=True)
            t = ev["telemetry"]
            print(f"    [{label}] PASS={ev['passes']}/{ev['total']} (steps={t['total_steps']}: center={t['center_root_steps']}, hub={t['hub_root_steps']})")
            print(f"      min dom margin l_(i)-a_i       : {t['worst_dom_margin']}")
            print(f"      min init center slack          : {t['worst_init_slack']}")
            print(f"      min greedy sequential slack    : {t['worst_greedy_slack']}")
            print(f"      min l_(1)/(n-1) [n>=7]         : {t['worst_l1_ratio'][0]:.3f} at ({t['worst_l1_ratio'][1]}, n={t['worst_l1_ratio'][2]})")
            print(f"      min l_(2)/(n-1) [n>=7]         : {t['worst_l2_ratio'][0]:.3f} at ({t['worst_l2_ratio'][1]}, n={t['worst_l2_ratio'][2]})")
            print(f"      min l_min/(n-1) [n>=11]        : {t['worst_lmin_ratio'][0]:.3f} at ({t['worst_lmin_ratio'][1]}, n={t['worst_lmin_ratio'][2]})")
            print(f"      max pair head-overlap ratio    : {t['worst_head_ov_ratio'][0]:.3f} (raw={t['worst_head_ov_ratio'][3]}) at ({t['worst_head_ov_ratio'][1]}, n={t['worst_head_ov_ratio'][2]})")
            print(f"      max pair color-overlap ratio   : {t['worst_color_ov_ratio'][0]:.3f} (raw={t['worst_color_ov_ratio'][3]}) at ({t['worst_color_ov_ratio'][1]}, n={t['worst_color_ov_ratio'][2]})")
            print(f"      max blocked-arc ratio (in star): {t['worst_blocked_ratio'][0]:.3f} (raw={t['worst_blocked_ratio'][3]}) at ({t['worst_blocked_ratio'][1]}, n={t['worst_blocked_ratio'][2]})", flush=True)

    # 3. Exhaustive n <= 8 Verification of the Winning Zero-Backtracking Rule(s)!
    print("\n--- Exhaustive n <= 8 Check for Top Zero-Backtracking Policies (ALL 2,100 TS + ALL 2,880 Depth-2) ---", flush=True)
    all_d2: Dict[int, List[Tuple[int, List[re_eng.Edge], bool]]] = {}
    for k in range(2, 9):
        tlist = ic.generate_all_trees(k)
        all_d2[k] = []
        for idx, (_, es) in enumerate(tlist):
            inv = ic.tree_invariants(k, es)
            if inv["diameter"] <= 4:
                all_d2[k].append((idx, es, inv["num_non_leaves"] <= 3))

    for pol in inspect_pols[:3]:
        r_pol, c_pol, a_pol = pol
        t0 = time.perf_counter()
        prefixes: List[Tuple[re_eng.PackingState, bool]] = [(re_eng.PackingState.initial_k2(), True)]
        d2_fail_by_n: Dict[int, int] = {}
        ts_fail_by_n: Dict[int, int] = {}
        d2_tot_by_n: Dict[int, int] = {}
        ts_tot_by_n: Dict[int, int] = {}
        for k in range(3, 9):
            nxt: List[Tuple[re_eng.PackingState, bool]] = []
            d2_f = ts_f = d2_t = ts_t = 0
            for prev_st, prev_is_ts in prefixes:
                for _, es, is_ts in all_d2[k]:
                    now_ts = prev_is_ts and is_ts
                    d2_t += 1
                    if now_ts:
                        ts_t += 1
                    step, _ = re_eng.solve_depth2_zero_backtrack(
                        prev_st, es, rooting_policy=r_pol, center_policy=c_pol, arc_policy=a_pol
                    )
                    if step is None:
                        d2_f += 1
                        if now_ts:
                            ts_f += 1
                    else:
                        nst = prev_st.apply_step(es, step, inplace=False)
                        if k == 8:
                            assert nst.verify().ok
                        else:
                            nxt.append((nst, now_ts))
            d2_fail_by_n[k] = d2_f
            ts_fail_by_n[k] = ts_f
            d2_tot_by_n[k] = d2_t
            ts_tot_by_n[k] = ts_t
            prefixes = nxt
        dt = time.perf_counter() - t0
        print(
            f"  Policy {pol}: n=8 TS={ts_tot_by_n[8]-ts_fail_by_n[8]}/{ts_tot_by_n[8]} (fails={ts_fail_by_n}), "
            f"Depth-2={d2_tot_by_n[8]-d2_fail_by_n[8]}/{d2_tot_by_n[8]} (fails={d2_fail_by_n}) [{dt:.2f}s]",
            flush=True,
        )

    return {"winners": winners, "evals": all_evals}


def main() -> None:
    parser = argparse.ArgumentParser(description="Rainbow Leaf-Arc & Multi-Degree Vertex-Swap Experiments")
    parser.add_argument("--phase", choices=["a", "b", "ab", "c", "c1", "c23", "d", "z", "all"], default="all")
    args = parser.parse_args()

    if args.phase in ("a", "ab", "all"):
        run_phase_a()
    if args.phase in ("b", "ab", "all"):
        run_phase_b()
    if args.phase in ("c", "all"):
        run_phase_c()
    elif args.phase == "c1":
        run_phase_c1()
    elif args.phase == "c23":
        run_phase_c23()
    if args.phase in ("d", "all"):
        run_phase_d()
    if args.phase in ("z", "all"):
        run_phase_z()


if __name__ == "__main__":
    main()
