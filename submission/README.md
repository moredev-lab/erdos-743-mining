# Erdős Problem #743 — All-$n$ Packing of Diameter $\le 4$ Trees with $\le 2$ Support Vertices ($\mathcal{C}_0$)

This directory contains a self-contained, referee-ready submission package for **Erdős Problem #743** (Gyárfás's Tree Packing Conjecture, 1976).

## Main Result (Theorem 1)

Let $\mathcal{C}_0$ be the class of all trees of **diameter $\le 4$ with at most $2$ support vertices** — equivalently, all:
- **Stars** $S_k$ ($k \ge 2$),
- **Double stars** $D(a, b)$ ($k \ge 4$, $a \ge b \ge 1$, $a + b = k - 2$), and
- **Zero-middle triple stars** $S(p, 0, r)$ ($k \ge 5$, $p \ge r \ge 1$, $p + r = k - 3$, with **zero** leaves on the center vertex).

> **Theorem 1.** For every integer $n \ge 2$ and every sequence of trees $T_2, T_3, \dots, T_n \in \mathcal{C}_0$ with $|V(T_k)| = k$, the complete graph $K_n$ admits an exact edge-disjoint decomposition $K_n = T_2 \oplus T_3 \oplus \dots \oplus T_n$. Moreover, the decomposition is produced deterministically in $O(n^2)$ time with zero backtracking.

By Gyárfás (2014), Theorem 1 immediately transfers to every $n$-chromatic host graph (Corollary 1). It is strictly disjoint from all prior diameter-$4$ / triple-star results: it requires **zero star padding** (unlike Txena, Dec 2026), imposes **no center-degree fraction** (unlike Dobson 2007 and Wu & Peng, Dec 2026, which exclude all $S(p,0,r)$ with $\min(p,r) \ge 2$), and holds for **all $n \ge 2$** with linear maximum degree $\Delta(T_k) = \Theta(k)$ (unlike Allen et al., Sep 2026).

---

## Contents of `submission/`

| File | Description |
|---|---|
| [`PAPER.md`](PAPER.md) | Complete, self-contained mathematical paper: definitions, novelty table, Lemmas 1–5, invariants (I1)–(I6), full proof of Theorem 1, worked $n = 7$ example, $O(n^2)$ pseudocode, and sharpness/obstruction remarks. |
| [`EPAD_SUBMISSION.md`](EPAD_SUBMISSION.md) | Ready-to-submit summary formatted for [`erdosproblemaday.com/submit`](https://erdosproblemaday.com/submit) (`Problem #743`, Claim Type `PARTIAL`). |
| [`verify_theorem1.py`](verify_theorem1.py) | Standalone, zero-dependency Python 3 implementation of the exact Section 5 algorithm + from-scratch decomposition & AHU isomorphism verifier + negative-control mutation tests. |
| [`README.md`](README.md) | This referee guide and reproduction instructions. |

---

## One-Command Verification

Requires only **Python 3.10+** (standard library only; zero external dependencies).

```bash
# Default referee suite (~4.5s):
#   - 6 negative-control mutation tests (asserts verifier catches collisions, swaps, shape mismatches, cycles, loops)
#   - Exhaustive ALL C_0 sequences for n = 2..9 (5,914/5,914 decompositions + step-by-step invariants (I1)-(I6))
#   - 10 adversarial large-n sequences up to n = 100 (exercising EVERY branch: A, B1({1,2}), B1({2}), B2a, B2b, B3, C1, C2, C3)
#   - 100 reproducible random C_0 trials (seed 20261230; n = 20x40, 50x40, 100x20)
python submission/verify_theorem1.py

# Also cross-check ALL 6,024 decompositions (~12s) against the repository's independent golden verifier (verify/independent_checker.py, locked to data/743.lean):
python submission/verify_theorem1.py --cross-check

# Print the explicit step-by-step worked trace for stacked balanced S(p,0,p) at n = 7 (including the degree-2 multi-vertex swap at m = 7):
python submission/verify_theorem1.py --trace-n7

# Quick smoke check (~0.5s) or custom order/seed:
python submission/verify_theorem1.py --quick
python submission/verify_theorem1.py --n 150 --seed 743
```

---

## Broader Research Repository

This submission is extracted from the broader research repository in the parent directory:
- [`../RESEARCH.md`](../RESEARCH.md) — Overall project status, verified results, and open frontier.
- [`../lit/SURVEY.md`](../lit/SURVEY.md) — Citation-verified literature survey through December 2026.
- [`../data/743.lean`](../data/743.lean) — Authoritative Lean 4 formal statement of Erdős Problem #743 (`google-deepmind/formal-conjectures`).
- [`../verify/independent_checker.py`](../verify/independent_checker.py) — Independent golden packing/decomposition verifier (`1,093` positive & negative controls).
- [`../theory/RAINBOW_THEORY.md`](../theory/RAINBOW_THEORY.md) — Complete barrier & duality monograph (Quadratic Pile-Up Theorem, Two-Matching Lemma 6, Universal $|I_3|$ identity, and exact obstructions for general $S(p,q,r)$ and diameter $\le 4$ trees).
