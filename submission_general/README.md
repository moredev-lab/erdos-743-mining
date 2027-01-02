# Erdős Problem #743 — Zero-Gap Deterministic $O_I(n^2)$ Packing for ALL Bounded-Internal-Vertex Trees of Arbitrary Diameter ($\mathcal{T}_I$ for Every Fixed $I \ge 2$)

This directory contains a self-contained, referee-ready EPAD submission package for **Erdős Problem #743** (Gyárfás's Tree Packing Conjecture, 1976), proving **Theorem 1 & Corollary 1** (= Working Draft Theorem G & Corollary G'): **zero-gap deterministic $O_I(n^2)$ packing of ALL trees with at most $I$ internal (non-leaf) vertices of arbitrary diameter $\le I + 1$ ($\mathcal{T}_I$) for EVERY fixed integer $I \ge 2$** — using purely elementary combinatorics (**zero Rosa / zero Ringel / zero MPS21 assumptions!**).

> **Progression of Companion Submissions (`submission/` $\to$ `submission_t3/` $\to$ `submission_t4/` $\to$ `submission_master/` $\to$ `submission_general/`):**
> - [`submission/`](../submission/PAPER.md): Unconditional all-$n \ge 2$ packing for zero-middle triple stars $\mathcal{C}_0 \subsetneq \mathcal{T}_3$ ($q = 0$, $\le 2$ support vertices).
> - [`submission_t3/`](../submission_t3/PAPER.md): Zero-gap packing for all $\le 3$-internal trees $\mathcal{T}_3$ (explicit $M_0 = 11{,}024$) + all-$n \ge 2$ stacked balanced triple stars (`Corollary A'`).
> - [`submission_t4/`](../submission_t4/PAPER.md): Zero-gap packing for all diameter $\le 4$ trees with $\le 4$ internal vertices ($\mathcal{T}_4^{(2)}$), plus explicit $M_0 = 35{,}192$ for $B_3(k)$ and $5$-internal $B_4(k)$.
> - [`submission_master/`](../submission_master/PAPER.md): Zero-gap packing for all bounded-hub **diameter $\le 4$** trees $\mathcal{T}_{t+1}^{(2)}$ for every fixed $t \ge 1$.
> - **This package (`submission_general/`)** **drops the diameter $\le 4$ restriction completely**, settling **ALL trees with at most $I$ internal vertices of arbitrary spine topology and arbitrary diameter $\le I + 1$** ($\mathcal{T}_I$ for every fixed $I \ge 2$) — including $P_I$ caterpillars, long zero-leaf double-brooms $C(p_1, 0^{I-2}, p_2)$ of diameter $I + 1$, subdivided spiders, and arbitrary zero-leaf branching vertices!

---

## Main Results

Let $\mathcal{T}_I$ denote the class of **all trees with at most $I$ internal (non-leaf) vertices** (arbitrary spine tree $S_{\mathrm{int}}(T)$ on $\le I$ vertices, arbitrary diameter $\le I + 1$, arbitrary non-negative leaf counts $p_v \ge 0$ including zero-leaf subdivision and branching vertices $p_v = 0$).

| Result | Scope & Guarantees | Key Mechanism |
|---|---|---|
| **Theorem 1** (All Bounded-Internal Trees $\mathcal{T}_I$ of Arbitrary Diameter) | **Every fixed $I \ge 2$, ALL $\mathcal{T}_I$ (arbitrary diameter $\le I + 1$, arbitrary zero-leaf vertices $p_v = 0$, zero gap, zero root-degree bound, zero star padding after $M_0(I)$, arbitrary interleaving and parity, linear $\Delta(T_k) \ge \lceil(k-1)/I\rceil = \Theta_I(k)$):** from the star prefix $K_{M_0(I)}$ (or any compliant base $K_m$, $m \ge M_0(I)$), every sequence $T_{m+1}, \dots, T_n \in \mathcal{T}_I$ extends deterministically in $O_I(n^2)$ time to an exact decomposition $K_n = T'_2 \oplus \dots \oplus T'_m \oplus T_{m+1} \oplus \dots \oplus T_n$. | Markov Co-Hub Core $H'''$ + $K_{\mathrm{ind}}$ + $(r+1)$-Clique Exchangeability (`Lemma 2`); General-$I$ `(Res-Twin)` $2$-Guard BFS Pre-Order $1$-Step Reservoir (`Lemma 3`); **5-Line Antisymmetric-Shift Theorem + 3-Layer Acyclic Host-Side Zero-Leaf Spine Embedding** (`Lemma 4`); Dual zero-gap $k=2$ $r=2$ + `Cyclic K_3` + 2-Step Multi-Shift Equalization + exhaustive `19/19` forests for $k=4,5,6$ + **Zero-Ringel Symmetric Sidon Forest & Integer $|D_0|$-Regular König–Birkhoff Matrix $M_S = |D_0| f_S$ for ALL $k \ge 7$** (`Lemma 5`, $S_{\mathrm{cap}} \ge 0.1696 - 1/r > 1/7$, $\rho_m \le 37/42 < 8/9$); **Streaming Carathéodory–Birkhoff Joint Block Deficit Schedule** (`Lemma 6`). |
| **Corollary 1** ($(1 - o_I(1))n$ Trees & $n$-Chromatic Host Transfer) | For every fixed $I \ge 2$ and $n \ge M_0(I)$, the $n - M_0(I) = (1 - o_I(1))n$ largest trees in $\mathcal{T}_I$ pack into $K_n$ (with $S_2, \dots, S_{M_0(I)}$) and into **every** $n$-chromatic host graph. | Theorem 1 + Gyárfás (2014) homomorphic pullback. |

The algorithm is completely constructive and deterministic ($O_I(n^2)$ time, zero backtracking, zero randomness, zero Ringel/Rosa/MPS21 assumptions). Eliminating the finite star prefix $K_{M_0(I)}$ and settling unbounded-$I$ classes ($I = \Theta(n)$) remain open and are documented transparently in [`PAPER.md`](PAPER.md).

---

## Contents of `submission_general/`

| File | Description |
|---|---|
| [`PAPER.md`](PAPER.md) | Self-contained, publication-grade mathematical paper with exact statements, verified literature & novelty table, sequential `Lemmas 1–6` matching `verify_general_theorem.py` 1-to-1, and complete proofs of Theorem 1 & Corollary 1. |
| [`EPAD_SUBMISSION.md`](EPAD_SUBMISSION.md) | Copy-paste ready submission formatted for [`erdosproblemaday.com/submit`](https://erdosproblemaday.com/submit) (`Problem #743`, Claim Type `PARTIAL`). |
| [`verify_general_theorem.py`](verify_general_theorem.py) | Standalone, zero-dependency Python 3 verifier (stdlib only, **zero floating-point constants in the AST**, 100% exact `int` / `fractions.Fraction` arithmetic) covering all 5 referee suites. |
| [`README.md`](README.md) | This referee guide and one-command verification instructions. |

---

## One-Command Verification

Requires only **Python 3.10+** (standard library only; zero external dependencies).

```bash
# Default standalone referee suite (~7.1s, fixed seed 20261231, 0 float constants in AST):
#   - Suite 1 (0.00s): 6/6 negative-control mutation tests rejected with tight distinct errors
#                      (collision, out-of-range, AHU shape mismatch, missing K_6 edge + edge count,
#                       induced cycle C_3, self-loop)
#   - Suite 2 (5.65s): Exact int/Fraction verification of Lemmas 4, 5D, 5E, 6(2), and Section 6:
#                      * Lemma 4: 477/477 k=3 spine trees (144 exhaustive I=3..5 + 333 distinct I=6)
#                        + k=4, z=4 branching (I=8, r=5) + k=8 odd-hub Sidon (r=41, s_0=-1)
#                      * Lemma 5D: exhaustive 19/19 forests for k=4,5,6 (r=5,7,9), 507/507 bijections,
#                        exact Stride-Mixture bounds (0.3060/3/4, 0.3631/5/6, 0.3949/7/8)
#                      * Lemma 5E: Greedy Symmetric Sidon (k=7..15, zero 3-APs at 0), 20/20 ALL 6-vertex
#                        forests on prime r=19 (a=(1,7,8), 0 collisions + 20/20 chord matchings),
#                        19/19 spill matchings, 161/161 6-regular Birkhoff decompositions of 6 f_S,
#                        universal exact Fraction bounds for ALL k=7..1,000 (s_m >= 7/44, rho_m <= 37/42 < 8/9,
#                        S_cap >= 106/625 - 1/r > 1/7)
#                      * Multi-shift 2-step residual spill equalization: 5/5 (r in {3, 5, 7, 9, 23})
#                      * Lemma 6(2) & Section 6: 30/30 Streaming Caratheodory-Birkhoff runs with varying
#                        per-tree Delta_i^(u), L=30/60/120 Cramer flatness & 100k->(300k,3M) (878,453 steps;
#                        0 Z_buf collisions, max_dev = 0.07 I^2 Delta_max^3 <= 4 I^2 Delta_max^3, max_bits=46)
#                        + exact rational excess (451/5000, 254/625, 17/5000, 17/2460, 151/30750 > 1/210)
#   - Suite 3 (0.19s): 11 LIVE General-I (Res-Twin) 1-Step BFS Pre-Order packings (Lemma 3):
#                      7 individual arbitrary-diameter classes (P_4, P_6 diam 7, Subdivided 3-star I=7 diam 6,
#                      D(2,2) I=6 diam 5, Binary-tree spine I=7 diam 6) + 4-step consecutive lockstep chain
#   - Suite 4 (0.27s): 24 LIVE k=2 & k=3 packings (Lemmas 5B-5C):
#                      16 dual Case 1/Case 2 k=2, r=2 packings (5B-1 adjacent + 5B-2 separated q=1,2,3 +
#                      side branches + tiny leaves, max_b=0.3258) + 8 k=3 Cyclic K_3 packings
#                      (z=1,2,3 chains diam 5..7 + branching Subdivided 3-star I=7 diam 6, max_b=0.3686)
#   - Suite 5 (0.94s): 22 LIVE k=4..6 Contiguous & k=7 Zero-Ringel Sidon+Birkhoff packings (Lemmas 5D-5E):
#                      16 k=4,5,6 packings (P_4, P_5, P_6, Fork, D(2,2), + z=2 branching at I=6,7,8,
#                      max_b=0.2880) + 6 k=7 (r=19) Sidon+Birkhoff packings (2-batch iter P_7 K_140->K_178,
#                      D(2,2)+u, P_3+P_3+u, I=9 z=2 P_9 diam 10, P_3+P_3+2z diam 8, max_b=0.1789)
python submission_general/verify_general_theorem.py

# Also 100% cross-check ALL 57/57 full K_n packings (~10.9s, ZERO silent skips)
# against the repository's independent golden verifier (verify/independent_checker.py, locked to data/743.lean):
python submission_general/verify_general_theorem.py --cross-check

# Optional custom RNG seed (e.g. --seed 42 or --seed 1, both 57/57 PASS):
python submission_general/verify_general_theorem.py --seed 42
```

---

## Repository Links

- Repository: [`https://github.com/moredev-lab/erdos-743-mining`](https://github.com/moredev-lab/erdos-743-mining)
- Paper: [`submission_general/PAPER.md`](https://github.com/moredev-lab/erdos-743-mining/blob/main/submission_general/PAPER.md)
- Standalone Verifier: [`submission_general/verify_general_theorem.py`](https://github.com/moredev-lab/erdos-743-mining/blob/main/submission_general/verify_general_theorem.py)
- Companion `submission_master/` (all fixed-$t$ diameter $\le 4$ trees $\mathcal{T}_{t+1}^{(2)}$): [`submission_master/`](https://github.com/moredev-lab/erdos-743-mining/tree/main/submission_master)
- Companion `submission_t4/` ($\mathcal{T}_4^{(2)}$, $B_3(k)$ $M_0 = 35{,}192$, $B_4(k)$): [`submission_t4/`](https://github.com/moredev-lab/erdos-743-mining/tree/main/submission_t4)
- Companion `submission_t3/` ($\mathcal{T}_3$, $M_0 = 11{,}024$, Corollary A'): [`submission_t3/`](https://github.com/moredev-lab/erdos-743-mining/tree/main/submission_t3)
- Companion `submission/` ($\mathcal{C}_0$, all $n \ge 2$): [`submission/`](https://github.com/moredev-lab/erdos-743-mining/tree/main/submission)
- Formal problem statement: [`data/743.lean`](https://github.com/moredev-lab/erdos-743-mining/blob/main/data/743.lean)
- Independent golden verifier: [`verify/independent_checker.py`](https://github.com/moredev-lab/erdos-743-mining/blob/main/verify/independent_checker.py)
