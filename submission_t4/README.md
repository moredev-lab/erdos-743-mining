# Erdős Problem #743 — Zero-Gap $O(n^2)$ Packing of ALL Diameter $\le 4$ Trees with $\le 4$ Internal Vertices ($\mathcal{T}_4^{(2)}$) & Balanced $4$- and $5$-Internal Depth-$2$ Trees

This directory contains a self-contained, referee-ready EPAD submission package for **Erdős Problem #743** (Gyárfás's Tree Packing Conjecture, 1976), proving deterministic $O(n^2)$ packing for **ALL diameter $\le 4$ trees with at most $4$ internal vertices ($\mathcal{T}_4^{(2)}$)** with **zero parameter gap** (`Theorem 1`), **explicit balanced quadruple stars** ($4$ internal vertices, $q = 0$, $M_0 = 35{,}192$, `Theorem 2`), and **balanced $4$-way depth-$2$ trees** ($5$ internal vertices, $q = 0$, `Theorem 3`).

> **Companion Submissions (`../submission/` and `../submission_t3/`):**
> - [`submission/`](../submission/PAPER.md) (Theorem 1) proved unconditional all-$n \ge 2$ packing for zero-middle triple stars $\mathcal{C}_0 \subsetneq \mathcal{T}_3$ ($q = 0$, $\le 2$ support vertices).
> - [`submission_t3/`](../submission_t3/PAPER.md) (Zero-Gap Theorem D & Corollary A') broke the $q = 0$ barrier across all $\le 3$-internal trees $\mathcal{T}_3$ ($M_0 = 11{,}024$) and proved all-$n \ge 2$ packing for stacked balanced triple stars.
> - **This package (`submission_t4/`)** breaks the $\le 3$-internal-vertices barrier completely, establishing zero-gap packing across **ALL diameter $\le 4$ trees with $\le 4$ internal vertices ($\mathcal{T}_4^{(2)}$)** and breaking further to **$5$ internal vertices ($B_4(k)$, $q = 0$)** with linear maximum degree $\Delta = \Theta(n)$ and zero root-degree restriction.

---

## Main Results

Let $\mathcal{T}_4^{(2)}$ be the class of **all diameter $\le 4$ (depth $\le 2$) trees with at most $4$ internal vertices**:
- **Stars** $S_k$ ($k \ge 2$),
- **Double stars** $D(a, b)$ ($k \ge 4$),
- **All triple stars** $S(p, q, r)$ ($k \ge 5$), and
- **All quadruple stars** $S(q; p_1, p_2, p_3)$ ($k \ge 7$, $p_1 \ge p_2 \ge p_3 \ge 1$, $q \ge 0$, $q + p_1 + p_2 + p_3 = k - 4$).

Let $B_t(k) = S(0; \lceil\frac{k-1-t}{t}\rceil, \dots, \lfloor\frac{k-1-t}{t}\rfloor)$ denote the balanced $t$-way depth-$2$ tree ($t + 1$ internal vertices, $q = 0$).

| Result | Scope & Threshold | Key Mechanism |
|---|---|---|
| **Theorem 1** (Zero-Gap $\mathcal{T}_4^{(2)}$) | **ALL $\mathcal{T}_4^{(2)}$ (zero $\Delta_3$-gap, zero root-degree bound, arbitrary interleaving, zero star padding after $m$):** every continuation $T_{m+1}, \dots, T_n \in \mathcal{T}_4^{(2)}$ from star prefix $K_{M_0}$ (or any compliant $K_m$, $m \ge M_0$) packs the $(1 - o(1))n$ largest trees deterministically in $O(n^2)$ time. | 10-Family Exact $\Delta_3$ Cover ($\eta = \frac{1}{2000}$, birth $\le 0.385 < 0.39$), Markov Spine Filter ($D_0 = 3{,}000$), Raw 6-Clique Exchangeability + $5 \times 5$ Circulant $K_5$-Universal 1-Table Mode Rule, Asymmetric Raw Venn, Unified `5b` Micro-Corners, Streaming Carathéodory–Birkhoff Joint Block Rounding ($\le 590$, zero shared-$A$ collisions) + Active-Color Exclusion $C_{\mathrm{forb}}$, Universal $3$-Reservoir Chebyshev Leftovers. |
| **Theorem 2** (Explicit $B_3(k)$) | **Balanced quadruple stars $B_3(k)$ ($4$ internal vertices, $q = 0$):** explicit elementary threshold **$M_0 = 35{,}192$** (no hypergraph Ramsey — uses only $R(3, 9) \le 45$!). | Exact $3 \times 6$ Cyclic $K_3$ across all $3$ residues $m \pmod 3$ + Sharpened Universal $3$-Subset Venn ($N \ge 45$) + exact rational excess $\frac{1}{48}M^2 - \frac{50}{3}M + \frac{21}{16}$. |
| **Theorem 3** ($5$-Internal $B_4(k)$) | **Balanced $4$-way depth-$2$ trees $B_4(k)$ ($5$ internal vertices, $q = 0$):** deterministic $O(n^2)$ packing from any compliant base $K_m$ ($m \ge M_0(4)$). | Exact $4 \times 7$ Cyclic $K_4$ + Order-$4$ Graeco-Latin Square ($1$ host hub/channel, load $\frac{1}{4}m$) + Universal $4$-Subset Venn via two exact quartic identities ($943^2 > 260^2 \cdot 13$). |
| **Corollary 1** ($n$-Chromatic Transfer) | Automatic transfer of Theorems 1–3 to every $n$-chromatic host graph. | Gyárfás (2014) homomorphic pullback. |

All three theorems are constructive and deterministic ($O(n^2)$ time, zero backtracking). Arbitrary small prefixes $T_2, \dots, T_{M_0}$ and unbounded-$t$ depth-$2$ trees remain open and are documented transparently in `PAPER.md`.

---

## Contents of `submission_t4/`

| File | Description |
|---|---|
| [`PAPER.md`](PAPER.md) | Self-contained, publication-grade mathematical paper with exact statements, verified literature & novelty comparison, and complete proofs of Theorems 1–3 and Corollary 1. |
| [`EPAD_SUBMISSION.md`](EPAD_SUBMISSION.md) | Copy-paste ready submission formatted for [`erdosproblemaday.com/submit`](https://erdosproblemaday.com/submit) (`Problem #743`, Claim Type `PARTIAL`). |
| [`verify_theorem_7b.py`](verify_theorem_7b.py) | Standalone, zero-dependency Python 3 verifier (stdlib only, **zero floating-point constants in the AST**, 100% exact `int` / `fractions.Fraction` arithmetic) covering all 5 referee suites. |
| [`README.md`](README.md) | This referee guide and one-command verification instructions. |

---

## One-Command Verification

Requires only **Python 3.10+** (standard library only; zero external dependencies).

```bash
# Default standalone referee suite (~11.5s, fixed seed 20261230, 0 float constants in AST):
#   - Suite 1: 6/6 negative-control mutation tests (collision, out-of-range, shape mismatch,
#              missing K_n edge, induced cycle C_3, self-loop)
#   - Suite 2: Exact integer/Fraction algebraic, cover & threshold proofs:
#              Lemma 1 cover at eta=1/2000 (0/223,872 on N=200 + 0/500,500 on N=4000 micro-collar,
#              max birth 19/50 = 0.380 <= 0.385); Lemma 2 IE bounds [96,44,18,6,1] & H'' > 1/210;
#              Lemma 3 SOS + asymmetric (7/1000, 3/1000) drops (1.096>1.080, 0.732>0.720, |I|>=0.051);
#              Lemma 4 exact 1/16 bound + hypergeometric neg. correlation + 6/6 live 3-reservoir replays;
#              Theorem 2 exact M_0=35,192 (35,191 fails, 35,192..40,000 pass, rational crossing at 35,203);
#              Theorem 3 both exact Quartic Identities (943^2 > 260^2*13);
#              Theorem 1 exact 17/5000 excess + 50/50 Streaming Caratheodory-Birkhoff Joint Block Rounding
#              runs across ALL layouts (2,242,022 multi-hub steps, 0 collisions, max_rem=216.00<=510,
#              max_err=5.27<=80, max_dev=216.00<=590, max_bits=75)
#   - Suite 3: Live constructive replays of Theorems 2 & 3:
#              Cyclic K_3 ALL 3 mod-3 residues (15 steps, K_18..20 -> K_33..35)
#              & Cyclic K_4 Graeco-Latin ALL 4 mod-4 residues (12 steps, K_20..23 -> K_32..35)
#   - Suite 4: All 10 Theorem 1 families + s-leaf peeling:
#              K5-Univ (35-edge blueprint, 1-table rule, K_40->K_60), A2-Core (12/12 loose matchings, K_40->K_56),
#              1a/1b, Z+, 5a, unified Lemma 10 5b (6/6 fixed tables + 8/8 live replays down to p1=0.60, q=0, p3=1),
#              5c/5d/5e, & 35/35 s-leaf peeling (s=0..6 across all 5 multi-step engines)
#   - Suite 5: End-to-end mixed T_4^(2) Multi-Buffer Skip-Over + Active-Color Exclusion (C_forb)
#              + 3-Reservoir replay K_55 -> K_95 (40/40 interleaved trees, 19 flushes, 3 reservoir leftovers,
#              verified at every intermediate flush + final K_95)
python submission_t4/verify_theorem_7b.py

# Also 100% cross-check ALL 72/72 full K_n packings (~11.3s, ZERO silent skips)
# against the repository's independent golden verifier (verify/independent_checker.py, locked to data/743.lean):
python submission_t4/verify_theorem_7b.py --cross-check

# Optional custom RNG seed for Suite 2 & Suite 5:
python submission_t4/verify_theorem_7b.py --seed 42
```

---

## Repository Links

- Repository: [`https://github.com/moredev-lab/erdos-743-mining`](https://github.com/moredev-lab/erdos-743-mining)
- Paper: [`submission_t4/PAPER.md`](https://github.com/moredev-lab/erdos-743-mining/blob/main/submission_t4/PAPER.md)
- Verifier: [`submission_t4/verify_theorem_7b.py`](https://github.com/moredev-lab/erdos-743-mining/blob/main/submission_t4/verify_theorem_7b.py)
- Companion Theorem D ($\mathcal{T}_3$, $M_0 = 11{,}024$) & Corollary A': [`submission_t3/`](https://github.com/moredev-lab/erdos-743-mining/tree/main/submission_t3)
- Companion Theorem 1 ($\mathcal{C}_0$, all $n \ge 2$): [`submission/`](https://github.com/moredev-lab/erdos-743-mining/tree/main/submission)
- Formal problem statement: [`data/743.lean`](https://github.com/moredev-lab/erdos-743-mining/blob/main/data/743.lean)
- Independent golden verifier: [`verify/independent_checker.py`](https://github.com/moredev-lab/erdos-743-mining/blob/main/verify/independent_checker.py)
