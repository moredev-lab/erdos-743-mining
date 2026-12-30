# Erdős Problem #743 — Zero-Gap $O(n^2)$ Packing of ALL $\le 3$-Internal Trees ($\mathcal{T}_3$) & All-$n$ Stacked Balanced 3-Hub Triple Stars

This directory contains a self-contained, referee-ready EPAD submission package for **Erdős Problem #743** (Gyárfás's Tree Packing Conjecture, 1976), proving deterministic $O(n^2)$ packing for **ALL trees with at most $3$ internal vertices ($\mathcal{T}_3$)** with **zero parameter gap** (`Theorem D`, $M_0 = 11{,}024$) and **unconditional all-$n \ge 2$ packing** for stacked balanced $3$-hub triple stars (`Corollary A'`).

> **Companion Submission (`../submission/`):** Our earlier package [`submission/PAPER.md`](../submission/PAPER.md) (Theorem 1) proved unconditional **all-$n \ge 2$** packing for the subclass $\mathcal{C}_0 \subsetneq \mathcal{T}_3$ of zero-middle triple stars $S(p, 0, r)$ ($q = 0$, $\le 2$ support vertices). This package (`submission_t3/`) breaks the $q = 0$ barrier completely, covering **arbitrary $p, q, r \ge 0$** (every tree in $\mathcal{T}_3$, including all balanced $3$-hub triple stars $S(m, m, m)$ with linear maximum degree $\Delta = \Theta(n)$).

---

## Main Results

Let $\mathcal{T}_3$ be the class of **all trees with at most $3$ internal vertices**:
- **Stars** $S_k$ ($k \ge 2$),
- **Double stars** $D(a, b)$ ($k \ge 4$, $a \ge b \ge 1$, $a + b = k - 2$), and
- **All triple stars** $S(p, q, r)$ ($k \ge 5$, $p \ge r \ge 1$, $q \ge 0$, $p + q + r = k - 3$).

For $\alpha \in (\frac{1}{3}, \frac{1}{2}]$, write $\mathcal{B}_3(\alpha) := \{S(p, q, r) : \max(p, q, r) \le \alpha(k - 3)\}$.

| Result | Scope & Exact Threshold | Base Requirement |
|---|---|---|
| **Corollary A'** | **Unconditional, ALL $n \ge 2$:** stacked balanced $3$-hub triple stars $T_k = S(\lfloor\frac{k-1}{3}\rfloor, \lfloor\frac{k-2}{3}\rfloor, \lfloor\frac{k-3}{3}\rfloor)$ ($k \ge 6$; $K_2, S_3, P_4, P_5$ for $k \le 5$). | None (all $43$ finite bases $n = 2..44$ explicitly constructed & verified). |
| **Theorem A** | Arbitrary $\alpha$-balanced triple stars $\mathcal{B}_3(\alpha)$ for $\alpha \in (\frac{1}{3}, \frac{1}{2})$, $m \ge m_0(\alpha) = \lceil\frac{6.5 - 4\alpha}{0.5 - \alpha}\rceil$ (explicitly $m_0(0.35) = 34$, $m_0(0.40) = 49$). | Any $2$-degenerate $K_m$ with $L(T_k) \ge k - 3$ ($k \ge 5$). |
| **Theorem B** | Arbitrary balanced triple stars $\mathcal{B}_3(\frac{1}{2})$ (arbitrary $q_k \in [0, \frac{k-3}{2}]$) for all $n \ge m \ge 324$, $n \equiv m \pmod 2$. | Any $2$-degenerate birth-compliant base $K_m$ (e.g., star prefix $S_2 \oplus \dots \oplus S_{324}$). |
| **Zero-Gap Theorem D** | **ALL $\mathcal{T}_3$ (zero gap, arbitrary interleaving, zero star padding after $m$, zero root-degree bound):** every continuation $T_{m+1}, \dots, T_n \in \mathcal{T}_3$ for all $n \ge m \ge M_0 = 11{,}024$ (packing the $n - 11{,}024 = (1 - o(1))n$ largest trees, plus $n$-chromatic transfer via Gyárfás 2014). | Any compliant base $K_m$ ($m \ge 11{,}024$, e.g., star prefix $S_2 \oplus \dots \oplus S_{11024}$). |

All four theorems construct the exact decomposition deterministically in **$O(n^2)$ time with zero backtracking**. Closing arbitrary small prefixes $T_2, \dots, T_{11024} \in \mathcal{T}_3$ (without a fixed-size compliant base $K_m$) remains open and is documented transparently in `PAPER.md`.

---

## Contents of `submission_t3/`

| File | Description |
|---|---|
| [`PAPER.md`](PAPER.md) | Self-contained, referee-proof mathematical paper: exact statements, novelty table, complete proofs of Theorem A, Corollary A', Theorem B, and Zero-Gap Theorem D (via 2-Vertex Multi-Degree Split-Swap, Two-Matching Lemma, 2-degenerate spine graphs, exact 5-class partition $\{\mathcal{D}, \mathcal{B}, \mathcal{Q}, \mathcal{P}_Q, \mathcal{P}_R\}$, and Simultaneous 5-Buffer Skip-Over). |
| [`EPAD_SUBMISSION.md`](EPAD_SUBMISSION.md) | Ready-to-submit summary formatted for [`erdosproblemaday.com/submit`](https://erdosproblemaday.com/submit) (`Problem #743`, Claim Type `PARTIAL`). |
| [`verify_theorem_d.py`](verify_theorem_d.py) | Standalone, zero-dependency Python 3 verifier (standard library + exact `fractions.Fraction` arithmetic only) covering all algebraic thresholds, all $43$ Corollary A' finite bases, verbatim Theorems A & B, all Theorem D pair/reduction lemmas, and end-to-end Simultaneous 5-Buffer Skip-Over replays. |
| [`README.md`](README.md) | This referee guide and one-command verification instructions. |

---

## One-Command Verification

Requires only **Python 3.10+** (standard library only; zero external dependencies).

```bash
# Default standalone referee suite (~3.3s, fixed seed 20261230):
#   - Suite 1: 6/6 negative-control mutation tests (collision, swap, shape mismatch, missing edge, cycle C_3, loop)
#   - Suite 2: Exact fractions.Fraction threshold & polynomial proofs:
#              Thm A m_0(0.35)=34, m_0(0.40)=49; Thm B m_0=324 (+m=323 direct);
#              Thm D M_0=11,024 (h=217, 11,023 fails, 0 floor-dips across [11,024, 15,000])
#   - Suite 3: All 43 finite Corollary A' bases n=2..44 (max_degen=2) + verbatim Thm A(0.35)
#              K_42->K_120 (min|H|=30) & K_43->K_119 (min|H|=33) + Thm A(0.40) K_50->K_66 + Thm B K_324->K_332
#   - Suite 4: Theorem D building blocks — L9 (30), L12 (108), L13a (108), L13b (12, hitting R1, R2[c_0=c_1 & diff], R3),
#              L14 parity-safe reductions (37,884) + adversarial Class B Case 1 split-peel (m'=30, s=3)
#   - Suite 5: 10 end-to-end Simultaneous 5-Buffer Skip-Over replays (K_42->K_75, max_r=5, ALL ranks s=0..4,
#              ALL 5 classes, c_0=c_1, Class B split-peel, reservoir {1,2}; 203 intermediate + 10 final decompositions)
python submission_t3/verify_theorem_d.py

# Also 100% cross-check ALL 518/518 verified decompositions (~11.3s, zero skips)
# against the repository's independent golden verifier (verify/independent_checker.py, locked to data/743.lean):
python submission_t3/verify_theorem_d.py --cross-check
```

---

## Repository Links

- Repository: [`https://github.com/moredev-lab/erdos-743-mining`](https://github.com/moredev-lab/erdos-743-mining)
- Paper: [`submission_t3/PAPER.md`](https://github.com/moredev-lab/erdos-743-mining/blob/main/submission_t3/PAPER.md)
- Verifier: [`submission_t3/verify_theorem_d.py`](https://github.com/moredev-lab/erdos-743-mining/blob/main/submission_t3/verify_theorem_d.py)
- Companion Theorem 1 ($\mathcal{C}_0$, all $n \ge 2$): [`submission/`](https://github.com/moredev-lab/erdos-743-mining/tree/main/submission)
- Formal problem statement: [`data/743.lean`](https://github.com/moredev-lab/erdos-743-mining/blob/main/data/743.lean)
- Independent golden verifier: [`verify/independent_checker.py`](https://github.com/moredev-lab/erdos-743-mining/blob/main/verify/independent_checker.py)
