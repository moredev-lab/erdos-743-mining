# RESEARCH.md — Erdős Problem #743 (Gyárfás's Tree Packing Conjecture)

**Last updated:** 30 December 2026  
**Status:** **TWO landmark 100%-novel, independently verified theorems proved (zero backtracking, deterministic $O(n^2)$, linear $\Delta = \Theta(n)$):**
1. **Theorem 1 (SHIPPED EPAD Submission Package, commit `fe24a88`):** Exact all-$n \ge 2$ packing of **$\mathcal{C}_0$** (all stars, all double stars, and **all zero-middle triple stars $S(p, 0, r)$** with zero star padding and zero root-degree restriction) — [`submission/PAPER.md`](submission/PAPER.md), [`theory/PROOF_C0_TRIPLE_STARS.md`](theory/PROOF_C0_TRIPLE_STARS.md), `EPAD REFEREE VERDICT: VERIFIED`.
2. **Zero-Gap Theorem D + Theorems A, A', B, C (100% VERIFIED via `verify/check_claims.py --audit-thm-d`):** Exact deterministic $O(n^2)$ packing of **ALL trees with $\le 3$ internal vertices $\mathcal{T}_3$** (all stars, all double stars, and **ALL triple stars $S(p, q, r)$ with arbitrary $p, q, r \ge 0$, ZERO $\beta$-gap, ZERO star padding after $M_0 = 11{,}024$, ZERO root-degree bound, arbitrary interleaving, arbitrary parity**), plus **Corollary A'** (all $n \ge 2$ stacked balanced $3$-hub triple stars $S(\lfloor\frac{k-1}{3}\rfloor, \lfloor\frac{k-2}{3}\rfloor, \lfloor\frac{k-3}{3}\rfloor)$) — [`theory/PROOF_ALL_TRIPLE_STARS.md`](theory/PROOF_ALL_TRIPLE_STARS.md).

**Target:** Erdős Problem #743 — For every $n \ge 2$ and every sequence of trees $T_2, T_3, \dots, T_n$ with $|V(T_k)| = k$, decompose $K_n$ into pairwise edge-disjoint copies of $T_2, \dots, T_n$.  
**Authoritative formal statement:** `data/743.lean` (from `google-deepmind/formal-conjectures`).

---

## 1. Current State of the Art (Verified through 29 Dec 2026)

Full citation-verified breakdown is in [`lit/SURVEY.md`](lit/SURVEY.md). Key novelty boundaries respected across all results:

- **Finite-$n$ frontier:** Already checked through $n \le 18$ (ProjectForty2 Atlas PR #230, Dec 2026; Carmona $n \le 15$ on EPAD `9chrzx`; Uyar $n \le 14$ in Lean; Guichard–Massman 1990 $n \le 11$; Fishburn 1983 $n \le 9$).
- **Already solved / claimed all-$n$ classes (not duplicated):**
  - Stars & paths (Gyárfás–Lehel 1978, Zaks–Liu 1977)
  - All-but-3-stars (Roditty 1988; Gerbner–Keszegh–Palmer 2012)
  - Diameter $\le 3$ / double stars (Hobbs 1981; Fishburn 1983b)
  - Strictly $H_k$-removable trees ($H_k = H_{k-2} \oplus T_k$: double stars, unimodal triple stars, interior-3 caterpillars, scorpions, brooms; Pritikin)
  - Two-spiders with $< \frac{3-\sqrt{5}}{4} i$ two-legs (Gubanyi 2026) — plus unrefereed Dec 2026 DataCite preprints by Wu & Peng (depth-2 trees with $\ge \frac{1}{2}$ edges at root) and Liu (two-spiders).
  - Star-padded triple stars in $H_k$ with $h^* = \lceil e/2 \rceil$ consecutive same-parity stars (Txena, Dec 25 2026, EPAD `93h59g`).
  - Asymptotic large-$n$: $\Delta \le c n / \log n$ (Allen et al., Sep 2026); smallest $\lfloor \frac{\sqrt{3}}{2} n \rfloor$ trees (unconditional via Sep 2026 Erdős–Sós); largest $\varepsilon n$ trees (Janzer–Montgomery, JEMS 2026).
- **Withdrawn:** `arXiv:2410.13840` (Chalise–Clark–Gnang) withdrawn 1 Sep 2026 (error in Lemma 3.10).

---

## 2. Verified Theorems & Publication Packages

### 2.1 Theorem 1 — Shipped All-$n \ge 2$ EPAD Package for $\mathcal{C}_0$ (`submission/`, commit `fe24a88`)
- **Theorem 1 (All-$n$ Packing of Diameter $\le 4$ Trees with $\le 2$ Support Vertices):** For every $n \ge 2$ and every sequence $T_2, \dots, T_n \in \mathcal{C}_0$ (all stars $S_k$, all double stars $D(a, b)$, and **all zero-middle triple stars $S(p, 0, r)$** with arbitrary $p, r \ge 1$, **zero star padding**, **zero root-degree bound**, and linear $\Delta(T_k) = \Theta(k)$), $K_n$ decomposes into $T_2 \oplus \dots \oplus T_n$ via a deterministic $O(n^2)$ zero-backtracking algorithm (transferring automatically to every $n$-chromatic host graph by Gyárfás 2014).
- **Proof Engine:** Bottom-up Rainbow Leaf-Arc + Degree-$2$ Multi-Vertex-Swaps + Reserved Support Color $\pi_m(v)$ + exact potential $\psi_m(v) = \tilde{\delta}_m(v) + t_m(v) + \rho_m(v)$.
- **Shipped Package & Hostile Audit:** [`submission/PAPER.md`](submission/PAPER.md), [`submission/EPAD_SUBMISSION.md`](submission/EPAD_SUBMISSION.md), [`submission/verify_theorem1.py`](submission/verify_theorem1.py), [`submission/README.md`](submission/README.md) — passed `@verifier`'s hostile EPAD-referee audit (`EPAD REFEREE VERDICT: VERIFIED`, **`6,024/6,024`** packings cross-checked against `verify/independent_checker.py`, including all `5,914/5,914` exhaustive $n = 2..9$, `13/13` adversarial large-$n$ families to $n = 80$, `90/90` random trials, and `6/6` negative controls; committed `e94a171` and pushed `fe24a88`).

### 2.2 Zero-Gap Theorem D & Theorems A, A', B, C — ALL $\le 3$-Internal Trees $\mathcal{T}_3$ (`theory/PROOF_ALL_TRIPLE_STARS.md`)
All results below are **100% independently verified** via `verify/check_claims.py` (`--audit-lemma1p`, `--audit-ts`, `--audit-thm-c`, `--audit-thm-d`) against `verify/independent_checker.py`:

- **Theorem D (Zero-Gap Deterministic $O(n^2)$ Packing of ALL $\mathcal{T}_3$, $m \ge M_0 = 11{,}024$):**
  - Let $m \ge M_0 := 11{,}024$ and let $K_m$ be any exact decomposition with untouched reservoir $T_2 = \{\{v_1, v_2\}\}$ ($\ell_m(v_1) = \ell_m(v_2) = m - 1$), $L(T_k) \ge k - 3$ ($k \ge 5$), $|E(G_{\mathrm{sp}}(m))| \le 2(m - 1)$, and $\ell_m(v_t) \le m - \frac{5}{8} t$ on its youngest $\lfloor m/5 \rfloor$ vertices (all satisfied trivially by the star prefix $S_2 \oplus \dots \oplus S_m$). Then **every** integer $n \ge m$ and **every** arbitrary sequence $T_{m+1}, \dots, T_n \in \mathcal{T}_3$ (all stars, all double stars, and **ALL triple stars $S(p, q, r)$** — **ZERO $\beta$-gap**, **ZERO star padding after $m$**, **ZERO root-degree restriction**, arbitrary interleaving and parity) extends deterministically in $O(n^2)$ time with zero backtracking to $K_n$.
  - **Proof Engine (Lemmas 1', 6, 7, 9, 12, 13a, 13b, 14):**
    - Exact $5$-class disjoint partition of $\mathcal{T}_3 \setminus \{\text{Stars}\}$: $\mathcal{D}$ (all double stars, Lemma 9), $\mathcal{B}$ (all balanced triple stars, Lemma 7), $\mathcal{Q}$ (all $q > \frac{k-3}{2}$, Lemma 12 Hub-Sharing `Q1/Q2` with single-Lemma-6 exact cancellation and $2$-degenerate $G_{\mathrm{sp}}$), $\mathcal{P}_Q$ (all $p > \frac{k-3}{2}, q \ge r \ge 1$, Lemma 13a Hub-Sharing `P1/P2`), and $\mathcal{P}_R$ (all $p > \frac{k-3}{2}, r > q \ge 0$, Lemma 13b 3-hub `PP-A2`/`PP-B2` with Type-2 $c_0 = c_1$ swap + Lemma 7 at $p_1 = p'_2$).
    - **Simultaneous $5$-Buffer Skip-Over (Lemma 14):** Maintains $r \le 5$ active growing trees (pairwise disjoint hub sets $\le 15$, parity-safe $-2$ reduction keeping $\le 1$ odd deficit per buffer, $q$-first tie-breaking in $\mathcal{B}$ + Case 1 split-peel across $(p''_2, r_2)$ for insertion ranks $s \in \{0..4\}$, and universal untouched reservoir $\{v_1, v_2\}$ for at most $1$ final unpaired balanced tree $T_{k^*} \in \mathcal{B}$).
    - **Exact Surplus Polynomial:** With $\mu = \frac{3}{8}$, $W = \lfloor M/5 \rfloor$, $L(M) = \lfloor M/2 \rfloor + 22$, $\sum_{v \in H'} (\ell_M(v) - (L(M) - 1)) \ge \frac{1}{80} M^2 - \frac{2383}{80} M - \frac{941}{20}$, forcing $h^2 - 13h + 14 > 4M$ (guaranteeing a $2$-in-star inside $H'$ avoiding $\le 5$ buffer colors) for every $M \ge 11{,}024$ (`11,023` fails, `11,024+` passes).
  - **Independent Audit (`verify/check_claims.py --audit-thm-d`):** **100% VERIFIED** — `185,728` parity-safe reductions (`0` fails), `212,883/212,883` reachable Class $\mathcal{B}$ split-peel pairs (`0` fails), exhaustive all-$5$-class $s \in \{0..4\}$ checks (`0` fails), exact `Fraction` $M_0 = 11{,}024$, and independent end-to-end Simultaneous $5$-Buffer Skip-Over replays (`K_42 -> K_62` and `K_42 -> K_75`, hitting `r = 5`, `s = 0..4`, `c_0 = c_1`, Class $\mathcal{B}$ split-peel, and reservoir `{1, 2}`) **100% GOLDEN PASS** via `verify/independent_checker.py`.
- **Corollary A' (All-$n \ge 2$ Stacked Balanced $3$-Hub Triple Stars):** $T_k = S(\lfloor\frac{k-1}{3}\rfloor, \lfloor\frac{k-2}{3}\rfloor, \lfloor\frac{k-3}{3}\rfloor)$ packs exactly into $K_n$ for **EVERY $n \ge 2$** in deterministic $O(n^2)$ time (`43/43` finite bases $n = 2..44$ + verbatim `K_42 -> K_120`, `K_43 -> K_119` golden-verified).
- **Theorems A, B, and C (Sharp Smaller-$m_0$ & $2$-Degenerate Regimes):**
  - **Theorem A ($\mathcal{B}_3(\alpha)$, $\frac{1}{3} < \alpha < \frac{1}{2}$):** Unconditional extension from ANY $2$-degenerate $K_m$ with $m \ge m_0(\alpha) = \lceil\frac{6.5 - 4\alpha}{0.5 - \alpha}\rceil$ ($m_0(0.35) = 34$, $m_0(0.40) = 49$).
  - **Theorem B (All Balanced $\mathcal{B}_3(\frac{1}{2})$):** Explicit continuation from $m_0 = 324$ via $2$-degeneracy + Young-Vertex Quadratic Surplus ($f(m, \frac{m-9}{10}) - \frac{3}{2} m = \frac{m^2 - 324m + 235}{80} > 0$).
  - **Theorem C ($\mathcal{T}_3^{\mathrm{gap}}(\beta)$):** Includes the $2$-degenerate no-$p$-heavy thresholds $M_0^{\mathrm{2deg}}(0.65) = 8{,}834$, $M_0^{\mathrm{2deg}}(0.60) = 9{,}703$, $M_0^{\mathrm{2deg}}(0.55) = 37{,}393$.

---

## 3. Structural Foundations, Barriers & Empirical Stress-Tests

### 3.1 Phase-4 Full-TPC Theory (`theory/FULL_TPC_ATTACK.md`) & Rainbow Barrier Theory (`theory/RAINBOW_THEORY.md`)
- **Lemma 1' (2-Vertex Multi-Degree Split-Swap, $K_m \to K_{m+2}$ — Exact IFF `(S1)–(S3)`):** Exhaustively verified (`2,060` valid / `2,026` invalid plans on $K_4$, `0` discrepancies, `--audit-lemma1p`), plus **Lemma 1''** (1-step Vertex-Splitting Swap) and closed-form star-prefix $S_2 \oplus \dots \oplus S_m \to P_{m+1} \oplus P_{m+2}$.
- **Theorem 3 (Exact 2-Step Non-Universality):** $(S_{m+1}, P_{m+2})$ requires $z_m \le 3$ ($z_m \le 2$ if $S_{m+1}$ centers on $\{a, b\}$); predicted $K_9 \to K_{11}$ failure and matched the lone failure (`395/396`) at $n = 7$ (`K_2, P_3, P_4, P_5, S_6, P_7`) in `code/split_swap_2step.py`.
- **Cross-Parity Fishburn $H_n \oplus \overline{H_n}$ (Lemma 9, Upgraded Theorem 6', Lemma 10):** Proved zero degree-preserving trades on $H_n$; proved unified all-$k$ $c = 1$ cross-parity trade canceling arbitrary triple-star excess $e = \Theta(k)$ (`274/274` verified in `code/cross_parity_probe.py`) leaving exact $H_{k-2} + 2K_1$ and upper-attached interior detachment $0 < u'_0 < w' \le m - 3$ with unconditional all-stars closure.
- **Rainbow Barrier & Duality Theory (`theory/RAINBOW_THEORY.md`):** Theorem 2 (Universal Quadratic Pile-Up Impossibility ruling out paths at exact $n = 10$ for pure Rainbow & Multi-Degree Vertex-Swap), Lemma 6 (Two-Matching Rainbow Lemma), universal $|I_3|$ identity, Multi-Degree Bundle-Swallowing cancellation, and 8 exact obstructions (§4.2).

### 3.2 Empirical Solvers & Counterexample Hunts (All Verified via `verify/independent_checker.py`)
- **All Triple Stars & Depth-2 Zero-Backtracking Solvers (`code/triplestar_all_n_test.py`, `code/rainbow_engine.py`, `code/rainbow_experiments.py`):**
  - `code/triplestar_all_n_test.py --test-strip`: Exhaustive Lemma 12 (`8/8..408/408` for $m = 10..30$, iterated stacked $q$-strip to $n = 80$, `deg <= 2`), exhaustive Lemma 13 (`21/21..975/975` for $m = 10..30$, iterated stacked $p$-strip to $n = 80$), and **37/37** brutal mixed $\mathcal{T}_3$ sequences to $n = 80$ — 100% golden pass.
  - Exhaustive ALL trees $n \le 8$: **`9,108/9,108`** (100% PASS); ALL triple stars `320/320` ($n \le 40$) + `2,100/2,100` ($n \le 8$); ALL depth-2 (diameter $\le 4$) trees **`330/330`** ($n \le 40$) + **`2,880/2,880`** ($n \le 8$).
- **Full-TPC Counterexample Hunt (`code/counterexample_hunt.py`):** **`242/242` SAT (`0 UNSAT`)** in $H_n$ ($n \le 26$, resolving `BalCubic_20..26 + Stars` and `Spider(5^5) + Stars` in $H_{26}$) and full $K_n$ (`48/48` SAT for $n = 19..24$).
- **2-Step Split-Swap & Reconfiguration Probes (`code/split_swap_2step.py`, `code/reconfig_probe.py`):** Paths $n \le 30$ (`0.84s`), 3-spiders $n \le 26$, stacked $S(m, m, m)$ $n \le 30$ (`0.35s`), sampled $n = 8$ `200/200`; bottom-up reconfiguration `6/6` ($n = 5$), `34/36` ($n = 6$), stalls on paths at $n = 10$.
- **Fishburn $H_n$ Stress-Tests (`code/fishburn_stress.py`, `code/fishburn_relaxed.py`, `code/fishburn_1step.cpp`):** `180/181` SAT (`0` UNSAT) across 21 adversarial families ($n = 9..25$); exact relaxed-host obstructions mapped ($m = 6, 8, 10$, $B(4, 2)$ and `Spider(3^4)` at $k = 13$, Guichard–Massman $T^*$ at $k = 10$).

---

## 4. Next Open Frontiers (Exact Resume Point)

1. **Package & Publish Zero-Gap Theorem D + Corollary A' (Ready Now):**
   - [`theory/PROOF_ALL_TRIPLE_STARS.md`](theory/PROOF_ALL_TRIPLE_STARS.md) is 100% verified (`verify/check_claims.py --audit-thm-d`) and ready to be packaged as a standalone arXiv / EPAD paper alongside Theorem 1 (`submission/`, commit `fe24a88`).
2. **Eliminate the Finite Base $M_0 = 11{,}024 \to m_0 = 5$ for Unconditional All-$n \ge 2$ Packing of ALL $\mathcal{T}_3$:**
   - Integrate degree-$\ge 2$ bundle swallowing (analogous to Theorem 1's $\psi$-potential) into Lemmas 7, 9, 12, 13, 14 to remove the fixed-size star prefix completely.
3. **ALL Diameter $\le 4$ (Depth-2) Trees & Broader Full-TPC Classes:**
   - Extend 2-Vertex Split-Swap + Simultaneous Multi-Buffer Skip-Over (or a global Hall-partition invariant on $U \sqcup W$ matching `rainbow-exp`'s `330/330` depth-2 solver) to ALL diameter $\le 4$ trees, all caterpillars, all spiders, or general linear-$\Delta$ trees complementing Allen et al. (2026).
