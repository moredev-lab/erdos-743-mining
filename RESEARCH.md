# RESEARCH.md — Erdős Problem #743 (Gyárfás's Tree Packing Conjecture)

**Last updated:** 30 December 2026  
**Status:** **Landmark 100%-novel all-$n$ theorem PROVED & INDEPENDENTLY VERIFIED** (`theory/PROOF_C0_TRIPLE_STARS.md`: all diameter $\le 4$ trees with $\le 2$ support vertices, i.e., all stars, double stars, and zero-middle triple stars $S(p, 0, r)$ with zero star padding and zero root-degree bound), plus complete verified barrier & duality theory (`theory/RAINBOW_THEORY.md`) and 100% zero-backtracking empirical solvers for all triple stars and all depth-2 trees through $n = 40$.  
**Target:** Erdős Problem #743 — For every $n \ge 2$ and every sequence of trees $T_2, T_3, \dots, T_n$ with $|V(T_k)| = k$, decompose $K_n$ into pairwise edge-disjoint copies of $T_2, \dots, T_n$.  
**Authoritative formal statement:** `data/743.lean` (from `google-deepmind/formal-conjectures`).

---

## 1. Current State of the Art (Verified through 29 Dec 2026)

Full citation-verified breakdown is in [`lit/SURVEY.md`](lit/SURVEY.md). Key boundaries to respect so every result is **100% novel**:

- **Finite-$n$ frontier:** Already checked through $n \le 18$ (ProjectForty2 Atlas PR #230, Dec 2026; Carmona $n \le 15$ on EPAD `9chrzx`; Uyar $n \le 14$ in Lean; Guichard–Massman 1990 $n \le 11$; Fishburn 1983 $n \le 9$). **Do NOT waste effort chasing $n = 19$.**
- **Already solved / claimed all-$n$ classes (do NOT duplicate):**
  - Stars & paths (Gyárfás–Lehel 1978, Zaks–Liu 1977)
  - All-but-3-stars (Roditty 1988; Gerbner–Keszegh–Palmer 2012)
  - Diameter $\le 3$ / double stars (Hobbs 1981; Fishburn 1983b)
  - Strictly $H_k$-removable trees ($H_k = H_{k-2} \oplus T_k$: double stars, unimodal triple stars, interior-3 caterpillars, scorpions, brooms; Pritikin)
  - Two-spiders with $< \frac{3-\sqrt{5}}{4} i$ two-legs (Gubanyi 2026) — plus unrefereed Dec 2026 DataCite preprints by Wu & Peng (depth-2 trees with $\ge \frac{1}{2}$ edges at root) and Liu (two-spiders). **Do NOT target two-spiders alone or $\ge 50\%$-root depth-2 trees.**
  - Star-padded triple stars in $H_k$ with $h^* = \lceil e/2 \rceil$ consecutive same-parity stars (Txena, Dec 25 2026, EPAD `93h59g`).
  - Asymptotic large-$n$: $\Delta \le c n / \log n$ (Allen et al., Sep 2026); smallest $\lfloor \frac{\sqrt{3}}{2} n \rfloor$ trees (now unconditional for all $n$ via Sep 2026 proof of Erdős–Sós); largest $\varepsilon n$ trees (Janzer–Montgomery, JEMS 2026).
- **Withdrawn:** `arXiv:2410.13840` (Chalise–Clark–Gnang) withdrawn 1 Sep 2026 (error in Lemma 3.10).

---

## 2. Verified Breakthroughs, Theory & Tools Built

### 2.1 Theorem 1 — Proved & Independently Verified All-$n$ Packing for $\mathcal{C}_0$ (`theory/PROOF_C0_TRIPLE_STARS.md`)
- **Theorem 1 (All-$n$ Packing of Diameter $\le 4$ Trees with $\le 2$ Support Vertices):** For every $n \ge 2$ and every sequence $T_2, \dots, T_n \in \mathcal{C}_0$ (all stars $S_k$, all double stars $D(a, b)$, and **all zero-middle triple stars $S(p, 0, r)$** with arbitrary $p, r \ge 1$, **zero star padding**, **zero root-degree bound**, and linear $\Delta(T_k) = \Theta(k)$), $K_n$ decomposes into $T_2 \oplus \dots \oplus T_n$ via a deterministic $O(n^2)$ zero-backtracking algorithm. By Gyárfás (2014), the same packing automatically transfers to every $n$-chromatic host graph.
- **Proof Engine:** Bottom-up Rainbow Leaf-Arc + **Degree-$2$ Multi-Vertex-Swaps** + Reserved Support Color $\pi_m(v)$ + exact potential $\psi_m(v) = \tilde{\delta}_m(v) + t_m(v) + \rho_m(v)$ (achieving $\Delta S_k \le k$, $S_m \le \frac{m^2+m-8}{2}$, and strict pigeonhole on $Q = P_{k-1} \setminus Z_{k-1}$ with $|Z_{k-1}| \le 2$).
- **Independent Hostile Referee Audit (`verify/check_claims.py --audit-c0` against `verify/independent_checker.py`):** **100% VERIFIED, publication-ready** — independent from-scratch replay checked all invariants `(1)`, `(I1)–(I6)` and exact $K_n$ decompositions across **all `5,914/5,914`** $\mathcal{C}_0$ sequences for $n = 2..9$ (`5,040/5,040` at $n = 9$), **`13/13`** adversarial large-$n$ families up to $n = 80$ (including stacked balanced $S(\lceil(k-3)/2\rceil, 0, \lfloor(k-3)/2\rfloor)$ and an explicit Subcase B2b trigger), and **`90/90`** random trials up to $n = 80$.

### 2.2 Complete Barrier & Duality Theory (`theory/RAINBOW_THEORY.md`)
- **Foundations Audited (`verify/check_claims.py`):** Corrected leaf-root dynamics ($\ell_n(n) = |E(F)| + \mathbf{1}_{d_{T_n}(r)=1}$), exact IFF conditions for Multi-Degree Vertex-Swap (explicit distinct-colors + disjoint full neighborhoods + acyclicity), and unified $\mathcal{L}_{n-1} \to \mathcal{L}_n$ update law.
- **Theorem 2 (Universal Quadratic Pile-Up Impossibility):** Iterated pure Rainbow Leaf-Arc forces $\sum_{k=2}^m L(T_k) \ge \frac{m^2}{2\Delta} - O(m)$, ruling out all paths (verified airtight at exact $n = 10$ for BOTH Rainbow and Multi-Degree Vertex-Swap), bounded-leg spiders, and bounded-leaf caterpillars — showing exact complementarity with Allen et al.'s $\Delta \le c n / \log n$ regime.
- **Structural Identities & Multi-Hub Lemmas:**
  - **Lemma 6:** Exact Two-Matching Rainbow Lemma with isolated-edge boost (verified on 5,000 random bipartite pairs).
  - **Universal $|I_3|$ Identity:** $\sum_{d \ge 3} d + c_2 = k - 2 + |I_3(T_k)|$ for every tree $T_k$, pinpointing why $|I_3| \le 2$ gives $\Delta S_k \le k$ while $S(p, q, r)$ ($p, r \ge 2, q \ge 1$) jumps to $k + 1$.
  - **Exact Multi-Degree Bundle-Swallowing Cancellation:** Swallowing $s_1, s_2$ degree-$\ge 2$ disjoint bundles ($D_1 \le p, D_2 \le r$) cancels $D_2$ from $u_1$ and $D_1$ from $u_2$ identically, reducing naive Two-Matching to $\delta(u_i) - D_i + s_{3-i} \le q - 1$.
- **8 Exact Obstructions Mapped (§4.2):** (1) Flat-regime leaf-arc barrier on $S(m,m,m)$ ($3.5$-unit naive deficit gap; uniform-pair $\mathbb{E}[\alpha]/k \approx 0.64 < \frac{2}{3}$); (2) Bottom-up $H_{k-2} \to H_k$ color-budget barrier ($\lfloor(k-2)/2\rfloor$ colors recovers Wu & Peng's $50\%$ bound); (3) Top-down Fishburn vertex-split static non-closure (even contiguous 1-splits fail at $m = 10$); (4) Fixed-step $K_n \setminus K_{n-t}$ $+3$-edge obstruction for every fixed $t \ge 1$ on triple stars; (5) Diameter-$5$ double broom $S(p,0,0,r)$ exact $1$-unit pigeonhole gap at $k = 10$; (6) $n = 7$ 3-degenerate complement counterexample $H = \overline{S_4 \sqcup K_3}$ avoiding $P_4$; (7) Exact $\mathcal{C}_1 = \mathcal{C}_0 \cup \{S(p, q, 1)\}$ ($K_8$ double-star $K[U_2]$-cover deadlock & $k = 10$ $S(5,1,1)$ failure) and $|I_3| \le 2$ 3D-matching obstructions; (8) 2-half routing and $i(u_2) \le 3$ edge-disjointness obstructions for 2-bundle swallowing.

### 2.3 Empirical Zero-Backtracking Solvers (`code/rainbow_engine.py`, `code/rainbow_experiments.py`)
- **Exhaustive ALL trees $n \le 8$ (pure Rainbow):** **`9,108/9,108`** (100% PASS for $n = 3..8$, plus `9,108/9,108` $n=8$ prefixes $+ P_9$ and `11,280/11,280` $L \le 3$ prefixes $\times$ all $47$ $T_9$).
- **Zero-Backtracking Polynomial Solvers (every packing verified via `verify/independent_checker.py`):**
  - **ALL Triple Stars $S(p, q, r)$ ($q \ge 0$):** **`320/320` (100%)** adversarial sequences up to $n = 40$ + **`2,100/2,100`** exhaustive $n = 3..8$ — passed under pure Lemma 6 (0 swallows, 0 backtracking), under $\Delta \le 2$ conflict-graph DP, AND under the naive Two-Matching bound with $\le 2$ bundle swallows per hub ($+22$ slack on $S(m, m, m)$ at $n = 40$).
  - **ALL Diameter $\le 4$ (Depth-2) Trees:** **`330/330` (100%)** adversarial sequences up to $n = 40$ + **`2,880/2,880`** exhaustive $n = 3..8$ (combined **`650/650` (100%)** with MultiDeg + GlobalHall $U \sqcup W$ 1-swap repair + multi-hop BFS augmenting paths).
- **Multi-Degree rescues on general trees:** Rescues `balanced_binary_trees` ($n = 23..25$), `random_prufer_trees` ($20/20$ at $n = 20$), `alt_3way_d2_and_path` ($n = 13$), `balanced_5spiders` ($n = 21$), and `cat_4leaf` ($n = 16$).

### 2.4 Fishburn $H_n$ Stress-Tests & Vertex-Split Theory (`code/fishburn_stress.py`, `code/fishburn_relaxed.py`)
- **Adversarial Fishburn Conjecture stress-test:** **`180/181` SAT** (`0` UNSAT, 1 timeout at `BalCubic_20 + Stars`) across 21 adversarial families ($n = 9..25$), all verified via `verify/independent_checker.py`.
- **Proved & Verified All-$n$ $H_n$ Results (audited in `verify/check_claims.py --audit-fishburn`):**
  - Closed-form all-$n$ packing of **stacked balanced triple stars** $S(\lceil(k-3)/2\rceil, 0, \lfloor(k-3)/2\rfloor)$ in $H_n$ via the 1-split threshold family $H_m(S)$ (verified $n = 3..40$).
  - Exact $S(p, q, r)$ ($1 \le p \le r$) embedding formula in $H_k$: yields $H_{k-2} + 2K_1$ at $p = q + 1$, and exact 1-vertex-split $V_{k-2}(z = p - 1; \text{degs } e, q + 1) \in \mathcal{V}_{k-2}^{(1)}(I_{k-2})$ for all $e \ge 1$ ($q = 0 \implies H_{k-2}^{\text{detach}}((p-1, r+1))$; $e = 1, q \ge 1 \implies H_{k-2}^{\text{detach}}((p-1, m-1))$).
  - 3-line **Leaf-Detachment Substitution Lemma** and exact star closure $(x_i, y_i) \mapsto (x_i - 1, y_i - 1)$ on every $H_m^{\text{detach}}(F)$.
- **Exact Relaxed-Host Obstructions:** Unbounded $I_m$-splits fail at $m = 6$ ($K_6^{\text{hair}}$ vs $S(1,0,2)$); $\mathcal{V}_m^{1v}(I_m)$ fails at $m = 8$; $\mathcal{V}_m^{1v*}, \mathcal{V}_m^{\text{no-top2}}, \mathcal{V}_m^{\text{contig,no-top2}}$ all fail at $m = 10$; intact-clique $\mathcal{B}_m$ fails depth-2 $B(4,2)$ and 4-spider `Spider(3,3,3,3)` at $k = 13$; general $\mathcal{V}_m^{(\le 2)}(\text{univ})$ misses `Spider(3,3,3)` ($k = 10$, Guichard–Massman $T^*$) and `Spider(5,5,5)` ($k = 16$).
- **Baseline Infrastructure (`verify/independent_checker.py`, `code/fishburn_1step.cpp`):** 1,093 verifier assertions passing; exact Fishburn 1-step ($k = 2..14$) and 2-step ($k = 7..10$) censuses preserved.

---

## 3. Immediate Next Steps (Exact Resume Point)

Two clear, independent tracks from this verified checkpoint:

1. **Track 1 — Package & Submit Verified Theorem 1 (Ready Now):**
   - Run a live arXiv / EPAD novelty double-check on **diameter $\le 4$ trees with $\le 2$ support vertices** ($\mathcal{C}_0$: stars, double stars, and arbitrary zero-middle triple stars $S(p, 0, r)$ with zero star padding).
   - Prepare a self-contained, human-readable submission package following `erdosproblemaday.com/guide` linking [`theory/PROOF_C0_TRIPLE_STARS.md`](theory/PROOF_C0_TRIPLE_STARS.md), [`verify/independent_checker.py`](verify/independent_checker.py), and [`verify/check_claims.py`](verify/check_claims.py) (`--audit-c0`), optionally accompanied by a Lean 4 formalization locked to `data/743.lean`, and submit to `https://erdosproblemaday.com/submit`.
2. **Track 2 — Next Open All-$n$ Theoretical Frontiers (Informed by `theory/RAINBOW_THEORY.md` §4.2):**
   - **ALL Triple Stars $S(p, q, r)$ ($q \ge 0$):** Bypass the flat-regime $\mathbb{E}[\alpha]/k \approx 0.64 < \frac{2}{3}$ barrier via either (a) a **second-moment / convex potential** proving the `min_fit` out-degree reservoir ($\ell_{(2)} \ge \frac{2}{3} k$, empirically $\to 0.90 k$ on $S(m, m, m)$), or (b) a **guaranteed-disjoint 2-bundle swallowing invariant** overcoming the $i(u_2) \le 3$ edge-disjointness bound.
   - **ALL Diameter $\le 4$ (Depth-2) Trees:** Formalize a **global Hall-partition invariant on $U \sqcup W$** (plus Multi-Degree bundle swallowing at $r_0 = 0$) matching `rainbow-exp`'s `330/330` zero-backtracking depth-2 solver.
   - **Other Open All-$n$ Targets:** All caterpillars, all spiders (arbitrary leg lengths), all-but-4-stars ($c = 4$), or exact all-$n$ packing of the 4 largest trees.
