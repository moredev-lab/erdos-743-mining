# RESEARCH.md — Erdős Problem #743 (Gyárfás's Tree Packing Conjecture)

**Last updated:** 30 December 2026  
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

## 2. Verified Findings & Tools Already Built

### 2.1 Independent Adversarial Verifier (`verify/independent_checker.py`)
- Completely independent from-scratch Python verifier locked to `data/743.lean`.
- Verifies trees, injective maps, exact edge-disjoint decompositions of $K_n$ and Fishburn's $H_n$, canonical AHU tree isomorphism + explicit isomorphism witnesses.
- **1,093 positive & negative control assertions passing** (OEIS A000055 verified for $k = 1..12$, rejects all mutated packings).

### 2.2 Computational Findings (`code/`)
- **Exact Fishburn 1-step $H_k = H_{k-2} \oplus T_k$ census ($k = 2..14$):**
  - Pass / A000055: `1/1, 1/1, 2/2, 3/3, 6/6, 10/11, 20/23, 38/47, 76/106, 150/235, 299/551, 600/1301, 1199/3159` (`code/fishburn_1step.cpp`, brute-force verified $k \le 8$).
  - Smallest failure: $S(2,0,2)$ at $k = 7$.
- **Exact Fishburn 2-step $H_k = H_{k-4} \oplus T_k \oplus T_{k-2}$ census ($k = 7..10$):**
  - $k = 7, 8, 9$: 0 failures among 1-step-failing $T_k$.
  - $k = 10$: 3 exact failures out of 690 tested pairs — all pair a hard $T_{10}$ (spider `(3,3,3)` or caterpillar `(3,0,1,0,1)`) with a star/almost-star $T_8$.

### 2.3 Theoretical Obstructions & New Structural Engine (`theory/IDEAS.md`)
- **Proved obstructions:**
  - Proposition 1: Exact necessary condition for $H_k = H_{k-2} \oplus T_k$ (explains $S(2,0,2)$ failure).
  - Proposition 2: Fixed $m$-step $H_k$ reduction fails for EVERY $m \ge 1$ via `(S_k, S_{k-2}, ..., S_9, S(2,0,2))`.
  - Disproof of transitive-tournament monotone arborescence packing (fails for all paths at $n = 7$).
- **Active Breakthrough Engine — Bottom-Up Rainbow Leaf-Arc Embedding in $K_{n-1} \to K_n$:**
  - Given $K_{n-1} = T_2 \oplus \dots \oplus T_{n-1}$, define the colored leaf-arc digraph $\mathcal{L}_{n-1}$ with arc $u \xrightarrow{k} w$ whenever $u$ is a leaf of $T_k$ with unique neighbor $w$.
  - **Theorem (Rainbow Leaf-Arc Embedding):** Root $T_n$ at $r$ and orient $F = T_n - r$ away from $r$'s neighbors. Any injective embedding $\phi: V(F) \hookrightarrow \{1,\dots,n-1\}$ into $\mathcal{L}_{n-1}$ using **pairwise distinct colors** immediately extends the packing to $K_n = T'_2 \oplus \dots \oplus T'_{n-1} \oplus T_n$ (with $T'_k \cong T_k$).
  - Generalizes to **Multi-Degree Vertex-Swap Embedding** (swapping any vertex $v \in V(T_k)$ of degree $d$ moving all $d$ edges at once).
  - Hand simulation on stacked balanced triple stars $S(\lceil (k-3)/2 \rceil, 0, \lfloor (k-3)/2 \rfloor)$ through $n = 10$ shows positive growing leaf-count slack!

---

## 3. Immediate Next Steps (Exact Resume Point)

When resuming locally, execute these exact steps in order:

1. **Test the Rainbow Leaf-Arc & Multi-Degree Vertex-Swap Engine computationally (`code/`):**
   - Implement and test `Rainbow Leaf-Arc Embedding` (and `Multi-Degree Vertex-Swap`) on:
     - Stacked balanced triple stars $T_k = S(\lceil (k-3)/2 \rceil, 0, \lfloor (k-3)/2 \rfloor)$ for $n = 3..40$.
     - Random & adversarial **diameter $\le 4$ (depth-2)** sequences (mixing balanced $S(p,0,p)$, $m$-way balanced depth-2 trees, stars, paths) for $n = 4..30$.
     - **All caterpillars**, **all spiders**, and **all trees** (exhaustive $n \le 8$, adversarial $n \le 20$).
   - Also stress-test Fishburn's $H_n$ on stacked balanced triple stars $S(p,0,p)$ for odd $n = 7..25$ (hunting for either a pattern or a counterexample to Fishburn's conjecture!).
2. **Push for the highest-impact 100%-open theorem:**
   - **Aim high first:** Can Rainbow Leaf-Arc + Multi-Degree Vertex-Swap (or a relaxed host invariant) settle the **full Tree Packing Conjecture** (or expose a counterexample)?
   - **Primary landmark all-$n$ targets (100% open, linear $\Delta = \Theta(n)$):**
     1. **ALL triple stars $S(p,q,r)$ (= all trees with $\le 3$ internal vertices)** for ALL $n$, with NO star padding and NO root-degree restriction.
     2. **ALL diameter $\le 4$ (depth-2 / radius $\le 2$) trees** for ALL $n$.
     3. **ALL caterpillars** or **ALL spiders** (arbitrary leg lengths) for ALL $n$.
     4. **Backup landmark all-$n$ targets:** all-but-4-stars; all-$n$ 4 largest trees; Gyárfás Conj. 3.1 (arbitrary caterpillar + smaller paths).
3. **Adversarial verification before publishing:**
   - Every candidate proof MUST pass: (a) empirical testing via `verify/independent_checker.py` across exhaustive small $n$ and large adversarial $n$, (b) a cold hostile adversarial referee pass trying to break every lemma, and (c) live arXiv/EPAD novelty double-check.
4. **Submission:**
   - Make this repo public (or extract the final clean proof + verifier repo), write a crystal-clear human-readable write-up following `erdosproblemaday.com/guide`, and submit to `https://erdosproblemaday.com/submit`.
