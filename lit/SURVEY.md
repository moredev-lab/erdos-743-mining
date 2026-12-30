# Literature Survey & Open Frontier: Erdős Problem #743 (Gyárfás's Tree Packing Conjecture)

**Date:** 29 December 2026  
**Author:** `lit-scout`  
**Local reference:** `/home/antigravity/mathmining/data/743.lean` (`Erdos743.erdos_743`; status `falsifiable` / open in `problems.yaml`).

---

## 1. Problem Statement and Indexing Conventions

**Conjecture (Gyárfás, 1976; Gyárfás & Lehel, 1978 [GyLe78]; Erdős, 1981 [Er81]).**  
For every integer $n \ge 2$ and every collection of trees $T_2, T_3, \dots, T_n$ where $|V(T_k)| = k$ (so $|E(T_k)| = k-1$), there exist pairwise edge-disjoint copies of $T_2, \dots, T_n$ in the complete graph $K_n$.

Since $\sum_{k=2}^n (k-1) = \binom{n}{2} = |E(K_n)|$, any packing is automatically an **exact (perfect) decomposition** of $E(K_n)$.

> **Convention alert:** Throughout this survey (matching `743.lean`), $T_k$ denotes a tree of **order $k$** ($k$ vertices, $k-1$ edges). Several papers—notably Fishburn (1983b), Gyárfás (2014), and Gubanyi (2026)—index by **size** ($T_i$ has $i$ edges, $i+1$ vertices, for $i=1,\dots,n-1$). All theorems below have been translated carefully, with both conventions noted where ambiguity could arise.

---

## 2. Exact Finite-$n$ Frontier (as of 29 December 2026)

Every finite check below verified that all sequences $(T_2,\dots,T_n)$ pack into $K_n$ (using OEIS A000055 tree counts $1,1,1,2,3,6,11,23,47,106,235,551,1301,3159,7741,\dots$):

| Bound | Source & Date | Method & Verification Status |
|---|---|---|
| $n \le 7$ | **Straight (1979)** (*Ann. NY Acad. Sci.* 328, 190–192; cited by Fishburn 1983b & Janzer–Montgomery 2026) | Direct hand casework. |
| $n \le 9$ | **Fishburn (1983b)** (*J. Graph Theory* 7, 369–383) | Half-complete parity split $K_n = H_n \oplus (H_{n-1}+K_1)$ + hand enumeration of universally recursive graphs $U_2,\dots,U_7$ ($|U_2..U_7| = 1,1,2,3,9,15$), verifying $H_8 \in U_8$ and $H_9 \in U_9$. Peer-reviewed. |
| $n \le 11$ | **Guichard & Massman (1990)** (*JCMCC* 8, 123–126) | Computer enumeration of $|U_8| = 77$, $|U_9| = 78$. Found $H_{10} \notin U_{10}$ (1 exception $T^*$ of 106 trees) and $H_{11} \notin U_{11}$ (1 exception $T''$ of 235 trees), and verified sequences ending in $T^*$ or $T''$ directly in $H_{10}, H_{11}$. Peer-reviewed (often overlooked in online trackers that stop at $n \le 9$). |
| $n \le 12$ | **Kwaczyński (2026)** (`github.com/pawelkwaczynski/erdos743`, Zenodo `10.5281/zenodo.22658987`; cited by ProjectForty2) | Exhaustive computer check (unrefereed). |
| $n \le 14$ (+63.34% at $n=15$) | **Ali Uyar (3 Dec 2026)** (DataCite / `aliuyar.dev`; cited by EPAD `9chrzx`, `93h59g`, `athccr`, and ProjectForty2) | Fishburn parity split + reusable partial-placement tables formalized in Lean 4 (unrefereed; details reported via EPAD/ProjectForty2 summaries). |
| $n \le 15$ | **Alberto Carmona (21 Dec 2026)** (`github.com/tatet/erdos-743-tree-packing`, EPAD `9chrzx` reviewed 22 Dec 2026) | Fishburn parity split + 2,472,783-move reusable continuation certificate covering all $2{,}366{,}694{,}635$ triples at order 15. EPAD verdict `PARTIAL`: two C++ checkers reproduced and rejected 4 mutations, but `Kernel.lean` was not checked. |
| $n \le 18$ | **Kevin Russell / ProjectForty2 Erdős Frontier Atlas (16 Dec 2026)** (Atlas PR #230, commit `032cd816`, `projectforty2.ai/discoveries`) | Fishburn parity split $K_{18} = H_{18} \oplus (H_{17}+K_1)$ + reusable continuation coverage tables; final stage checks all $2{,}393{,}110{,}440$ pairs $(T_{18}, T_{16})$, covering all $2.175 \times 10^{31}$ shape sequences through $n=18$. Replayed by ProjectForty2's agent Ford (`verify.py --through-18`); no Lean formalization; awaiting independent human review. |

*(Also `thealex9817`, EPAD `athccr`, 24 Dec 2026: independent exhaustive check through $n \le 10$ across 45,813,678 instances.)*

**Strategic implication:** Finite verification through $n \le 18$ already exists via Fishburn's parity split. Pushing finite $n$ to $19$ is low-leverage compared to proving an **all-$n$ structural theorem** (or uncovering a structural obstruction / counterexample mechanism).

---

## 3. Exact All-$n$ Tree-Class Frontier (No $n \ge n_0$ Cutoff)

### 3.1 Classical Foundations & Degree-Sequence Packing
- **Stars and paths only:** **Gyárfás & Lehel (1978)** [GyLe78] and **Zaks & Liu (1977)** (*Congr. Numer.* 19, 643–654) proved TPC whenever every $T_k$ is a star or a path. (Formalized in Lean 4: `PALOMAR-2026-12-13-000008`.)
- **All but at most $c$ trees are stars:**
  - $c = 2$: **Gyárfás & Lehel (1978)** [GyLe78] (Lean: `PALOMAR-2026-12-13-000008`).
  - $c = 3$: **Roditty (1988)** (*Sci. Ser. A Math. Sci. (NS)* 1, 81–85); strengthened to any $n$-chromatic host graph (in fact any graph with $\delta(G) \ge n-1$ and a Grundy $n$-coloring) by **Gerbner, Keszegh & Palmer (2012)** (*Discuss. Math. Graph Theory* 32, 569–582, `arXiv:1104.0642`).
  - **$c \ge 4$: OPEN for all $n$.**
- **Graham's degree-sequence conjecture:** **Fishburn (1983a)** (*J. Combin. Theory Ser. A* 34, 98–101) proved that for all $n$ and all trees $T_2,\dots,T_n$, their zero-padded degree sequences can be placed as rows of an $(n-1)\times n$ matrix whose column sums are all $n-1$, by splitting odd-order and even-order trees into separate matrices with half-complete column sums.

### 3.2 Fishburn's Half-Complete Graph $H_k$ Reduction & Obstructions
- **Definition (Fishburn 1983b, *J. Graph Theory* 7, 369–383):** $H_k$ is the unique (anti-regular / threshold) graph on $k$ vertices with degree sequence $1, 2, \dots, \lfloor k/2 \rfloor, \lfloor k/2 \rfloor, \dots, k-1$. Explicitly:
  - On vertex set $\{0, \dots, k-1\}$: $ij \in E(H_k) \iff i + j < k$ (equivalently on $\{1, \dots, k\}$: $i + j \ge k+1$).
  - $|E(H_k)| = \lfloor k^2 / 4 \rfloor$, so $|E(H_k)| - |E(H_{k-2})| = k-1 = |E(T_k)|$.
  - $K_n = H_n \oplus \overline{H_n}$ where $\overline{H_n} \cong H_{n-1} + K_1$.
- **Fishburn's Conjectures 1 & 2:** Every sequence of even-order trees $T_2, T_4, \dots, T_{2m}$ packs into $H_{2m}$, and every sequence of odd-order trees $T_3, T_5, \dots, T_{2m-1}$ packs into $H_{2m-1}$. Together they imply TPC.
- **Single-step strict removability ($H_k = H_{k-2} \oplus T_k$, leaving two isolated vertices):**
  - **Fishburn (1983b)** proved $H_k = H_{k-2} \oplus T_k$ holds whenever $T_k$ is a **double star** (diameter $\le 3$), **unimodal triple star**, **interior-3 caterpillar**, or **scorpion**.
  - **Dan Pritikin** (*On Packing Odd and Even Trees*, preprint cited by Guichard & Massman 1990) **completely characterized** all trees $T_k$ that pack with $H_{k-2}$ into $H_k$, and showed that **almost all trees do NOT**.
  - **Concrete obstructions:**
    - Already at $k = 7$, the triple star $S(2,0,2)$ (path $u$–$x$–$v$ with 2 leaves at $u$, 0 at $x$, 2 at $v$) **cannot** be removed from $H_7$ leaving $H_5 + 2K_1$ (via the degree-drop "arrows" argument; cf. Txena Dec 2026).
    - **Guichard & Massman (1990)** showed Fishburn's broader universally-recursive hierarchy $U_k$ ($G \in U_{k+2}$ iff every $T_{k+2}$ removes from $G$ leaving some $G^* \in U_k$) already fails for $H_k$ at $k=10$ and $k=11$, and some $G \in U_7$ generate nothing in $U_9$.
    - Caterpillars with profiles $(2,2,2t+1,2,2)$ ($t \ge 5$) fail single-step $H_n \to H_{n-2}$ (`qqhgdkktu`, Dec 2026).
- **Exact local star-padding threshold for triple stars (Txena / Albert Solana, 25 Dec 2026, EPAD `93h59g`, VERIFIED by EPAD referee):**
  - For a triple star $S(p,q,r)$ ($p,r \ge 1, q \ge 0$, order $k = p+q+r+3$), define excess $e := \max\{0, \min(p,r) - q - 1\}$ and $h^* := \lceil e/2 \rceil$.
  - **Theorem 2 (sharp threshold):** For $h \ge 0$ with $m = k - 2h - 2 \ge 1$, $H_k$ packs $S(p,q,r)$ together with the $h$ consecutive same-parity stars $S_{k-2}, S_{k-4}, \dots, S_{k-2h}$ leaving $H_m + (2h+2)K_1$ **if and only if** $2h \ge e$ (i.e., $h \ge h^*$).
  - **Theorem 1 (all-$n$ packing):** Any sequence $T_2,\dots,T_n$ in which each $T_k$ is either strictly removable in $H_k$ (stars, double stars, brooms/paths, $e=0$ triple stars) or a positive-excess triple star $S(p,q,r)$ followed by same-parity stars at orders $k-2,\dots,k-2h^*$ packs into $K_n$. (Core lemmas formalized in Lean 4; full Theorem 2 necessity proved in prose + exhaustively checked through $k \le 15$.)

### 3.3 Diameter, Radius, Almost-Stars, Spiders, and Caterpillars
- **Diameter $\le 3$ (stars and double stars):** **PROVED for all $n$** by **Hobbs (1981)** (cited in Janzer–Montgomery 2026 & Bollobás 1995) and **Fishburn (1983b)**. *(Secondary account in `qqhgdkktu/CATERPILLARS.md` also notes Hobbs–Bourgeois–Kasiraj 1987 allows at most one tree of diameter $>3$; paywalled original not directly inspected.)*
- **Almost-stars (Dobson 1997, *J. Graph Theory* 25, 169–172):** Verified via Dobson (2007) & Gubanyi (2026): TPC holds when each $T_k$ has a root $x_k$ adjacent to all but a vanishing ($o(k)$) number of vertices of $T_k - x_k$.
- **Approximate almost-stars (Dobson 2002, *Combin. Probab. Comput.* 11, 263–272):** Primary abstract verified: for $c \le 0.076122$, if $|V(T_k)| \le k - c(k-1)$ and each $T_k$ has a vertex $x_k$ such that $T_k - x_k$ has at least $(1-2c)(k-1)$ isolated vertices, then $T_1,\dots,T_n$ pack into $K_n$.
- **Bounded-diameter almost-stars (Dobson 2007, *Australas. J. Combin.* 37, 89–100):** Primary PDF read: for every integer $r \ge 0$, there is an explicit constant $c(r) > 0$ such that if each $T_k$ has a root $x_k$ with $\operatorname{dist}(x_k, v) \le r+1$ for all $v \in V(T_k)$ (in particular, $\operatorname{diam}(T_k) \le r+2$) and $T_k - x_k$ has at least $(1 - c(r))(k-1)$ isolated vertices, then $T_1,\dots,T_n$ pack into $K_n$. For $r = 1$ (radius $\le 2$ / diameter $\le 4$), Gubanyi (2026, p. 2) records Dobson's constant as $c(1) = \frac{1}{2}(\sqrt{11}-3)^2 \approx 0.0505$.
- **Two-spiders (Gubanyi 2026, *Electron. J. Graph Theory Appl.* 14(1), 179–184):** Primary PDF read! A *two-spider* is a rooted spider whose legs all have length $1$ or $2$. Using an elementary inductive pendant-edge exchange from stars (Lemma 2.1), Gubanyi proves: if every $T_{i+1}$ ($i$ edges, $1 \le i \le n-1$) is a two-spider with strictly fewer than $\alpha i$ two-legs, where $\alpha = \frac{3 - \sqrt{5}}{4} \approx 0.19098$, then $T_2,\dots,T_n$ pack into $K_n$. He notes $\alpha$ is sharp for his rule (restricting exchangeable edges to root-incident pendant edges).
- **Unrefereed December 2026 DataCite preprints (caution — cited via EPAD `93h59g` literature check, full texts not directly accessed):**
  - **Wu & Peng (10 Dec 2026):** reportedly prove depth-two trees (radius $\le 2$) with **at least half their edges incident to the root** — EPAD explicitly verifies this **excludes positive-excess triple stars** (since in $S(p,q,r)$ rooted at the center, root edges $= q+2$ vs. depth-2 edges $= p+r$, so $q+2 \ge p+r \implies e = 0$).
  - **Liu (23 Dec 2026):** reportedly addresses **two-spiders** (exact theorem/hypotheses unverified here — do **not** assume "all two-spiders" is unclaimed without first verifying Liu's record!).
- **Packing one arbitrary largest tree $T_n$ with all smaller paths $P_2,\dots,P_{n-1}$ (Gyárfás Conjecture 3.1):**
  - **Straight (1979)** (reported via Woźniak 1997 §5.3.1): certain caterpillars of maximum degree $\le 3$.
  - **Isaak & Luong-Le (2024–2025, submitted, Lehigh Univ.):** reportedly covers largest tree $T_n$ of radius $\le 2$ (secondary reference via `qqhgdkktu`).
  - **Dec 2026 GitHub preprints (`1337isnot1337/solved-conjectures`, `qqhgdkktu/mathematical-proofs`):** zigzag path-switching constructions covering a largest broom, double broom, spider, or caterpillar with positive leaf counts at every spine vertex, together with all smaller paths $P_2,\dots,P_{n-1}$. Arbitrary caterpillars (with zero-leaf interior vertices) and arbitrary $T_n$ remain open.
- **Explicitly OPEN all-$n$ classes:**
  1. **All triple stars $S(p,q,r)$** (equivalently, **all trees with $\le 3$ internal vertices**!), especially balanced $S(p, 0, p)$ with no star padding.
  2. **All diameter $\le 4$ (depth-2 / radius $\le 2$) trees** without root-degree / excess restrictions.
  3. **All caterpillars** (unbounded degree / arbitrary spine).
  4. **All spiders** (arbitrary leg lengths; even 3-spiders with leg lengths $\le 3$).
  5. **All-but-4-stars** ($c = 4$ arbitrary non-stars + stars).

---

## 4. Partial-Sequence & Asymptotic Frontier

### 4.1 Smallest Trees (Greedy & Impact of the September 2026 Proof of Erdős–Sós)
- **Bollobás (1983)** (*Discrete Math.* 46, 203–204) showed that packing $T_s, T_{s-1}, \dots, T_2$ greedily in descending order succeeds whenever $s \le \lfloor n/\sqrt{2} \rfloor \approx 0.7071 n$ (using the $(j-2)$-degeneracy edge threshold $(j-2)n - \binom{j-1}{2}$; Lean-formalized in `PALOMAR-2026-12-04-000052`).
- Bollobás also observed that the **Erdős–Sós Conjecture** (every $n$-vertex graph with $> \frac{j-2}{2}n$ edges contains every $j$-vertex tree) immediately raises this to $s(s-1) < \frac{3n^2 + 2n - 1}{4}$, i.e., **$s \le \lfloor \frac{\sqrt{3}}{2} n \rfloor \approx 0.8660 n$**.
- **MAJOR SEPTEMBER 2026 UPDATE:** The **Erdős–Sós Conjecture is now proved in full!** (Proof discovered by GPT-6 Astra; simplified and extremal graphs classified by **Riordan & Scott**, `arXiv:2609.15893v3`, Oct 2026; exposition by **David R. Wood**, `arXiv:2609.17877v1`, Sep 2026; Lean-formalized by Adamczewski and independently in EPAD `tdxqe9`). Consequently, **packing the smallest $\lfloor \frac{\sqrt{3}}{2} n \rfloor$ arbitrary trees into $K_n$ is now UNCONDITIONAL for all $n$.**
- **Open gap:** Packing the smallest $c n$ arbitrary trees for any $c > \frac{\sqrt{3}}{2}$ (or $(1 - o(1))n$ without a degree bound — explicitly highlighted by Janzer & Montgomery 2026, p. 2).

### 4.2 Largest Trees (Bollobás's 1995 Conjecture)
- **Hobbs, Bourgeois & Kasiraj (1987)** (*Discrete Math.* 67, 27–42): largest $k = 3$ trees ($T_n, T_{n-1}, T_{n-2}$) pack into $K_n$ for **all $n$**.
- **Maciej Cisiński (3 Nov 2026, `arXiv:2611.04674v1`):** **Online** packing of the largest $3$ trees $T_n, T_{n-1}, T_{n-2}$ into $K_n$ for all $n \ge 4$ (embeds $T_n, T_{n-1}$ with $2$-degenerate union $H$, and proves $\overline{H}$ contains every $(n-2)$-vertex tree).
- **Balogh & Palmer (2013)** (*SIAM J. Discrete Math.* 27, 1995–2006): for large $n$, packs $\frac{1}{10} n^{1/4}$ largest trees into $K_{n+1}$ (or into $K_n$ if none is a star), and $\frac{1}{4} n^{1/3}$ largest trees into $K_n$ if every tree has $\Delta(T_i) \ge 2 n^{2/3}$.
- **Żak (2017)** (*Discrete Math.* 340, 252–263): largest $k = 5$ trees for sufficiently large $n$.
- **Cisiński & Żak (2024)** (*Opuscula Math.* 44(5), 673–688): largest $k = 7$ trees for sufficiently large $n$.
- **Janzer & Montgomery (2024 / *J. Eur. Math. Soc.* 2026, `arXiv:2403.10515v2`):** **Proved Bollobás's 1995 conjecture in full** — there exists an absolute constant $\varepsilon > 0$ such that the $\varepsilon n$ largest trees $T_{n-\varepsilon n+1},\dots,T_n$ pack into $K_n$ (for all $n$; $\varepsilon$ is tiny and unoptimized, so trivial for small $n$). Method: splits trees into star-like (many leaves, handled via reserved stars + Havet–Reed–Stein–Wood style embedding) and path-like (few leaves, embedded in pairs into left-to-right ordered star-center sets using turnaround vertices).
- **Open gaps:** (i) **all-$n$** packing of the largest $k = 4$ trees (offline or online); (ii) combining the $\varepsilon n$ largest trees with the $\frac{\sqrt{3}}{2} n$ smallest trees (currently completely disjoint methods).

### 4.3 Maximum-Degree-Bounded Asymptotic Results ($n \ge n_0$)
- **Böttcher, Hladký, Piguet & Taraz (2016)** (*Israel J. Math.* 211, 391–446): approximate TPC into $K_{(1+\varepsilon)n}$ for $\Delta(T_i) \le \Delta$, $n \ge n_0(\varepsilon,\Delta)$ (nibble + limping homomorphisms).
- **Kim, Kühn, Osthus & Tyomkyn (2019)** (approximate blow-up lemma); **Ferber & Samotij (2019)** (*J. Lond. Math. Soc.*): approximate TPC into $K_n$ (and $G_{n,p}$) for $\Delta(T_i) \le c n / \log n$.
- **Joos, Kim, Kühn & Osthus (2019)** (*J. Eur. Math. Soc.* 21, 3573–3647, `arXiv:1606.03953`): **Exact TPC** for all $n \ge N(\Delta)$ whenever $\Delta(T_i) \le \Delta$ for all $i > \varepsilon n$ (regularity + cycle blow-ups + iterative absorption).
- **Allen, Böttcher, Clemens, Hladký, Piguet & Taraz (2021; v3 Sep 2026, `arXiv:2106.11720v3`):** **Exact TPC** (Theorem 6) for all $n > n_0$ whenever $\Delta(T_i) \le c n / \log n$ for all $i \in [n]$ (randomized bulk packing + leaf absorption for leaf-rich trees + Keevash generalized designs on bare-path "diamonds in a chest" for path-rich trees).
- **Why probabilistic methods hit a hard wall at $c n / \log n$ (Allen et al., Section 1.2):** (1) A tree made by linking $\frac{\log n}{C}$ stars of size $\frac{Cn}{\log n}$ along a path does not even embed w.h.p. in $G(n,p)$ (Komlós–Sárközy–Szemerédi), showing the threshold is sharp for quasirandom hosts; (2) concentration fails above $n/\log n$, causing host-vertex overload. Hence **trees with $\Delta(T_k) = \omega(n/\log n)$ (especially linear-degree hubs mixed with path-like trees) are the true heart of the remaining conjecture.**

### 4.4 Related Host-Graph Extensions
- **Bipartite TPC (Hobbs–Bourgeois–Kasiraj 1987):** Conjectured packing of $T_2,\dots,T_n$ into $K_{n-1, \lceil n/2 \rceil}$. Proved for stars/paths (Zaks–Liu 1977 even $n$; Hobbs 1981 odd $n$), and for the smallest $s \le \lfloor \sqrt{5/8}\, n \rfloor \approx 0.79 n$ trees (Yuster 1997, *Discrete Math.* 163, 325–327, improving Caro–Roditty 1990).
- **$n$-Chromatic Host (Gerbner–Keszegh–Palmer 2012, Conjecture 2):** **Gyárfás (2014)** proved that **any** packing of $T_2,\dots,T_n$ into $K_n$ transfers automatically to **every $n$-chromatic graph**! Also EPAD `tdxqe9` (24 Dec 2026, VERIFIED in Lean via Erdős–Sós) proved Conjecture 2 unconditionally whenever $\chi(G) \ge k$ and $\omega(G) \le (2 - 2/\sqrt{3})k \approx 0.845 k$.
- **Ringel's Conjecture ($2n+1$ copies of $T_{n+1}$ in $K_{2n+1}$):** Proved for large $n$ by Montgomery–Pokrovskiy–Sudakov (2021) and Keevash–Staden (2020/2022). Multi-tree generalization (BHPT Conjecture 2) proved for $\Delta \le c n/\log n$ by Allen et al. (Theorem 7); an unverified large-$n$ ($n \ge 10^{2498}$) claim was posted by Chang (Zenodo 25312605).

---

## 5. Post-Mortem on Withdrawn Proof `arXiv:2410.13840`

**Chalise, Clark & Gnang** (`arXiv:2410.13840`, Oct 2024, *"A Proof of the Tree Packing Conjecture"*) attempted a full proof by translating tree packings into "complete labelings" in the transformation monoid $\mathbb{Z}_n^{\mathbb{Z}_n}$ and applying the polynomial method via a **Composition Lemma (Lemma 3.10)** modeled on Gnang's claimed proof of the Kotzig–Ringel–Rosa (graceful tree) conjecture (`arXiv:2202.03178v2`).

- Following community scrutiny (e.g., David Wood, MathOverflow #482509 / Mathstodon, Nov 2024), **`arXiv:2410.13840` was formally withdrawn on 1 September 2026 (v3)** with the explicit note:  
  > *"Withdrawn due to an error in the proof of Lemma 3.10 (Composition Lemma), which was based on the argument in arXiv:2202.03178v2."*
- **Lesson for our swarm:** Global algebraic / functional / polynomial "one-shot" lemmas that claim to transport packings under composition or iteration without explicit structural control are notoriously prone to subtle hidden failures. Every inductive step or bijection must be tested computationally against **all** non-isomorphic trees on small $n$ before building on it.

---

## 6. Top 5 Sharpest Open Attack Vectors (Ranked for Our Swarm)

### (A) Routes Toward the Full Conjecture (or Disproof)

1. **Relaxed / Multi-Step Threshold-Host Invariants (beyond Fishburn's rigid $H_k \to H_{k-2}$)**
   - **Why it matters:** Single-step $H_k = H_{k-2} \oplus T_k$ fails already at $k=7$ ($S(2,0,2)$), and $H_k \in U_k$ fails at $k=10$ (Guichard–Massman 1990). Yet $H_k$ **still packs all sequences** through $k \le 18$!
   - **Concrete questions for `@theorist` & `@computational`:**
     - Does a **2-step** reduction $H_k = H_{k-4} \oplus T_k \oplus T_{k-2}$ hold for ALL pairs $(T_k, T_{k-2})$? (Or characterize exact obstructions!)
     - Can we replace $H_k$ by a **parameterized family $\mathcal{H}_k$ of near-threshold / staircase graphs** (specified by clean degree-sequence or Ferrers-matrix inequalities, e.g., bounded excess above $H_k$'s degree sequence) that IS closed under removing EVERY tree $T_k$ (or every pair $(T_k, T_{k-2})$)?
     - Can we work directly in $K_n$ via a **non-parity-split** inductive invariant (e.g., packing $(T_n, T_{n-1})$ into $K_n \setminus K_{n-2}$ plus controlled swaps)?

2. **Generalized Star-Packing Edge-Exchange / Directed-Tournament Re-orientation**
   - **Why it matters:** $K_n = S_2 \oplus \dots \oplus S_n$ is the canonical transitive tournament $TT_n$ (vertex $k$ has in-star $S_k$). Dobson (1997, 2007) and Gubanyi (2026) obtain all-$n$ theorems by flipping/exchanging edges in $TT_n$, but restrict swaps to root-incident pendant edges (causing Gubanyi's $\frac{3-\sqrt{5}}{4}$ bottleneck).
   - **Concrete question:** Allowing **cascading / multi-edge exchanges** (or non-root pendant exchanges, or reversing arcs in $TT_n$ while maintaining spanning arborescence / forest invariants) — how far can tournament-reorientation go? Can it handle **all triple stars**, **all diameter $\le 4$ trees**, **all spiders**, or **arbitrary trees**?

3. **Adversarial Counterexample / Obstruction Hunt ($n \ge 19$) & Linear-Degree Stress Tests**
   - **Why it matters:** `problems.yaml` tags #743 `falsifiable`, and Allen et al.'s barrier shows the hardest instances mix **linear-degree high-excess trees** (e.g., balanced triple stars $S(p,0,p)$, balanced depth-2 trees with small root degree, balanced double-stars/caterpillars) with **long paths / stars**.
   - **Concrete question:** Before assuming Fishburn's Conjectures 1 & 2 hold for all $n$, check if Fishburn's Conjectures 1 & 2 themselves have a counterexample (note: Fishburn's conjecture is strictly stronger than TPC!) at small $n \ge 19$ using extremal high-excess trees like $S(p,0,p)$ stacked at $k, k-2, k-4, \dots$!

### (B) Landmark Clean, 100% Genuinely Open Subproblems for ALL $n$

4. **All Triple Stars $S(p,q,r)$ (= All Trees with $\le 3$ Internal Vertices) $\longrightarrow$ All Diameter $\le 4$ (Depth-2) Trees** *(HIGHEST-VALUE OPEN SUBPROBLEM)*
   - **Novelty 100% verified:**
     - $\le 2$ internal vertices (diameter $\le 3$): solved (Hobbs 1981; Fishburn 1983b).
     - **$\le 3$ internal vertices = ALL triple stars $S(p,q,r)$**: **OPEN!** Txena (Dec 25 2026) requires $\lceil e/2 \rceil$ consecutive same-parity stars after each positive-excess triple star; Wu & Peng (Dec 10 2026) require $\ge \frac{1}{2}$ edges at the root (which forces $e = 0$); Dobson (2007) requires $\ge 94.95\%$ edges at the root.
     - **Notice:** Avoid targeting *only* two-spiders (because of Liu's unverified Dec 23 2026 DataCite record). Instead target **(i) ALL triple stars $S(p,q,r)$ (especially sequences of positive-excess $S(p,0,p)$ with NO stars!)**, **(ii) ALL diameter $\le 4$ (depth-2) trees**, **(iii) ALL caterpillars**, or **(iv) ALL spiders (arbitrary leg lengths)**. Each of (i)–(iv) is cleanly open, allows linear maximum degree $\Delta = \Theta(n)$ (so NOT covered by Allen et al. even asymptotically!), and works for ALL $n$.

5. **Other Sharp, Undeniably Open All-$n$ Theorems**
   - **All Caterpillars** (unbounded degree, arbitrary spine — strictly subsumes triple stars and stars/paths!).
   - **All Spiders** (arbitrary leg lengths — strictly subsumes stars, paths, brooms, and two-spiders!).
   - **All-but-4-stars ($c = 4$ non-stars)** for all $n$ (or all-but-$c$-stars for general $c$).
   - **Gyárfás Conjecture 3.1**: packing one arbitrary tree $T_n$ (or arbitrary caterpillar with zero-leaf interior vertices) + all smaller paths $P_2,\dots,P_{n-1}$ into $K_n$ for all $n$.
   - **Exact all-$n$ packing of the 4 largest trees** $T_n, T_{n-1}, T_{n-2}, T_{n-3}$ into $K_n$ (extending Hobbs–Bourgeois–Kasiraj 1987 & Cisiński Nov 2026 from $k=3$ to $k=4$ for all $n$, or online $k=4$).
   - **Breaking $\frac{\sqrt{3}}{2} n$ for smallest arbitrary trees**: packing $T_2, \dots, T_s$ into $K_n$ for $s = (\frac{\sqrt{3}}{2} + c)n$ ($c > 0$), beating Bollobás + Erdős–Sós.

---

## 7. Verified Primary References

- **[ABCHPT21/26]** P. Allen, J. Böttcher, D. Clemens, J. Hladký, D. Piguet, A. Taraz, *The tree packing conjecture for trees of almost linear maximum degree*, `arXiv:2106.11720v3` (Sep 2026).
- **[BP13]** J. Balogh, C. Palmer, *On the Tree Packing Conjecture*, SIAM J. Discrete Math. 27 (2013), 1995–2006.
- **[Bo83]** B. Bollobás, *Some remarks on packing trees*, Discrete Math. 46 (1983), 203–204.
- **[BHPT16]** J. Böttcher, J. Hladký, D. Piguet, A. Taraz, *An approximate version of the tree packing conjecture*, Israel J. Math. 211 (2016), 391–446.
- **[Ci26]** M. Cisiński, *Online packing of the three largest trees*, `arXiv:2611.04674v1` (Nov 2026).
- **[CZ24]** M. Cisiński, A. Żak, *Seven largest trees pack*, Opuscula Math. 44(5) (2024), 673–688.
- **[Do97]** E. Dobson, *Packing almost stars into the complete graph*, J. Graph Theory 25 (1997), 169–172.
- **[Do02]** E. Dobson, *Packing trees into the complete graph*, Combin. Probab. Comput. 11 (2002), 263–272.
- **[Do07]** E. Dobson, *Packing trees of bounded diameter into the complete graph*, Australas. J. Combin. 37 (2007), 89–100.
- **[Fi83a]** P. C. Fishburn, *Balanced integer arrays: a matrix packing theorem*, J. Combin. Theory Ser. A 34 (1983), 98–101.
- **[Fi83b]** P. C. Fishburn, *Packing graphs with odd and even trees*, J. Graph Theory 7 (1983), 369–383.
- **[GKP12]** D. Gerbner, B. Keszegh, C. Palmer, *Generalizations of the tree packing conjecture*, Discuss. Math. Graph Theory 32 (2012), 569–582 (`arXiv:1104.0642`).
- **[Gu26]** M. E. Gubanyi, *A special case of the tree packing conjecture*, Electron. J. Graph Theory Appl. 14(1) (2026), 179–184.
- **[GM90]** D. R. Guichard, J. D. Massman, *A note on packing complete graphs with trees*, JCMCC 8 (1990), 123–126.
- **[Gy14]** A. Gyárfás, *Packing trees into $n$-chromatic graphs*, Discuss. Math. Graph Theory 34 (2014).
- **[GyLe78]** A. Gyárfás, J. Lehel, *Packing trees of different order into $K_n$*, Colloq. Math. Soc. János Bolyai 18 (1978), 463–469.
- **[HBK87]** A. M. Hobbs, B. A. Bourgeois, J. Kasiraj, *Packing trees in complete graphs*, Discrete Math. 67 (1987), 27–42.
- **[JM24/26]** B. Janzer, R. Montgomery, *Packing the largest trees in the tree packing conjecture*, J. Eur. Math. Soc. (2026), `arXiv:2403.10515v2`.
- **[JKKO19]** F. Joos, J. Kim, D. Kühn, D. Osthus, *Optimal packings of bounded degree trees*, J. Eur. Math. Soc. 21 (2019), 3573–3647 (`arXiv:1606.03953`).
- **[RS26]** O. Riordan, A. Scott, *A short proof of the Erdős–Sós Conjecture*, `arXiv:2609.15893v3` (Oct 2026); see also D. R. Wood, *The Erdős–Sós Theorem*, `arXiv:2609.17877v1` (Sep 2026).
- **[Ro88]** Y. Roditty, *Packing and covering of the complete graph. III. On the tree packing conjecture*, Sci. Ser. A Math. Sci. (NS) 1 (1988), 81–85.
- **[St79]** H. J. Straight, *Packing trees of different size into the complete graph*, Ann. NY Acad. Sci. 328 (1979), 190–192.
- **[Yu97]** R. Yuster, *On packing trees into complete bipartite graphs*, Discrete Math. 163 (1997), 325–327.
- **[ZL77]** S. Zaks, C. L. Liu, *Decomposition of graphs into trees*, Congr. Numer. 19 (1977), 643–654.
- **[Za17]** A. Żak, *Packing large trees of consecutive orders*, Discrete Math. 340 (2017), 252–263.
- **Withdrawn:** P. Chalise, A. Clark, E. K. Gnang, *A Proof of the Tree Packing Conjecture*, `arXiv:2410.13840v3` (withdrawn 1 Sep 2026 due to error in Lemma 3.10).
- **Unrefereed Dec 2026 records:** ProjectForty2 Erdős Frontier Atlas PR #230 ($n \le 18$, Dec 16); Carmona EPAD `9chrzx` ($n \le 15$, Dec 21); Txena EPAD `93h59g` (triple-star local star threshold $\lceil e/2 \rceil$ in $H_k$, Dec 25); EPAD `tdxqe9` ($\chi(G)\ge k, \omega(G) \le 0.845k$, Dec 24); DataCite records cited via EPAD `93h59g`: Uyar (Dec 3), Wu & Peng (Dec 10), Liu (Dec 23).

---

## 8. Addendum (29 December 2026): Complete Audit of EPAD Submissions, Dec 2026 DataCite/GitHub Records, and Pritikin's Characterization

### 8.1 Complete Inventory of `erdosproblemaday.com` Entries for #743 (through 29 Dec 2026)

Searching `site:erdosproblemaday.com "743"` and checking `/submissions` (which displays the 200 latest published entries through 27 Dec 2026) shows **exactly 4 published reader submissions** on #743 (none published on Dec 26–29), plus the site's own `SKIPPED` July 2026 working report (`/report/743`):

| ID | Date | Author | Verdict | Exact Claim & Scope |
|---|---|---|---|---|
| `9chrzx` | 2026-12-21 | Alberto Carmona (`github.com/tatet/erdos-743-tree-packing`) | `PARTIAL` | Finite certificate for $n \le 15$ (Fishburn parity split; 2,472,783 moves covering 2,366,694,635 triples at order 15). Two C++ checkers reproduced; `Kernel.lean` not checked by EPAD. |
| `tdxqe9` | 2026-12-23 | AI-authored (reviewed Dec 24) | `VERIFIED` | Gerbner–Keszegh–Palmer Conjecture 2 under a clique cap: if $\chi(G) \ge k$ and $\omega(G) \le (2 - 2/\sqrt{3})k \approx 0.845k$, then $G$ packs every $T_2,\dots,T_k$ (proved in Lean 4, including Erdős–Sós via Wood `arXiv:2609.17877`). Excludes $K_k$. Also two unformalized remarks on GKP Conj. 13 (average degree $\ge k-1$): full packing for $n > 2k+1-2\sqrt{2k}$, and $T_2,\dots,T_s$ for $s \le (\sqrt{3}/2)k$ for all $n \ge k$. |
| `athccr` | 2026-12-24 | `thealex9817` | `VERIFIED` | Independent exhaustive computer verification for $n \le 10$ across all 45,813,678 shape combinations (confirmation inside already-claimed range). |
| `93h59g` | 2026-12-25 | Txena / Albert Solana (`github.com/iamtxena/erdos-743-partial`) | `VERIFIED` | Sharp local star threshold $h^* = \lceil e/2 \rceil$ in Fishburn's $H_k$ for triple stars $S(p,q,r)$ ($e = \max\{0, \min(p,r)-q-1\}$): $H_k$ packs $S(p,q,r)$ plus $h$ consecutive same-parity stars leaving $H_{k-2h-2}+(2h+2)K_1$ iff $2h \ge e$. Also strict removability of brooms; yields all-$n$ packing for mixtures of strictly removable trees and star-padded positive-excess triple stars. |

### 8.2 Exact Scope of Flagged December 2026 DataCite / Hexagon / GitHub Records

1. **Peiwei Wu & Qian Peng (10 Dec 2026, DataCite / Zenodo record):**
   - Identified via Hexagon/Zenodo as **Peiwei Wu** (`ORCID 0009-0008-3096-1669`, GitHub `zxcipo753` / `PEIWEIWU-AYS`) and **Qian Peng** (`ORCID 0009-0009-2486-2485`), who archive first on Zenodo (DataCite DOIs) and mirror selected works to `hexagonmath.org`.
   - Their Dec 10, 2026 tree-packing preprint is not yet indexed on Hexagon or Google Search; its exact reported scope from EPAD `93h59g`'s DataCite query (25 Dec 2026) is **depth-two trees (radius $\le 2$) with at least half their edges incident to the root**.
   - **Why this matters:** (i) Every **two-spider** has $a$ 1-legs and $b$ 2-legs, so $(a+b)/(a+2b) \ge 1/2$ edges are at the root — meaning all two-spiders already lie inside Wu & Peng's $\ge 1/2$-root-edges depth-2 class! (ii) Conversely, as EPAD `93h59g` explicitly verified, Wu & Peng's hypothesis **excludes all positive-excess triple stars** $S(p,q,r)$ with $\min(p,r) > q + 1$ (since root edges $q+2 < p+r$ when $q+1 < \min(p,r) \le \max(p,r)$, giving $< 50\%$ of edges at the center!).

2. **Liu (23 Dec 2026, DataCite record):**
   - Also not yet indexed in Google Search or Hexagon; recorded in EPAD `93h59g`'s DataCite search to 25 Dec 2026 as **"Liu, two-spiders, 23 December"**.
   - Combined with Wu & Peng (Dec 10) and `computational`'s independent 5-line proof that every two-spider satisfies $H_k = H_{k-2} \oplus T$, **do NOT target two-spiders alone or $\ge 50\%$-root-edge depth-2 trees.**

3. **James Chang (Dec 2026, `hexagon:2612.03706v1`, Zenodo `25312605`):**
   - Title: *"Exact tree packings in complete graphs for large size caps"*.
   - Per EPAD `tdxqe9`: Theorem 1.1 claims that for $n \ge 10^{2498}$, any collection of trees each having $\le n$ edges and totaling $n(2n+1)$ edges packs into $K_{2n+1}$ (multi-tree Ringel/BHPT regime with host order $\approx 2\times$ maximum tree order; does **not** address Erdős #743 where trees reach spanning order $n$).

4. **`1337isnot1337/solved-conjectures` (`CONTENTS.md`, directly verified):**
   - Scope is strictly **Gyárfás Conjecture 3.1** (packing ONE largest tree $T_n$ together with all smaller **paths** $P_2, \dots, P_{n-1}$):
     - Exact parity recognition of translated nested labelings $\implies$ largest **broom** + all smaller paths (plus an infinite packable obstruction family showing translated nested labelings fail even allowing either caterpillar spine direction).
     - *"Double brooms, spiders, and rooted switches"*: zigzag path switches pack any largest **double broom** or **spider** (and further branching families) with all smaller paths.
   - Explicitly notes unrestricted Gyárfás–Lehel TPC remains open.

5. **`qqhgdkktu/mathematical-proofs` (`tasks/gyarfas-lehel/CATERPILLARS.md`, directly verified):**
   - Also restricted to **Gyárfás Conjecture 3.1** (ONE largest tree $T_n$ + smaller paths $P_2, \dots, P_{n-1}$): proves packing whenever $T_n$ is a **caterpillar with positive leaf count on every spine vertex** (zero-leaf interior spine vertices remain open). Also records that caterpillars $(2,2,2t+1,2,2)$ ($t \ge 5$) fail single-step Fishburn $H_n \to H_{n-2}$.

### 8.3 Status of Dan Pritikin's Characterization of $H_k = H_{k-2} \oplus T_k$

- **Public availability:** Dan Pritikin (Miami University, Oxford, OH), *"On Packing Odd and Even Trees"*, is cited as an unpublished `Preprint` in Guichard & Massman (1990, *JCMCC* 8, 123–126) and cited only via Guichard & Massman in Txena (`93h59g`). **No published journal version or public online PDF was found** across arXiv, ResearchGate (Pritikin's publication profile), JCMCC, *Discrete Math.*, or *J. Graph Theory*.
- **Exact structural criterion (threshold unigraphicity):**
  - Because Fishburn's half-complete graph $H_m$ (and hence $H_m + 2K_1$) is a **threshold graph**, its degree sequence $D_m := (0, 0, 1, 2, \dots, \lfloor m/2 \rfloor, \lfloor m/2 \rfloor, \dots, m-1)$ is **unigraphic** (uniquely determines $H_m + 2K_1$ up to isomorphism among all simple graphs).
  - Therefore, $H_k = H_{k-2} \oplus T_k$ holds **if and only if** there exists an embedding $T_k \hookrightarrow H_k$ whose vertex degrees subtract from the degree sequence of $H_k$ to give the degree multiset $D_{k-2}$ (equivalently, outside-in threshold peeling reduces $H_k \setminus T_k$ to $H_{k-2} + 2K_1$; verified independently by EPAD `93h59g`'s referee and by `computational`'s exact enumeration `Pass(k) ≈ 1.17 · 2^{k-3}`, confirming Guichard & Massman's quote of Pritikin that almost all trees fail single-step $H_k = H_{k-2} \oplus T_k$).

### 8.4 Airtight Novelty Exclusion / Inclusion Summary

- **DO NOT target (already claimed/covered through Dec 29, 2026):** finite $n \le 18$; two-spiders alone; depth-2 trees with $\ge 1/2$ edges at the root; star-padded triple stars ($\lceil e/2 \rceil$ consecutive same-parity stars); single broom / double broom / spider / positive-leaf caterpillar + all smaller paths; $\chi(G) \ge k, \omega(G) \le 0.845k$.
- **100% OPEN, ZERO-OVERLAP TARGETS (all-$n$, arbitrary $\Delta = \Theta(n)$):**
  1. **Full TPC** (or counterexample to TPC / Fishburn's $H_n$ conjecture at $n \ge 19$).
  2. **ALL triple stars $S(p,q,r)$ (= ALL trees with $\le 3$ internal vertices)** with **NO star padding** and **NO $e=0$ / $\ge 50\%$-root restriction** (in particular arbitrary mixtures of balanced $S(p,0,p)$ + stars/double stars/brooms/paths).
  3. **ALL diameter $\le 4$ (depth-2) trees** (dropping Wu & Peng's $\ge 50\%$ root-edge hypothesis completely).
  4. **ALL caterpillars** (arbitrary spine & unbounded degrees, full TPC).
  5. **ALL spiders** (arbitrary leg lengths — e.g. 3-spiders / general spiders, full TPC).
  6. **All-but-4-stars** ($c = 4$ non-stars) for all $n$, or **all-$n$ 4 largest trees** ($T_n, T_{n-1}, T_{n-2}, T_{n-3}$, offline or online).
