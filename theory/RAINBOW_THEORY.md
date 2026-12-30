# Rainbow Leaf-Arc, Multi-Degree Vertex-Swap, and Relaxed-Host Theory for Erdős Problem #743

**Author:** `theorist`  
**Date:** 30 December 2026  
**Companion Proof:** [`theory/PROOF_C0_TRIPLE_STARS.md`](PROOF_C0_TRIPLE_STARS.md) (complete all-$n$ proof of Theorem 1 for all diameter $\le 4$ trees with $\le 2$ support vertices, i.e., all stars, double stars, and zero-middle triple stars $S(p, 0, r)$).

---

## 1. Exact Audit & Corrected Foundations of `theory/IDEAS.md` §2.1–§2.2

Independent mathematical audit (cross-checked with `@verifier` #6 in `verify/check_claims.py`) establishes the exact valid forms and fixes two defects in `theory/IDEAS.md` §2.2:

1. **General Vertex-Swap Lemma (§2.1) — SOUND (IFF).**  
   For simple graphs $G = H \oplus T$ ($H$ on $U \subset V(G)$, $T$ a spanning tree, $x \notin U$, $y \in U$) with $N_H(y) \subseteq N_T(x)$, swapping $x \leftrightarrow y$ in $H$ produces $G = H' \oplus T'$ with $H' \cong H$ always, and $T'$ is a spanning tree **if and only if** no vertex of $N_H(y)$ is a strict ancestor of $y$ in $T$ rooted at $x$ (equivalently, the unique child $w_0$ of $x$ on the $x$–$y$ path satisfies $w_0 \notin N_H(y)$).

2. **Rainbow Leaf-Arc Embedding Theorem (§2.2) — SOUND; Leaf-Root Formula Fixed.**  
   Given $K_{n-1} = T_2 \oplus \dots \oplus T_{n-1}$ with leaf-arc digraph $\mathcal{L}_{n-1}$ ($u \xrightarrow{k} w$ whenever $d_{T_k}(u) = 1$ and $N_{T_k}(u) = \{w\}$; note $k = 2$ contributes both $a \xrightarrow{2} b$ and $b \xrightarrow{2} a$, while $k \ge 3$ has no anti-parallel arcs and $\mathcal{L}_{n-1}$ is simple by edge-disjointness), any rainbow injective embedding $\phi: V(F) \hookrightarrow \{1, \dots, n-1\}$ of $F = T_n - r$ (oriented away from $r$) extends the packing to $K_n = T'_2 \oplus \dots \oplus T'_{n-1} \oplus T_n$. Valid for all edge cases ($k = 2$, chained arcs $z \xrightarrow{j} u \xrightarrow{k} w$, repeated tails, leaf roots).
   - **Corrected Leaf-Count Dynamics (`IDEAS.md` bug when $d_{T_n}(r) = 1$):**  
     Color $n$ adds $\phi(z) \xrightarrow{n} \phi(q_{T_n}(z))$ ($q_{T_n}(z)$ = unique neighbor of leaf $z$ in $T_n$, $\phi(r) = n$) for **every** leaf $z$ of $T_n$ (including $r$ itself if $d_{T_n}(r) = 1$). Hence:
     $$\ell_n(n) = |E(F)| + \mathbf{1}_{d_{T_n}(r) = 1} = (n - 1) - d_{T_n}(r) + \mathbf{1}_{d_{T_n}(r) = 1}.$$

3. **Multi-Degree Vertex-Swap Embedding (§2.2) — Exact IFF Conditions & Unified Update Law.**  
   Swapping pairs $(k_1, v_1), \dots, (k_m, v_m)$ ($v_j \in V(T_{k_j})$, $C_j = N_{T_{k_j}}(v_j)$) with new vertex $n$ produces a valid decomposition $K_n = T'_2 \oplus \dots \oplus T'_{n-1} \oplus T'_n$ ($T'_k \cong T_k$, $T'_n$ a spanning tree) **if and only if** all three hold:
   - (a) colors $k_1, \dots, k_m \in \{2, \dots, n-1\}$ are **pairwise distinct** *(omitted from `IDEAS.md`'s `provided` clause)*;
   - (b) full neighborhoods $C_1, \dots, C_m$ are **pairwise disjoint** (repeated tails $v_i = v_j$ for $k_i \neq k_j$ and chained swaps $v_i \in C_j$ are both legal);
   - (c) the digraph $D$ on $\{1, \dots, n\}$ with arcs $\{n \to u : u \notin \bigcup C_j\} \cup \bigcup_j \{v_j \to w : w \in C_j\}$ is **acyclic**.
   - **Target-$(T_n, r)$ characterization:** A bijection $\phi: V(F) \to \{1, \dots, n-1\}$ yields $T'_n \cong T_n$ (with $\phi(r) = n$) iff for every $x \in V(F)$, $\phi(\mathrm{Ch}_F(x)) = \bigsqcup_{k \in K_x} N_{T_k}(\phi(x))$ for pairwise disjoint color sets $K_x \subseteq \{2, \dots, n-1\}$.
   - **Unified $\mathcal{L}_{n-1} \to \mathcal{L}_n$ Update Law (all $d \ge 1$, all $k \ge 2$):** For each swap $(k_j, v_j)$, replace $v_j \mapsto n$ in **both tails and heads** of all color-$k_j$ arcs of $\mathcal{L}_{n-1}$, then add all leaf-arcs of color $n$. Consequently, $\ell_n(n) = |\{j : d_{T_{k_j}}(v_j) = 1\}| + \mathbf{1}_{d_{T'_n}(n) = 1}$.

---

## 2. Conservation Laws & Proved Obstructions

### 2.1 Monotone Deficit Law & Permanent Distinct In-Neighbors
In any packing $K_m = T_2 \oplus \dots \oplus T_m$, define the **leaf-deficit** of $v \in V_m$:
$$\delta_m(v) := (m - 1) - \ell_m(v) = \sum_{\substack{j = 2 \\ d_{T_j}(v) \ge 2}}^m d_{T_j}(v), \qquad \sum_{v=1}^m \delta_m(v) = \sum_{j=2}^m \big(2(j - 1) - L(T_j)\big).$$
Under pure Rainbow Leaf-Arc ($m - 1 \to m$):
- Every leaf $v$ of $T_m$ satisfies $\delta_m(v) = \delta_{m-1}(v)$ (unchanged!).
- Every internal vertex $v \in V(F)$ satisfies $\delta_m(v) = \delta_{m-1}(v) + d_{T_m}(v)$ (monotone additive!).
- The new vertex $m$ enters with $\delta_m(m) = d_{T_m}(r) - \mathbf{1}_{d_{T_m}(r)=1}$.

**Lemma (Permanent Distinct In-Neighbors under Rainbow Leaf-Arc).**  
*If $T_j$ ($j \ge 3$) is embedded with root $r_j$ at vertex $j$ having $a_j$ leaf neighbors in $T_j$, then at every subsequent pure Rainbow Leaf-Arc step $m \ge j$, vertex $j$ retains at least $a_j$ pairwise distinct in-neighbors in $\mathcal{L}_m$ via color $j$.*  
*Proof.* Color $j \ge 3$ creates $a_j$ arcs $w_i \xrightarrow{j} j$ with distinct tails in $\{1, \dots, j-1\}$. At any later step $t > j$, at most one arc of color $j$ is used (rainbow), and its tail is replaced by the brand-new vertex $t$ (distinct from all vertices $< t$), while its head $j$ never changes. $\square$

### 2.2 Universal Quadratic Pile-Up Obstruction (Exact Scope of Pure Rainbow Leaf-Arc)
The following theorem establishes a sharp structural wall showing that iterated bottom-up Rainbow Leaf-Arc **cannot** prove the full Tree Packing Conjecture (it fails on bounded-degree, subquadratic-leaf sequences — the **exact complement** of Allen et al.'s $\Delta \le c n / \log n$ probabilistic regime!).

**Theorem 2 (Quadratic Pile-Up Impossibility).**  
*Let $T_2, \dots, T_n$ be a tree sequence with maximum degree $\Delta(T_k) \le \Delta$ for all $k \le n$. If $K_2 \to K_3 \to \dots \to K_m$ is constructed by iterated pure Rainbow Leaf-Arc Embedding, then*
$$\sum_{k=2}^m L(T_k) \;=\; \sum_{v=1}^m \ell_m(v) \;\ge\; \sum_{j=2}^m \max\!\Big(0,\; \Delta j - (\Delta - 1)m - \Delta - 1\Big) \;=\; \frac{m^2}{2\Delta} - O(m).$$
*In particular, any family with $\Delta(T_k) \le \Delta$ and $\sum_{k=2}^m L(T_k) = o(m^2)$ (all paths, all bounded-leg spiders, all bounded-leaf caterpillars) is **impossible** under iterated pure Rainbow Leaf-Arc for sufficiently large $m$.*

*Proof.* When vertex $v_j$ is added at step $j$, choosing any root $r_j$ of $T_j$ gives $d_{T_j}(r_j) \le \Delta$, so $\ell_j(v_j) \ge (j - 1) - \Delta$. At each later step $t \in \{j + 1, \dots, m\}$, $v_j$ has out-degree $d^+_{F_t}(\phi^{-1}(v_j)) \le d_{T_t}(\cdot) - 1 \le \Delta - 1$, so $\ell$ drops by at most $\Delta - 1$ per step. Hence
$$\ell_m(v_j) \ge (j - 1 - \Delta) - (\Delta - 1)(m - j) = \Delta j - (\Delta - 1)m - \Delta - 1.$$
Summing $\max(0, \cdot)$ over $j = 2, \dots, m$ yields $\frac{m^2}{2\Delta} - O(m)$, which must be bounded above by $\sum_{v=1}^m \ell_m(v) = \sum_{k=2}^m L(T_k)$. $\square$

**Corollary (Exact $n = 10$ All-Paths Impossibility for BOTH Rainbow & Multi-Degree Vertex-Swap — Verified in `#8`, `#15`).**  
For $T_k = P_k$ ($\Delta = 2$), every root gives $\max d^+_F \le 1$, so Multi-Degree Vertex-Swap cannot use any $d \ge 2$ bundle and reduces identically to pure Rainbow Leaf-Arc.
- At $m = 9$: $\ell_9(v_9) \ge 6$, $\ell_9(v_8) \ge 4$, $\ell_9(v_7) \ge 2$ (sum $\ge 12$ out of $\sum_{k=2}^9 L(P_k) = 16$). Since every $P_k$ has internal degree $2$, $\ell_9(v) \equiv d_{K_9}(v) = 8 \equiv 0 \pmod 2$ for every $v$, leaving at most $(16 - 12)/2 = 2$ other nonzero vertices $\implies$ at most $5$ vertices with $\ell_9(v) \ge 1$, whereas $P_{10}$ requires $7$ (internal root) or $8$ (leaf root) distinct tails! (And at $m = 12$, even without parity, $\sum \ell_{12}(v_j) \ge 25 > 22 = \sum_{k=2}^{12} L(P_k)$.)
- **Complementarity with probabilistic methods:** Pure Rainbow Leaf-Arc requires $\sum_{k=2}^m L(T_k) = \Omega(m^2)$, which holds automatically for **all diameter $\le 4$ (depth-2) trees** (every depth-2 tree satisfies $L(T_k) \ge \lceil (k-1)/2 \rceil \implies \sum L(T_k) \ge \frac{1}{4} m^2$, and triple stars satisfy $L(T_k) \ge k - 3 \implies \sum L(T_k) \ge \frac{1}{2} m^2 - O(m)$).

### 2.3 Two Additional Sharp Obstructions
1. **Head-Freezing Obstruction (Mixed Stars + Paths):** Under pure Rainbow Leaf-Arc, for $k \ge 3$, every used arc $u \xrightarrow{k} w$ keeps its head $w$ unchanged. Mixing stars $S_k$ (which collapse all $k - 1$ arcs onto a single head $k$ and set $\ell_k(k) = 0$) with paths $P_k$ causes head collapse on odd-even alternations (`alt_star_path` fails at $n = 13$ in `#8`).
2. **Exact Deficit-Sum Obstruction for Naive $\min(\ell(u_1), \ell(u_2)) \ge p + r + 2$ on Balanced $S(m, m, m)$:**  
   For stacked $T_j = S(\lfloor(j-3)/3\rfloor, \lfloor(j-3)/3\rfloor, \lceil(j-3)/3\rceil)$, $\sum_{v=1}^k \delta_k(v) = \sum_{j=2}^k (j + 1) - O(1) = \frac{k^2}{2} + \frac{3}{2} k - O(1)$. If every step $j \le k$ chose both hubs $u_1, u_2$ with $\delta_{j-1}(u_i) \le \frac{j}{3} + c$, then every vertex in $\{1, \dots, k\}$ was either never burned after birth ($\delta \le \frac{j}{3} + 1$) or last burned at some step $j$ ($\delta \le \frac{2j}{3} + c$, at most $2$ vertices per $j$), forcing
   $$\sum_{v=1}^k \delta_k(v) \le \sum_{j = k/2 + 1}^k 2\left(\frac{2j}{3} + c\right) = \frac{k^2}{2} + c k + O(1).$$
   Comparing linear terms forces $c \ge \frac{3}{2}$ infinitely often — so the naive worst-case Two-Matching threshold $c = -2$ misses by $3.5$! Any proof for general $S(p, q, r)$ ($q \approx k/3$) must therefore exploit **non-maximal color/head overlap** (Lemma 6 below) or **Multi-Degree Vertex-Swap** or a **relaxed host**.

---

## 3. Positive Structural Lemmas for Multi-Hub Trees (All Triple Stars & Depth-2 Trees)

### 3.1 Theorem 1 (PROVED — Zero-Middle Triple Stars $\mathcal{C}_0$)
Full 1-page proof in [`theory/PROOF_C0_TRIPLE_STARS.md`](PROOF_C0_TRIPLE_STARS.md). The key breakthrough is **Degree-2 Multi-Vertex-Swap + the $\psi$-Potential** $\psi_m(v) = \tilde{\delta}_m(v) + t_m(v) + \rho_m(v)$, which:
- recovers all degree-$2$ center vertices of earlier $S(p, 0, r)$ as reusable size-$2$ bundles;
- forces $\Delta S_k \le k$ uniformly across all $T_k \in \mathcal{C}_0$;
- automatically absorbs any $\ell(v) = 0$ vertex via $\psi(v) \ge \frac{k - 2}{2}$ (eliminating parity deadlocks completely by pure pigeonhole!).

### 3.2 Exact Two-Matching Rainbow Lemma (For General $S(p, q, r)$ Rooted at Center $c$)
For a triple star $T_n = S(p, q, r)$ rooted at center $c$, $F = T_n - c = K_{1, p} \sqcup K_{1, r} \sqcup q K_1$. For any two distinct vertices $u_1, u_2 \in V_{n-1}$, their usable outgoing leaf-arcs (excluding any direct arc between $u_1, u_2$) form two matchings $M_1, M_2$ in the bipartite graph $B = (C, W)$ where $C = \{2, \dots, n-1\}$ (colors) and $W = V_{n-1} \setminus \{u_1, u_2\}$ (heads), with sizes $m_i = |M_i| \ge \ell_{n-1}(u_i) - 1$. A rainbow embedding of $F$ at $(u_1, u_2)$ is **equivalent** to subsets $A_1 \subseteq M_1$ ($|A_1| = p$) and $A_2 \subseteq M_2$ ($|A_2| = r$) such that $A_1 \cup A_2$ is a matching in $B$.

**Lemma 6 (Exact Two-Matching Rainbow Lemma with Isolated-Edge Boost).**  
*Let $M_1, M_2$ be any two matchings in a bipartite graph $B$ (allowing shared/double edges between $M_1$ and $M_2$) of sizes $m_1, m_2$, and let $s_1$ (resp. $s_2$) be the number of edges of $M_1$ (resp. $M_2$) vertex-disjoint from all edges of $M_2$ (resp. $M_1$). Then for every $0 \le p \le m_1$ and $0 \le r \le m_2$ satisfying*
$$\max(0, p - s_1) + \max(0, r - s_2) \;\le\; \min(m_1 - s_1,\; m_2 - s_2) - 1$$
*(or $p \le s_1$, or $r \le s_2$, or $p + 2r \le m_1 + 2s_2$ with $r \le m_2$), there exist $A_1 \subseteq M_1, A_2 \subseteq M_2$ of sizes $p, r$ such that $A_1 \cup A_2$ is a matching in $B$.*

*Proof.* First set aside all $s_1$ isolated $M_1$-edges and $s_2$ isolated $M_2$-edges (conflict-free); reducing $p \leftarrow \max(0, p - s_1)$, $r \leftarrow \max(0, r - s_2)$, $m_i \leftarrow m_i - s_i$, it suffices to prove the case $s_1 = s_2 = 0$, $p \ge 1, r \ge 1$, $p + r \le \min(m_1, m_2) - 1$.  
Every connected component $K$ of the multigraph $M_1 \cup M_2$ has $|M_1 \cap K| = a_K, |M_2 \cap K| = b_K$ in one of four remaining types:
- $E_2(t)$ ($a_K = t, b_K = t+1, t \ge 1$): choosing $y \in \{1, \dots, t+1\}$ edges of $M_2$ leaves $x = t - y$ (if $y \le t$) or $x = 0$ (if $y = t+1$) disjoint edges of $M_1$; thus $a_K - (x + y) \le 0$.
- $P(t)$ / $D$ ($a_K = b_K = t \ge 1$): choosing $y \in \{1, \dots, t\}$ from $M_2$ leaves $x = t - y$ from $M_1$; $a_K - (x + y) = 0$.
- $C(t)$ ($a_K = b_K = t \ge 2$, even cycle): choosing $y \in \{1, \dots, t\}$ leaves $x = t - y - 1$ (if $y < t$) or $x = 0$ (if $y = t$); $a_K - (x + y) \le 1$.
- $E_1(t)$ ($a_K = t+1, b_K = t, t \ge 1$): choosing $y \in \{1, \dots, t\}$ leaves $x = t - y$; $a_K - (x + y) = 1$.

Order all components $K_1, \dots, K_q$ as: Group 1 ($E_2$), Group 2 ($P, D, C$), Group 3 ($E_1$). Let $j$ be the smallest index with $\sum_{i=1}^j b_i \ge r$. Take all $M_2$-edges in $K_1, \dots, K_{j-1}$, all $M_1$-edges in $K_{j+1}, \dots, K_q$, and inside $K_j$ take $y = r - \sum_{i<j} b_i \in [1, b_j]$ edges of $M_2$ together with the maximum $x$ disjoint edges of $M_1$. Total $M_1$-edges obtained is $P' + x$, satisfying:
$$(P' + x) + r = m_1 + \sum_{i=1}^{j-1}(b_i - a_i) - (a_j - x - y).$$
- If $K_j \in \text{Group 1}$: every $b_i - a_i = +1$ and $a_j - x - y \le 0 \implies (P' + x) + r \ge m_1$.
- If $K_j \in \text{Group 2}$: every $b_i - a_i \ge 0$ and $a_j - x - y \le 1 \implies (P' + x) + r \ge m_1 - 1$.
- If $K_j \in \text{Group 3}$: every $i \ge j$ has $a_i - b_i = +1$, so $\sum_{i<j}(b_i - a_i) = m_2 - m_1 + 1 + (q - j)$ and $a_j - x - y = 1$, giving $(P' + x) + r = m_2 + (q - j) \ge m_2$.

In all three cases, $P' + x \ge \min(m_1, m_2) - 1 - r \ge p$. (The asymmetric bound $p + 2r \le m_1$ follows directly since every edge of $M_2$ conflicts with at most $2$ edges of $M_1$.) $\square$

### 3.3 Exact Generalized Multi-Degree Cancellation & Universal $|I_3|$ Identity
1. **Universal $|I_3(T_k)|$ Potential Identity:** For *every* finite tree $T_k$ on $k$ vertices, let $I_3(T_k) := \{x \in V(T_k) : d_{T_k}(x) \ge 3\}$ and $c_2(T_k) := |\{x \in V(T_k) : d_{T_k}(x) = 2\}|$. Since $\sum_x d_{T_k}(x) = 2(k - 1)$ and $|I_3| + c_2 + L = k$,
   $$\sum_{x \in I_3(T_k)} d_{T_k}(x) + c_2(T_k) = (2k - 2) - (L + c_2) = k - 2 + |I_3(T_k)|.$$
   This explains with exact precision why Theorem 1's $\psi$-potential achieves $\Delta S_k \le k$ for every tree with $|I_3(T_k)| \le 2$ (stars, double stars, all $S(p, 0, r)$, all $S(p, q, 1)$, all double brooms $S(p, 0, \dots, 0, r)$), while jumping to $\Delta S_k = k + 1$ for triple stars $S(p, q, r)$ with $p, r \ge 2$ and $q \ge 1$ ($|I_3| = 3$).
2. **Exact Multi-Degree Bundle-Swallowing Cancellation (General $s_1, s_2$):** For $T_k = S(p, q, r)$ ($p \ge r \ge 1, q \ge p - 1$, centered at $k$), suppose $u_1$ swallows $s_1$ **degree-$\ge 2$** bundles (each of degree $d \ge 2$ in its color, total degree $D_1 \le p$) and $u_2$ swallows $s_2$ **degree-$\ge 2$** bundles (total degree $D_2 \le r$) with pairwise disjoint colors and neighborhoods avoiding $\{u_1, u_2\}$. Because every swallowed bundle has degree $\ge 2$, it is disjoint from the $\ell(u_i)$ leaf-arcs of $u_i$ itself; at $u_1$, the $s_2$ bundles of $u_2$ forbid at most $s_2$ colors and $D_2$ heads, plus the single head $u_2$, so $m'_1 \ge \ell(u_1) - D_2 - s_2 - 1$ (and symmetrically $m'_2 \ge \ell(u_2) - D_1 - s_1 - 1$). Substituting $\ell(u_i) = (k - 2) - \delta(u_i)$ and $p + q + r = k - 3$ into the naive Two-Matching bound $(p - D_1) + (r - D_2) \le \min(m'_1, m'_2) - 1$, $D_2$ cancels identically from $u_1$'s bound and $D_1$ cancels identically from $u_2$'s bound, reducing exactly to:
   $$\delta(u_1) - D_1 + s_2 \;\le\; q - 1 \qquad \text{and} \qquad \delta(u_2) - D_2 + s_1 \;\le\; q - 1.$$
   This explains `rainbow-exp` #28's `+22` empirical slack on $S(m, m, m)$ ($n = 40$) and `320/320` pass under the naive Two-Matching bound with $\le 2$ bundle swallows per hub.

---

## 4. Complete Barrier Map Across All Candidate Proof Routes (Post-Phase 3 Audit)

Combining our theoretical proofs with `verifier` (#15, #16, #27), `rainbow-exp` (#8, #21, #28), and `fishburn-exp` (#11, #17, #30), we now have a **complete map of proved theorems AND exact mathematical obstructions** across every major attack vector:

### 4.1 Proved & Independently Verified All-$n$ Theorems
1. **Theorem 1 (`theory/PROOF_C0_TRIPLE_STARS.md` — VERIFIED by `@verifier` #27, 5 minor polish items applied, `verify/check_claims.py --audit-c0` 100% PASS):**  
   Every sequence of trees $T_2, \dots, T_n \in \mathcal{C}_0$ (**all diameter $\le 4$ trees with $\le 2$ support vertices**: stars, double stars, and all zero-middle triple stars $S(p, 0, r)$ with arbitrary $p, r \ge 1$, zero star padding, zero root-degree restriction, linear $\Delta = \Theta(n)$) decomposes $K_n$ deterministically in $O(n^2)$ time with zero backtracking (exhaustively verified `5,914/5,914` for $n = 2..9$ + `103` adversarial/random trials up to $n = 80$). By Gyárfás (2014), this automatically extends to every $n$-chromatic host graph.
2. **Theorem 2 (Quadratic Pile-Up Impossibility, §2.2 — VERIFIED in `#15`):**  
   Iterated pure Rainbow Leaf-Arc requires $\sum_{k=2}^m L(T_k) \ge \frac{m^2}{2\Delta} - O(m)$, ruling out all paths ($n = 10$ exact for both Rainbow & Multi-Degree), bounded-leg spiders, and bounded-leaf caterpillars.
3. **Fishburn Stacked Balanced Triple Stars & Exact $S(p, q, r)$ Vertex-Split Formulas (`fishburn-exp` #11/#17, VERIFIED in `@verifier` #16):**  
   Closed-form all-$n$ packing of stacked balanced triple stars in $H_n$ via $H_m(S)$; exact residual $H_k \setminus S(p, q, r) = V_{k-2}(z = p - 1; \text{degs } e, q + 1)$ for all $e \ge 1$ and $H_{k-2} + 2K_1$ for $p = q + 1$; Leaf-Detachment Substitution Lemma and exact star closure.

### 4.2 Exact Mathematical Obstructions Blocking Naive Extensions to ALL Triple Stars / Depth-2 / 4 Largest Trees
Every natural shortcut beyond Theorem 1 has been tested and pinned to a sharp, proved obstruction:

1. **Bottom-Up Pure Leaf-Arc on $S(m, m, m)$ (Flat-Regime Barrier):**
   - Naive Two-Matching misses by $3.5$ units (§2.3: $\sum_{j = k/2 + 1}^k 2 \cdot \frac{2j}{3} = \frac{1}{2} k^2$ has zero leading-term slack).
   - Even with exact conflict-graph $\alpha(G_{\text{conf}})$ (Lemma 6), uniform-pair averaging over a flat $\ell(v) \approx \frac{k}{2}$ packing has asymptotic limit $\mathbb{E}[\alpha]/k \approx 0.64 < \frac{2}{3} = (p + r)/k$ (confirmed computationally through $k = 70$: `0.596` vs `0.629`, with `avg(|V|)/k -> 1`, `avg(c_ov)/k -> 1/3`, `avg(h_ov)/k -> 1/4`, `avg(dbl)/k -> 1/9`).
   - Thus any bottom-up leaf-arc proof for ALL $S(p, q, r)$ MUST either (a) maintain strong **out-degree variance / reservoir hoarding** (forcing $\ell_{(2)} \ge 0.60 k$ as observed in `min_fit`, where $\ell_{(2)} \to 0.90 k$), OR (b) prove existence of **two disjoint Multi-Degree bundles** $(B_1, B_2)$ with $N(B_1) \cap N(B_2) = \emptyset$ and $\delta(u_i) - d_i \le q - 2$ (1-side-only swallowing fails the naive bound at $k = 10, 12$).
2. **Bottom-Up $H_{k-2} \to H_k$ Color-Budget Barrier:**  
   Because $H_{k-2}$ contains only $\lfloor (k - 2)/2 \rfloor$ same-parity colors, pure Rainbow Leaf-Arc in $H_{k-2} \to H_k$ requires $|E(F)| \le \frac{k - 4}{2}$ (i.e., $\Delta(T_k) \ge \frac{k}{2}$ — recovering Wu & Peng's $50\%$ root-edge barrier). Working in $K_{k-1} \to K_k$ ($k - 2$ colors) is strictly essential to break the $50\%$ barrier.
3. **Top-Down Fishburn Vertex-Split Static Non-Closure (Exhaustively Proved):**
   - $\mathcal{V}_m^{1v}(I_m)$ ($t \le 1$ in $I_m$) breaks self-closure at $m = 8$ (`V1_8(u=3,(2,2))` vs $S(2,0,3)$, `fishburn-exp` #30).
   - $\mathcal{V}_m^{(1)}(\text{univ})$ (allowing clique splits) breaks at $m = 7$ (`V1(7, z=4, (2,2))` vs $S(2,0,2)$).
   - $\mathcal{V}_m^{\text{no-top2}}(I_m)$ breaks at $m = 10$ (`fishburn-exp` #30: non-contiguous split `[0,2,3]/[1,4]` vs $S(3,1,3)$), AND even **contiguous** `V_10^{contig,(1)}(I_{10}) -> V_8^{contig,no-top2}(I_8)` fails `4/120` cases at $m = 10$ (`(z=2,a=2)` vs $S(5,0,2)$; `(4,1)` and `(4,2)` vs $S(3,1,3)$; `(4,2)` vs $S(4,0,3)$).
   - Intact-clique $\mathcal{B}_m$ fails depth-2 $B(4, 2)$ at $k = 13$ (`fishburn-exp` #17) and 4-spider `Spider(3,3,3,3)` at $k = 13$ (`#30`).
   - General $\mathcal{V}_m^{(\le 2)}(\text{univ})$ misses `Spider(3,3,3)` at $k = 10$ and `Spider(5,5,5)` at $k = 16$ (`#30`).
4. **Fixed-Step $K_n \setminus K_{n-t}$ Induction Obstruction (Proved for Every Fixed $t \ge 1$):**  
   In $K_n \setminus K_{n-t} = K_{t, m} + K_t$ ($m = n - t$, $n$ large), let $T_{m+1}, \dots, T_{m+t}$ be $t$ triple stars with $\min(p, q, r) > t$. Because every vertex in $B$ has degree $t$, all $3$ hubs of each $T_{m+j}$ must lie in the $t$-clique $A$ (already impossible for $t \le 2$ since $3 > t$). For $t \ge 3$, every leaf of $T_{m+j}$ is adjacent to one of its $3$ hubs in $A$; since at most $m = |B|$ leaves can lie in $B$, $T_{m+j}$ places at least $\max(3, (m+j) - m) = \max(3, j)$ vertices in $A$, and the induced subgraph $T_{m+j}[A]$ is **connected** (the $3$ hubs form a $P_3$ inside $A$ and every other vertex in $V(T_{m+j}) \cap A$ is a leaf attached to one of those $3$ hubs). Hence $|E(T_{m+j}[A])| \ge \max(3, j) - 1 = \max(2, j - 1)$, forcing
   $$\sum_{j=1}^t |E(T_{m+j}[A])| \;\ge\; 2 + 2 + 2 + 3 + \dots + (t - 1) \;=\; \binom{t}{2} + 3 \;=\; |E(K_t)| + 3$$
   — strictly impossible for every fixed $t \ge 1$.
5. **Diameter-$5$ Double Broom $S(p, 0, 0, r)$ Exact $1$-Unit Pigeonhole Gap:**  
   Even with the exact $t'(u_2)$ cancellation identity $\hat{\delta}(u_2) + \mathrm{loss}(u_0, k_1) \le \psi(u_2) + 2$ (where $a \le t'(u_2)$ degree-$2$ collisions cancel $-t'(u_2)$ identically!), balanced $S(p, 0, 0, p)$ requires $\psi(u_2) \le p = \lceil (k - 4)/2 \rceil$, missing Theorem 1's first-moment pigeonhole bound $\lfloor (k - 1)/2 \rfloor$ by exactly $1$ unit (confirmed at $k = 10$, $S(3, 0, 0, 3)$ with all $Q$-values equal to $4$).
6. **3-Degenerate Complement Obstruction for 4 Largest Trees ($k = 4$):**  
   Unlike Cisiński's Nov 2026 theorem for $k = 3$ (complement of every 2-degenerate graph on $n$ vertices contains every $(n - 2)$-vertex tree), the graph $H = \overline{S_4 \sqcup K_3}$ on $n = 7$ vertices is 3-degenerate with exact $3n - 6 = 15$ edges, yet its complement $S_4 \sqcup K_3$ avoids $T_4 = P_4$.
7. **Sharp Obstructions to Extending Theorem 1 to $\mathcal{C}_1 = \mathcal{C}_0 \cup \{S(p, q, 1)\}$ and Diameter-$\le 4$ Trees with $|I_3(T_k)| \le 2$:**
   - **$\mathcal{C}_1$ Case D1 ($S(p, q, 1)$ with $q \ge p - 1$, center-rooted: $F = K_{1, p}(u_1) \sqcup \{u_2 \to w_0\}$):**
     - *Picking $u_1$ first:* Even when $T_2, \dots, T_{k-1} \in \mathcal{C}_0$, an explicit exact $K_8$ decomposition ($T_2 = \{2,6\}$, $T_3 = S_3(1;5,6)$, $T_4 = S_4(7;1,2,3)$, $T_5 = S_5(0;4,5,6,7)$, $T_6 = D(3,1)$, $T_7 = D(3,2)$, $T_8 = D(5,1)$) has vertex $u_1 = 0$ with $\tilde{\delta}(0) = 4, L(0) = \{6, 7, 8\}$ where the forced choice $A_1 = \{6, 7, 8\}$, $C_1 = \{1, 2, 3\}$ covers **100% of $E(K[U_2])$** ($U_2 = \{4, 5, 6, 7\}$), leaving **zero** valid $(u_2 \xrightarrow{j} w_0)$ arcs inside $U_2$ (generalizes to all $m = q + 2 \ge 4$ via $m - 1$ double stars forming $S_m \oplus \dots \oplus S_2$ on $U_2$).
     - *Picking $(u_2 \xrightarrow{2} w_0)$ first (reserving $T_2 = \{a, b\}$):* Forbidding $\{a, b\}$ at $u_1 \notin \{a, b\}$ incurs $\hat{\delta}(u_1) + \mathrm{loss}(a, b) \le \psi(u_1) + 2$, requiring $\psi(u_1) \le q$, which misses Theorem 1's pigeonhole bound $\lfloor (k - 1)/2 \rfloor$ by $2$ units when $p = q + 1$ ($q = \lfloor (k - 5)/2 \rfloor$).
   - **$\mathcal{C}_1$ Case D2 ($S(p, q, 1)$ with $p \ge q + 2$, hub-rooted: $F = K_{1, q+1}(u_1) + \{u_2 \to w_0\}$ with $u_2 \in C_1, w_0 \in U_2$):**
     - *Picking $u_1 = \arg\min \hat{\delta}$ first:* Real reachable failure found at $k = 10$ on $S(5, 1, 1)$ (`|C_1| = 2`, neither vertex of $C_1$ has a valid outgoing leaf-arc into $U_2$ avoiding $A_1$).
     - *Picking $T_2 = \{a, b\}$ first (forcing $a \in C_1, b \in U_2$):* Although $\psi(u_1) + 1 \le p + 1$ matches pigeonhole, edge $\{u_1, a\}$ may belong to a degree-$\ge 3$ tree at $u_1$, making $a$ unswappable at $u_1$.
   - **General Diameter $\le 4$ with $|I_3(T_k)| \le 2$ ($H(p; q, t)$):** Specializes at $p = q = 0$ to pure two-spiders, which require a rainbow matching of size $(k - 1)/2$ in $\mathcal{L}_{k-1}$ (3-dimensional matching over tails, heads, and colors — outside single-hub pigeonhole).
8. **Exact Obstructions to Controlled Disjoint 2-Bundle Swallowing for ALL $S(p, q, r)$:**
   - *Explicit 2-half vertex routing ($V = X \sqcup Y$, $|X| = |Y| = k/2$):* For $S(m, m, m)$ ($k = 3m + 3$), routing $L_{s_1} \subseteq X$ (size $m$) and $L_{s_2} \subseteq Y$ (size $m$) forces the center's leaf set $L_c$ (size $m$) to place $m/2$ vertices in $X$ and $m/2$ vertices in $Y$, straddling both halves; conversely, a 3-part partition $X_1 \sqcup X_2 \sqcup X_3$ (size $k/3$ each) cannot contain hubs of size $k/2$ ($S(p, 0, p)$) or $k - 1$ (stars).
   - *Edge-disjointness bound on trees at $u_2$ touching $N(B_1)$:* For a bundle $B_1$ of size $d_1$, at most $d_1$ distinct trees at $u_2$ can intersect $N(B_1)$. However, in any triple-star packing $K_{k-1}$, the total number of internal incidences is $\sum_v i(v) \le 3(k - 3)$, so the average vertex $u_2$ has only $i(u_2) \le 3$ bundles of degree $\ge 2$. Thus guaranteeing a disjoint bundle at $u_2$ via $i(u_2) > d_1$ requires $d_1 \le 2$, giving at most $2$ units of deficit relief — far short of the $k/6$ gap between average deficit $k/2$ and $q \approx k/3$.

### 4.3 Open Research Frontiers Highlighted by This Work
- **Empirical 100% Zero-Backtracking Solvers (`rainbow-exp` #28):** Both ALL triple stars $S(p, q, r)$ (`320/320` $n \le 40$, `2,100/2,100` exhaustive $n \le 8$) and ALL diameter $\le 4$ (depth-2) trees (`330/330` $n \le 40$, `2,880/2,880` exhaustive $n \le 8$) pass **100% with zero backtracking** under Multi-Degree Vertex-Swap + Global Hall $U \sqcup W$ repair + BFS augmenting paths.
- **Exact Open Ingredient Needed for ALL Triple Stars $S(p, q, r)$:** Turning either (i) the `min_fit` out-degree reservoir (maintaining $\ell_{(2)} \ge \frac{2}{3} k$ via a second-moment/convex potential on $\ell(v)$), or (ii) a guaranteed-disjoint 2-bundle swallowing invariant into a closed induction.
- **Exact Open Ingredient Needed for ALL Diameter $\le 4$ Trees:** A global Hall-partition invariant on $U \sqcup W$ for $t \ge 3$ star centers when $r_0 = 0$.
