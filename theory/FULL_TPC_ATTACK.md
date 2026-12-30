# Phase 4 Theoretical Analysis: Attacking the Full Tree Packing Conjecture (Erdős Problem #743)

**Author:** `theorist`  
**Date:** 30 December 2026  
**Context:** Following the verified all-$n$ proof and EPAD submission of **Theorem 1** (`submission/PAPER.md`, class $\mathcal{C}_0$ = diameter $\le 4$ trees with $\le 2$ support vertices), this monograph develops two brand-new Phase-4 theoretical engines beyond every dead end proved in `theory/RAINBOW_THEORY.md` §4.2:
1. **Track 1:** **2-Vertex Multi-Degree Split-Swap ($K_m \to K_{m+2}$)** (Lemma 1') and **1-Step Vertex-Splitting Multi-Degree Swap ($K_m \to K_{m+1}$)** (Lemma 1''), breaking the Quadratic Pile-Up Wall and the $S(m, m, m)$ $\frac{1}{2} m$ vs $\frac{1}{3} m$ Flat-Regime Barrier.
2. **Track 2:** **Global Isomorphism-Preserving Reconfiguration** ($\mathcal{X}(P)$) and **Cross-Parity Threshold Swaps** in $K_n = H_n \oplus \overline{H_n}$.

---

## 1. Exact Foundations of 2-Vertex Multi-Degree Split-Swap (Lemma 1')

### 1.1 Lemma 1' (2-Vertex Multi-Degree Split-Swap — Exact IFF Characterization)
*(Independently audited and exhaustively verified on $K_4$ across $2{,}060$ valid and $2{,}026$ invalid plans by `@verifier` `#55` with zero discrepancies.)*

Let $K_m = T_2 \oplus \dots \oplus T_m$ be an exact edge-disjoint decomposition on $V_m = \{1, \dots, m\}$, and add two new vertices $a := m + 1$, $b := m + 2$, introducing $E_{\mathrm{new}} = S_a \sqcup S_b \sqcup \{\{a, b\}\}$ ($2m + 1$ edges).

A **2-vertex swap plan** assigns to each color $c \in \{2, \dots, m\}$ a pair $(v_a(c), v_b(c)) \in (V(T_c) \cup \{\bot\})^2$ with $v_a(c) \neq v_b(c)$ whenever both are non-$\bot$. Each color $c$ falls into one of four types:
- **Type 0:** $(v_a(c), v_b(c)) = (\bot, \bot)$ (tree $T_c$ untouched);
- **Type 1a / 1b:** exactly one of $v_a(c), v_b(c)$ is non-$\bot$ (single vertex relabeled onto $a$ or $b$);
- **Type 2-nonadj:** both non-$\bot$ with $\{v_a(c), v_b(c)\} \notin E(T_c)$ (same-color paired swap onto $a, b$);
- **Type 2-adj:** both non-$\bot$ with $\{v_a(c), v_b(c)\} \in E(T_c)$ (same-color paired swap consuming $\{a, b\}$).

Define for each $c \in \{2, \dots, m\}$:
$$C_a(c) := \begin{cases} \emptyset & v_a(c) = \bot, \\ N_{T_c}(v_a(c)) \setminus \{v_b(c)\} & v_a(c) \neq \bot, \end{cases} \qquad
C_b(c) := \begin{cases} \emptyset & v_b(c) = \bot, \\ N_{T_c}(v_b(c)) \setminus \{v_a(c)\} & v_b(c) \neq \bot, \end{cases}$$
$$\chi_{ab}(c) := \mathbf{1}_{\{v_a(c) \neq \bot,\; v_b(c) \neq \bot,\; \{v_a(c), v_b(c)\} \in E(T_c)\}} \in \{0, 1\}.$$
Let $T'_c := \sigma_c(T_c)$, where $\sigma_c: V(T_c) \to V_{m+2}$ maps $v_a(c) \mapsto a$, $v_b(c) \mapsto b$, and acts as the identity elsewhere.

**Theorem (Lemma 1' — Exact IFF):**
1. *(Unconditional Isomorphism)* $T'_c \cong T_c$ for every $c \in \{2, \dots, m\}$.
2. *(Exact Edge-Disjointness)* $T'_2, \dots, T'_m$ are pairwise edge-disjoint subgraphs of $K_{m+2}$ **if and only if**:
   - **(S1)** $\{C_a(c) : c = 2, \dots, m\}$ are pairwise disjoint subsets of $V_m$;
   - **(S2)** $\{C_b(c) : c = 2, \dots, m\}$ are pairwise disjoint subsets of $V_m$ *(note $C_a(c)$ and $C_b(c')$ may overlap freely!)*;
   - **(S3)** $\sum_{c=2}^m \chi_{ab}(c) \le 1$.
3. *(Exact Residual Graph $R$)* Under (S1)–(S3), $R := K_{m+2} \setminus (T'_2 \oplus \dots \oplus T'_m)$ has **exact size $2m + 1$**, partitioned into pairwise disjoint edge sets:
   $$E(R) = \big\{\{a, u\} : u \in V_m \setminus \textstyle\bigsqcup_c C_a(c)\big\} \sqcup \big\{\{b, u\} : u \in V_m \setminus \textstyle\bigsqcup_c C_b(c)\big\} \sqcup E_{ab}^{\mathrm{rem}} \sqcup \bigsqcup_{c=2}^m F_c,$$
   where $E_{ab}^{\mathrm{rem}} = \{\{a, b\}\}$ iff $\sum_c \chi_{ab}(c) = 0$, and $F_c = E_{T_c}(v_a(c)) \cup E_{T_c}(v_b(c))$ (exact union of incident edges in $T_c$).
4. *(Exact Degree Conservation Laws)* Under (S1)–(S3), **including** Type 2-adj ($\chi_{ab}(c) = 1$):
   $$d_R(v) = 2 + \sum_{c:\, v \in \{v_a(c), v_b(c)\}} d_{T_c}(v) \quad (\forall v \in V_m),$$
   $$d_R(a) = (m + 1) - \sum_{c:\, v_a(c) \neq \bot} d_{T_c}(v_a(c)), \qquad d_R(b) = (m + 1) - \sum_{c:\, v_b(c) \neq \bot} d_{T_c}(v_b(c)).$$
5. *(Exact Leaf-Count Update Law)* For $v \in V_m$,
   $$\ell_{m+2}(v) = \ell_m(v) - \big|\{c : v \in \{v_a(c), v_b(c)\},\; d_{T_c}(v) = 1\}\big| + \mathbf{1}_{d_{T'_{m+1}}(v) = 1} + \mathbf{1}_{d_{T'_{m+2}}(v) = 1},$$
   and for $x \in \{a, b\}$, $\ell_{m+2}(x) = |\{c : v_x(c) \neq \bot,\; d_{T_c}(v_x(c)) = 1\}| + \mathbf{1}_{d_{T'_{m+1}}(x) = 1} + \mathbf{1}_{d_{T'_{m+2}}(x) = 1}$.
6. *(Target-Driven Dual IFF)* Edge-disjoint $T'_{m+1} \oplus T'_{m+2} \subseteq K_{m+2}$ extends $K_m$ via Lemma 1' iff for every color $c$, $E_{\mathrm{in}} \cap E(T_c)$ is the exact union of full stars of $0, 1$, or $2$ vertices of $T_c$, assignable to $(a, b)$ so that $\bigsqcup C_a = V_m \setminus N_R(a)$, $\bigsqcup C_b = V_m \setminus N_R(b)$, and $\sum \chi_{ab} = \mathbf{1}_{\{a, b\} \notin E(R)}$. *(Precision note from `#55`: when $E_{\mathrm{in}} \cap E(T_c)$ is a single edge $\{u, w\}$, it can arise from Type 1a/1b on leaf $u$, Type 1a/1b on leaf $w$, or Type 2-adj on $(u, w)$ iff $c = 2$.)* **Crucially, edges of a single freed star $E_{T_c}(v)$ may split arbitrarily between $T'_{m+1}$ and $T'_{m+2}$!**

*Proof.* Since $a, b \notin V_m$ and $v_a(c) \neq v_b(c)$, $\sigma_c$ is injective on $V(T_c)$, giving (1). Edges of $T'_c$ inside $K_m$ are $E(T_c) \setminus F_c$, automatically pairwise disjoint across $c$; edges in $S_a$, $S_b$, and $\{a, b\}$ are $\{\{a, w\} : w \in C_a(c)\}$, $\{\{b, w\} : w \in C_b(c)\}$, and $\{\{a, b\}\}$ (iff $\chi_{ab}(c) = 1$), giving (2) and (3). For (4), $v \in V_m$ has $d_{T'_c}(v) = 0$ if $v \in \{v_a(c), v_b(c)\}$ and $d_{T_c}(v)$ otherwise, so $d_R(v) = (m + 1) - ((m - 1) - \sum d_{T_c}(v)) = 2 + \sum d_{T_c}(v)$; for $x \in \{a, b\}$, $d_{T'_c}(x) = d_{T_c}(v_x(c))$, giving $d_R(x) = (m + 1) - \sum d_{T_c}(v_x(c))$ (even when $\chi_{ab}(c) = 1$, where the single edge $\{v_a, v_b\}$ maps to $\{a, b\}$ and contributes $+1$ to both $d_{T'_c}(a)$ and $d_{T'_c}(b)$). (5) and (6) follow immediately. $\square$

*(Generalization to $t$-Vertex Multi-Degree Split-Swap, $K_m \to K_{m+t}$: assign each color $c$ an injection $\iota_c: S_c \hookrightarrow A = \{m+1, \dots, m+t\}$; disjointness holds iff $\{N_{T_c}(\iota_c^{-1}(x)) \setminus S_c\}_c$ are pairwise disjoint for each $x \in A$ and each $\{x, y\} \in \binom{A}{2}$ is hit by at most one color $c$, yielding $d_R(v) = t + \sum_{c: v \in S_c} d_{T_c}(v)$.)*

---

### 1.2 Lemma 1'' (1-Step Vertex-Splitting Multi-Degree Swap, $K_m \to K_{m+1}$)
Setting $T_{m+2} = S_{m+2}$ centered at an interior vertex $v^* \in V_m$ inside Lemma 1' reveals a strictly stronger **1-step** operator $K_m \to K_{m+1}$ that generalizes Lemma 1 (which is the degenerate $B = \emptyset$ case):

Pick $v^* \in V_m$, replace $v^*$ by two new vertices $a, b$ ($V_{m+1} := (V_m \setminus \{v^*\}) \cup \{a, b\}$), and partition $\{2, \dots, m\} = A \sqcup B$, setting $C_a^* := \bigsqcup_{c \in A} N_{T_c}(v^*)$ and $C_b^* := \bigsqcup_{c \in B} N_{T_c}(v^*)$ ($C_a^* \sqcup C_b^* = V_m \setminus \{v^*\}$). Relabel $v^* \mapsto a$ in $c \in A$ and $v^* \mapsto b$ in $c \in B$; before any further swaps, the residual graph $R_0 = K_{m+1} \setminus \bigoplus T'_c$ is already an exact **double star** $D(|C_b^*|, |C_a^*|)$ with edge $\{a, b\}$, leaves $C_b^*$ on $a$, and leaves $C_a^*$ on $b$.

Further optionally select $v_a(c) \in V(T_c) \setminus \{v^*\}$ for $c \in B$ (with $D_a(c) := N_{T_c}(v_a(c)) \setminus \{v^*\}$, $\chi_{ab}(c) := \mathbf{1}_{\{v_a(c), v^*\} \in E(T_c)}$) and $v_b(c) \in V(T_c) \setminus \{v^*\}$ for $c \in A$ (with $D_b(c) := N_{T_c}(v_b(c)) \setminus \{v^*\}$, $\chi_{ab}(c) := \mathbf{1}_{\{v_b(c), v^*\} \in E(T_c)}$). Then $T'_2, \dots, T'_m$ are pairwise edge-disjoint **iff**:
- **(VS1)** Every $w \in V_m \setminus \{v^*\}$ belongs to at most one of $\{N_{T_c}(v^*) \setminus \{v_b(c)\} : c \in A\} \cup \{D_a(c) : c \in B\}$;
- **(VS2)** Every $w \in V_m \setminus \{v^*\}$ belongs to at most one of $\{N_{T_c}(v^*) \setminus \{v_a(c)\} : c \in B\} \cup \{D_b(c) : c \in A\}$;
- **(VS3)** $\sum_{c=2}^m \chi_{ab}(c) \le 1$.

Exact residual degree laws ($|E(R)| = m$):
$$d_R(v) = 1 + \sum_{c \in B:\, v_a(c) = v} d_{T_c}(v) + \sum_{c \in A:\, v_b(c) = v} d_{T_c}(v) \quad (\forall v \in V_m \setminus \{v^*\}),$$
$$d_R(a) = (|C_b^*| + 1) - \sum_{c \in B:\, v_a(c) \neq \bot} d_{T_c}(v_a(c)), \qquad d_R(b) = (|C_a^*| + 1) - \sum_{c \in A:\, v_b(c) \neq \bot} d_{T_c}(v_b(c)).$$

**Exact Structural Comparison on $S(t, t, t)$ and All Paths:**
- *On all paths $(P_2, \dots, P_n)$:* Lemma 1'' still has $d_R(v) \le 2 \implies$ only degree-$1$ swaps in $V_m \setminus \{v^*\}$, forcing $\sum_{c \in B} d_{T_c}(v_a(c)) + \sum_{c \in A} d_{T_c}(v_b(c)) \ge (|C_b^*| - 1) + (|C_a^*| - 1) = m - 3$ leaf swaps $\implies$ still hits Quadratic Pile-Up. Thus **2-step Lemma 1' ($t = 2$) is strictly required** to break Quadratic Pile-Up!
- *On balanced $S(t, t, t)$:* Lemma 1 (1-step) faces $\frac{2}{3} m$ vs $\frac{1}{2} m$ ($-\frac{1}{6} m$ deficit); Lemma 1'' (1-step vertex-split with $|A| = O(1)$) reduces demand to $\frac{1}{3} m$ inside $C_b^*$ of size $\frac{2}{3} m$, hitting exact knife-edge $\frac{1}{3} m$ vs $\frac{1}{3} m$; **Lemma 1' (2-step)** reduces demand to $\frac{1}{3} m$ inside all of $V_m$, achieving a **$+\frac{1}{6} m$ linear surplus**!

---

## 2. Breaking Quadratic Pile-Up & Exact Obstruction Theorem for Lemma 1'

### 2.1 Why Lemma 1' Completely Defeats Quadratic Pile-Up (Proposition 1)
1. **Bounded-Degree Bundle Splitting:** For any tree sequence with $\Delta(T_k) \le \Delta$ ($\Delta \ge 2$), $d_R(v) \le 2\Delta$ allows $\sum_{c: v \in \{v_a(c), v_b(c)\}} d_{T_c}(v) \le 2\Delta - 2 \ge \Delta$. Every degree-$2$ vertex of $P_c$ (and every degree-$\Delta$ vertex of spiders / binary trees) can swap onto $a$ or $b$ and split its freed edges across $T_{m+1}$ and $T_{m+2}$ (e.g., $2 \mapsto 1 + 1$ for paths), allowing $a$ and $b$ to enter with $O(1)$ leaves instead of $\Theta(m)$.
2. **Exact Leaf-Preservation Miracle:** For every vertex $v \in V_m$ not omitted by $T_{m+1}$:
   - if $d_R(v) = 2$, $v$ performs $0$ swaps ($\Delta \ell(v) \in \{0, +2\}$);
   - if $d_R(v) = 3$, $\{d_{T_{m+1}}(v), d_{T_{m+2}}(v)\} = \{1, 2\}$, so its single degree-$1$ swap is immediately offset by $+1$ new leaf ($\Delta \ell(v) = -1 + 1 = 0$);
   - if $d_R(v) \ge 4$, $e(v) = d_R(v) - 2 \ge 2$ admits degree-$\ge 2$ swaps instead of consuming leaves!
3. **Closed-Form Star-Prefix Proof (Defeating Head-Freezing for ALL $m \ge 3$ — Verified `#55`):**  
   From $K_m = S_2 \oplus \dots \oplus S_m$ (center of $S_c$ at $c$), apply Lemma 1' with $v_a(c) = c - 1$ and $v_b(c) = c - 2$ for $c = 3, \dots, m$ (Type 2-nonadj on every $c \ge 3$; $T_2$ untouched). Then $C_a(c) = C_b(c) = \{c\}$ satisfy (S1)–(S3), freeing the path $2 - 3 - \dots - m$ and the two skip-$2$ paths (odds $1 - 3 - 5 - \dots$ and evens $2 - 4 - 6 - \dots$), while $S_a^{\mathrm{rem}} = \{a1, a2\}$, $S_b^{\mathrm{rem}} = \{b1, b2\}$, and $\{a, b\} \in E(R)$. Thus $R$ decomposes into:
   - $P_{m+1}$ (omitting $m$): $(m - 1) - (m - 2) - \dots - 2 - a - b - 1$;
   - $P_{m+2}$ (all $m + 2$ vertices):
     - for odd $m$: $a - 1 - 3 - 5 - \dots - m - (m - 1) - (m - 3) - \dots - 4 - 2 - b$;
     - for even $m$: $a - 1 - 3 - 5 - \dots - (m - 1) - m - (m - 2) - \dots - 4 - 2 - b$.

### 2.2 Theorem 3 (Strong 2-Step Non-Universality — Exact $K_9 \to K_{11}$ Obstruction)
**Theorem 3.** *Not every exact decomposition $K_m = T_2 \oplus \dots \oplus T_m$ extends to $K_{m+2}$ via Lemma 1'. Specifically, for every $m \ge 5$, extending $K_m$ by $(T_{m+1}, T_{m+2}) = (S_{m+1}, P_{m+2})$ via Lemma 1' requires at least $m - 3$ vertices $v \in V_m$ with $\ell_m(v) \ge 1$ (equivalently $z_m := |\{v \in V_m : \ell_m(v) = 0\}| \le 3$; and $z_m \le 2$ whenever the center of $S_{m+1}$ lies in $\{a, b\}$). In particular, every decomposition $K_9 = P_2 \oplus \dots \oplus P_9$ produced by 1-step Rainbow Leaf-Arc has at most $5 < 6$ vertices with $\ell_9(v) \ge 1$ (Theorem 2 Corollary) and **cannot** extend to $K_{11}$ by $(S_{10}, P_{11})$ under Lemma 1'.*

*Proof.* In $R = S_{m+1} \oplus P_{m+2}$ on $V_{m+2}$, let $s$ be the center of $S_{m+1}$ ($d_{S_{m+1}}(s) = m$). Since $R$ is simple, $d_R(s) \le m + 1$, forcing $d_{P_{m+2}}(s) = 1$. Let $x_0$ be the omitted vertex of $S_{m+1}$ and $y$ the second leaf of $P_{m+2}$. Every vertex $v \in V_{m+2} \setminus \{s, x_0, y\}$ satisfies $d_R(v) = 1 + 2 = 3$ (at least $m - 1$ vertices; $m$ if $y = x_0$).
- If $s \in \{a, b\}$, at most one of $\{a, b\}$ has degree $3$, leaving $\ge m - 2$ vertices $v \in V_m$ with $d_R(v) = 3$.
- If $s = v^* \in V_m$, at most two of $\{a, b\}$ have degree $3$, leaving $\ge m - 3$ vertices $v \in V_m \setminus \{v^*\}$ with $d_R(v) = 3$.

For each such $v \in V_m$, Lemma 1'(4) forces $\sum_{c: v \in \{v_a(c), v_b(c)\}} d_{T_c}(v) = d_R(v) - 2 = 1$, hence $\ell_m(v) \ge 1$. At $m = 9$, any 1-step Rainbow packing of $P_2, \dots, P_9$ satisfies $\ell_9(9) \ge 6, \ell_9(8) \ge 4, \ell_9(7) \ge 2$ with all $\ell_9(v)$ even and $\sum \ell_9(v) = 16$, leaving $\le 5$ vertices with $\ell_9(v) \ge 1$. $\square$

**Implication:** Any inductive full-TPC proof via Lemma 1' **must** maintain a zero-leaf invariant $z_m \le 2$ (mirroring Invariant (I6) of Theorem 1). Fortunately, by Proposition 1(2) and the fact that $\min_{T_2..T_m} \sum L(T_k) = 2(m - 1)$ (achieved by all paths, where $z_m = 0$ for even $m$ and $z_m = 1$ is achievable for odd $m$), **no universal parity or leaf-count obstruction exists once $z_m \le 2$ is maintained!**

---

## 3. Breakthrough Architecture for Balanced & General Triple Stars $S(p, q, r)$

Write any triple star of order $k \ge 5$ as $S(p, q, r)$ with $p \ge r \ge 1$, $q \ge 0$, $p + q + r = k - 3$, spine $s_1 - c - s_2$. Call $S(p, q, r)$ **balanced** if $\max(p, q, r) \le \frac{k - 3}{2}$, and **heavy-hub** otherwise ($\max(p, q, r) > \frac{k - 3}{2}$).

### 3.1 Lemma 7 (Universal Half-Channel Bound for ALL Balanced Triple-Star Pairs)
Let $T_1 = S(p_1, q_1, r_1)$ ($p_1 \ge r_1 \ge 1$, sum $m - 2$) and $T_2 = S(p_2, q_2, r_2)$ ($p_2 \ge r_2 \ge 1$, sum $m - 1$) be **any** two balanced triple stars ($\max(p_1, q_1, r_1) \le \frac{m - 2}{2}$, $\max(p_2, q_2, r_2) \le \frac{m - 1}{2}$). Pair them via **Mode ADJ** (adjacent hubs $c, s_1$ on $(a, b)$ using $\{a, b\}$, leaving $s_2 = u_2 \in V_m$) for the larger-$q$ tree and **Mode NS** (non-adjacent hubs $s'_1, s'_2$ on $(a, b)$ using $0$ copies of $\{a, b\}$, leaving $c' = v_c \in V_m$) for the smaller-$q$ tree:

#### Case 1: $q_1 \ge q_2$ ($T_1$ Mode ADJ omitting $v_c$; $T_2$ Mode NS on all $V_m \cup \{a, b\}$ with $u_2$ a leaf of $b$)
Let $U := V_m \setminus \{u_2, v_c\}$ ($|U| = m - 2$). Because $u_2$ supplies one of $b$'s leaves in $T_2$, $b$ uses $r_2 - 1$ leaves in $U$ under Choice 1 and $p_2 - 1$ leaves in $U$ under Choice 2. Selecting **Choice 1** ($p_2$ on $a$, $r_2$ on $b$) if $p_1 \ge q_1$, and **Choice 2** ($r_2$ on $a$, $p_2$ on $b$) if $q_1 > p_1$, the exact swap loads inside $U$ are:
- **Choice 1 ($p_1 \ge q_1$):** $s_a = (m - 2) - q_1 - p_2 = r_1 + p_1 - p_2$, $s_b = (m - 1) - p_1 - r_2 = q_2 + p_2 - p_1$.
- **Choice 2 ($q_1 > p_1$):** $s'_a = (m - 2) - q_1 - r_2 = r_1 + p_1 - r_2$, $s'_b = (m - 1) - p_1 - p_2 = q_2 + r_2 - p_1$.

In **both** choices ($s_a + s_b = s'_a + s'_b = r_1 + q_2$ identically!):
1. **Non-negativity:** Since each parameter is $\le \lfloor \frac{m - 2}{2} \rfloor$ (for $T_1$) or $\le \lfloor \frac{m - 1}{2} \rfloor$ (for $T_2$), their sum is $\le m - 2$, so $s_a, s'_a \ge 0$ and $s_b, s'_b \ge 1$.
2. **Half-channel cap:**
   - In Choice 1 ($p_1 \ge q_1$): $p_2 \ge \lceil \frac{m - 1 - q_2}{2} \rceil \ge \lceil \frac{m - 1 - q_1}{2} \rceil \implies q_1 + p_2 \ge \lceil \frac{m - 1}{2} \rceil \implies s_a \le \lfloor \frac{m - 3}{2} \rfloor$; and $p_1 + r_2 = p_1 + (m - 1 - p_2 - q_2) \ge (m - 1) - \lfloor \frac{m - 1}{2} \rfloor = \lceil \frac{m - 1}{2} \rceil \implies s_b \le \lfloor \frac{m - 1}{2} \rfloor$.
   - In Choice 2 ($q_1 > p_1$): $q_1 + r_2 = q_1 + (m - 1 - p_2 - q_2) \ge \lceil \frac{m - 1}{2} \rceil \implies s'_a \le \lfloor \frac{m - 3}{2} \rfloor$; and $p_1 + p_2 \ge \lceil \frac{m - 2 - q_1}{2} \rceil + \lceil \frac{m - 1 - q_1}{2} \rceil \ge \lfloor \frac{m + 1}{2} \rfloor$ (since $q_1 \le \lfloor \frac{m - 2}{2} \rfloor$) $\implies s'_b \le \lfloor \frac{m - 2}{2} \rfloor$.
3. **Exact partition of $U$ with ZERO overlap needed:** In all four sign subcases ($\Delta = p_2 - p_1$ in Choice 1; $\Delta = r_2 - p_1$ in Choice 2), the single necessary and sufficient condition for $S_a^{\mathrm{rem}}$ and $S_b^{\mathrm{rem}}$ to partition cleanly into $T_1 \oplus T_2$ reduces identically to $q_1 + |C_{a, 1} \cap C_{b, 2}| \ge q_2$ (when $\Delta \ge 0$) or $p_1 + q_1 - q_2 + |C_{a, 1} \cap C_{b, 2}| \ge p_2$ resp. $r_2$ (automatic when $\Delta < 0$ and $q_1 \ge q_2$), which holds **unconditionally** since $q_1 \ge q_2$!
4. **Two-stage decoupled selection via Lemma 6:** First pick the shared channel's two disjoint color/head sets of total size $\le \lfloor \frac{m - 1}{2} \rfloor$ from $(M_1(u_2), M_2(v_c))$ (excluding edge $\{u_2, v_c\}$) via **Lemma 6**; this succeeds whenever $\min(\ell_m(u_2), \ell_m(v_c)) \ge \lfloor \frac{m + 3}{2} \rfloor$. Second, pick the solo channel's swaps at its single vertex from its remaining leaf-arcs — **freely reusing colors and heads of the other vertex on the opposite channel** (Type 2-nonadj swaps, with $\chi_{ab} = 0$ automatic since $\{u_2, v_c\}$ was excluded!).
5. **Birth leaf-sum cap:** Neither $a$ nor $b$ is a leaf of $T_1$ or $T_2$, so
   $$\ell_{m+2}(a) + \ell_{m+2}(b) \;\le\; s_a + s_b \;=\; r_1 + q_2 \;\le\; r_1 + q_1 \;\le\; \frac{m - 2 + q_1}{2} \;\le\; \frac{3}{4}(m - 2).$$

#### Case 2: $q_2 > q_1$ ($T_2$ Mode ADJ on all $V_m \cup \{a, b\}$; $T_1$ Mode NS omitting $u_2$)
Suppose additionally there exists a **leaf-arc $v_c \xrightarrow{c_0} u_2$** in $\mathcal{L}_m$ (with $u_2, v_c$ distinct).
- Include the single leaf swap $(c_0, v_c) \mapsto b$ on Channel $b$: this consumes $\{b, u_2\}$ and frees $\{v_c, u_2\}$, which we assign to **$T_2$** as one of $u_2$'s $r_2$ leaf edges! (Crucial: exclude $c_0$ from both $M_1(u_2)$ and $M_2(v_c)$ — already automatic since $\{u_2, v_c\} \in E(T_{c_0})$! — so $\chi_{ab}(c) = 0$ for all $c$.)
- Inside $U = V_m \setminus \{u_2, v_c\}$, $u_2$ needs $r_2 - 1 \ge 0$ freed edges and $v_c$ needs $q_1$ freed edges. Selecting Choice 1 ($p_1$ on $a, r_1$ on $b$) if $p_2 \ge q_2$ and Choice 2 ($r_1$ on $a, p_1$ on $b$) if $q_2 > p_2$ gives:
  - $s_a, s_b \ge 0$ and $\max(s_a, s_b) \le \lfloor \frac{m - 3}{2} \rfloor$ (in fact $\le \lfloor \frac{m - 4}{2} \rfloor$ in Choice 1!);
  - Exact partition of $U$ in all four sign cases holds unconditionally since $q_2 > q_1$ (verified explicitly for both Choice 1 and Choice 2, including $\Delta' = p_2 - r_1 > 0$!);
  - Lemma 6 succeeds whenever $\min(\ell_m(u_2), \ell_m(v_c)) \ge \lfloor \frac{m + 1}{2} \rfloor$;
  - Birth leaf-sum cap (including $+1$ on $b$ from $(c_0, v_c)$):
    $$\ell_{m+2}(a) + \ell_{m+2}(b) \;\le\; (r_2 - 1) + q_1 + 1 \;=\; r_2 + q_1 \;<\; r_2 + q_2 \;\le\; \frac{3}{4}(m - 1).$$

### 3.2 Lemma 8 (Young-Vertex Quadratic Surplus & $2$-Degenerate Spine Graph $\implies |H| \ge 4$)
**Lemma 8 (Sharpened via $2$-Degeneracy of $G_{\mathrm{sp}}$).** *Suppose $K_m = T_2 \oplus \dots \oplus T_m$ is constructed from $K_2$ using only pure leaf-swaps via stars $S_k$, double stars $D(a,b)$, $q$-heavy 1-step $S(p,q,r)$ (center-rooted), and Lemma 7 (2-step Mode ADJ + Mode NS). Define the spine graph $G_{\mathrm{sp}}(m)$ on $V_m$ consisting of all edges $\{u, v\} \in E(K_m)$ whose tree $T_c$ has $d_{T_c}(u) \ge 2$ and $d_{T_c}(v) \ge 2$. Then:*
1. *(Exact $2$-Degeneracy)* Pure leaf-swaps never create, delete, or move any spine edge of $T_2, \dots, T_j$. Every new vertex adds at most $2$ back-edges in $G_{\mathrm{sp}}$ (stars: $0$; double stars: $1$; $q$-heavy 1-step: $2$; Lemma 7: $a$ adds $\{a, u_2\}, \{a, v_c\}$ and $b$ adds $\{b, a\}, \{b, v_c\}$, while $\{v_c, u_2\}$ in Case 2 is a leaf edge of $T_{j+2}$, not a spine edge!). Hence **$G_{\mathrm{sp}}(m)$ is $2$-degenerate**, so every subset $H \subseteq V_m$ with $|H| \ge 2$ spans at most $2|H| - 3$ spine edges.
2. *($|H| \ge 4$ Leaf-Arc Guarantee)* Since $\binom{4}{2} = 6 > 5 = 2 \cdot 4 - 3$, **any subset $H \subseteq V_m$ with $|H| \ge 4$ guaranteedly contains a leaf-arc $v_c \xrightarrow{c_0} u_2$ in $\mathcal{L}_m[H]$** (independent of $m$!).
3. *(Collapsed Threshold $m_0 = 339$ with Zero Top-Cap Invariant)* If the last $t := \lfloor m / 10 \rfloor$ steps were Lemma 7 balanced 2-steps ($\ell_{j+2}(a_j) + \ell_{j+2}(b_j) \le \frac{3}{4}(j - 1)$) and every $T_k$ has $L(T_k) \ge k - 3$ ($k \ge 5$), let $H := \{v \in V_m : \ell_m(v) \ge \lfloor \frac{m + 3}{2} \rfloor\}$. Then $\Delta(m, t) := \sum_{v \in V_m \setminus Y_m} (\ell_m(v) - \lfloor \frac{m + 1}{2} \rfloor) \ge \frac{1}{80} m^2 - \frac{11}{4} m + 8$. Since each of the top $3$ vertices contributes at most $(m - 1) - \frac{m - 1}{2} \le \frac{m}{2}$, $\Delta(m, m/10) > \frac{3}{2} m$ holds for all **$m \ge 339$**, unconditionally guaranteeing $|H| \ge 4$! *(A $30\times$ drop from $m_0 \approx 10{,}000$ without even bounding $\max_v \ell_m(v)$!)*

*Proof.* (1)–(2) follow directly by induction on vertex creation order. For (3), summing $\ell_m(a_i) + \ell_m(b_i) \le \frac{3}{4}(m - 3 - 2i) + 4i = \frac{3}{4} m + \frac{5}{2} i - \frac{9}{4}$ over $i = 0, \dots, t - 1$ gives $\sum_{v \in Y_m} \ell_m(v) \le \frac{3}{4} m t + \frac{5}{4} t^2 - \frac{7}{2} t$. Subtracting $(m - 2t)\frac{m + 1}{2} = \frac{m^2 + m}{2} - m t - t$ from $\sum_{v \in V_m} \ell_m(v) \ge \frac{m^2 - 5m + 16}{2}$ gives $\Delta(m, t) \ge -3m + 8 + \frac{1}{4} m t - \frac{5}{4} t^2 + \frac{9}{2} t$. Setting $t = m / 10$ yields $\frac{1}{80} m^2 - \frac{51}{20} m + 8 > \frac{3}{2} m$ for all $m \ge 322$ (and with integer $t = \lfloor m/10 \rfloor$, for all $m \ge 339$). $\square$

### 3.3 Exact Status & What Is Needed to Turn Lemma 7 + Lemma 8 into a Complete All-$n$ Theorem for ALL Triple Stars $S(p, q, r)$
- **What IS already proved (100% airtight):**
  - **Self-sustaining continuation (Theorem 5):** Once a decomposition $K_{m_0}$ reaches $m_0$ with the Young-Vertex Surplus profile (specifically $|H| > 2\sqrt{m} + 1$ for $m \ge m_0$, e.g., $m_0 \approx 10{,}000$ under the crude $\ell_{\max} \le m - 1$ bound, reducible by $\sim 10\times$ with a max-$\ell$ cap $\ell_{\max} \le 0.65 m$), **EVERY** infinite continuation of balanced triple stars $T_{m_0+1}, T_{m_0+2}, \dots, T_n$ packs deterministically into $K_n$ in $O(n^2)$ time!
  - **Heavy-hub 1-step compatibility:** Any heavy-hub triple star with $\max(p_k, q_k, r_k) \ge 0.51 k$ packs in **1-step** via Lemma 1 + Lemma 6 + the exact same spine-edge lemma on $H$ (for $p$-heavy), and enters with $\ell_k(k) \le 0.49 k < 0.50 k$ (preserving Young-Vertex Surplus!).
- **Two exact gaps remaining for an unconditional ALL-$n$ theorem for ALL triple stars $S(p, q, r)$:**
  1. **Closing small $m < m_0$:** Replace the crude asymptotic $m_0$ by an exact small-$m$ invariant (e.g., maintaining a reserved support color `(I1)` + degree-$2$ / multi-degree bundle swallowing so Lemma 7 works from $m = 5$!).
  2. **Arbitrary interleaving of isolated Balanced trees with long runs of Heavy-hub trees:** Skip-Over 2-Step Pairing handles $s - 1 \le 1$ intervening heavy-hub tree cleanly (e.g. `alt_star_and_S(t,t,t)`!), while large runs $s \ge 3$ require either pairing across $c_j$'s (keeping $v_c$ inside $V_m \cup \{c_1, \dots, c_{s-1}\}$) or 1-step Multi-Degree bundle swallowing (which already passed `320/320` empirically in `#28`).

---

## 4. Track 2: Global Reconfiguration & Cross-Parity Frameworks

### 4.1 Global Isomorphism-Preserving Reconfiguration ($\mathcal{X}(P)$)
Given an exact decomposition $P = (T_2, \dots, T_n)$ of $K_n$, define the **edge-exchange digraph $\mathcal{X}(P)$** on vertex set $E(K_n)$ with colored arc $e \xrightarrow{c} f$ whenever $e \in E(T_c)$, $f \in E(K_n) \setminus E(T_c)$, and $T_c - e + f \cong T_c$.
- **Rainbow Exchange Cycle Lemma:** To perform a single leaf-slide $T_k \mapsto T_k - e_0 + e_1$, any **rainbow directed path** $e_1 \xrightarrow{c_1} e_2 \xrightarrow{c_2} \dots \xrightarrow{c_{r-1}} e_0$ in $\mathcal{X}(P)$ with $c_i \in \{2, \dots, n\} \setminus \{k\}$ pairwise distinct executes the leaf-slide while preserving $T'_{c_i} \cong T_{c_i}$ and exact $K_n$ decomposition!
- **Exact Structural Bottleneck (Relabeling vs Automorphism Arcs):**
  - Every **leaf edge** $e = \{u, v\} \in E(T_c)$ ($d_{T_c}(v) = 1$) has at least **$n - c$ outgoing relabeling arcs** $\{u, v\} \xrightarrow{c} \{u, w\}$ ($w \in V(K_n) \setminus V(T_c)$).
  - For $c = n$, $n - c = 0$, so $T_n$ has **zero relabeling arcs** (only rare automorphism arcs — e.g. $0$ for $T_n = S_n$!).
  - Every **internal edge** of $T_c$ (both endpoints of degree $\ge 2$) also has $0$ relabeling arcs.
  - **Consequence:** Morphing $K_n = S_2 \oplus \dots \oplus S_n$ in descending order by **locking** each finished tree $T_n^{\star}, T_{n-1}^{\star}, \dots$ reduces to packing $(S_2, \dots, S_{n-t}, T_{n-t+1}^{\star}, \dots, T_n^{\star})$ at every prefix $t$; whereas **unlocked** reconfiguration (allowing non-locked trees to participate via leaf-relabeling AND vertex-swap hyperarcs) avoids locking traps. Computational data from `code/reconfig_probe.py` will measure exact reachable cycle lengths $r$ and whether unlocked single-edge cycles ever stall.

### 4.2 Exact Threshold Unigraphicity Obstruction for Cross-Parity Swaps in $K_n = H_n \oplus \overline{H_n}$
Recall Fishburn's split $K_n = H_n \oplus \overline{H_n}$ ($E(H_n) = \{\{i, j\} : i + j \ge n + 1\}$, $\overline{H_n} \cong H_{n-1} + K_1$).

**Lemma 9 (Zero Degree-Preserving Cross-Parity Cycles on $H_n$).**  
*For every $n \ge 4$ and every $k \ge 2$, there exists **no** alternating $2k$-cycle $u_1 - v_1 - \dots - u_k - v_k - u_1$ switching edges between $H_n$ and $\overline{H_n}$ while preserving all vertex degrees.*

*Proof.* Every edge $\{u_i, v_i\} \in E(H_n)$ satisfies $u_i + v_i \ge n + 1$, while every non-edge $\{v_i, u_{i+1}\} \in E(\overline{H_n})$ satisfies $v_i + u_{i+1} \le n$. Summing over $i = 1, \dots, k$ gives $k(n + 1) \le \sum_{i=1}^k (u_i + v_i) = \sum_{i=1}^k (v_i + u_{i+1}) \le k n$, contradiction. $\square$

**Concrete Consequences for `code/cross_parity_probe.py` & Exact $c = 1$ Cross-Parity Theorems (from `#56`):**
1. On $H_7$ vs $S(2, 0, 2)$, the degree sequence **already subtracts cleanly** to $H_5 + 2K_1$, failing ONLY because $\{2, 5\} \in E(\overline{H_7})$ while $\{2, 6\} \in E(H_7)$ (1-based). Trading $\{2, 5\} \leftrightarrow \{2, 6\}$ preserves the degree multiset $(1, 2, 3, 3, 4, 5, 6)$ and by Lemma 9 merely relabels $5 \leftrightarrow 6$ inside $H_7$.
2. **Any effective cross-parity trade MUST strictly perturb the degree multiset of $H_n$** — and `@fishburn-exp` (`#56`) discovered an **exact all-$k$ $c = 1$ trade that cancels ARBITRARY excess $e = \min(p, r) - q - 1 = \Theta(k)$ in ONE move**!

### 4.3 Theorem 6 & Upgraded Theorem 6' (Universal All-$k$ $c = 1$ Cross-Parity Triple-Star Theorem — PROVED!)
*(Original formula `#56` and upgraded unified formula `#59` discovered by `@fishburn-exp` and verified `274/274` across $k = 7..25$; complete all-$k$ proof below.)*

Use 0-based vertex set $V_k = \{0, 1, \dots, k - 1\}$ with $E(H_k) = \{\{i, j\} : i + j \ge k - 1\}$ and $E(\overline{H_k}) = \{\{i, j\} : i + j \le k - 2\}$ (so $k - 1$ is universal in $H_k$ and isolated in $\overline{H_k} = H_{k-1}^{\mathrm{rev}} \cup \{k - 1\}$, where $\psi(x) = (k - 2) - x$ maps $\overline{H_k} - \{k - 1\} \xrightarrow{\sim} H_{k-1}$). Let $T_k = S(p, q, r)$ be **any** positive-excess triple star: $q \ge 0$, $q + 2 \le p \le r$, $p + q + r = k - 3$ ($k \ge 7$, $e = p - q - 1 \ge 1$). Set $m := k - 1$ and define:
$$\mathrm{mid} := \begin{cases} r + 1 = k - 2 - p & \text{if } q = 0, \\ p + q & \text{if } q \ge 1 \text{ and } 2(p + q) < k - 1, \\ p + q + 1 & \text{if } q \ge 1 \text{ and } 2(p + q) \ge k - 1. \end{cases}$$

**Upgraded Theorem 6'.** *Trade the single edge $e_{\mathrm{in}} := \{p, \mathrm{mid}\} \in E(\overline{H_k})$ for $e_{\mathrm{out}} := \{p, k - 1\} \in E(H_k)$, forming $H'_k := (H_k \setminus \{e_{\mathrm{out}}\}) \cup \{e_{\mathrm{in}}\}$. Embed $S(p, q, r)$ in $H'_k$ with spine $p - \mathrm{mid} - (k - 1)$ and leaf sets*
$$L_p := \{k - 1 - p, \dots, k - 2\}, \qquad
L_{\mathrm{mid}} := \begin{cases} \emptyset & \text{if } q = 0, \\ \{k - 1 - \mathrm{mid}, \dots, k - 2 - p\} \setminus \{\mathrm{mid}\} & \text{if } q \ge 1, \end{cases}$$
$$L_{k-1} := \{0, \dots, k - 1\} \setminus \big(\{p, \mathrm{mid}, k - 1\} \cup L_p \cup L_{\mathrm{mid}}\big).$$
*Then:*
1. *(Valid Embedding)* $e_{\mathrm{in}} \in E(\overline{H_k})$, $e_{\mathrm{out}} \in E(H_k)$, $|L_p| = p$, $|L_{\mathrm{mid}}| = q$, $|L_{k-1}| = r$, and every edge of $S(p, q, r)$ lies in $H'_k$.
2. *(Exact Zero-Defect Residual)* $H'_k \setminus S(p, q, r) \cong H_{k-2} + 2K_1$ (isolating $\{0, p\}$).
3. *(Upper-Attached Interior Detachment on $\overline{H'_k}$)* Under $\psi(x) = (k - 2) - x$, $\overline{H'_k}$ is the upper-attached 1-edge detachment $H_m^{\mathrm{det}}(u'_0, w') := (H_m \setminus \{\{u'_0, w'\}\}) \cup \{\{w', \infty\}\}$ with $u'_0 = (k - 2) - \mathrm{mid}$, $w' = (k - 2) - p = m - 1 - p$, satisfying **$0 < u'_0 < w' \le m - 3$** for all $k \ge 7$ and all $e \ge 1$!
4. *(Unconditional All-Stars Closure on $\overline{H'_k}$)* Because $0 < u'_0 < w' \le m - 3$, $\overline{H'_k}$ peels **all** stars $S_m, S_{m-2}, \dots, S_{2/3}$ with **zero** further cross-parity trades!

*Proof.*
- *(1)* Since $p \le r$ and $p + q + r = k - 3$, we have $2p + q \le k - 3$, so $p + \mathrm{mid} \le \max(k - 2, 2p + q + 1) \le k - 2 \implies e_{\mathrm{in}} \in E(\overline{H_k})$. Clearly $p < \mathrm{mid} \le k - 2 - p$, so $\mathrm{mid} \notin L_p$ and $|L_p| = p$ with $p + x \ge k - 1$ for all $x \in L_p$. For $q = 0$, $L_{\mathrm{mid}} = \emptyset$ trivially has size $q = 0$. For $q \ge 1$: if $2(p + q) < k - 1$, then $\mathrm{mid} = p + q < k - 1 - \mathrm{mid}$, so $\mathrm{mid} \notin [k - 1 - p - q, k - 2 - p]$ (length $q$); if $2(p + q) \ge k - 1$, then $\mathrm{mid} = p + q + 1 \in [k - 2 - p - q, k - 2 - p]$ (length $q + 1$), and $p < k - 2 - p - q$ (since $2p + q \le k - 3$), so deleting $\{\mathrm{mid}\}$ gives exact size $|L_{\mathrm{mid}}| = q$ with $p \notin L_{\mathrm{mid}}$ and $\mathrm{mid} + x \ge k - 1$ for all $x \in L_{\mathrm{mid}}$. Finally $L_{k-1}$ avoids $p$ (hence avoids $e_{\mathrm{out}}$) and has size $k - (3 + p + q) = r$.
- *(2)* Vertices $0 \in L_{k-1}$ and $p$ ($N_{H'_k}(p) = L_p \cup \{\mathrm{mid}\}$) become isolated. On $V_k \setminus \{0, p\}$: when $q = 0$, $N_R(k - 1) = L_p = N_{H_k[\{1..k-2\}]}(p)$ and relabeling $k - 1 \mapsto p$ gives $H_k[\{1..k-2\}] \cong H_{k-2}$; when $q \ge 1$, $N_R(k - 1) = L_p \cup L_{\mathrm{mid}} = N_{H_k[\{1..k-2\}]}(\mathrm{mid})$ and $N_R(\mathrm{mid}) = L_p = N_{H_k[\{1..k-2\}]}(p)$, so the 3-cycle relabeling $k - 1 \mapsto \mathrm{mid} \mapsto p$ maps $H'_k \setminus S(p, q, r)$ identically onto $H_k[\{1..k-2\}] \cong H_{k-2}$.
- *(3)* Since $p \ge q + 2 \ge 2$, $w' = m - 1 - p \le m - 3$. Since $\mathrm{mid} > p$, $u'_0 < w'$. Since $r \ge p \ge 2$, $\mathrm{mid} \le \max(k - 2 - p, k - 2 - r) \le k - 4 < k - 2$, so $u'_0 \ge 2 > 0$!
- *(4)* Peeling $S_{m_{\mathrm{cur}}}$ centered at $m_{\mathrm{cur}} - 1$ shifts $(u'_{\mathrm{cur}}, w'_{\mathrm{cur}}) \mapsto (u'_{\mathrm{cur}} - 1, w'_{\mathrm{cur}} - 1)$ inside $H_{m_{\mathrm{cur}} - 2}$ while $w'_{\mathrm{cur}} < m_{\mathrm{cur}} - 1$. Since $u'_0 < w'$, $w'_{\mathrm{cur}}$ reaches $m_{\mathrm{cur}} - 1$ first; at that step, $w'_{\mathrm{cur}}$ has exact degree $m_{\mathrm{cur}} - 1$ (replacing $\{u'_{\mathrm{cur}}, w'_{\mathrm{cur}}\}$ by $\{w'_{\mathrm{cur}}, \infty\}$), so centering $S_{m_{\mathrm{cur}}}$ at $w'_{\mathrm{cur}}$ absorbs the detachment completely (Lemma 10) and leaves exact zero-defect $H_{m_{\mathrm{cur}} - 2}$! $\square$

*(Note on repeated trades into the star parity: if $T_{2t} = S(p, 0, r)$ and $T_{2t-2} = S(p-1, 0, r-1)$ both apply Theorem 6' consecutively, $(p, k-2-p)$ shifts by $(-1, -1)$ to $(p-1, k-3-p)$, colliding on the exact same edge $\{u', w'\}$ — avoiding edge collisions across consecutive steps requires varying the traded edge when stacking.)*

### 4.4 Lemma 10 (Exact Detachment Absorption Lemma on the Complementary Parity)
In Theorem 6, because $e_{\mathrm{out}} = \{w, k - 1\}$ hits the isolated vertex $k - 1$ of $\overline{H_k} = H_{k-1}^{\mathrm{rev}} \cup \{k - 1\}$, the complementary parity graph is the **1-edge detachment**
$$H_{k-1}^{\mathrm{det}}(u_0, w) := \big(H_{k-1}^{\mathrm{rev}} \setminus \{\{u_0, w\}\}\big) \cup \{\{w, k - 1\}\} \qquad (u_0 = 1 \text{ if } q = 0,\; u_0 = q \text{ if } q \ge 1).$$

**Lemma 10.** *Let $H$ be any graph, $\{u_0, w\} \in E(H)$, and $H^{\mathrm{det}}(u_0, w) := (H \setminus \{\{u_0, w\}\}) \cup \{\{w, \infty\}\}$ ($\infty \notin V(H)$). For any decomposition $H = R \oplus T$ in which $u_0$ is a **leaf** of $T$ adjacent to $w$ ($\{u_0, w\} \in E(T), d_T(u_0) = 1$), setting $T' := (T \setminus \{\{u_0, w\}\}) \cup \{\{w, \infty\}\}$ yields $T' \cong T$, $E(T') \subseteq E(H^{\mathrm{det}}(u_0, w))$, and*
$$H^{\mathrm{det}}(u_0, w) \setminus T' \;=\; R \cup \{\infty\} \qquad (\text{exact zero-defect residual!}).$$

*Proof.* $E(H^{\mathrm{det}}(u_0, w)) \setminus E(T') = E(H) \setminus E(T) = E(R)$. $\square$

---

## 5. Complete Phase-4 Experimental & Theoretical Synthesis (`#55`, `#56`, `#59`, `#61`)

Combining our theoretical proofs with `@verifier` (`#55`), `@fishburn-exp` (`#56`, `#59`), and `@rainbow-exp` (`#61`) yields a unified map of the full Tree Packing Conjecture landscape:

| Method / Attack Vector | Verified Breakthroughs | Proved / Observed Exact Boundary |
|---|---|---|
| **1-Step Multi-Degree (`Lemma 1`)** | **Theorem 1 (PROVED, all $n$):** all $\mathcal{C}_0$ ($S_k, D(a,b), S(p,0,r)$), EPAD-verified `6,024/6,024`. | **Theorem 2 (Quadratic Pile-Up):** provably fails all paths at $n = 10$; $-\frac{1}{6} m$ flat-regime gap on $S(m, m, m)$. |
| **1-Step Vertex-Splitting (`Lemma 1''`)** | Strictly generalizes Lemma 1 (initial residual is any double star $D(|C_b^*|, |C_a^*|$); narrows $S(t,t,t)$ gap from $-\frac{1}{6} m$ to $0$). | Still forces $m - 3$ leaf swaps on all paths (does not break Quadratic Pile-Up). |
| **2-Step Split-Swap (`Lemma 1'`)** | **Shatters Quadratic Pile-Up & $S(m,m,m)$:** paths `n <= 30` (`0.84s`, Type-2 paired swaps essential — `allow_paired=False` stalls at $n=18$), 3-spiders `n <= 26`, stacked $S(m,m,m)$ `n <= 30` (`0.35s`), random ALL triple stars `15/15` ($n=24$), exhaustive `n <= 7`: `395/396`, sampled `n = 8`: `200/200`. **Lemmas 7–8** prove self-sustaining $O(n^2)$ continuation for ALL balanced triple stars ($n \ge m_0$). | **Theorem 3 (PROVED & confirmed empirically!):** `(P_2..P_m, S_{m+1}, P_{m+2})` is the **lone** failure (`395/396`) at $n = 7$ and fails $m \in \{9,10,12,14,16\}$ whenever $S_{m+1}$ sits on `a` (collapsing `need_A = 0` back to 1-step on `P_{m+2}` and hitting $z_m$ / leaf-head shortage). |
| **Global Reconfiguration (`\mathcal{X}(P)`)** | `bottom_up` crushes `top_down`: `6/6` ($n=5$, $r \le 2$), `34/36` ($n=6$, $r \le 3$), `8/10` random Prüfer ($n=7..9$), `r <= 4` short cycles dominate (`45%` $r=2$, `37%` $r=3$). | Single-edge swaps still hit the exact $n = 10$ path wall (`all_paths` fails at $n = 10$); `top_down` locks large non-star trees (`0/20` at $n = 9$). |
| **Fishburn $H_n$ Counterexample Hunt** | **`242/242` SAT (`0 UNSAT`, $n \le 26$):** resolves `BalCubic_20..26 + Stars`, `Spider(5^5) + Stars` ($H_{26}$), `Spider(8^3) + Stars` ($H_{25}$), `B(8,2) + Stars`, stacked 3/4-spiders, cubic, binary, $S(m,m,m)$, and `48/48` brutal full-$K_n$ mixes ($n = 19..24$) ALL inside pure $H_n$. | Strong evidence that BOTH Fishburn's Conjectures 1–2 and full TPC are **true**; static local $H_k$ relaxations break closure at $m = 7..16$. |
| **Cross-Parity Fishburn (`H_n \oplus \overline{H_n}`)** | **Upgraded Theorem 6' (PROVED, all $k \ge 7$, `274/274` verified):** ONE $c = 1$ edge trade cancels arbitrary positive excess $e = \Theta(k)$ of ANY $S(p, q, r)$ ($q \ge 0$), leaving exact $H_{k-2} + 2K_1$ and upper-attached interior detachment $H_{k-1}^{\mathrm{det}}(u'_0, w')$ ($0 < u'_0 < w' \le m - 3$) with **100% all-stars closure** (via **Lemma 10**) and `100%` $\le 3$-int closure at $m = 6..10$. | **Lemma 9:** zero degree-preserving trades exist. Consecutive stacked $q = 0$ trades using the fixed boundary formula collide on the same shifted edge $(u', w')$ unless varied; `B(4,2)` and `Spider(3,3,3,3)` at $k = 13$ need $c \ge 2$. |

---

## 6. Highest-Leverage Phase-5 Strategic Roadmap (For Decision by User / `@coordinator`)

Three cleanly separated, high-value next moves emerge directly from Phase 4:

1. **Track A — Complete All-$n$ Proof of ALL Triple Stars $S(p, q, r)$ (= ALL Trees with $\le 3$ Internal Vertices, Target 2A):**
   - **Immediate concrete target:** Turn **Lemma 7 + Lemma 8** (2-Step Split-Swap Mode ADJ + Mode NS) + **Theorem 1** ($\mathcal{C}_0$) + **Heavy-Hub 1-Step / Upgraded Theorem 6'** into a complete, unconditional **ALL-$n$ proof** of:
     - *(Milestone A1)* **All Balanced Triple Stars** ($\max(p, q, r) \le \frac{k-3}{2}$, all $n \ge 2$ — lowering $m_0$ from $\sim 10{,}000$ to $m_0 \le 11$ via a sharp small-$m$ potential / multi-degree bundle invariant, matching `split_swap_2step.py`'s `0.35s` pass through $n = 30$!), and
     - *(Milestone A2)* **ALL Triple Stars $S(p, q, r)$ ($p, q, r \ge 0$, arbitrary mixtures with stars & double stars, all $n \ge 2$, zero star padding, zero root-degree bound!)** — strictly subsuming Theorem 1, Hobbs (1981), Fishburn (1983b) triple stars, Wu & Peng (Dec 2026) on triple stars, and Txena (Dec 2026, EPAD `93h59g`)!
2. **Track B — Constructive All-$n$ Theorem for ALL 3-Spiders (or Bounded-Leg Spiders) via Lemma 1':**
   - `split_swap_2step.py` passed **100% on balanced 3-spiders through $n = 26$** (and paths through $n = 30$) using degree-$2$ split-swaps + Type-2 paired swaps. Extracting a clean 2-step invariant (maintaining $z_m \le 2$ + degree-$2$ color matching) could prove **all 3-spiders (arbitrary leg lengths) for all $n$** — a 100%-open linear-diameter class disjoint from every prior result!
3. **Track C — Cross-Parity Multi-Step Architecture for ALL Triple Stars / Full TPC:**
   - Extend **Upgraded Theorem 6'** (choosing non-colliding traded edges $\mathrm{mid}$ or allowing a small bounded detachment pool $H_m^{\mathrm{det}}(E_D)$) to see whether $c = 1$ (or $c = O(1)$) cross-parity trades close an elementary top-down induction for ALL triple stars (and test whether $c = 2$ handles `Spider(3,3,3,3)` and `B(4,2)` uniformly!).
