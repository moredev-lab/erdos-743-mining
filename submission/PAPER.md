# All-$n$ Tree Packing for Diameter-$\le 4$ Trees with at Most Two Support Vertices

**Target Problem:** Erdős Problem #743 (Gyárfás's Tree Packing Conjecture, 1976)  
**Claim Type:** `PARTIAL` (exact all-$n$ structural theorem; linear maximum degree $\Delta(T_k) = \Theta(k)$; zero star padding; zero root-degree restriction)  
**Formal Reference:** `Erdos743.IsPacking` in `data/743.lean` (`google-deepmind/formal-conjectures`)  
**Date:** 30 December 2026  

---

## Abstract

Gyárfás's Tree Packing Conjecture (Erdős Problem #743) asserts that for every $n \ge 2$, any sequence of trees $T_2, T_3, \dots, T_n$ with $|V(T_k)| = k$ admits an exact edge-disjoint decomposition of the complete graph $K_n$. While all trees of diameter $\le 3$ (stars and double stars) were settled by Hobbs (1981) and Fishburn (1983b), trees of diameter $4$ with small center degree—most notably balanced zero-middle triple stars $S(p, 0, p)$—violate Fishburn's single-step half-complete reduction $H_k = H_{k-2} \oplus T_k$ already at $k = 7$ ($S(2, 0, 2)$), fall outside recent $\ge 50\%$ root-edge depth-$2$ bounds, and have linear maximum degree $\Delta = \Theta(n)$ beyond probabilistic blow-up methods ($\Delta \le c n / \log n$).

We prove that the Tree Packing Conjecture holds **for all $n \ge 2$** whenever every tree $T_k$ belongs to the class $\mathcal{C}_0$ of **trees of diameter at most $4$ with at most $2$ support vertices**—equivalently, arbitrary mixtures of stars $S_k$, double stars $D(a, b)$, and **all zero-middle triple stars $S(p, 0, r)$** ($p, r \ge 1, p + r = k - 3$), with **no star padding** and **no root-degree restriction**. By a theorem of Gyárfás (2014), the same packing transfers automatically to every $n$-chromatic host graph.

Our proof introduces a bottom-up **$K_{k-1} \to K_k$ Multi-Degree Vertex-Swap** method combined with a **reserved support-color invariant** and an exact degree-$2$-discounted potential $\psi_m(v) = \tilde{\delta}_m(v) + t_m(v) + \rho_m(v)$, yielding an explicit deterministic $O(n^2)$ zero-backtracking packing algorithm. The algorithm and every step invariant have been independently verified from scratch (and cross-checked against a separate golden checker) across all $5{,}914$ sequences in $\mathcal{C}_0$ for $n = 2, \dots, 9$ plus $110$ adversarial and random families up to $n = 100$ ($6{,}024$ verified decompositions in total, with negative-control mutation tests). We also establish a sharp scope boundary via a Universal $|I_3|$ potential identity and a Quadratic Pile-Up Impossibility Theorem explaining why iterated bottom-up Rainbow/Multi-Degree swapping is complementary to bounded-degree methods (failing on all paths at exact $n = 10$).

---

## 1. Main Results and Novelty

Throughout this paper, $T_k$ denotes a tree on **order $k$** ($k$ vertices, $k - 1$ edges), matching `data/743.lean`. A **support vertex** of a tree $T$ is a vertex adjacent to at least one leaf of $T$.

### 1.1 Exact Characterization of the Class $\mathcal{C}_0$

**Observation 1.** *A tree $T$ of order $k \ge 2$ has diameter $\le 4$ and at most $2$ support vertices if and only if $T$ is one of the following three types:*
- **Type 0 (Star $S_k$, $k \ge 2$):** $\operatorname{diam}(T) \le 2$ ($K_2$ for $k = 2$; $K_{1, k-1}$ for $k \ge 3$).
- **Type 1 (Double star $D(a, b)$, $k \ge 4$):** $\operatorname{diam}(T) = 3$; two adjacent hubs $s_1, s_2$ carrying $a \ge b \ge 1$ leaves respectively, with $a + b = k - 2$.
- **Type 2 (Zero-middle triple star $S(p, 0, r)$, $k \ge 5$):** $\operatorname{diam}(T) = 4$; a $3$-vertex spine $s_1 - c - s_2$ where $s_1, s_2$ carry $p \ge r \ge 1$ leaves respectively and the center $c$ carries $0$ leaves, with $p + r = k - 3$.

*Proof.* For $k = 2$, the unique tree is $K_2 = S_2$ ($\operatorname{diam}(K_2) = 1$, with both vertices being support vertices). Assume now that $k \ge 3$; then no leaf is adjacent to another leaf, so leaves and support vertices are disjoint, and every leaf has a unique neighbor (which is an internal support vertex). Since every vertex of a finite tree lies on a path between two leaves, $T$ has $\le 1$ support vertex if and only if $T$ is a star $S_k$. If $T$ has exactly $2$ support vertices $s_1, s_2$, then every leaf is adjacent to $s_1$ or $s_2$, so every internal vertex outside $\{s_1, s_2\}$ lies strictly on the unique $s_1$–$s_2$ path and has degree $2$ (any vertex of degree $\ge 3$ off the $s_1$–$s_2$ path or branching from it would lead to a third support vertex). Thus $\operatorname{diam}(T) = \operatorname{dist}_T(s_1, s_2) + 2$, so $\operatorname{diam}(T) \le 4$ holds iff $\operatorname{dist}_T(s_1, s_2) \in \{1, 2\}$, giving $D(a, b)$ and $S(p, 0, r)$. $\square$

Let $\mathcal{C}_0$ denote this class of trees. Note that for $k = 2, 3$ every tree lies in $\mathcal{C}_0$ ($K_2, S_3$), for $k = 4$ both trees ($S_4, P_4 = D(1, 1)$) lie in $\mathcal{C}_0$, and for $k = 5$ all three trees ($S_5, D(2, 1), P_5 = S(1, 0, 1)$) lie in $\mathcal{C}_0$. For $k \ge 7$, $\mathcal{C}_0$ contains the canonical Fishburn obstructions $S(p, 0, r)$ with $\min(p, r) \ge 2$ (smallest: $S(2, 0, 2)$ at $k = 7$).

### 1.2 Main Theorem and Corollary

> **Theorem 1 (All-$n$ Tree Packing for $\mathcal{C}_0$).**  
> *For every integer $n \ge 2$ and every sequence of trees $T_2, T_3, \dots, T_n \in \mathcal{C}_0$ with $|V(T_k)| = k$, the complete graph $K_n$ admits an exact edge-disjoint decomposition*
> $$K_n = T_2 \oplus T_3 \oplus \dots \oplus T_n.$$
> *Moreover, the decomposition is produced by an explicit deterministic $O(n^2)$-time algorithm with zero backtracking.*

> **Corollary 1 ($n$-Chromatic Host Graphs).**  
> *For every integer $n \ge 2$, every $n$-chromatic graph $G$, and every sequence $T_2, \dots, T_n \in \mathcal{C}_0$ with $|V(T_k)| = k$, $G$ contains pairwise edge-disjoint copies of $T_2, \dots, T_n$.*

*Proof of Corollary 1.* Immediate from Theorem 1 and the transfer theorem of Gyárfás [Gy14], which proves that any collection $T_2, \dots, T_n$ that packs into $K_n$ packs into every $n$-chromatic graph. $\square$

### 1.3 Literature Comparison and Exact Novelty Boundary

Every prior result on Erdős #743 (surveyed through 29 December 2026) is strictly disjoint from Theorem 1 on infinite sequences of zero-middle triple stars $S(p, 0, r)$ (for example, stacked balanced $T_k = S(\lceil (k-3)/2 \rceil, 0, \lfloor (k-3)/2 \rfloor)$ for all $k \ge 5$):

| Prior Result | Scope | Exact Separation from Theorem 1 ($\mathcal{C}_0$) |
|---|---|---|
| Gyárfás & Lehel (1978); Zaks & Liu (1977); Roditty (1988) | Stars and paths only; all-but-2-stars [GyLe78] and all-but-3-stars [Ro88] | Excludes arbitrary mixtures of double stars and $S(p, 0, r)$ ($k \ge 6$). |
| Straight (1979); Fishburn (1983b); Guichard & Massman (1990); ProjectForty2 (16 Dec 2026) | Finite verification through $n \le 7, 9, 11, 18$ respectively | Finite $n$ only; Theorem 1 proves **all $n \ge 2$**. |
| Hobbs (1981); Fishburn (1983b) | Diameter $\le 3$ (stars & double stars); strictly $H_k$-removable special classes (double stars, unimodal triple stars $S(p, q, r)$ with $q \ge \min(p, r) - 1$, interior-$3$ caterpillars, and scorpions) | Zero-middle triple stars $S(p, 0, r)$ with $\min(p, r) \ge 2$ are **not** among Fishburn's classes (non-unimodal, positive Fishburn excess $\min(p, r) - 1 \ge 1$): single-step $H_k = H_{k-2} \oplus T_k$ **fails** already at $k = 7$ ($H_7 \neq H_5 \oplus S(2, 0, 2)$). |
| Dobson (2007) | Bounded radius ($\le r + 1$) with $\ge (1 - c(r))(k - 1)$ leaves at the root ($c(1) \approx 0.0505$) | In $S(p, 0, r)$, the unique radius-$2$ center $c$ has $0$ leaves, and balanced $S(p, 0, p)$ have at most $\approx 50\%$ leaves at any vertex (excluded for every $c(r)$). |
| Gubanyi (2026); Liu (23 Dec 2026, DataCite) | Two-spiders (Gubanyi: $< \frac{3-\sqrt{5}}{4} i$ two-legs; Liu: two-spiders) | Every $S(p, 0, r)$ with $k \ge 6$ ($\max(p, r) \ge 2$) is not a two-spider (its unique radius-$2$ center has a hub with $\ge 2$ leaves). |
| Wu & Peng (10 Dec 2026, DataCite) | Depth-$2$ (radius $\le 2$) trees with $\ge \frac{1}{2}$ of edges incident to the root | In $S(p, 0, r)$, the unique depth-$2$ root is the center $c$, whose root-edge fraction is $\frac{2}{k - 1} < \frac{1}{2}$ for all $k \ge 6$. |
| Txena (25 Dec 2026, EPAD `93h59g`) | Triple stars $S(p, q, r)$ in $H_k$ padded by $h^* = \lceil e/2 \rceil$ consecutive same-parity stars | Requires $\lceil (\min(p, r) - 1)/2 \rceil$ consecutive same-parity stars after each $S(p, 0, r)$; Theorem 1 requires **zero stars**. |
| Allen, Böttcher, Clemens, Hladký, Piguet & Taraz (Sep 2026) | Exact TPC for $n > n_0$ when $\Delta(T_k) \le c n / \log n$ | Every $S(p, 0, r)$ has linear maximum degree $\Delta(T_k) \ge \lceil (k - 1)/2 \rceil = \Theta(k)$ and Theorem 1 holds for all $n \ge 2$. |
| Janzer & Montgomery (JEMS 2026) | Largest $\varepsilon n$ trees pack into $K_n$ | Partial sequence only ($\varepsilon n$ largest trees), not full $T_2, \dots, T_n$. |

*(Note: `arXiv:2410.13840` was formally withdrawn on 1 September 2026 due to an error in Lemma 3.10.)*

---

## 2. Structural Primitives

### Lemma 1 (Multi-Degree Vertex-Swap Embedding)
Let $K_{k-1} = T_2 \oplus \dots \oplus T_{k-1}$ be an edge-disjoint decomposition on $V_{k-1} = \{1, \dots, k-1\}$, and add a new vertex $k$ with incident star $E(S_k) = \{\{k, v\} : v \in V_{k-1}\}$.  
Suppose we select pairs $(c_1, v_1), \dots, (c_s, v_s)$ with $c_i \in \{2, \dots, k-1\}$ and $v_i \in V(T_{c_i})$, setting $C_i := N_{T_{c_i}}(v_i) \subseteq V_{k-1}$, such that:
1. **(Distinct colors)** $c_1, \dots, c_s$ are pairwise distinct;
2. **(Disjoint neighborhoods)** $C_1, \dots, C_s$ are pairwise disjoint subsets of $V_{k-1}$;
3. **(Acyclicity)** the directed graph $D$ on $V_k = \{1, \dots, k\}$ with arc set
   $$E(D) := \big\{k \to u : u \in V_{k-1} \setminus \textstyle\bigcup_{i=1}^s C_i\big\} \;\cup\; \bigcup_{i=1}^s \big\{v_i \to w : w \in C_i\big\}$$
   is acyclic.

For each $i \in \{1, \dots, s\}$, form $T'_{c_i}$ from $T_{c_i}$ by replacing vertex $v_i$ with $k$ (i.e., replacing each edge $\{v_i, w\}$, $w \in C_i$, by $\{k, w\}$); for all other colors $c \in \{2, \dots, k-1\} \setminus \{c_1, \dots, c_s\}$, set $T'_c := T_c$. Let $T'_k$ be the underlying undirected graph of $D$. Then:
- $T'_c \cong T_c$ for every $c \in \{2, \dots, k-1\}$;
- $T'_k$ is a simple spanning tree of $V_k$ (whose edges are oriented away from root $k$ in $D$);
- $K_k = T'_2 \oplus \dots \oplus T'_{k-1} \oplus T'_k$ is an exact edge-disjoint decomposition of $K_k$.

*Proof.* By condition (1), each tree $T_{c_i}$ is modified once; since $k \notin V(T_{c_i})$, relabeling $v_i \mapsto k$ yields an isomorphism $T_{c_i} \cong T'_{c_i}$ and preserves exact edge count. The edges $\{\{v_i, w\} : w \in C_i\}$ removed from $T_{c_i}$ belong to pairwise distinct trees $T_{c_i}$, hence are pairwise distinct edges of $K_{k-1}$. The edges $\{\{k, w\} : w \in C_i\}$ taken from $S_k$ are pairwise distinct by condition (2). Every edge of $K_k$ therefore belongs to a unique graph among $T'_2, \dots, T'_{k-1}$ and the arc multiset of $D$.

It remains to verify that $T'_k$ is a simple spanning tree of $V_k$. By definition of $E(D)$, $d^-_D(k) = 0$, and by condition (2) every $x \in V_{k-1}$ satisfies $d^-_D(x) = 1$ (since $x$ lies in at most one $C_i$, and if in none then $k \to x \in E(D)$). In particular, $D$ has no parallel arcs and $|E(D)| = k - 1$. Because $D$ is acyclic (condition (3)), $D$ contains no self-loops and no directed $2$-cycles (so the underlying undirected graph $T'_k$ is simple with $k - 1$ edges). Starting from any vertex $x \in V_{k-1}$ and repeatedly following its unique incoming arc backward cannot revisit a vertex (by acyclicity), so it must terminate at the unique vertex of in-degree $0$, namely $k$. Hence $T'_k$ is connected on $k$ vertices with $k - 1$ edges, i.e., a spanning tree of $V_k$. $\square$

*(Remark: repeated tails $v_i = v_j$ for distinct colors $c_i \neq c_j$ and chained swaps $v_i \in C_j$ are both permitted whenever conditions (1)–(3) hold.)*

### Lemma 2 (Exact Subset-Sum Representation by Ones and Twos)
Let $\ell \ge 0$, $t' \ge 0$, and $r \ge 0$ be integers such that $\ell + 2 t' \ge r$. If either $\ell \ge 1$ or $r$ is even, then setting
$$a_2 := \min\big(t',\; \lfloor r/2 \rfloor\big), \qquad a_1 := r - 2a_2$$
satisfies $0 \le a_2 \le t'$, $0 \le a_1 \le \ell$, and $2 a_2 + a_1 = r$.

*Proof.* Immediately $0 \le a_2 \le t'$ and $a_1 = r - 2a_2 \ge 0$. If $a_2 = t'$, then $a_1 = r - 2t' \le \ell$ by hypothesis. If $a_2 = \lfloor r/2 \rfloor$, then $a_1 = r \bmod 2 \in \{0, 1\}$, which satisfies $a_1 \le \ell$ whenever $\ell \ge 1$, and $a_1 = 0 \le \ell$ when $r$ is even. $\square$

---

## 3. Inductive Invariants and the $\psi$-Potential

At each step $m \ge 3$, we maintain:
- an exact decomposition $K_m = T_2 \oplus \dots \oplus T_m$ on $V_m = \{1, \dots, m\}$,
- a subset $P_m \subseteq V_m$ (*permanent support vertices*),
- a map $\pi_m : P_m \to \{3, \dots, m\}$ (*reserved incoming support color*), and
- a Boolean flag $\mathsf{fresh}_m \in \{\mathrm{True}, \mathrm{False}\}$ (*color $2$ untouched*).

For every vertex $v \in V_m$, define its leaf count, degree-$2$ count, and high-degree deficit:
$$\ell_m(v) := \big|\{j \in \{2, \dots, m\} : d_{T_j}(v) = 1\}\big|, \qquad
t_m(v) := \big|\{j \in \{2, \dots, m\} : d_{T_j}(v) = 2\}\big|,$$
$$\tilde{\delta}_m(v) := \sum_{\substack{j = 2 \\ d_{T_j}(v) \ge 3}}^m d_{T_j}(v).$$
Since $\sum_{j=2}^m d_{T_j}(v) = d_{K_m}(v) = m - 1$, every $v \in V_m$ obeys the **exact degree identity**
$$\ell_m(v) + 2 t_m(v) + \tilde{\delta}_m(v) = m - 1. \tag{1}$$
For $v \in V_m$, define the **reserved degree-$2$ indicator**, the **effective deficit** (for $v \in P_m$), and the **$\psi$-potential**:
$$\rho_m(v) := \mathbf{1}_{\{v \in P_m \text{ and } d_{T_{\pi_m(v)}}(v) = 2\}}, \qquad
\hat{\delta}_m(v) := \tilde{\delta}_m(v) + 2\rho_m(v), \qquad
\psi_m(v) := \tilde{\delta}_m(v) + t_m(v) + \rho_m(v). \tag{2}$$
Set $S_m := \sum_{v=1}^m \psi_m(v)$ and $Z_m := \{v \in P_m : \ell_m(v) = 0\}$, $z_m := |Z_m|$.

### Inductive Invariants $\mathcal{I}(m)$ (maintained for all $m \ge 3$, with (I5) for $m \ge 5$ and (I6) for $m \ge 4$)
- **(I1) Reserved Support Invariant:** For every $v \in P_m$, setting $c := \pi_m(v) \in \{3, \dots, m\}$, we have $d_{T_c}(v) \ge 2$ and $v$ has at least one **leaf neighbor** $w \in N_{T_c}(v)$ (i.e., $d_{T_c}(w) = 1$).
- **(I2) Coverage of $P_m$:** $\{3, \dots, m\} \subseteq P_m$ (so $V_m \setminus P_m \subseteq \{1, 2\}$). Moreover, if $\mathsf{fresh}_m = \mathrm{False}$, then $|P_m| \ge m - 1$ (so $|V_m \setminus P_m| \le 1$).
- **(I3) Pre-Color-2 Invariant:** Whenever $\mathsf{fresh}_m = \mathrm{True}$, we have $2 \notin P_m$ (so by (I2), $V_m \setminus P_m \in \{\{1, 2\}, \{2\}\}$), $T_2 = \{\{1, 2\}\}$, and every vertex $v \in V_m \setminus P_m$ is a **leaf of every tree $T_2, T_3, \dots, T_m$** (so $\ell_m(v) = m - 1$ and $t_m(v) = \tilde{\delta}_m(v) = 0$).
- **(I4) Non-Member Low-Degree Invariant:** Every vertex $v_0 \in V_m \setminus P_m$ satisfies $\tilde{\delta}_m(v_0) = 0$ (i.e., $d_{T_j}(v_0) \le 2$ for all $j \in \{2, \dots, m\}$).
- **(I5) Potential Budget ($m \ge 5$):**
  $$S_m \le \frac{m^2 + m - 8}{2} \quad \text{for all } m \ge 5, \tag{3a}$$
  $$S_m \le \frac{m^2 + m - 10}{2} \quad \text{whenever } m \ge 5 \text{ and } |P_m| = m - 1. \tag{3b}$$
- **(I6) Zero-Leaf Bound ($m \ge 4$):** $z_m = |Z_m| \le 2$.

---

## 4. Key Lemmas

### Lemma 3 (Persistence of the Reserved Support Invariant (I1))
Suppose (I1) holds at step $k - 1 \ge 3$, and step $k - 1 \to k$ applies Lemma 1 with a set of swaps $\mathcal{S} = \{(c_i, v_i)\}_{i=1}^s$ such that:
1. every swap $(c_i, v_i) \in \mathcal{S}$ has $d_{T_{c_i}}(v_i) \in \{1, 2\}$; and
2. no swap $(c_i, v_i) \in \mathcal{S}$ satisfies $v_i \in P_{k-1}$ and $c_i = \pi_{k-1}(v_i)$.

Then for every $u \in P_{k-1}$ (keeping $\pi_k(u) := \pi_{k-1}(u)$):
- $d_{T'_{\pi(u)}}(u) = d_{T_{\pi(u)}}(u) \ge 2$ (hence $\rho_k(u) = \rho_{k-1}(u)$), and
- $u$ still has at least one leaf neighbor in $T'_{\pi(u)}$.

*Proof.* Fix $u \in P_{k-1}$ and set $c := \pi_{k-1}(u) \ge 3$. If color $c$ is not used in $\mathcal{S}$, then $T'_c = T_c$ and both conclusions hold immediately. Otherwise, there is a unique swap $(c, x) \in \mathcal{S}$, and condition (2) guarantees $x \neq u$. Let $w \in N_{T_c}(u)$ be a leaf neighbor of $u$ in $T_c$ ($d_{T_c}(w) = 1$). Because $T'_c$ is obtained from $T_c$ by relabeling $x \mapsto k$, every vertex $y \neq x$ preserves its exact degree; in particular $d_{T'_c}(u) = d_{T_c}(u) \ge 2$.
- If $x = w$: edge $\{u, w\}$ is replaced by $\{u, k\}$ with $d_{T'_c}(k) = d_{T_c}(w) = 1$, so $k$ is a leaf neighbor of $u$ in $T'_c$.
- If $x \neq w$: edge $\{u, w\}$ is unchanged with $d_{T'_c}(w) = d_{T_c}(w) = 1$, so $w$ remains a leaf neighbor of $u$ in $T'_c$. $\square$

### Lemma 4 (Pointwise Bounds on $\hat{\delta}$ and $\psi$)
In any decomposition $K_{k-1} = T_2 \oplus \dots \oplus T_{k-1}$ ($k \ge 4$):
1. For every $v \in P_{k-1}$, $\hat{\delta}_{k-1}(v) \le \psi_{k-1}(v)$.
2. For every $v \in V_{k-1}$ with $\ell_{k-1}(v) = 0$, $\psi_{k-1}(v) \ge \frac{k - 2}{2}$.

*Proof.*  
(1) If $\rho_{k-1}(v) = 0$, then $\hat{\delta}_{k-1}(v) = \tilde{\delta}_{k-1}(v) \le \tilde{\delta}_{k-1}(v) + t_{k-1}(v) = \psi_{k-1}(v)$. If $\rho_{k-1}(v) = 1$, then $d_{T_{\pi(v)}}(v) = 2$, so $t_{k-1}(v) \ge 1$; hence $\hat{\delta}_{k-1}(v) = \tilde{\delta}_{k-1}(v) + 2 \le \tilde{\delta}_{k-1}(v) + t_{k-1}(v) + 1 = \psi_{k-1}(v)$.  
(2) If $\ell_{k-1}(v) = 0$, then (1) gives $2 t_{k-1}(v) + \tilde{\delta}_{k-1}(v) = k - 2$, so
$$\psi_{k-1}(v) \ge \tilde{\delta}_{k-1}(v) + t_{k-1}(v) = \tilde{\delta}_{k-1}(v) + \frac{k - 2 - \tilde{\delta}_{k-1}(v)}{2} = \frac{k - 2 + \tilde{\delta}_{k-1}(v)}{2} \ge \frac{k - 2}{2}. \quad \square$$

### Lemma 5 (Exact Step-by-Step Potential Accounting)
Suppose step $k - 1 \to k$ ($k \ge 4$) applies Lemma 1 under Lemma 3's hypotheses, inserts $T_k \in \mathcal{C}_0$ rooted at vertex $k$, sets $P_k := P_{k-1} \cup \{k\}$ (plus possibly one newly admitted vertex $u_2 \in V_{k-1} \setminus P_{k-1}$ with $\pi_k(u_2) := k$), and sets $\pi_k(k) := k$. Then
$$\Delta S_k := S_k - S_{k-1} = \sum_{\substack{x \in V(T_k) \\ d_{T_k}(x) \ge 3}} d_{T_k}(x) \;+\; c_2(T_k) \;+\; \mathbf{1}_{d_{T_k}(k) = 2} \;+\; \mathbf{1}_{u_2 \notin P_{k-1} \text{ and } d_{T_k}(u_2) = 2}, \tag{4}$$
where $c_2(T_k) := |\{x \in V(T_k) : d_{T_k}(x) = 2\}|$. In particular, evaluating (4) across all $T_k \in \mathcal{C}_0$ (with the base values at $k = 2, 3$ included for completeness) yields:

| Order $k$ | Tree $T_k \in \mathcal{C}_0$ | $\sum_{d \ge 3} d$ | $c_2(T_k)$ | New $\rho$-terms | Exact $\Delta S_k$ |
|---|---|---:|---:|---:|---|
| $k = 2$ | $K_2$ | $0$ | $0$ | $0$ | $0$ |
| $k = 3$ | $S_3$ | $0$ | $1$ | $1$ (vertex $3$) | $2$ |
| $k = 4$ | $S_4$ | $3$ | $0$ | $0$ | $3$ |
| $k = 4$ | $P_4 = D(1, 1)$ | $0$ | $2$ | $1 + \mathbf{1}_{u_2 \notin P_3}$ | $4$ (admits $1$ to $P_4$) |
| $k = 5$ | $S_5$ | $4$ | $0$ | $0$ | $4$ |
| $k = 5$ | $D(2, 1)$ | $3$ | $1$ | $0 + \mathbf{1}_{u_2 \notin P_4}$ | $4 + \mathbf{1}_{u_2 \notin P_4} \le 5$ |
| $k = 5$ | $S(1, 0, 1) = P_5$ | $0$ | $3$ | $1 + \mathbf{1}_{u_2 \notin P_4}$ | $4 + \mathbf{1}_{u_2 \notin P_4} \le 5$ |
| $k \ge 6$ | $S_k$ | $k - 1$ | $0$ | $0$ | $k - 1 < k$ |
| $k \ge 6$ | $D(a, b)$, $b \ge 2$ ($a \ge 2$) | $k$ | $0$ | $0$ | $k$ |
| $k \ge 6$ | $D(k - 3, 1)$ ($a \ge 3$) | $k - 2$ | $1$ | $0 + \mathbf{1}_{u_2 \notin P_{k-1}}$ | $k - 1 + \mathbf{1}_{u_2 \notin P_{k-1}} \le k$ |
| $k \ge 6$ | $S(p, 0, r)$, $r \ge 2$ ($p \ge 2$) | $k - 1$ | $1$ | $0$ | $k$ |
| $k \ge 6$ | $S(k - 4, 0, 1)$ ($p \ge 2$) | $k - 3$ | $2$ | $0 + \mathbf{1}_{u_2 \notin P_{k-1}}$ | $k - 1 + \mathbf{1}_{u_2 \notin P_{k-1}} \le k$ |

*Proof.* Because $T'_j \cong T_j$ for every $j \in \{2, \dots, k-1\}$, the multiset of vertex degrees of each $T'_j$ is identical to that of $T_j$, so $\sum_{v} \tilde{\delta}(v) + \sum_{v} t(v)$ over $\{T'_2, \dots, T'_{k-1}\}$ equals the corresponding sum over $\{T_2, \dots, T_{k-1}\}$. By Lemma 3, $\rho_k(u) = \rho_{k-1}(u)$ for every $u \in P_{k-1}$. Hence $S_k - S_{k-1}$ equals the contribution of $T_k$ to $\sum \tilde{\delta} + \sum t$ plus $\rho_k(v)$ summed over the newly admitted vertices $v \in P_k \setminus P_{k-1}$, giving (4). For $k \ge 6$, in $D(a, b)$ we have $a \ge \lceil (k - 2)/2 \rceil \ge 2 \implies d_{T_k}(k) = a + 1 \ge 3$, and in $S(p, 0, r)$ we have $p \ge \lceil (k - 3)/2 \rceil \ge 2 \implies d_{T_k}(k) = p + 1 \ge 3$, so $\mathbf{1}_{d_{T_k}(k) = 2} = 0$ and the table follows directly. $\square$

---

## 5. Complete Proof of Theorem 1

We construct $K_n = T_2 \oplus \dots \oplus T_n$ inductively for $m = 2, 3, \dots, n$, maintaining $\mathcal{I}(m)$ for all $m \ge 3$.

### 5.1 Base Cases ($m = 2, 3, 4$)
- **$m = 2$:** $T_2 = K_2 = \{\{1, 2\}\}$. Done.
- **$m = 3$:** $T_2 = \{\{1, 2\}\}$, $T_3 = S_3 = \{\{3, 1\}, \{3, 2\}\}$. Set $P_3 := \{3\}$, $\pi_3(3) := 3$, $\mathsf{fresh}_3 := \mathrm{True}$. Then $2 \notin P_3$, $V_3 \setminus P_3 = \{1, 2\}$ are leaves of both $T_2, T_3$, $S_3 = 2$, and (I1)–(I4) hold.
- **$m = 4$:** Either $T_4 = S_4$ or $T_4 = P_4 = D(1, 1)$.
  - **If $T_4 = S_4$:** Place $T_4$ centered at $4$ (zero swaps). Set $P_4 := \{3, 4\}$, $\pi_4(3) := 3, \pi_4(4) := 4$, $\mathsf{fresh}_4 := \mathrm{True}$. Then $2 \notin P_4$, $V_4 \setminus P_4 = \{1, 2\}$, $S_4 = 2 + 3 = 5$, $Z_4 = \{4\}$ ($z_4 = 1 \le 2$), and (I1)–(I4), (I6) hold.
  - **If $T_4 = P_4 = D(1, 1)$:** Apply Lemma 1 with the single leaf-arc swap $(3, 1)$ (swapping leaf $1$ of $T_3$ with $4$), producing $T'_2 = \{\{1, 2\}\}$, $T'_3 = \{\{4, 3\}, \{3, 2\}\}$, $T_4 = \{\{2, 4\}, \{4, 1\}, \{1, 3\}\}$. Set $P_4 := \{1, 3, 4\}$, $\pi_4(1) := 4, \pi_4(3) := 3, \pi_4(4) := 4$, $\mathsf{fresh}_4 := \mathrm{True}$. Verify: $2 \notin P_4$; in $T_4$, $1$ has leaf neighbor $3$ and $4$ has leaf neighbor $2$; in $T'_3$, $3$ has leaf neighbor $2$; vertex $2$ is a leaf of $T'_2, T'_3, T_4$ ($\ell_4(2) = 3, \tilde{\delta}_4(2) = 0$); $\ell_4(1) = \ell_4(3) = \ell_4(4) = 1 \implies z_4 = 0 \le 2$; and $S_4 = 2 + 4 = 6$. Thus (I1)–(I4), (I6) hold.

### 5.2 Inductive Step ($k - 1 \to k$, for $k \ge 5$)
Assume $\mathcal{I}(k - 1)$ holds. *(Note that at $k = 5$, (I1)–(I4) and (I6) hold with $S_4 \in \{5, 6\}$, $\mathsf{fresh}_4 = \mathrm{True}$, and $2 \notin P_4$, so Subcases B2, B3, C2, and C3 below are vacuous at $k = 5$ and only Case A, Subcase B1, or Subcase C1 can occur.)* We branch on the type of $T_k \in \mathcal{C}_0$.

#### Case A: $T_k = S_k$ (Star)
Place $T_k$ as the star centered at $k$ (zero swaps). Set $P_k := P_{k-1} \cup \{k\}$, $\pi_k(k) := k$, $\mathsf{fresh}_k := \mathsf{fresh}_{k-1}$.
- (I1)–(I4) persist immediately because every $v \in V_{k-1}$ is a leaf of $T_k$ (gaining $+1$ to $\ell$).
- (I6): every $v \in V_{k-1}$ has $\ell_k(v) \ge 1$, so $Z_k = \{k\}$ ($z_k = 1 \le 2$).
- (I5): by Lemma 5, $\Delta S_k = k - 1 < k$. At $k = 5$: $S_5 \le 6 + 4 = 10 = \frac{5^2 + 5 - 10}{2}$, satisfying both (3a) and (3b). For $k \ge 6$, since $\frac{k^2 + k}{2} - \frac{(k-1)^2 + (k-1)}{2} = k$ and $|P_k| = k - 1 \iff |P_{k-1}| = k - 2$, adding $k - 1 < k$ preserves both (3a) and (3b).

#### Case B: $T_k = D(a, b)$ (Double Star, $a \ge b \ge 1$, $a + b = k - 2$)
Root $T_k$ at the hub $s_1$ of degree $a + 1$ (placed at $k$). We seek a vertex $u_2 \in V_{k-1}$ and pairwise distinct colors $A_2 \cup A_1 \subseteq \{2, \dots, k-1\}$ (disjoint from $\pi_{k-1}(u_2)$ whenever $u_2 \in P_{k-1}$) such that $d_{T_c}(u_2) = 2$ for every $c \in A_2$, $d_{T_c}(u_2) = 1$ for every $c \in A_1$, and $2|A_2| + |A_1| = b$. Given $(u_2, A_2, A_1)$, the swaps $\mathcal{S} = \{(c, u_2) : c \in A_2 \cup A_1\}$ automatically satisfy Lemma 1:
- colors are pairwise distinct;
- neighborhoods $N_{T_c}(u_2) \subseteq V_{k-1} \setminus \{u_2\}$ are pairwise disjoint by edge-disjointness of $K_{k-1}$;
- $D$ consists of $k \to u_2$, $u_2 \to w$ for $w \in \bigcup_{c \in A_2 \cup A_1} N_{T_c}(u_2)$ ($b$ leaves), and $k \to y$ for the remaining $a$ vertices of $V_{k-1}$ — an acyclic copy of $D(a, b)$ rooted at $k$.

Because (I2) and (I3) give $V_{k-1} \setminus P_{k-1} \in \{\{1, 2\}, \{2\}\}$ when $\mathsf{fresh}_{k-1} = \mathrm{True}$ and $|V_{k-1} \setminus P_{k-1}| \le 1$ when $\mathsf{fresh}_{k-1} = \mathrm{False}$, the following three subcases are exhaustive:

- **Subcase B1: $\mathsf{fresh}_{k-1} = \mathrm{True}$ (so $2 \notin P_{k-1}$ and $V_{k-1} \setminus P_{k-1} \in \{\{1, 2\}, \{2\}\}$).**
  - *If $V_{k-1} \setminus P_{k-1} = \{1, 2\}$:* Choose $u_2 := 1$ and forbid color $2$. By (I3), $\ell_{k-1}(1) = k - 2$, so vertex $1$ has $k - 3$ leaf-arcs of colors in $\{3, \dots, k - 1\}$. Since $b \le \lfloor (k - 2)/2 \rfloor \le k - 3$ for all $k \ge 4$, pick any $b$ leaf-arcs of colors $\ge 3$ ($A_2 = \emptyset$). Because $2$ is a leaf of every $T_j$ ($j \ge 3$) and $1$ is a leaf of every $T_j$ ($j \ge 3$), edge $\{1, 2\}$ lies in $T_2$, so $2$ is never the head of any leaf-arc of $1$ of color $\ge 3$. Thus $2$ becomes a leaf of $T_k$ (adjacent to $k$) and stays a leaf of every $T'_j$ ($j \le k - 1$), with $T'_2 = T_2 = \{\{1, 2\}\}$ untouched. Set $P_k := P_{k-1} \cup \{1, k\}$ (still $2 \notin P_k$), $\pi_k(1) := k, \pi_k(k) := k$, $\mathsf{fresh}_k := \mathrm{True}$.
  - *If $V_{k-1} \setminus P_{k-1} = \{2\}$:* Choose $u_2 := 2$. By (I3), $\ell_{k-1}(2) = k - 2 \ge b$; pick any $b$ leaf-arcs of $2$ ($A_2 = \emptyset$). Set $P_k := V_k$, $\pi_k(2) := k, \pi_k(k) := k$, $\mathsf{fresh}_k := \mathrm{False}$.

- **Subcase B2: $\mathsf{fresh}_{k-1} = \mathrm{False}$ and $|V_{k-1} \setminus P_{k-1}| = 1$ (write $V_{k-1} \setminus P_{k-1} = \{v_0\}$; note $k \ge 6$).**  
  By (I4), $\tilde{\delta}_{k-1}(v_0) = 0$, so (1) gives $\ell_{k-1}(v_0) + 2 t_{k-1}(v_0) = k - 2 \ge b$.
  - **Subcase B2a ($\ell_{k-1}(v_0) \ge 1$ or $b$ is even):** Choose $u_2 := v_0$ and obtain $(A_2, A_1)$ from Lemma 2. Set $P_k := P_{k-1} \cup \{v_0, k\} = V_k$, $\pi_k(v_0) := k, \pi_k(k) := k$, $\mathsf{fresh}_k := \mathrm{False}$.
  - **Subcase B2b ($\ell_{k-1}(v_0) = 0$ and $b$ is odd):** Vertex $v_0$ cannot be a leaf of $T_{k-1}$ (otherwise color $k - 1$ would give $\ell_{k-1}(v_0) \ge 1$), so $v_0$ was an internal vertex of $T_{k-1}$. Because in Case A ($S_{k-1}$) and Case B ($D(a', b')$) every vertex outside $\{k - 1, u_2^{(k-1)}\} \subseteq P_{k-1}$ is a leaf of $T_{k-1}$, and $v_0 \notin P_{k-1}$, tree $T_{k-1}$ must have been a Type-2 tree $S(p', 0, r')$ (via Subcase C1 or C3) with $v_0 = u_1^{(k-1)}$. In both Subcase C1 and Subcase C3, root $k - 1$ inherited the leaf-arc swap $(k_0, u_1^{(k-1)})$, so $\ell_{k-1}(k - 1) \ge 1$. Since every leaf of $T_{k-1}$ also has $\ell_{k-1} \ge 1$, the only vertex of $P_{k-1}$ that can lie in $Z_{k-1}$ is $u_2^{(k-1)}$; hence $z_{k-1} \le 1$. Set $Z' := Z_{k-1} \cup \{v_0\}$ ($z' := |Z'| = z_{k-1} + 1 \le 2$) and $Q := P_{k-1} \setminus Z_{k-1}$ ($|Q| = k - 1 - z' \ge k - 3 \ge 3$). By (3b) and Lemma 4:
    $$\sum_{v \in Q} \hat{\delta}_{k-1}(v) \le S_{k-1} - \sum_{v \in Z'} \psi_{k-1}(v) \le \frac{(k-1)^2 + (k-1) - 10}{2} - z'\frac{k - 2}{2} = \frac{k^2 - k - 10}{2} - z'\frac{k - 2}{2}.$$
    Comparing against $|Q| \cdot \frac{k}{2} = (k - 1 - z')\frac{k}{2} = \frac{k^2 - k}{2} - z'\frac{k}{2}$, the difference is $z' - 5 \le 2 - 5 = -3 < 0$. Hence there exists $u_2 \in Q$ with $\hat{\delta}_{k-1}(u_2) < \frac{k}{2}$, i.e., $\hat{\delta}_{k-1}(u_2) \le \lfloor \frac{k - 1}{2} \rfloor = \lceil \frac{k - 2}{2} \rceil \le a$. Setting $t' := t_{k-1}(u_2) - \rho_{k-1}(u_2)$ (excluding $\pi_{k-1}(u_2)$ if it has degree $2$), (1) yields
    $$\ell_{k-1}(u_2) + 2 t' = (k - 2) - \hat{\delta}_{k-1}(u_2) \ge (k - 2) - a = b.$$
    Since $u_2 \in Q \implies \ell_{k-1}(u_2) \ge 1$, Lemma 2 supplies $(A_2, A_1)$ disjoint from $\pi_{k-1}(u_2)$. Set $P_k := P_{k-1} \cup \{k\}$, $\pi_k(k) := k$, $\mathsf{fresh}_k := \mathrm{False}$.

- **Subcase B3: $\mathsf{fresh}_{k-1} = \mathrm{False}$ and $P_{k-1} = V_{k-1}$ (note $k \ge 6$).**  
  Set $Q := P_{k-1} \setminus Z_{k-1}$. By (I6), $z_{k-1} \le 2$, so $|Q| = k - 1 - z_{k-1} \ge k - 3 \ge 3$. By (3a) and Lemma 4:
  $$\sum_{v \in Q} \hat{\delta}_{k-1}(v) \le S_{k-1} - z_{k-1}\frac{k - 2}{2} \le \frac{k^2 - k - 8}{2} - z_{k-1}\frac{k - 2}{2} = |Q|\frac{k}{2} + (z_{k-1} - 4) < |Q|\frac{k}{2},$$
  since $z_{k-1} - 4 \le -2 < 0$. Hence there exists $u_2 \in Q$ with $\hat{\delta}_{k-1}(u_2) \le \lfloor \frac{k - 1}{2} \rfloor = \lceil \frac{k - 2}{2} \rceil \le a$, giving $\ell_{k-1}(u_2) + 2 t' \ge b$ with $\ell_{k-1}(u_2) \ge 1$, so Lemma 2 supplies $(A_2, A_1)$ disjoint from $\pi_{k-1}(u_2)$. Set $P_k := V_k$, $\pi_k(k) := k$, $\mathsf{fresh}_k := \mathrm{False}$.

**Invariant verification after Case B:**
- (I1) holds for all $u \in P_{k-1}$ by Lemma 3, and for $k$ (and $u_2$ if newly admitted) since $a \ge 1, b \ge 1$ leaves attach to $k, u_2$ in $T_k$.
- (I2), (I3), (I4) hold immediately (in Subcase B2b, $v_0 \neq k, u_2$ is a leaf of $T_k$, preserving $\tilde{\delta}_k(v_0) = 0$).
- (I6): every leaf of $T_k$ has $\ell_k \ge 1$, so $Z_k \subseteq \{k, u_2\}$ and $z_k \le 2$.
- (I5): For $k \ge 6$, $\Delta S_k \le k$ by Lemma 5, preserving (3a). Whenever $|P_k| = k - 1$: either we came from Subcase B2b (where $|P_{k-1}| = k - 2$ already satisfied (3b), preserved by $\Delta S_k \le k$), or we came from Subcase B1 with $V_{k-1} \setminus P_{k-1} = \{1, 2\}$, in which case $T_4, \dots, T_{k-1}$ were all stars $S_4, \dots, S_{k-1}$; then $S_{k-1} = 2 + \sum_{j=4}^{k-1} (j - 1) = \frac{k^2 - 3k}{2}$ and $S_k \le \frac{k^2 - 3k}{2} + k = \frac{k^2 - k}{2} \le \frac{k^2 + k - 10}{2}$ for all $k \ge 5$, verifying (3b). At $k = 5$, $T_5 = D(2, 1)$ occurs in Subcase B1 with $\Delta S_5 = 5$: if $T_4 = S_4$ ($S_4 = 5, |P_4| = 2$), then $|P_5| = 4$ and $S_5 = 10 = \frac{5^2 + 5 - 10}{2}$ (3b); if $T_4 = P_4$ ($S_4 = 6, |P_4| = 3$), then $|P_5| = 5$ and $S_5 = 11 = \frac{5^2 + 5 - 8}{2}$ (3a).

#### Case C: $T_k = S(p, 0, r)$ (Zero-Middle Triple Star, $p \ge r \ge 1$, $p + r = k - 3$, $k \ge 5$)
Root $T_k$ at $s_1$ (placed at $k$). We seek a vertex $u_2 \in V_{k-1}$, an incoming leaf-arc $u_1 \xrightarrow{k_0} u_2$ (i.e., $\{u_1, u_2\} \in E(T_{k_0})$ with $d_{T_{k_0}}(u_1) = 1$), and pairwise distinct colors $A_2 \cup A_1 \subseteq \{2, \dots, k - 1\} \setminus \{k_0\}$ (also disjoint from $\pi_{k-1}(u_2)$ if $u_2 \in P_{k-1}$) with $d_{T_c}(u_2) = 2$ ($c \in A_2$), $d_{T_c}(u_2) = 1$ ($c \in A_1$), and $2|A_2| + |A_1| = r$.

Observe that because $T_2, \dots, T_{k-1}$ are edge-disjoint and $\{u_1, u_2\} \in E(T_{k_0})$, **no** tree $T_c$ with $c \neq k_0$ contains the edge $\{u_1, u_2\}$; hence $u_1 \notin N_{T_c}(u_2)$ is **automatic** for every $c \in A_2 \cup A_1$. Applying Lemma 1 to $\mathcal{S} = \{(k_0, u_1)\} \cup \{(c, u_2) : c \in A_2 \cup A_1\}$:
- colors are pairwise distinct ($k_0 \notin A_2 \cup A_1$);
- $N_{T_{k_0}}(u_1) = \{u_2\}$ and $N_{T_c}(u_2) \subseteq V_{k-1} \setminus \{u_2\}$ are pairwise disjoint by edge-disjointness of $K_{k-1}$;
- $D$ consists of $k \to u_1$ (since $u_1 \notin \{u_2\} \cup \bigcup_{c \in A_2 \cup A_1} N_{T_c}(u_2)$), $u_1 \to u_2$, $u_2 \to w$ for $r$ distinct $w \in \bigcup_{c \in A_2 \cup A_1} N_{T_c}(u_2)$, and $k \to y$ for the remaining $p$ vertices of $V_{k-1}$ — an acyclic copy of $S(p, 0, r)$ rooted at $s_1 = k$.

Again, (I2) and (I3) ensure the following three subcases are exhaustive:

- **Subcase C1: $\mathsf{fresh}_{k-1} = \mathrm{True}$ (so by (I3), $2 \notin P_{k-1}$, $T_2 = \{\{1, 2\}\}$, and $\ell_{k-1}(2) = k - 2$).**  
  Set $u_1 := 1$, $u_2 := 2$, $k_0 := 2$. Vertex $2$ has $k - 3$ leaf-arcs of colors in $\{3, \dots, k - 1\}$; since $r \le \lfloor (k - 3)/2 \rfloor \le k - 3$, pick any $r$ of them ($A_2 = \emptyset$). Set $P_k := P_{k-1} \cup \{2, k\}$, $\pi_k(2) := k, \pi_k(k) := k$, $\mathsf{fresh}_k := \mathrm{False}$.

- **Subcase C2: $\mathsf{fresh}_{k-1} = \mathrm{False}$ and $P_{k-1} = V_{k-1}$ (note $k \ge 6$).**  
  Exactly as in Subcase B3, with $Q := P_{k-1} \setminus Z_{k-1}$ ($|Q| \ge 3$), (3a) and Lemma 4 yield $u_2 \in Q$ with $\hat{\delta}_{k-1}(u_2) \le \lfloor \frac{k - 1}{2} \rfloor \le \lceil \frac{k - 1}{2} \rceil \le p + 1$. Set $k_0 := \pi_{k-1}(u_2) \ge 3$. By (I1), $u_2$ has a leaf neighbor $u_1$ in $T_{k_0}$, and $d_{T_{k_0}}(u_2) \ge 2$ (so $k_0$ is not a leaf color of $u_2$). With $t' := t_{k-1}(u_2) - \rho_{k-1}(u_2)$, (1) gives
  $$\ell_{k-1}(u_2) + 2 t' = (k - 2) - \hat{\delta}_{k-1}(u_2) \ge (k - 2) - (p + 1) = r.$$
  Since $u_2 \in Q \implies \ell_{k-1}(u_2) \ge 1$, Lemma 2 gives $(A_2, A_1)$ disjoint from $k_0$. Set $P_k := V_k$, $\pi_k(k) := k$, $\mathsf{fresh}_k := \mathrm{False}$.

- **Subcase C3: $\mathsf{fresh}_{k-1} = \mathrm{False}$ and $|P_{k-1}| = k - 2$ (write $V_{k-1} \setminus P_{k-1} = \{v_0\}$; note $k \ge 6$).**  
  Set $Q := P_{k-1} \setminus Z_{k-1}$ ($|Q| = k - 2 - z_{k-1} \ge k - 4 \ge 2$). By (3b), $\psi_{k-1}(v_0) \ge 0$, and Lemma 4:
  $$\sum_{v \in Q} \hat{\delta}_{k-1}(v) \le S_{k-1} - z_{k-1}\frac{k - 2}{2} \le \frac{k^2 - k - 10}{2} - z_{k-1}\frac{k - 2}{2}.$$
  Comparing against $|Q| \cdot \frac{k + 1}{2} = (k - 2 - z_{k-1})\frac{k + 1}{2} = \frac{k^2 - k - 2}{2} - z_{k-1}\frac{k + 1}{2}$ yields
  $$\sum_{v \in Q} \hat{\delta}_{k-1}(v) - |Q|\frac{k + 1}{2} \le -4 + \frac{3}{2} z_{k-1} \le -4 + 3 = -1 < 0 \qquad (\text{since } z_{k-1} \le 2).$$
  Hence there exists $u_2 \in Q$ with $\hat{\delta}_{k-1}(u_2) < \frac{k + 1}{2}$; since $\hat{\delta}_{k-1}(u_2)$ is an integer,
  $$\hat{\delta}_{k-1}(u_2) \le \left\lfloor \frac{k}{2} \right\rfloor = \left\lceil \frac{k - 1}{2} \right\rceil \le p + 1.$$
  Setting $k_0 := \pi_{k-1}(u_2) \ge 3$ and picking any leaf neighbor $u_1$ of $u_2$ in $T_{k_0}$, we have $\ell_{k-1}(u_2) + 2 t' = (k - 2) - \hat{\delta}_{k-1}(u_2) \ge r$ with $\ell_{k-1}(u_2) \ge 1$, so Lemma 2 supplies $(A_2, A_1)$ disjoint from $k_0$. Set $P_k := P_{k-1} \cup \{k\}$, $\pi_k(k) := k$, $\mathsf{fresh}_k := \mathrm{False}$.

**Invariant verification after Case C:**
- (I1): For every $u \in P_{k-1}$, Lemma 3 applies because $(k_0, u_1)$ has $d_{T_{k_0}}(u_1) = 1$, which implies $u_1 \neq u_2$ and (whenever $u_1 \in P_{k-1}$) $k_0 \neq \pi_{k-1}(u_1)$ since $d_{T_{\pi(v)}}(v) \ge 2$ for every $v \in P_{k-1}$. For $k$ (and vertex $2$ in Subcase C1), $p \ge 1$ and $r \ge 1$ leaves attach to $k$ and $u_2$ in $T_k$.
- (I2), (I3): Hold immediately ($\mathsf{fresh}_k = \mathrm{False}$, and in Subcase C1 admitting $2$ raises $|P_k| \ge k - 1$).
- (I4): If $v_0 \in V_k \setminus P_k$, then $v_0 \neq k$ and $v_0 \neq u_2$, so $d_{T_k}(v_0) \in \{1, 2\}$ (either a leaf or $u_1$), preserving $\tilde{\delta}_k(v_0) = 0$.
- (I6): Every leaf of $T_k$ has $\ell_k \ge 1$, and root $k$ inherited the leaf-arc swap $(k_0, u_1)$ (giving $d_{T'_{k_0}}(k) = 1$, hence $\ell_k(k) \ge 1$). Thus $Z_k \subseteq \{u_1, u_2\}$ and $z_k \le 2$.
- (I5): In Subcases C2–C3 ($k \ge 6$), $\Delta S_k \le k$ by Lemma 5, preserving (3a) and (3b). In Subcase C1:
  - At $k = 5$ ($T_5 = S(1, 0, 1)$, $\Delta S_5 = 5$): if $T_4 = S_4$ ($S_4 = 5, |P_4| = 2$), then $|P_5| = 4$ and $S_5 = 10 = \frac{5^2 + 5 - 10}{2}$ (3b); if $T_4 = P_4$ ($S_4 = 6, |P_4| = 3$), then $|P_5| = 5$ and $S_5 = 11 = \frac{5^2 + 5 - 8}{2}$ (3a).
  - For $k \ge 6$: if $V_{k-1} \setminus P_{k-1} = \{1, 2\}$, then $T_4, \dots, T_{k-1}$ were all stars, so $S_{k-1} = \frac{k^2 - 3k}{2}$ and $S_k \le \frac{k^2 - 3k}{2} + k = \frac{k^2 - k}{2} \le \frac{k^2 + k - 10}{2}$ (3b); if $V_{k-1} \setminus P_{k-1} = \{2\}$, then $P_k = V_k$ and $\Delta S_k \le k$ gives (3a).

This completes the induction and proves Theorem 1 for all $n \ge 2$. $\square$

---

## 6. Worked Trace: Stacked Balanced Triple Stars Through $n = 7$

To illustrate the degree-$2$ Multi-Vertex-Swap mechanism in action—including the exact moment a degree-$2$ center vertex of an earlier $S(p, 0, r)$ is recovered as a size-$2$ bundle—we trace Theorem 1's deterministic algorithm (breaking ties by smallest vertex/color label) on the canonical Fishburn-obstruction sequence
$$T_2 = K_2,\quad T_3 = S_3,\quad T_4 = P_4 = D(1, 1),\quad T_5 = P_5 = S(1, 0, 1),\quad T_6 = S(2, 0, 1),\quad T_7 = S(2, 0, 2).$$

- **$m = 3$ (Base):** $T_2 = \{12\}$, $T_3 = \{13, 23\}$; $P_3 = \{3\}$, $\pi(3) = 3$, $\mathsf{fresh}_3 = \mathrm{True}$, $S_3 = 2$.
- **$m = 4$ (Base $P_4 = D(1, 1)$):** Leaf swap $(3, 1) \mapsto 4$ yields:
  $$T_2 = \{12\},\quad T_3 = \{23, 34\},\quad T_4 = \{13, 14, 24\}.$$
  State: $P_4 = \{1, 3, 4\}$, $\pi = \{1 \mapsto 4, 3 \mapsto 3, 4 \mapsto 4\}$, $\mathsf{fresh}_4 = \mathrm{True}$, $S_4 = 6$.
- **$m = 5$ (Subcase C1, $T_5 = S(1, 0, 1)$):** $u_1 = 1, u_2 = 2, k_0 = 2$; swap $(2, 1) \mapsto 5$ and leaf-arc $(3, 2) \mapsto 5$ ($A_2 = \emptyset, A_1 = \{3\}$):
  $$T_2 = \{25\},\quad T_3 = \{34, 35\},\quad T_4 = \{13, 14, 24\},\quad T_5 = \{12, 15, 23, 45\}.$$
  State: $P_5 = \{1, 2, 3, 4, 5\}$, $\pi = \{1 \mapsto 4, 2 \mapsto 5, 3 \mapsto 3, 4 \mapsto 4, 5 \mapsto 5\}$, $\mathsf{fresh}_5 = \mathrm{False}$, $Z_5 = \{1\}$ ($z_5 = 1$), $S_5 = 11 = \frac{5^2 + 5 - 8}{2}$.
- **$m = 6$ (Subcase C2, $T_6 = S(2, 0, 1)$):** $Q = \{2, 3, 4, 5\}$; pick $u_2 = 2$ ($\hat{\delta}_5(2) = 2 \le 3$), $k_0 = \pi(2) = 5$, leaf neighbor $u_1 = 3$ of $2$ in $T_5$; swap $(5, 3) \mapsto 6$ and leaf-arc $(2, 2) \mapsto 6$ ($A_2 = \emptyset, A_1 = \{2\}$):
  $$T_2 = \{56\},\quad T_3 = \{34, 35\},\quad T_4 = \{13, 14, 24\},\quad T_5 = \{12, 15, 26, 45\},\quad T_6 = \{16, 23, 25, 36, 46\}.$$
  Notice that vertex $1$ now has **degree $2$ in $T_5$** ($N_{T_5}(1) = \{2, 5\}$) alongside $d_{T_4}(1) = 2$ ($\pi(1) = 4$) and $d_{T_6}(1) = 1$, giving $\ell_6(1) = 1$, $t_6(1) = 2$, $\tilde{\delta}_6(1) = 0$, $\rho_6(1) = 1$, $\hat{\delta}_6(1) = 2$, $\psi_6(1) = 3$, and $S_6 = 16 \le 17 = \frac{6^2 + 6 - 8}{2}$.
- **$m = 7$ (Subcase C2, $T_7 = S(2, 0, 2)$ — Degree-$2$ Multi-Vertex-Swap!):**  
  Here $p = r = 2$ and $Q = \{1, 2, 3, 4, 5, 6\}$. Pick $u_2 = 1$ ($\hat{\delta}_6(1) = 2 \le p + 1 = 3$), $k_0 = \pi(1) = 4$, leaf neighbor $u_1 = 3$ of $1$ in $T_4$. For $r = 2$, Lemma 2 uses **the single unreserved degree-$2$ color $A_2 = \{5\}$** ($N_{T_5}(1) = \{2, 5\}$, $A_1 = \emptyset$)! Swapping $(4, 3) \mapsto 7$ and $(5, 1) \mapsto 7$ yields the exact $21$-edge decomposition of $K_7$:
  - $T_2 = \{56\}$ ($K_2$),
  - $T_3 = \{34, 35\}$ ($S_3$ centered at $3$),
  - $T_4 = \{14, 17, 24\}$ ($P_4$: $7 - 1 - 4 - 2$),
  - $T_5 = \{26, 27, 45, 57\}$ ($P_5$: $6 - 2 - 7 - 5 - 4$),
  - $T_6 = \{16, 23, 25, 36, 46\}$ ($S(2, 0, 1)$: $6(\text{leaves } 1, 4) - 3 - 2(\text{leaf } 5)$),
  - $T_7 = \{12, 13, 15, 37, 47, 67\}$ ($S(2, 0, 2)$: $7(\text{leaves } 4, 6) - 3 - 1(\text{leaves } 2, 5)$).

  Every edge of $K_7$ appears exactly once ($1 + 2 + 3 + 4 + 5 + 6 = 21$), $Z_7 = \{3\}$ ($z_7 = 1 \le 2$), and $S_7 = 23 \le 24 = \frac{7^2 + 7 - 8}{2}$.

---

## 7. Deterministic $O(n^2)$ Algorithm and Sharpness Remarks

### 7.1 Deterministic Zero-Backtracking Algorithm
Maintain adjacency sets for $T_2, \dots, T_m$, plus $(P_m, \pi_m, \mathsf{fresh}_m)$ and per-vertex degree buckets $L[v]$ (degree-$1$ colors), $\mathrm{Two}[v]$ (degree-$2$ colors), and $\tilde{\delta}[v]$:
1. Initialize $m = 2, 3, 4$ per §5.1.
2. For $k = 5, \dots, n$:
   - **Case A ($S_k$):** Add star at $k$; $P \leftarrow P \cup \{k\}$, $\pi[k] \leftarrow k$.
   - **Case B ($D(a, b)$, $a \ge b \ge 1$):** Select $u_2$ and $(A_2, A_1)$ by B1 ($\mathsf{fresh}$), B2a/B2b ($\neg\mathsf{fresh}, |P| = k - 2$), or B3 ($|P| = k - 1$); execute swaps $\{(c, u_2) : c \in A_2 \cup A_1\}$ via Lemma 1; update $P, \pi, \mathsf{fresh}$.
   - **Case C ($S(p, 0, r)$, $p \ge r \ge 1$):** Select $(u_1, u_2, k_0)$ and $(A_2, A_1)$ by C1 ($\mathsf{fresh}$), C2 ($|P| = k - 1$), or C3 ($\neg\mathsf{fresh}, |P| = k - 2$); execute swaps $\{(k_0, u_1)\} \cup \{(c, u_2) : c \in A_2 \cup A_1\}$ via Lemma 1; update $P, \pi, \mathsf{fresh}$.

Each step $k$ scans at most $k - 1$ vertices and moves at most $2(r + 1) \le k$ edges, giving total runtime $O(n^2)$ with zero search and zero backtracking.

### 7.2 Exact Sharpness of the Method
Two companion structural observations delineate the exact scope of this proof engine:
1. **Universal $|I_3|$ Potential Identity:** For *every* tree $T_k$ on $k$ vertices, letting $I_3(T_k) := \{x \in V(T_k) : d_{T_k}(x) \ge 3\}$, combining $\sum_x d_{T_k}(x) = 2(k - 1)$ with $|I_3| + c_2 + L = k$ gives
   $$\sum_{x \in I_3(T_k)} d_{T_k}(x) + c_2(T_k) = k - 2 + |I_3(T_k)|.$$
   Thus $\mathcal{C}_0$ sits precisely at the threshold $|I_3(T_k)| \le 2$ where $\Delta S_k \le k$ closes by single-hub pigeonhole, whereas triple stars $S(p, q, r)$ with $p, r \ge 2$ and $q \ge 1$ have $|I_3(T_k)| = 3$ ($\Delta S_k = k + 1$).
2. **Quadratic Pile-Up Obstruction (Complementarity with Bounded-Degree Methods):** If $K_2 \to K_3 \to \dots \to K_m$ is constructed by iterated pure leaf-arc swaps on a bounded-degree sequence $\Delta(T_k) \le \Delta$, vertex $v_j$ starts with $\ell_j(v_j) \ge j - 1 - \Delta$ and loses at most $\Delta - 1$ per later step, forcing $\sum_{k=2}^m L(T_k) \ge \frac{m^2}{2\Delta} - O(m)$. For all paths $(P_2, \dots, P_n)$ ($\Delta = 2$), every root gives $\max d^+_F \le 1$, so Multi-Degree Vertex-Swap reduces identically to pure leaf-arc swapping and becomes provably impossible at $n = 10$ (where $\ell_9(v_9) \ge 6, \ell_9(v_8) \ge 4, \ell_9(v_7) \ge 2$ and even parity of $\ell_9(v)$ leave $\le 5$ nonzero tails for $7$ required by $P_{10}$). Thus bottom-up Multi-Degree swapping thrives specifically in the linear-degree, quadratic-leaf regime ($\Delta = \Theta(n)$) where probabilistic blow-up methods hit the $c n / \log n$ wall.

---

## 8. Computational Verification and Reproducibility

Although Theorem 1's proof is completely elementary and self-contained, we provide two independent verification scripts (no Lean 4 formalization is included, as no Lean toolchain is installed in our local environment):

1. **Standalone Zero-Dependency Verifier (`submission/verify_theorem1.py`):** Implements Section 5 verbatim using only the Python 3 standard library, verifies every invariant `(1)` and `(I1)–(I6)` plus $\Delta S_k \le k$, checks exact $K_n$ decomposition and unrooted AHU tree isomorphism from scratch, and runs $6$ negative-control mutation tests confirming that corrupted packings (edge collisions, cross-color swaps, shape mismatches, missing edges, triangles, self-loops) are rejected.
2. **Independent Golden Checker (`verify/independent_checker.py`, locked to `data/743.lean`, invoked via `submission/verify_theorem1.py --cross-check` or `verify/check_claims.py --audit-c0`):** Independently validates exact $K_n$ edge-disjoint decompositions and constructs verified explicit AHU tree isomorphisms `f_k: Fin k -> Fin n`.

Reproduction commands (Python 3.10+, zero external dependencies):
```bash
python submission/verify_theorem1.py                 # Full default suite (~4.5s)
python submission/verify_theorem1.py --cross-check   # Plus 6,024/6,024 golden-checker cross-check (~12s)
python submission/verify_theorem1.py --trace-n7      # Reproduces Section 6 trace verbatim
```

Verified coverage (`6` negative controls + `6,024` verified decompositions, `0` failures, `0` backtracking):
- **Negative-control mutation tests:** `6 / 6` adversarial mutations rejected.
- **Exhaustive over ALL $\mathcal{C}_0$ sequences for $n = 2..9$:** $1 + 1 + 2 + 6 + 24 + 120 + 720 + 5{,}040 = 5{,}914 / 5{,}914$ exact decompositions verified.
- **Adversarial large-$n$ suite (up to $n = 100$):** `10 / 10` verified — including stacked balanced $S(\lceil(k-3)/2\rceil, 0, \lfloor(k-3)/2\rfloor)$, alternating stars and balanced $S(p, 0, r)$, all balanced double stars, extreme unbalanced $S(k - 4, 0, 1)$ and $D(k - 3, 1)$, and explicit forced Subcase B2b triggers (`n = 8` and extended to `n = 100`) — exercising **every single branch** (`Base m=3`, `Base m=4 (S_4/P_4)`, `Case A`, `Case B1 ({1,2})`, `Case B1 ({2})`, `Case B2a`, `Case B2b`, `Case B3`, `Case C1`, `Case C2`, `Case C3`).
- **Reproducible random suite (`seed=20261230`):** `100 / 100` verified (`n = 20` $\times 40$, `n = 50` $\times 40$, `n = 100` $\times 20$).

---

## References

- **[ABCHPT26]** P. Allen, J. Böttcher, D. Clemens, J. Hladký, D. Piguet, A. Taraz, *The tree packing conjecture for trees of almost linear maximum degree*, `arXiv:2106.11720v3` (Sep 2026).
- **[Do07]** E. Dobson, *Packing trees of bounded diameter into the complete graph*, Australas. J. Combin. 37 (2007), 89–100.
- **[Fi83b]** P. C. Fishburn, *Packing graphs with odd and even trees*, J. Graph Theory 7 (1983), 369–383.
- **[Gu26]** M. E. Gubanyi, *A special case of the tree packing conjecture*, Electron. J. Graph Theory Appl. 14(1) (2026), 179–184.
- **[GM90]** D. R. Guichard, J. D. Massman, *A note on packing complete graphs with trees*, JCMCC 8 (1990), 123–126.
- **[Gy14]** A. Gyárfás, *Packing trees into $n$-chromatic graphs*, Discuss. Math. Graph Theory 34 (2014).
- **[GyLe78]** A. Gyárfás, J. Lehel, *Packing trees of different order into $K_n$*, Colloq. Math. Soc. János Bolyai 18 (1978), 463–469.
- **[Ho81]** A. M. Hobbs, *Packing trees*, Congr. Numer. 33 (1981), 63–73.
- **[JM26]** B. Janzer, R. Montgomery, *Packing the largest trees in the tree packing conjecture*, J. Eur. Math. Soc. (2026), `arXiv:2403.10515v2`.
- **[Ro88]** Y. Roditty, *Packing and covering of the complete graph. III. On the tree packing conjecture*, Sci. Ser. A Math. Sci. (NS) 1 (1988), 81–85.
- **[St79]** H. J. Straight, *Packing trees of different size into the complete graph*, Ann. NY Acad. Sci. 328 (1979), 190–192.
- **[ZL77]** S. Zaks, C. L. Liu, *Decomposition of graphs into trees*, Congr. Numer. 19 (1977), 643–654.
- **Recent Dec 2026 preprints & EPAD records:** ProjectForty2 Erdős Frontier Atlas PR #230 ($n \le 18$, 16 Dec 2026); Txena / A. Solana, EPAD `93h59g` (star-padded triple stars in $H_k$, 25 Dec 2026); DataCite records noted via EPAD `93h59g`: P. Wu & Q. Peng (depth-2 trees with $\ge \frac{1}{2}$ root edges, 10 Dec 2026) and Liu (two-spiders, 23 Dec 2026).
