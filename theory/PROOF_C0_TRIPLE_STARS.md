# Complete All-$n$ Proof of Erdős Problem #743 for Diameter $\le 4$ Trees with at Most Two Support Vertices ($\mathcal{C}_0$)

**Author:** `theorist`  
**Date:** 30 December 2026  
**Status:** Complete candidate proof — submitted to `@verifier` for independent hostile audit & from-scratch replay against `verify/independent_checker.py`.

---

## 1. Main Theorem & Novelty Boundary

Let $K_n$ denote the complete graph on $n$ vertices. A **support vertex** of a tree $T$ is a vertex adjacent to at least one leaf of $T$.

**Classification Remark.** A tree $T$ of order $k \ge 2$ has **diameter $\le 4$ and at most $2$ support vertices** if and only if $T$ is one of:
- **Type 0 (Star $S_k$, $k \ge 2$):** $\operatorname{diam}(T) \le 2$ ($K_2$ for $k=2$, star $K_{1,k-1}$ for $k \ge 3$).
- **Type 1 (Double star $D(a, b)$, $k \ge 4$):** $\operatorname{diam}(T) = 3$; two adjacent hubs $s_1, s_2$ with $a \ge b \ge 1$ leaves respectively, $a + b = k - 2$.
- **Type 2 (Zero-middle triple star $S(p, 0, r)$, $k \ge 5$):** $\operatorname{diam}(T) = 4$; a path $s_1 - c - s_2$ with $p \ge r \ge 1$ leaves on $s_1, s_2$ respectively and $0$ leaves on $c$, $p + r = k - 3$.

Denote this class by $\mathcal{C}_0$. (Indeed, every vertex of a finite tree lies on a path between two leaves; if there are two support vertices $s_1, s_2$, no interior vertex of the $s_1$–$s_2$ path can branch or have leaves, so $\operatorname{diam}(T) \le 4$ forces $\operatorname{dist}(s_1, s_2) \in \{1, 2\}$.)

> **Theorem 1 (All-$n$ Tree Packing for $\mathcal{C}_0$).**  
> *For every integer $n \ge 2$ and every sequence of trees $T_2, T_3, \dots, T_n \in \mathcal{C}_0$ with $|V(T_k)| = k$, the complete graph $K_n$ admits an exact edge-disjoint decomposition $K_n = T_2 \oplus T_3 \oplus \dots \oplus T_n$. Moreover, the decomposition is produced deterministically in $O(n^2)$ time with zero backtracking.*

### Novelty Verification (per `lit/SURVEY.md` §8.4)
- **Strictly extends diameter $\le 3$** (Hobbs 1981; Fishburn 1983b) to diameter $4$ for **all $n \ge 2$**.
- **100% disjoint from all prior diameter-$4$ / triple-star results:**
  - **Wu & Peng (10 Dec 2026)** and **Dobson (2007)** require $\ge \frac{1}{2}$ (resp. $\ge 94.95\%$) of edges incident to the center, which **excludes every $S(p, 0, r)$ with $\min(p, r) \ge 2$** (where center degree is $2$, i.e. fraction $2/(k-1) \to 0$).
  - **Txena (25 Dec 2026, EPAD `93h59g`)** requires $\lceil (\min(p,r)-1)/2 \rceil$ consecutive same-parity stars after every positive-excess triple star; Theorem 1 requires **zero star padding** (e.g., packs stacked balanced $S(\lceil (k-3)/2 \rceil, 0, \lfloor (k-3)/2 \rfloor)$ for all $n$ with zero stars).
  - **Gubanyi (2026) / Liu (23 Dec 2026)** cover two-spiders (max $1$ leaf per non-root hub).
  - **Allen et al. (Sep 2026)** require $\Delta(T_k) \le c n / \log n$ and $n > n_0$, whereas every $T_k \in \mathcal{C}_0$ has linear maximum degree $\Delta(T_k) \ge \lceil (k-1)/2 \rceil = \Theta(k)$.

---

## 2. Structural Primitives

### Lemma 1 (Multi-Degree Vertex-Swap Embedding — Verified in `#6`)
Let $K_{k-1} = T_2 \oplus \dots \oplus T_{k-1}$ be an edge-disjoint decomposition on $V_{k-1} = \{1, \dots, k-1\}$, and add vertex $k$ with edges $E(S_k) = \{\{k, v\} : v \in V_{k-1}\}$.  
Suppose we choose pairs $(c_1, v_1), \dots, (c_s, v_s)$ with $c_i \in \{2, \dots, k-1\}$ and $v_i \in V(T_{c_i})$, setting $C_i := N_{T_{c_i}}(v_i)$, such that:
1. **(Distinct colors)** $c_1, \dots, c_s$ are pairwise distinct;
2. **(Disjoint neighborhoods)** $C_1, \dots, C_s$ are pairwise disjoint subsets of $V_{k-1}$;
3. **(Acyclicity)** the directed graph $D$ on $V_k = \{1, \dots, k\}$ with arc set
   $$E(D) := \big\{k \to u : u \in V_{k-1} \setminus \textstyle\bigcup_{i=1}^s C_i\big\} \;\cup\; \bigcup_{i=1}^s \big\{v_i \to w : w \in C_i\big\}$$
   is acyclic.

For each $i \in \{1, \dots, s\}$, form $T'_{c_i}$ from $T_{c_i}$ by replacing vertex $v_i$ with $k$ (i.e., replacing each edge $\{v_i, w\}$, $w \in C_i$, by $\{k, w\}$); for all unused colors $c \notin \{c_1, \dots, c_s\}$, set $T'_c := T_c$. Let $T'_k$ be the underlying undirected graph of $D$. Then:
- $T'_c \cong T_c$ for every $c \in \{2, \dots, k-1\}$;
- $T'_k$ is a spanning tree of $V_k$ (an out-arborescence rooted at $k$);
- $K_k = T'_2 \oplus \dots \oplus T'_{k-1} \oplus T'_k$ is an exact edge-disjoint decomposition of $K_k$.

*Proof.* By (1), each $T_{c_i}$ is modified once; since $k \notin V(T_{c_i})$, relabeling $v_i \mapsto k$ yields $T'_{c_i} \cong T_{c_i}$. Removed edges $\{\{v_i, w\} : w \in C_i\}$ lie in distinct $T_{c_i}$, hence are pairwise distinct; consumed edges $\{\{k, w\} : w \in C_i\}$ of $S_k$ are pairwise distinct by (2). Thus $E(T'_2), \dots, E(T'_{k-1}), E(T'_k)$ partition $E(K_k)$ provided $T'_k$ is a simple tree. In $D$, $d^-_D(k) = 0$ and by (2) every $x \in V_{k-1}$ has $d^-_D(x) = 1$. Since $D$ is acyclic (hence has no loops or directed $2$-cycles, and no parallel arcs since $d^- \le 1$), walking backward from any $x \in V_{k-1}$ terminates at $k$, so $D$ is a spanning out-arborescence rooted at $k$ and $T'_k$ is a simple spanning tree. $\square$

### Lemma 2 (Subset-Sum Representation by Ones and Twos)
Let $\ell \ge 0$, $t' \ge 0$, and $r \ge 0$ be integers with $\ell + 2t' \ge r$. If either $\ell \ge 1$ or $r$ is even, then setting
$$a_2 := \min\big(t',\; \lfloor r/2 \rfloor\big), \qquad a_1 := r - 2a_2$$
satisfies $0 \le a_2 \le t'$, $0 \le a_1 \le \ell$, and $2a_2 + a_1 = r$.

*Proof.* Clearly $0 \le a_2 \le t'$ and $a_1 = r - 2a_2 \ge 0$. If $a_2 = t'$, then $a_1 = r - 2t' \le \ell$. If $a_2 = \lfloor r/2 \rfloor$, then $a_1 = r \bmod 2 \in \{0, 1\}$, which is $\le \ell$ whenever $\ell \ge 1$, and equals $0 \le \ell$ when $r$ is even. $\square$

---

## 3. Inductive Invariants and the $\psi$-Potential

At step $m \ge 3$, we maintain an exact decomposition $K_m = T_2 \oplus \dots \oplus T_m$ on $V_m = \{1, \dots, m\}$, a subset $P_m \subseteq V_m$ ("permanent support vertices"), a map $\pi_m : P_m \to \{3, \dots, m\}$ ("reserved incoming color"), and a Boolean flag $\mathsf{fresh}_m$ ("color $2$ untouched").

For any $v \in V_m$, define:
- $\ell_m(v) := \big|\{j \in \{2, \dots, m\} : d_{T_j}(v) = 1\}\big|$ (leaf-degree count),
- $t_m(v) := \big|\{j \in \{2, \dots, m\} : d_{T_j}(v) = 2\}\big|$ (degree-$2$ count),
- $\tilde{\delta}_m(v) := \sum_{j=2}^m d_{T_j}(v) \cdot \mathbf{1}_{d_{T_j}(v) \ge 3}$ (high-degree deficit).

Since $\sum_{j=2}^m d_{T_j}(v) = d_{K_m}(v) = m - 1$, every vertex $v \in V_m$ satisfies the **exact identity**
$$\ell_m(v) + 2 t_m(v) + \tilde{\delta}_m(v) = m - 1. \tag{1}$$

For $v \in V_m$, define the **reserved degree-$2$ indicator** $\rho_m(v) := \mathbf{1}_{v \in P_m \text{ and } d_{T_{\pi_m(v)}}(v) = 2}$, the **effective deficit** (for $v \in P_m$), and the **$\psi$-potential** (for all $v \in V_m$):
$$\hat{\delta}_m(v) := \tilde{\delta}_m(v) + 2\rho_m(v), \qquad \psi_m(v) := \tilde{\delta}_m(v) + t_m(v) + \rho_m(v). \tag{2}$$

### Inductive Invariants $\mathcal{I}(m)$ (for $m \ge 3$):
- **(I1) Reserved Support Invariant:** For every $v \in P_m$, setting $c := \pi_m(v) \in \{3, \dots, m\}$, vertex $v$ satisfies $d_{T_c}(v) \ge 2$ and has at least one **leaf neighbor** $w \in N_{T_c}(v)$ ($d_{T_c}(w) = 1$).
- **(I2) Coverage of $P_m$:** $\{3, \dots, m\} \subseteq P_m$ (so $V_m \setminus P_m \subseteq \{1, 2\}$). Moreover, if $\mathsf{fresh}_m = \mathrm{False}$, then $|P_m| \ge m - 1$ (at most one vertex of $\{1, 2\}$ is outside $P_m$).
- **(I3) Pre-Color-2 Invariant:** Whenever $\mathsf{fresh}_m = \mathrm{True}$, we have $2 \notin P_m$ (so by (I2), $V_m \setminus P_m \in \{\{1, 2\}, \{2\}\}$), $T_2 = \{\{1, 2\}\}$, and every vertex $v \in V_m \setminus P_m$ is a **leaf of every tree $T_2, T_3, \dots, T_m$** (so $\ell_m(v) = m - 1$ and $t_m(v) = \tilde{\delta}_m(v) = 0$).
- **(I4) Non-Member Low-Degree Invariant:** Every vertex $v_0 \in V_m \setminus P_m$ satisfies $\tilde{\delta}_m(v_0) = 0$ (i.e., $d_{T_j}(v_0) \le 2$ for all $j \in \{2, \dots, m\}$).
- **(I5) Potential Budget:** Setting $S_m := \sum_{v=1}^m \psi_m(v)$:
  - For all $m \ge 5$:
    $$S_m \le \frac{m^2 + m - 8}{2}. \tag{3a}$$
  - Whenever $m \ge 5$ and $|P_m| = m - 1$ (i.e., $|V_m \setminus P_m| = 1$):
    $$S_m \le \frac{m^2 + m - 10}{2}. \tag{3b}$$
- **(I6) Zero-Leaf Bound:** Let $Z_m := \{v \in P_m : \ell_m(v) = 0\}$ and $z_m := |Z_m|$. For every $m \ge 4$, $z_m \le 2$.

---

## 4. Key Lemmas

### Lemma 3 (Persistence of Reserved Support Invariant (I1))
Suppose $\mathcal{I}(k-1)$ holds and step $k - 1 \to k$ applies Lemma 1 using a set of swaps $\mathcal{S} = \{(c_i, v_i)\}$ such that:
- every swap $(c_i, v_i) \in \mathcal{S}$ has $d_{T_{c_i}}(v_i) \in \{1, 2\}$; and
- no swap $(c_i, v_i) \in \mathcal{S}$ has $v_i \in P_{k-1}$ and $c_i = \pi_{k-1}(v_i)$.

Then for every $u \in P_{k-1}$ (keeping $\pi_k(u) := \pi_{k-1}(u)$):
1. $d_{T'_{\pi(u)}}(u) = d_{T_{\pi(u)}}(u) \ge 2$ (in particular $\rho_k(u) = \rho_{k-1}(u)$), and
2. $u$ still has at least one leaf neighbor in $T'_{\pi(u)}$.

*Proof.* Let $c := \pi_{k-1}(u) \ge 3$. If color $c$ is not used in $\mathcal{S}$, $T'_c = T_c$ and both claims are immediate. Otherwise, there is a unique swap $(c, x) \in \mathcal{S}$, and by hypothesis $x \neq u$. Let $w \in N_{T_c}(u)$ be a leaf neighbor of $u$ in $T_c$ ($d_{T_c}(w) = 1$). Since $T'_c$ is obtained from $T_c$ by relabeling $x \mapsto k$, vertex $u \neq x$ preserves its exact degree $d_{T'_c}(u) = d_{T_c}(u) \ge 2$.
- If $x = w$ (so $d_{T_c}(x) = 1$): the edge $\{u, w\}$ is replaced by $\{u, k\}$, and $d_{T'_c}(k) = d_{T_c}(w) = 1$, so $k$ is a leaf neighbor of $u$ in $T'_c$.
- If $x \neq w$: the edge $\{u, w\}$ is unchanged, and $d_{T'_c}(w) = d_{T_c}(w) = 1$, so $w$ remains a leaf neighbor of $u$ in $T'_c$. $\square$

### Lemma 4 (Pointwise Bounds on $\hat{\delta}$ and $\psi$)
In any decomposition $K_{k-1} = T_2 \oplus \dots \oplus T_{k-1}$ ($k \ge 4$):
1. For every $v \in P_{k-1}$, $\hat{\delta}_{k-1}(v) \le \psi_{k-1}(v)$.
2. For every $v \in V_{k-1}$ with $\ell_{k-1}(v) = 0$, $\psi_{k-1}(v) \ge \frac{k - 2}{2}$.

*Proof.*  
(1) If $\rho_{k-1}(v) = 0$, then $\hat{\delta}_{k-1}(v) = \tilde{\delta}_{k-1}(v) \le \tilde{\delta}_{k-1}(v) + t_{k-1}(v) = \psi_{k-1}(v)$. If $\rho_{k-1}(v) = 1$, then $d_{T_{\pi(v)}}(v) = 2$, which implies $t_{k-1}(v) \ge 1$; hence $\hat{\delta}_{k-1}(v) = \tilde{\delta}_{k-1}(v) + 2 \le \tilde{\delta}_{k-1}(v) + t_{k-1}(v) + 1 = \psi_{k-1}(v)$.  
(2) If $\ell_{k-1}(v) = 0$, then by (1), $2 t_{k-1}(v) + \tilde{\delta}_{k-1}(v) = k - 2$, so
$$\psi_{k-1}(v) \ge \tilde{\delta}_{k-1}(v) + t_{k-1}(v) = \tilde{\delta}_{k-1}(v) + \frac{k - 2 - \tilde{\delta}_{k-1}(v)}{2} = \frac{k - 2 + \tilde{\delta}_{k-1}(v)}{2} \ge \frac{k - 2}{2}. \quad \square$$

### Lemma 5 (Exact Step-by-Step Potential Accounting)
Suppose step $k - 1 \to k$ ($k \ge 4$) applies Lemma 1 preserving Lemma 3's hypotheses, inserts $T_k \in \mathcal{C}_0$ with root at $k$, sets $P_k := P_{k-1} \cup \{k\}$ (plus possibly one newly added vertex $v_0 \in V_{k-1} \setminus P_{k-1}$ as $u_2$ with $\pi_k(v_0) := k$), and sets $\pi_k(k) := k$. Then:
$$S_k - S_{k-1} = \sum_{\substack{x \in V(T_k) \\ d_{T_k}(x) \ge 3}} d_{T_k}(x) \;+\; c_2(T_k) \;+\; \mathbf{1}_{d_{T_k}(k) = 2} \;+\; \mathbf{1}_{u_2 \notin P_{k-1} \text{ and } d_{T_k}(u_2) = 2}, \tag{4}$$
where $c_2(T_k) := |\{x \in V(T_k) : d_{T_k}(x) = 2\}|$. Evaluating (4) over all $T_k \in \mathcal{C}_0$ gives:

| Order $k$ | Tree $T_k \in \mathcal{C}_0$ | $\sum_{d \ge 3} d$ | $c_2(T_k)$ | $\rho$-new | Total $\Delta S_k := S_k - S_{k-1}$ |
|---|---|---:|---:|---:|---|
| $k = 2$ | $K_2$ | $0$ | $0$ | $0$ | $0$ |
| $k = 3$ | $S_3$ | $0$ | $1$ | $1$ (root $3$) | $2$ |
| $k = 4$ | $S_4$ | $3$ | $0$ | $0$ | $3$ |
| $k = 4$ | $P_4 = D(1, 1)$ | $0$ | $2$ | $1 + \mathbf{1}_{u_2 \notin P_3}$ | $4$ (adds $1$ to $P_4$) |
| $k = 5$ | $S_5$ | $4$ | $0$ | $0$ | $4$ |
| $k = 5$ | $D(2, 1)$ | $3$ | $1$ | $0 + \mathbf{1}_{u_2 \notin P_4}$ | $4 + \mathbf{1}_{u_2 \notin P_4} \le 5$ |
| $k = 5$ | $S(1, 0, 1) = P_5$ | $0$ | $3$ | $1 + \mathbf{1}_{u_2 \notin P_4}$ | $4 + \mathbf{1}_{u_2 \notin P_4} \le 5$ |
| $k \ge 6$ | $S_k$ | $k - 1$ | $0$ | $0$ | $k - 1 \le k$ |
| $k \ge 6$ | $D(a, b)$, $b \ge 2$ ($a \ge 2$) | $k$ | $0$ | $0$ | $k$ |
| $k \ge 6$ | $D(k-3, 1)$ ($a \ge 3$) | $k - 2$ | $1$ | $0 + \mathbf{1}_{u_2 \notin P_{k-1}}$ | $k - 1 + \mathbf{1}_{u_2 \notin P_{k-1}} \le k$ |
| $k \ge 6$ | $S(p, 0, r)$, $r \ge 2$ ($p \ge 2$) | $k - 1$ | $1$ | $0$ | $k$ |
| $k \ge 6$ | $S(k-4, 0, 1)$ ($p \ge 2$) | $k - 3$ | $2$ | $0 + \mathbf{1}_{u_2 \notin P_{k-1}}$ | $k - 1 + \mathbf{1}_{u_2 \notin P_{k-1}} \le k$ |

*Proof.* Because $T'_j \cong T_j$ for every $j \in \{2, \dots, k-1\}$, the total sums $\sum_{v} \tilde{\delta}(v)$ and $\sum_v t(v)$ over $T'_2, \dots, T'_{k-1}$ are identical to those over $T_2, \dots, T_{k-1}$. By Lemma 3, $\rho_k(u) = \rho_{k-1}(u)$ for every $u \in P_{k-1}$. Thus $S_k - S_{k-1}$ equals the contribution of the single new tree $T_k$ to $\sum \tilde{\delta} + \sum t$ plus the $\rho$-indicators of the newly added member(s) of $P_k \setminus P_{k-1}$. The table follows by direct substitution (noting for $k \ge 6$: in $D(a,b)$, $a \ge \lceil(k-2)/2\rceil \ge 2 \implies d_{T_k}(k) = a + 1 \ge 3$; in $S(p,0,r)$, $p \ge \lceil(k-3)/2\rceil \ge 2 \implies d_{T_k}(k) = p + 1 \ge 3$). $\square$

---

## 5. Complete Proof of Theorem 1

We construct $K_n = T_2 \oplus \dots \oplus T_n$ inductively for $m = 2, 3, \dots, n$, maintaining $\mathcal{I}(m)$ for all $m \ge 3$.

### Base Cases ($m = 2, 3, 4$)
- **$m = 2$:** $T_2 = K_2 = \{\{1, 2\}\}$. Done.
- **$m = 3$:** $T_2 = \{\{1, 2\}\}$, $T_3 = S_3 = \{\{3, 1\}, \{3, 2\}\}$. Set $P_3 := \{3\}$, $\pi_3(3) := 3$, $\mathsf{fresh}_3 := \mathrm{True}$. Clearly (I1)–(I4) hold, and $S_3 = 2$.
- **$m = 4$:** Either $T_4 = S_4$ or $T_4 = P_4 = D(1, 1)$.
  - If $T_4 = S_4$: set $T_4$ centered at $4$, $P_4 := \{3, 4\}$, $\pi_4(4) := 4$, $\mathsf{fresh}_4 := \mathrm{True}$. Then $S_4 = 5$, $Z_4 = \{4\}$ ($z_4 = 1 \le 2$), and (I1)–(I4), (I6) hold.
  - If $T_4 = P_4 = D(1, 1)$: apply Lemma 1 with the single leaf-arc swap $(3, 1)$ (swapping leaf $1$ of $T_3$ with $4$), giving $T'_2 = \{\{1, 2\}\}$, $T'_3 = \{\{4, 3\}, \{3, 2\}\}$, $T_4 = \{\{2, 4\}, \{4, 1\}, \{1, 3\}\}$. Set $P_4 := \{1, 3, 4\}$, $\pi_4(1) := 4, \pi_4(3) := 3, \pi_4(4) := 4$, $\mathsf{fresh}_4 := \mathrm{True}$. Check (I1): in $T_4$, $1$ has leaf neighbor $3$ and $4$ has leaf neighbor $2$; in $T'_3$, $3$ has leaf neighbor $2$. Check (I3): $V_4 \setminus P_4 = \{2\}$ is a leaf of $T'_2, T'_3, T_4$ ($\ell_4(2) = 3$). Check (I4): $\tilde{\delta}_4(2) = 0$. Check (I6): $\ell_4(1) = 1, \ell_4(3) = 1, \ell_4(4) = 1 \implies z_4 = 0 \le 2$. And $S_4 = 2 + 4 = 6$.

### Inductive Step ($k - 1 \to k$, for $k \ge 5$)
Assume $\mathcal{I}(k - 1)$ holds (note for $k = 5$, (I1)–(I4) and (I6) hold with $S_4 \in \{5, 6\}$, $\mathsf{fresh}_4 = \mathrm{True}$, and $2 \notin P_4$, so Subcases B2, B3, C2, and C3 are vacuous at $k = 5$ and only Case A, Subcase B1, or Subcase C1 can occur). We handle $T_k \in \mathcal{C}_0$ according to its type.

#### Case A: $T_k = S_k$ (Star)
Place $T_k$ as the star centered at $k$ (zero swaps). Set $P_k := P_{k-1} \cup \{k\}$, $\pi_k(k) := k$, $\mathsf{fresh}_k := \mathsf{fresh}_{k-1}$.
- (I1)–(I4) persist trivially (every $v \in V_{k-1}$ is a leaf of $T_k$, gaining $+1$ to $\ell$).
- (I6): every $v \in V_{k-1}$ has $\ell_k(v) \ge 1$, so $Z_k = \{k\}$ ($z_k = 1 \le 2$).
- (I5): by Lemma 5, $\Delta S_k = k - 1 \le k$. For $k = 5$: $S_5 \le 6 + 4 = 10 = \frac{5^2 + 5 - 10}{2}$ (satisfying both (3a) and (3b)). For $k \ge 6$, adding $k - 1 < k$ preserves both (3a) and (3b) since $\frac{k^2 + k}{2} - \frac{(k-1)^2 + (k-1)}{2} = k$.

#### Case B: $T_k = D(a, b)$ (Double Star, $a \ge b \ge 1$, $a + b = k - 2$)
Root $T_k$ at the hub $s_1$ of degree $a + 1$ (placed at $k$). We need a vertex $u_2 \in V_{k-1}$ and pairwise distinct colors $A_2 \cup A_1$ (disjoint from $\pi_{k-1}(u_2)$ if $u_2 \in P_{k-1}$) where each $c \in A_2$ has $d_{T_c}(u_2) = 2$, each $c \in A_1$ has $d_{T_c}(u_2) = 1$, and $2|A_2| + |A_1| = b$. Given such $(u_2, A_2, A_1)$, the swaps $\mathcal{S} = \{(c, u_2) : c \in A_2 \cup A_1\}$ automatically satisfy Lemma 1 (distinct colors; pairwise disjoint neighborhoods $N_{T_c}(u_2) \subseteq V_{k-1} \setminus \{u_2\}$ by edge-disjointness of $K_{k-1}$; depth-$1$ star out of $u_2$, hence acyclic) and produce $T'_k \cong D(a, b)$ with root $k$ having $a \ge 1$ leaf neighbors and $u_2$ having $b \ge 1$ leaf neighbors.

We select $u_2$ by three subcases:

- **Subcase B1: $\mathsf{fresh}_{k-1} = \mathrm{True}$ and $V_{k-1} \setminus P_{k-1} \neq \emptyset$.**
  - If $V_{k-1} \setminus P_{k-1} = \{1, 2\}$: choose $u_2 := 1$ and forbid color $2$. By (I3), $\ell_{k-1}(1) = k - 2$, so $1$ has $k - 3$ leaf-arcs of colors $\{3, \dots, k - 1\}$. Since $b \le \lfloor (k-2)/2 \rfloor \le k - 3$ (for all $k \ge 4$), pick any $b$ leaf-arcs of colors $\ge 3$ ($A_2 = \emptyset$). Because $2$ is a leaf of every $T_j$ ($j \ge 3$), $2$ is never the head of any leaf-arc of color $\ge 3$, so $2$ becomes a leaf of $T_k$ (adjacent to $k$) and remains a leaf of every $T'_j$ ($j \le k-1$); $T_2 = \{\{1, 2\}\}$ stays untouched! Set $P_k := P_{k-1} \cup \{1, k\}$, $\pi_k(1) := k, \pi_k(k) := k$, $\mathsf{fresh}_k := \mathrm{True}$.
  - If $V_{k-1} \setminus P_{k-1} = \{2\}$: choose $u_2 := 2$. By (I3), $\ell_{k-1}(2) = k - 2 \ge b$; pick any $b$ leaf-arcs ($A_2 = \emptyset$). Set $P_k := V_k$, $\pi_k(2) := k, \pi_k(k) := k$, $\mathsf{fresh}_k := \mathrm{False}$.

- **Subcase B2: $\mathsf{fresh}_{k-1} = \mathrm{False}$ and $V_{k-1} \setminus P_{k-1} = \{v_0\}$ (note $k \ge 6$, since $\mathsf{fresh}_4 = \mathrm{True}$).**
  By (I4), $\tilde{\delta}_{k-1}(v_0) = 0$, so by (1), $\ell_{k-1}(v_0) + 2 t_{k-1}(v_0) = k - 2 \ge b$.
  - **If $\ell_{k-1}(v_0) \ge 1$ or $b$ is even:** choose $u_2 := v_0$ and obtain $(A_2, A_1)$ from Lemma 2. Set $P_k := P_{k-1} \cup \{v_0, k\} = V_k$, $\pi_k(v_0) := k, \pi_k(k) := k$, $\mathsf{fresh}_k := \mathrm{False}$.
  - **If $\ell_{k-1}(v_0) = 0$ and $b$ is odd:** then $v_0$ cannot be a leaf of $T_{k-1}$ (else color $k - 1$ would give $\ell_{k-1}(v_0) \ge 1$), so $v_0$ was an internal vertex of $T_{k-1}$. Because in Case A ($S_{k-1}$) and Case B ($D(a', b')$) every vertex outside $\{k - 1, u_2^{(k-1)}\} \subseteq P_{k-1}$ is a leaf of $T_{k-1}$, and $v_0 \notin P_{k-1}$, $T_{k-1}$ must have been a Type-2 tree $S(p', 0, r')$ (via Subcase C1 or C3) with $v_0 = u_1^{(k-1)}$. In both Subcase C1 and Subcase C3, root $k - 1$ inherited the leaf-arc swap $(k_0, u_1^{(k-1)})$, so $\ell_{k-1}(k - 1) \ge 1$. Since every leaf of $T_{k-1}$ also has $\ell_{k-1} \ge 1$, the only vertex of $P_{k-1}$ that can have $\ell_{k-1} = 0$ is $u_2^{(k-1)}$; thus $z_{k-1} \le 1$. Set $Z' := Z_{k-1} \cup \{v_0\}$ ($z' := |Z'| = z_{k-1} + 1 \le 2$) and $Q := P_{k-1} \setminus Z_{k-1}$ ($|Q| = k - 1 - z' \ge k - 3 \ge 3$). By (3b) and Lemma 4:
    $$\sum_{v \in Q} \hat{\delta}_{k-1}(v) \le S_{k-1} - \sum_{v \in Z'} \psi_{k-1}(v) \le \frac{(k-1)^2 + (k-1) - 10}{2} - z'\frac{k - 2}{2} = \frac{k^2 - k - 10}{2} - z'\frac{k - 2}{2}.$$
    Comparing with $|Q| \cdot \frac{k}{2} = (k - 1 - z')\frac{k}{2} = \frac{k^2 - k}{2} - z'\frac{k}{2}$, the difference is $z' - 5 \le 2 - 5 = -3 < 0$. Hence there exists $u_2 \in Q$ with $\hat{\delta}_{k-1}(u_2) < \frac{k}{2}$, so $\hat{\delta}_{k-1}(u_2) \le \lfloor \frac{k-1}{2} \rfloor = \lceil \frac{k-2}{2} \rceil \le a$. Writing $t' := t_{k-1}(u_2) - \rho_{k-1}(u_2)$ (excluding $\pi_{k-1}(u_2)$ if it has degree $2$), (1) yields
    $$\ell_{k-1}(u_2) + 2t' = (k - 2) - \hat{\delta}_{k-1}(u_2) \ge (k - 2) - a = b.$$
    Since $u_2 \in Q \implies \ell_{k-1}(u_2) \ge 1$, Lemma 2 supplies $(A_2, A_1)$ disjoint from $\pi_{k-1}(u_2)$. Set $P_k := P_{k-1} \cup \{k\}$, $\pi_k(k) := k$, $\mathsf{fresh}_k := \mathrm{False}$.

- **Subcase B3: $P_{k-1} = V_{k-1}$ (note $k \ge 6$, since $|P_4| \le 3 < 4$).**
  Let $Q := P_{k-1} \setminus Z_{k-1}$. By (I6), $z_{k-1} \le 2$, so $|Q| = k - 1 - z_{k-1} \ge k - 3 \ge 3$. By (3a) and Lemma 4:
  $$\sum_{v \in Q} \hat{\delta}_{k-1}(v) \le S_{k-1} - z_{k-1}\frac{k - 2}{2} \le \frac{k^2 - k - 8}{2} - z_{k-1}\frac{k - 2}{2} = (k - 1 - z_{k-1})\frac{k}{2} + (z_{k-1} - 4) < |Q|\frac{k}{2},$$
  since $z_{k-1} - 4 \le -2 < 0$. Thus there exists $u_2 \in Q$ with $\hat{\delta}_{k-1}(u_2) \le \lfloor \frac{k-1}{2} \rfloor = \lceil \frac{k-2}{2} \rceil \le a$, so $\ell_{k-1}(u_2) + 2t' \ge b$ with $\ell_{k-1}(u_2) \ge 1$, and Lemma 2 supplies $(A_2, A_1)$ disjoint from $\pi_{k-1}(u_2)$. Set $P_k := V_k$, $\pi_k(k) := k$, $\mathsf{fresh}_k := \mathrm{False}$.

**Invariant verification after Case B:**
- (I1) holds for all $u \in P_{k-1}$ by Lemma 3, and for $k$ (and $u_2$ if newly added) since $a \ge 1, b \ge 1$ leaves attach to $k, u_2$ in $T_k$.
- (I2), (I3), (I4) hold immediately (in Subcase B2 with $u_2 \in Q$, $v_0$ is a leaf of $T_k$, so $\tilde{\delta}_k(v_0) = 0$).
- (I6): every leaf of $T_k$ has $\ell_k \ge 1$, so only $\{k, u_2\}$ can lie in $Z_k$, giving $z_k \le 2$.
- (I5): For $k \ge 6$, $\Delta S_k \le k$ by Lemma 5, preserving (3a). Whenever $|P_k| = k - 1$: either we came from Subcase B2 with $u_2 \in Q$ (so $|P_{k-1}| = k - 2$ already satisfied (3b), and $\Delta S_k \le k$ preserves (3b)), or we came from Subcase B1 with $V_{k-1} \setminus P_{k-1} = \{1, 2\}$, meaning $T_4, \dots, T_{k-1}$ were all stars $S_4, \dots, S_{k-1}$; in that case $S_{k-1} = 2 + \sum_{j=4}^{k-1}(j-1) = \frac{k^2 - 3k}{2}$ and $S_k \le \frac{k^2 - 3k}{2} + k = \frac{k^2 - k}{2} \le \frac{k^2 + k - 10}{2}$ for all $k \ge 5$, so (3b) holds! For $k = 5$: $D(2, 1)$ has $\Delta S_5 = 4 + \mathbf{1}_{u_2 \notin P_4}$:
  - If $T_4 = S_4$ ($S_4 = 5$, $|P_4| = 2$): $u_2 = 1 \notin P_4$ enters $P_5$, so $|P_5| = 4 = 5 - 1$ and $S_5 = 5 + 5 = 10 = \frac{5^2 + 5 - 10}{2}$ — (3b) holds!
  - If $T_4 = P_4$ ($S_4 = 6$, $|P_4| = 3$): $u_2 = 2 \notin P_4$ enters $P_5$, so $|P_5| = 5$ (not $4$!) and $S_5 = 6 + 5 = 11 = \frac{5^2 + 5 - 8}{2}$ — (3a) holds!

#### Case C: $T_k = S(p, 0, r)$ (Zero-Middle Triple Star, $p \ge r \ge 1$, $p + r = k - 3$, $k \ge 5$)
Root $T_k$ at $s_1$ (placed at $k$). We need a vertex $u_2 \in V_{k-1}$, an incoming leaf-arc $u_1 \xrightarrow{k_0} u_2$ (i.e., $\{u_1, u_2\} \in E(T_{k_0})$ with $d_{T_{k_0}}(u_1) = 1$), and pairwise distinct colors $A_2 \cup A_1$ (not containing $k_0$, and not containing $\pi_{k-1}(u_2)$ if $u_2 \in P_{k-1}$) with $2|A_2| + |A_1| = r$, such that $u_1 \notin \bigcup_{c \in A_2 \cup A_1} N_{T_c}(u_2)$.  
Observe that because $T_2, \dots, T_{k-1}$ are edge-disjoint and $\{u_1, u_2\} \in E(T_{k_0})$, **no** tree $T_c$ ($c \neq k_0$) contains the edge $\{u_1, u_2\}$; hence $u_1 \notin N_{T_c}(u_2)$ is **automatic** for every $c \neq k_0$! Applying Lemma 1 to $\mathcal{S} = \{(k_0, u_1)\} \cup \{(c, u_2) : c \in A_2 \cup A_1\}$:
- colors are pairwise distinct ($k_0 \notin A_2 \cup A_1$);
- neighborhoods $N_{T_{k_0}}(u_1) = \{u_2\}$ and $N_{T_c}(u_2) \subseteq V_{k-1} \setminus \{u_2\}$ are pairwise disjoint by edge-disjointness of $K_{k-1}$;
- the resulting digraph $D$ has $k \to u_1$ (since $u_1 \notin \{u_2\} \cup \bigcup N_{T_c}(u_2)$), $u_1 \to u_2$, $u_2 \to w$ for $r$ distinct $w \in \bigcup N_{T_c}(u_2)$, and $k \to y$ for the remaining $p$ vertices of $V_{k-1}$ — an acyclic copy of $S(p, 0, r)$ rooted at $s_1 = k$!

We select $(u_1, u_2, k_0)$ by three subcases:

- **Subcase C1: $\mathsf{fresh}_{k-1} = \mathrm{True}$ (which by (I3) implies $2 \notin P_{k-1}$).**
  By (I3), $T_2 = \{\{1, 2\}\}$ and $\ell_{k-1}(2) = k - 2$, so vertex $2$ has $k - 3$ leaf-arcs of colors $\{3, \dots, k - 1\}$. Set $u_1 := 1$, $u_2 := 2$, $k_0 := 2$, and pick any $r \le \lfloor (k-3)/2 \rfloor \le k - 3$ leaf-arcs of $2$ from $\{3, \dots, k - 1\}$ ($A_2 = \emptyset$). Set $P_k := P_{k-1} \cup \{2, k\}$, $\pi_k(2) := k, \pi_k(k) := k$, $\mathsf{fresh}_k := \mathrm{False}$.
  *(Check $k = 5$: if $T_4 = S_4$, $S_4 = 5$, $P_5 = \{2, 3, 4, 5\}$ ($|P_5| = 4$), $S_5 = 5 + 5 = 10 = \frac{5^2 + 5 - 10}{2}$, so (3b) holds; if $T_4 = P_4$, $S_4 = 6$, $P_5 = V_5$ ($|P_5| = 5$), $S_5 = 6 + 5 = 11 = \frac{5^2 + 5 - 8}{2}$, so (3a) holds. For $k \ge 6$: if $V_{k-1} \setminus P_{k-1} = \{1, 2\}$, then $T_4, \dots, T_{k-1}$ were all stars, so $S_{k-1} = \frac{k^2 - 3k}{2}$ and $S_k \le \frac{k^2 - 3k}{2} + k = \frac{k^2 - k}{2} \le \frac{k^2 + k - 10}{2}$, giving (3b); if $V_{k-1} \setminus P_{k-1} = \{2\}$, then $P_k = V_k$ and $\Delta S_k \le k$ gives (3a).)*

- **Subcase C2: $\mathsf{fresh}_{k-1} = \mathrm{False}$ and $P_{k-1} = V_{k-1}$ (so $k \ge 6$).**
  Exactly as in Subcase B3, with $Q := P_{k-1} \setminus Z_{k-1}$ ($|Q| = k - 1 - z_{k-1} \ge 3$), (3a) and Lemma 4 yield $u_2 \in Q$ with $\hat{\delta}_{k-1}(u_2) \le \lfloor \frac{k-1}{2} \rfloor \le \lceil \frac{k-1}{2} \rceil \le p + 1$. Set $k_0 := \pi_{k-1}(u_2) \ge 3$. By (I1), $u_2$ has a leaf neighbor $u_1$ in $T_{k_0}$, and $d_{T_{k_0}}(u_2) \ge 2$ (so $k_0$ is not a leaf color of $u_2$). Writing $t' := t_{k-1}(u_2) - \rho_{k-1}(u_2)$ (excluding $k_0$ if $d_{T_{k_0}}(u_2) = 2$), (1) yields
  $$\ell_{k-1}(u_2) + 2t' = (k - 2) - \hat{\delta}_{k-1}(u_2) \ge (k - 2) - (p + 1) = r.$$
  Since $u_2 \in Q \implies \ell_{k-1}(u_2) \ge 1$, Lemma 2 gives $(A_2, A_1)$ disjoint from $k_0$. Set $P_k := V_k$, $\pi_k(k) := k$, $\mathsf{fresh}_k := \mathrm{False}$.

- **Subcase C3: $|P_{k-1}| = k - 2$ and $\mathsf{fresh}_{k-1} = \mathrm{False}$ (so $k \ge 6$, $V_{k-1} \setminus P_{k-1} = \{v_0\}$).**
  Let $Q := P_{k-1} \setminus Z_{k-1}$ ($|Q| = k - 2 - z_{k-1} \ge k - 4 \ge 2$). By (3b), $\psi_{k-1}(v_0) \ge 0$, and Lemma 4:
  $$\sum_{v \in Q} \hat{\delta}_{k-1}(v) \le S_{k-1} - z_{k-1}\frac{k - 2}{2} \le \frac{k^2 - k - 10}{2} - z_{k-1}\frac{k - 2}{2}.$$
  Compare with $|Q| \cdot \frac{k + 1}{2} = (k - 2 - z_{k-1})\frac{k + 1}{2} = \frac{k^2 - k - 2}{2} - z_{k-1}\frac{k + 1}{2}$:
  $$\sum_{v \in Q} \hat{\delta}_{k-1}(v) - |Q|\frac{k + 1}{2} \le -4 + \frac{3}{2} z_{k-1} \le -4 + 3 = -1 < 0 \qquad (\text{since } z_{k-1} \le 2).$$
  Hence there exists $u_2 \in Q$ with $\hat{\delta}_{k-1}(u_2) < \frac{k + 1}{2}$. Since $\hat{\delta}_{k-1}(u_2)$ is an integer,
  $$\hat{\delta}_{k-1}(u_2) \le \left\lfloor \frac{k}{2} \right\rfloor = \begin{cases} \frac{k}{2} = \lceil \frac{k-1}{2} \rceil & (k \text{ even}), \\ \frac{k-1}{2} = \lceil \frac{k-1}{2} \rceil & (k \text{ odd}) \end{cases} \;\le\; p + 1.$$
  Setting $k_0 := \pi_{k-1}(u_2) \ge 3$ and taking any leaf neighbor $u_1$ of $u_2$ in $T_{k_0}$, we have $\ell_{k-1}(u_2) + 2t' = (k - 2) - \hat{\delta}_{k-1}(u_2) \ge r$ with $\ell_{k-1}(u_2) \ge 1$, so Lemma 2 supplies $(A_2, A_1)$ disjoint from $k_0$. Set $P_k := P_{k-1} \cup \{k\}$, $\pi_k(k) := k$, $\mathsf{fresh}_k := \mathrm{False}$.

**Invariant verification after Case C:**
- (I1): holds for all $u \in P_{k-1}$ by Lemma 3 (noting $(k_0, u_1)$ has $d_{T_{k_0}}(u_1) = 1$, so $u_1 \neq u_2$ and $k_0 \neq \pi_{k-1}(u_1)$ since $d_{T_{\pi(v)}}(v) \ge 2$ for every $v \in P_{k-1}$!), and for $k$ (and $2$ in Subcase C1) since $p \ge 1, r \ge 1$ leaves attach to $k, u_2$ in $T_k$.
- (I2), (I3): hold immediately.
- (I4): if $v_0 \in V_k \setminus P_k$, then $v_0 \neq k$ and $v_0 \neq u_2$, so $d_{T_k}(v_0) \in \{1, 2\}$ (leaf or $u_1$), preserving $\tilde{\delta}_k(v_0) = 0$.
- (I6): every leaf of $T_k$ has $\ell_k \ge 1$, AND root $k$ inherited the leaf-arc swap $(k_0, u_1)$, so $\ell_k(k) \ge 1$! Hence $Z_k \subseteq \{u_1, u_2\}$, giving $z_k \le 2$.
- (I5): already checked for Subcase C1; in Subcases C2–C3 ($k \ge 6$), $\Delta S_k \le k$ by Lemma 5, preserving (3a) and (3b).

This completes the induction and proves Theorem 1 for all $n \ge 2$. $\square$

---

## 6. Independent Verification Summary (Self-Check Prior to `@verifier` Audit)

Implementing the exact deterministic algorithm of Section 5 (zero search, zero backtracking) and validating every output packing via `verify/independent_checker.py`'s `verify_edge_coloring_packing` (exact $K_n$ decomposition + explicit verified AHU tree isomorphisms):
- **Exhaustive over ALL $\mathcal{C}_0$ sequences for $n = 2..9$:** `1/1` ($n=2$), `1/1` ($n=3$), `2/2` ($n=4$), `6/6` ($n=5$), `24/24` ($n=6$), `120/120` ($n=7$), `720/720` ($n=8$), **`5,040/5,040` ($n=9$)** — **100% PASS (`5,914/5,914`)**.
- **Random & adversarial large-$n$ stress tests:** `150/150` random $\mathcal{C}_0$ sequences up to $n = 75$ + extreme stacked balanced $S(\lceil(k-3)/2\rceil, 0, \lfloor(k-3)/2\rfloor)$ through $n = 59$ — **100% PASS**.
