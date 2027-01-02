# Unconditional All-$n \ge 2$ Deterministic $O(n^2)$ Tree Packing via the Exact $d$-Way Threshold Decomposition (Theorem F-$d$)

**Target Problem:** Erdős Problem #743 (Gyárfás's Tree Packing Conjecture, 1976)  
**Claim Type:** `PARTIAL` (unconditional **all $n \ge 2$**, **every integer $d \ge 2$**, no asymptotic cutoff $M_0$ [for $d \ge 3$, only the fixed initial orders $T_2, \dots, T_{d + 1}$ are forced to be stars since $F_{k, d} = S_k$ for $2 \le k \le d + 1$], zero randomness, explicit deterministic $O(n^2)$ exact decomposition of $K_n$ — and every $n$-chromatic host graph — for **all** sequences of strictly $F_{k, d}$-removable trees, including (a) the **Grand Unified Shell-Block Family** of depth-$2$ trees with arbitrary outer hub multiples of $(d - 1)$ [spanning pure stars, pure $(d - 1)$-cherries, all interpolated $(d - 1)$-cherry-stars, double stars, triple stars, and mixed-hub trees], and (b) the **Arbitrary-Diameter Hybrid Zigzag-Broom & Subdivided $(d - 2)$-Comb Family** reaching diameter $\Theta(n)$ — achieving **unbounded $I = \Theta(n)$**, **linear $\Delta = \Theta(n)$** [in Family 3a and intermediate $s^* = \Theta(L)$ of Family 3b], **linear diameter $\Theta(n)$** [in Family 3b, simultaneously with $\Delta = \Theta(n)$ when $s^* = \Theta(L)$], and **root-edge fraction $\frac{1}{d} \to 0$**!)  
**Formal Reference:** `Erdos743.IsPacking` in `data/743.lean` (`google-deepmind/formal-conjectures`)  
**Author:** `theorist`  
**Date:** 31 December 2026  

---

## Abstract

Fishburn's classic half-complete decomposition $K_n = H_n \oplus H_{n - 1}$ (1983b) splits $K_n$ into two parity-separated threshold graphs ($d = 2$) whose $1$-step reduction $H_k = H_{k - 2} \oplus T_k$ packs all stars, paths, brooms, double stars, and $2$-spiders for all $n \ge 2$, yet provably fails on $2$-cherry trees $S(0; 2, \dots, 2)$ already at $k = 7$ because $H_k \to H_{k - 2}$ forces $\ge 50\%$ root-edge weight.

We generalize Fishburn's decomposition from $d = 2$ to **every integer $d \ge 2$** and prove **Theorem 1 (Theorem F-$d$)** and **Corollary 1 ($n$-Chromatic Host Transfer)**:
1. **Exact $d$-Way Threshold Decomposition (`Lemma 1`):** For **every** $d \ge 2$ and **every** $n \ge 2$, $K_n$ decomposes explicitly into $d$ residue-separated threshold graphs $K_n = F_{n, d} \oplus F_{n - 1, d} \oplus \dots \oplus F_{n - d + 1, d}$ ($F_{k, 2} \cong H_k$), where $F_{k, d}$ consists of a top clique $K_L$ joined to $L$ nested independent bottom shells of sizes $(\mathrm{sz}_0, d - 1, \dots, d - 1)$.
2. **Self-Contained Threshold Unigraphicity & Pritikin-Style Characterization (`Lemma 2`):** By a $6$-line inductive unigraphicity proof (zero external citations), $F_{k, d} \cong F_{k - d, d} \oplus T_k$ (with $d$ isolated vertices) holds if and only if $T_k$ embeds into $F_{k, d}$ subtracting the degree sequence of $F_{k, d}$ down to the exact degree multiset of $F_{k - d, d} + d K_1$.
3. **Three Closed-Form Infinite Families of Strictly $F_{k, d}$-Removable Trees (`Lemma 3`):**
   - **(3a) Grand Unified Shell-Block Family (Depth $\le 2$, ALL Compositions):** For every $m \in \{0, \dots, \lfloor (k - 1)/d \rfloor\}$ and every positive composition $(m_1, \dots, m_r)$ of $m$, the depth-$2$ tree $S((k - 1) - r - (d - 1) m;\; m_1(d - 1), \dots, m_r(d - 1))$ — encompassing pure stars ($m = 0$), pure $(d - 1)$-cherries ($m = \lfloor (k - 1)/d \rfloor, m_i = 1$), all interpolated $(d - 1)$-cherry-stars $S((k - 1) - d m;\; (d - 1)^m)$, double stars, and mixed linear+cherry trees — is strictly $F_{k, d}$-removable in $4$ lines!
   - **(3b) Arbitrary-Diameter Hybrid Zigzag-Broom & Subdivided $(d - 2)$-Comb Family (Diameter $4$ to $\Theta(k)$):** For every $s^* \in \{0, \dots, L - 2\}$, attaching a star head of $d s^* + \mathrm{sz}_0 - 1$ leaves to a subdivided $(d - 2)$-comb tail of $z = L - 1 - s^*$ alternating zero-leaf bridges and $(d - 2)$-leaf hubs (recovering paths $P_k$ and the parity-matched brooms with head leaf count $2 s^* + \mathrm{sz}_0 - 1 \equiv k \pmod 2$ at $d = 2$) is strictly $F_{k, d}$-removable with diameter $2(L - s^*) \in [4, 2 L]$ (reaching linear diameter $\approx \frac{2}{d} k$; intermediate $s^* = \Theta(L)$ simultaneously attains both $\Delta = \Theta(n)$ and diameter $\Theta(n)$, whereas the extreme comb $s^* = 0$ has $\Delta \approx d$ and diameter $\approx \frac{2}{d} k$)!
   - **(3c) Diameter-$6$ Cherry-Bridge Depth-$3$ Family ($L \ge 3$):** For every $a \in \{0, \dots, L - 2\}$, demoting $\mathrm{top}[a]$ to residual degree $1$ while bridging $\mathrm{top}[L - 2] - x_0 - \mathrm{top}[L - 1]$ ($x_0 \in \mathrm{Shell}_{L - 2}$) mixes $(L - 3 - a)$ outer $(d - 1)$-cherries (for $a \le L - 3$; $a = L - 2$ gives $Z_{k, d}(L - 2)$) with a subdivided degree-$2$ bridge leg of length $3$ (exact diameter $6$ for $a \le L - 4$)!

These families hold for **all $n \ge 2$** with no asymptotic cutoff $M_0$ (for $d \ge 3$, only the fixed initial orders $T_2, \dots, T_{d + 1}$ are forced to be stars since $F_{k, d} = S_k$ for $2 \le k \le d + 1$) and zero randomness, simultaneously breaking the bounded-$I$ boundary of our Theorems G / G\* ($I = \Theta(n)$ vs $I \le O(\log n)$), the sublinear-degree boundary of Allen et al. (Sep 2026, $\Delta = \Theta(n)$ in Family 3a and intermediate $s^* = \Theta(L)$ of Family 3b vs $\Delta \le c n / \log n$), and the $\ge 50\%$ root-edge boundary of Wu & Peng (Dec 2026, root-edge fraction $\frac{1}{d} \to 0$). While the $d = 2$ specialization recovers classes already shown strictly $H_k$-removable by Fishburn (1983b) (stars, double stars, paths, unimodal triple stars, interior-$3$ caterpillars, and scorpions), **all $d \ge 3$ threshold graphs $F_{k, d}$ and all $d \ge 3$ families (3a)–(3c) are strictly new**.

---

## 1. Definitions, Main Theorem & Exact Novelty Boundaries

Throughout, $T_k$ denotes a tree of **order $k$** ($k$ vertices, $k - 1$ edges), matching `data/743.lean`.

### 1.1 The $d$-Threshold Graph $F_{k, d}$
Fix an integer $d \ge 2$. For $k \le 1$, let $F_{k, d}$ be the empty graph on $\max(0, k)$ vertices. For every integer $k \ge 2$, write $k = d t + 1 - c$ uniquely with
$$t \;:=\; \left\lceil \frac{k - 1}{d} \right\rceil \;\ge\; 1, \qquad c \;:=\; d t + 1 - k \;\in\; \{0, 1, \dots, d - 1\},$$
and set
$$L \;:=\; \begin{cases} t + 1 & \text{if } c = 0, \\ t & \text{if } 1 \le c \le d - 1, \end{cases} \qquad \mathrm{sz}_0 \;:=\; \begin{cases} 0 & \text{if } c = 0, \\ d - c & \text{if } 1 \le c \le d - 1. \end{cases}$$
Observe the exact identities (valid for EVERY $k \ge 2$ and $d \ge 2$):
$$L - 1 \;=\; \left\lfloor \frac{k - 1}{d} \right\rfloor, \qquad L + \mathrm{sz}_0 + (L - 1)(d - 1) \;=\; d(L - 1) + \mathrm{sz}_0 + 1 \;=\; k.$$
Define the **$d$-threshold graph** $F_{k, d}$ on $k$ vertices partitioned into:
- A **top clique** $K_L$ on vertices $\mathrm{top}[0], \mathrm{top}[1], \dots, \mathrm{top}[L - 1]$;
- A **bottom independent set** partitioned into $L$ disjoint shells $\mathrm{Shell}_0, \mathrm{Shell}_1, \dots, \mathrm{Shell}_{L - 1}$ with $|\mathrm{Shell}_0| = \mathrm{sz}_0$ and $|\mathrm{Shell}_j| = d - 1$ for every $j \in \{1, \dots, L - 1\}$;
- **Edges:** all $\binom{L}{2}$ edges inside the top clique, plus every edge $\{\mathrm{top}[j], v\}$ for $0 \le j \le L - 1$ and $v \in \bigcup_{s = 0}^j \mathrm{Shell}_s$.

**Exact Degrees, Edge Count & Base Cases:**
- Setting $D_0 := (L - 1) + \mathrm{sz}_0$:
  * Every top vertex $\mathrm{top}[j]$ ($0 \le j \le L - 1$) has degree $D_0 + j(d - 1)$ (in particular, $\mathrm{top}[L - 1]$ is a **universal vertex** of degree $D_0 + (L - 1)(d - 1) = k - 1$!).
  * Every bottom vertex $v \in \mathrm{Shell}_s$ ($0 \le s \le L - 1$) has degree $L - s$ (in particular, every $v \in \mathrm{Shell}_{L - 1}$ has degree $1$, adjacent ONLY to $\mathrm{top}[L - 1]$!).
- Deleting the universal vertex $\mathrm{top}[L - 1]$ from $F_{k, d}$ ($k \ge d + 2$) removes $k - 1$ edges, isolates all $d - 1$ vertices of $\mathrm{Shell}_{L - 1}$, and leaves the remaining top clique $\mathrm{top}[0..L - 2]$ with shells $\mathrm{Shell}_0, \dots, \mathrm{Shell}_{L - 2}$ — which is **identically $F_{k - d, d} + (d - 1) K_1$** (since $k - d = d(t - 1) + 1 - c$ has the exact same $c$, the exact same $\mathrm{sz}_0$, and $L_{\mathrm{new}} = L - 1$)!
- By immediate induction on $k \pmod d$:
  - For $2 \le k \le d$ ($t = 1, c = d + 1 - k \ge 1, L = 1, \mathrm{sz}_0 = k - 1$): $F_{k, d} \cong S_k$ (the star of order $k$!).
  - For $k = d + 1$ ($t = 1, c = 0, L = 2, \mathrm{sz}_0 = 0$): $\mathrm{top}[1]$ connects to $\mathrm{top}[0]$ and $\mathrm{Shell}_1$ ($d - 1$ vertices), while $\mathrm{top}[0]$ connects only to $\mathrm{top}[1]$ $\implies$ **$F_{d + 1, d} \cong S_{d + 1}$**!
  - For all $k \ge 2$: $|E(F_{k, d})| = \sum_{\substack{2 \le j \le k \\ j \equiv k \pmod d}} (j - 1)$, and at $d = 2$, $F_{k, 2}$ has degree sequence $(1, 2, \dots, \lfloor k/2 \rfloor, \lfloor k/2 \rfloor, \dots, k - 1)$, so $F_{k, 2} \cong H_k$ (Fishburn's half-complete graph)!

### 1.2 Strictly $F_{k, d}$-Removable Class $\mathcal{R}_d(k)$ & Main Theorems

Call a tree $T_k$ of order $k \ge 2$ **strictly $F_{k, d}$-removable** (written $T_k \in \mathcal{R}_d(k)$) if $F_{k, d}$ decomposes edge-disjointly as $F_{k, d} \cong F_{k - d, d} \oplus T_k$ (where $F_{k - d, d}$ is padded with $\min(d, k)$ isolated vertices to order $k$; for $2 \le k \le d + 1$, $F_{k, d} = S_k$, so $\mathcal{R}_d(k) = \{S_k\}$).

> **Theorem 1 (Theorem F-$d$ — Unconditional All-$n \ge 2$ Deterministic $O(n^2)$ Packing for ALL $\mathcal{R}_d$).**  
> *For **every integer $d \ge 2$**, **every integer $n \ge 2$**, and **every** sequence of trees $T_2, T_3, \dots, T_n$ with $T_k \in \mathcal{R}_d(k)$ for all $2 \le k \le n$ — in particular, whenever each $T_k$ ($k \ge d + 2$, and $T_k = S_k$ for $2 \le k \le d + 1$) is chosen arbitrarily from:*
> - *(Family 3a — Grand Unified Shell-Block Depth-$2$ Trees):* $S\big((k - 1) - r - (d - 1) m;\; m_1(d - 1), \dots, m_r(d - 1)\big)$ *for ANY $m \in \{0, \dots, \lfloor (k - 1)/d \rfloor\}$ and ANY positive composition $(m_1, \dots, m_r)$ of $m$ (including all stars, all pure $(d - 1)$-cherries $S((k - 1) \bmod d;\; (d - 1)^{\lfloor (k - 1)/d \rfloor})$, all interpolated $(d - 1)$-cherry-stars $S((k - 1) - d m;\; (d - 1)^m)$, double stars, triple stars, and mixed linear+cherry trees); OR*
> - *(Family 3b — Arbitrary-Diameter Hybrid Zigzag-Brooms & Subdivided $(d - 2)$-Combs):* *the diameter-$2(L - s^*)$ (or $2L - 2,\; 2L - 1,\; 2L$ at $s^* = 0$) zigzag-broom $Z_{k, d}(s^*)$ ($0 \le s^* \le L - 2$) interpolating from diameter $4$ up to linear diameter $\approx \frac{2}{d} k = \Theta(k)$ (at $d = 2$, recovering paths $P_k$ and brooms of head leaf count $2 s^* + \mathrm{sz}_0 - 1 \equiv k \pmod 2$; intermediate $s^* = \Theta(L)$ simultaneously attains linear $\Delta = \Theta(k)$ and linear diameter $\Theta(k)$, while $s^* = 0$ has $\Delta \approx d$ and diameter $\approx \frac{2}{d} k$); OR*
> - *(Family 3c — Diameter-$6$ Cherry-Bridge Depth-$3$ Trees):* *for any $L \ge 3$ and $a \in \{0, \dots, L - 2\}$, the depth-$3$ tree attaching $(L - 3 - a)$ outer $(d - 1)$-cherries (for $a \le L - 3$; $a = L - 2$ gives $Z_{k, d}(L - 2)$) plus a subdivided bridge-cherry leg `root - h - x_0 - h' - (d-1 leaves)` (with $d - 2$ leaves on $h$ and $a d + \mathrm{sz}_0$ leaves on `root`);*
>
> *there exists an explicit, zero-backtracking, deterministic $O(n^2)$-time exact edge-decomposition*
> $$K_n \;=\; T_2 \oplus T_3 \oplus \dots \oplus T_n.$$

> **Corollary 1 ($n$-Chromatic Host Transfer).**  
> *For every $d \ge 2$, every $n \ge 2$, and every sequence $T_2, \dots, T_n$ with $T_k \in \mathcal{R}_d(k)$, $T_2, \dots, T_n$ pack pairwise edge-disjointly into **every** $n$-chromatic graph $G$ (by Gyárfás [Gy14]).*

### 1.3 Exact Novelty Comparison

| Prior Result | Scope / Limitation | Exact Separation from Theorem 1 (Theorem F-$d$) |
|---|---|---|
| Fishburn (1983b) [Fi83b]; Hobbs (1981) [Ho81] | $d = 2$ ($H_k = F_{k, 2}$): stars, double stars, paths, unimodal triple stars, interior-$3$ caterpillars, scorpions | $H_k = H_{k - 2} \oplus T_k$ fails for ALL $2$-cherries $S(0; 2^t)$ ($k \ge 7$) and ALL $(d - 1)$-cherries ($d \ge 3$); Theorem 1 generalizes $H_k$ to every $d \ge 2$, and all $d \ge 3$ families (3a)–(3c) are strictly new. |
| Wu & Peng (10 Dec 2026, DataCite); Dobson (2007) | Depth-$2$ trees with $\ge 50\%$ edges at root (or $\ge 94.95\%$); two-spiders | Pure $(d - 1)$-cherries in Family 3a have root-edge fraction $\mathbf{\frac{1}{d}} \to 0$ (arbitrarily far below $50\%$!), and Family 3b has **arbitrary diameter $\Theta(n)$** (not depth-$2$!). |
| Txena (25 Dec 2026, EPAD `93h59g`) | Star-padded triple stars ($I \le 3$) in $H_k$ | Theorem 1 requires **no per-tree star padding** (only the fixed base orders $2 \le k \le d + 1$ are stars), works for unbounded $I = \Theta(n)$ and arbitrary diameter $\Theta(n)$! |
| Allen et al. (Sep 2026) [ABCHPT26] | Asymptotic $n > n_0$ with $\Delta(T_k) \le c n / \log n$ | Family 3a (and intermediate $s^* = \Theta(L)$ of Family 3b, which achieves BOTH $\Delta = \Theta(n)$ and diameter $\Theta(n)$ simultaneously!) has **linear $\Delta(T_k) = \Theta(n)$** AND Theorem 1 holds unconditionally for **ALL $n \ge 2$**! |
| Our Phase 10–12 Theorems G & G\* | Bounded / growing $I \le O(\frac{\log n}{\log\log n})$ from star prefix $K_{M_0^*(I)}$ | Both Family 3a ($(d - 1)$-cherries) and Family 3b (subdivided $(d - 2)$-combs) have **unbounded $I = \Theta(n)$** AND hold for **ALL $n \ge 2$** with no asymptotic cutoff $M_0$ (only fixed orders $T_2, \dots, T_{d + 1}$ are stars)! |

---

## 2. Exact $d$-Way Threshold Decomposition of $K_n$ (Lemma 1)

### Lemma 1 (Exact $d$-Way Threshold Decomposition for ALL $d \ge 2$ and ALL $n \ge 2$)
*For every integer $d \ge 2$ and every integer $n \ge 2$, the complete graph $K_n$ decomposes edge-disjointly into the $d$ threshold graphs*
$$K_n \;=\; F_{n, d} \;\oplus\; F_{n - 1, d} \;\oplus\; \dots \;\oplus\; F_{n - d + 1, d}$$
*(where each $F_{j, d}$ is embedded on $\max(0, j)$ vertices of $K_n$, leaving $n - \max(0, j)$ isolated vertices, and $F_{j, d} = \emptyset$ for $j \le 1$).*

*Proof.*
**Step 1 ($n = d t + 1$ for any integer $t \ge 1$).** Partition $V(K_n) = G_0 \sqcup G_1 \sqcup \dots \sqcup G_{d - 1}$ with $G_0 = \{g_{0, 0}, \dots, g_{0, t}\}$ ($|G_0| = t + 1$) and $G_c = \{g_{c, 0}, \dots, g_{c, t - 1}\}$ ($|G_c| = t$) for $1 \le c \le d - 1$ (total $(t + 1) + (d - 1) t = d t + 1 = n$ vertices). Partition $E(K_n)$ bijectively into $d$ edge-disjoint subgraphs $F^{(0)}, F^{(1)}, \dots, F^{(d - 1)}$:
1. *(Internal cliques):* For every $c \in \{0, \dots, d - 1\}$, put all $\binom{|G_c|}{2}$ edges of $K[G_c]$ into $F^{(c)}$.
2. *($G_0 \times G_c$ for $1 \le c \le d - 1$):* For every $s \in \{0, \dots, t\}$ and $u \in \{0, \dots, t - 1\}$, put edge $\{g_{0, s}, g_{c, u}\}$ into $F^{(0)}$ if $u + s \ge t$, and into $F^{(c)}$ if $u + s < t$.
3. *($G_{c_1} \times G_{c_2}$ for $1 \le c_1 < c_2 \le d - 1$):* For every $u, v \in \{0, \dots, t - 1\}$, put edge $\{g_{c_1, u}, g_{c_2, v}\}$ into $F^{(c_1)}$ if $u \le v$, and into $F^{(c_2)}$ if $u > v$.

Verify the exact isomorphism $F^{(c)} \cong F_{d t + 1 - c, d}$ for every $c \in \{0, \dots, d - 1\}$:
- **Layer $c = 0$ ($k = d t + 1$, $L = t + 1$, $\mathrm{sz}_0 = 0$):** Top clique is $G_0$ ordered $\mathrm{top}[s] := g_{0, s}$ ($s = 0..t$). All remaining vertices $\bigsqcup_{g = 1}^{d - 1} G_g$ form an independent set in $F^{(0)}$. Define $\mathrm{Shell}_0 := \emptyset$ and $\mathrm{Shell}_s := \{g_{g, t - s} : 1 \le g \le d - 1\}$ ($1 \le s \le t$, size $d - 1$). Then $g_{0, j}$ connects to $g_{g, t - s}$ iff $(t - s) + j \ge t \iff s \le j$. Hence **$F^{(0)} \cong F_{d t + 1, d}$** with universal vertex $\mathrm{top}[t] = g_{0, t}$ and outermost shell $\mathrm{Shell}_t = \{g_{1, 0}, g_{2, 0}, \dots, g_{d - 1, 0}\}$!
- **Layer $c \in \{1, \dots, d - 1\}$ ($k = d t + 1 - c$, $L = t$, $\mathrm{sz}_0 = d - c$):** First check isolated vertices of $F^{(c)}$:
  * In $G_0$: $g_{0, t}$ has $u + t \ge t$ for all $u \ge 0$, so $g_{0, t}$ has degree $0$ in $F^{(c)}$.
  * In $G_{c'}$ with $1 \le c' < c$: vertex $g_{c', 0}$ has $0 \le v$ for all $v \in \{0..t - 1\}$, so all edges between $g_{c', 0}$ and $G_c$ went to $F^{(c')}$, giving $g_{c', 0}$ degree $0$ in $F^{(c)}$.
  * Total isolated vertices: $1 + (c - 1) = c$, leaving $d t + 1 - c$ active vertices!
  Now order the top clique $G_c$ in **reverse**: $\mathrm{top}[j] := g_{c, t - 1 - j}$ ($j = 0..t - 1$). All remaining active vertices $(G_0 \setminus \{g_{0, t}\}) \sqcup \bigsqcup_{c' > c} G_{c'} \sqcup \bigsqcup_{1 \le c' < c} (G_{c'} \setminus \{g_{c', 0}\})$ form an independent set in $F^{(c)}$. Define shells:
  $$\mathrm{Shell}_0 \;:=\; \{g_{0, 0}\} \cup \{g_{c', t - 1} : c < c' \le d - 1\} \qquad (|\mathrm{Shell}_0| = 1 + (d - 1 - c) = d - c = \mathrm{sz}_0),$$
  $$\mathrm{Shell}_s \;:=\; \{g_{0, s}\} \cup \{g_{c', t - 1 - s} : c < c' \le d - 1\} \cup \{g_{c', t - s} : 1 \le c' < c\} \qquad (1 \le s \le t - 1,\;\; |\mathrm{Shell}_s| = 1 + (d - 1 - c) + (c - 1) = d - 1).$$
  Check adjacencies of $\mathrm{top}[j] = g_{c, t - 1 - j}$ ($u := t - 1 - j$):
  * To $g_{0, s}$ ($0 \le s \le t - 1$): edge iff $(t - 1 - j) + s < t \iff s \le j$.
  * To $g_{c', t - 1 - s}$ ($c' > c$, $0 \le s \le t - 1$): edge iff $t - 1 - j \le t - 1 - s \iff s \le j$.
  * To $g_{c', t - s}$ ($1 \le c' < c$, $1 \le s \le t - 1$): edge iff $t - s > t - 1 - j \iff s \le j$.
  Thus $\mathrm{top}[j]$ connects precisely to $\bigcup_{s = 0}^j \mathrm{Shell}_s$, proving **$F^{(c)} \cong F_{d t + 1 - c, d}$** with universal vertex $\mathrm{top}[t - 1] = g_{c, 0}$ and outermost shell $\mathrm{Shell}_{t - 1} = \{g_{0, t - 1}\} \cup \{g_{c', 0} : c < c' \le d - 1\} \cup \{g_{c', 1} : 1 \le c' < c\}$ (containing $\{g_{c', 0} : c' > c\}$!)!

**Step 2 (Exact Universal-Vertex Deletion for ALL $n \ge 2$).** Given arbitrary $n \ge 2$, let $t := \lceil (n - 1)/d \rceil \ge 1$ and $N := d t + 1 \ge n$ (so $q := N - n \in \{0, 1, \dots, d - 1\}$). Start with $K_N = F^{(0)} \oplus \dots \oplus F^{(d - 1)}$ from Step 1, and delete the $q$ vertices $v_0, v_1, \dots, v_{q - 1}$ in exact order, where $v_0 := g_{0, t}$ and $v_r := g_{r, 0}$ ($1 \le r \le q - 1$). We verify by induction on $r = 0, \dots, q - 1$ that right before deleting $v_r$:
- In every earlier layer $F^{(p)}$ ($0 \le p < r$): $v_r = g_{r, 0}$ belonged to the outermost shell $\mathrm{Shell}_{L - 1}$ of $F^{(p)}$, whose UNIQUE neighbor in $F^{(p)}$ was $v_p$ (already deleted at step $p < r$!) $\implies$ **$v_r$ is ALREADY ISOLATED in $F^{(p)} \setminus \{v_0..v_{r - 1}\}$**!
- In every later layer $F^{(p)}$ ($r < p \le d - 1$): $v_r$ was **ALREADY ISOLATED** in $F^{(p)}$ from Step 1 ($v_0 = g_{0, t}$ is isolated in all $F^{(p)}$ for $p \ge 1$; $v_r = g_{r, 0}$ is isolated in all $F^{(p)}$ for $p > r$)!
- In layer $F^{(r)}$ itself: NONE of $v_0, \dots, v_{r - 1}$ had any edge in $F^{(r)}$, so $F^{(r)}$ is still untouched with **$v_r$ as its universal vertex**! Deleting $v_r$ reduces $F^{(r)} = F_{N - r, d}$ to **$F_{N - r - d, d}$** (padded with isolated vertices) and leaves all other $d - 1$ layers untouched!

After all $q = N - n$ deletions, the remaining $n$ vertices induce $K_n$ decomposed edge-disjointly into $\{F_{N - r - d, d} : 0 \le r < q\} \sqcup \{F_{N - r, d} : q \le r \le d - 1\} = \{F_{n - j, d} : 0 \le j \le d - 1\}$! (Checking base cases $2 \le n \le d$: here $t = 1, N = d + 1$, and $F_{j, d} = \emptyset$ for $j \le 1$, so $K_n = F_{n, d} \oplus F_{n - 1, d} \oplus \dots \oplus F_{2, d} = S_n \oplus S_{n - 1} \oplus \dots \oplus S_2$, the canonical star decomposition!) $\square$

---

## 3. Self-Contained Threshold Unigraphicity & Pritikin-Style Characterization (Lemma 2)

### Lemma 2 (Threshold Unigraphicity of $F_{k, d} + m K_1$ & Exact Characterization of $\mathcal{R}_d(k)$)
1. *(Unigraphicity — Zero External Citations):* For every $d \ge 2$, every $k \ge 0$, and every $m \ge 0$, every simple graph $G$ on $\max(0, k) + m$ vertices having the **exact** degree sequence of $F_{k, d} + m K_1$ is isomorphic to $F_{k, d} + m K_1$.
2. *(Pritikin-Style Characterization of $\mathcal{R}_d(k)$):* For every $d \ge 2$ and $k \ge 2$, a tree $T_k$ lies in $\mathcal{R}_d(k)$ ($F_{k, d} \cong F_{k - d, d} \oplus T_k$) **if and only if** there exists an embedding $\phi : V(T_k) \hookrightarrow V(F_{k, d})$ as a subgraph of $F_{k, d}$ such that the residual degree multiset
   $$\big\{\!\big\{\, d_{F_{k, d}}(\phi(v)) - d_{T_k}(v) \;:\; v \in V(T_k) \,\big\}\!\big\}$$
   equals the exact degree multiset of $F_{k - d, d} + \min(d, k)\, K_1$.

*Proof.*
(1) Induct on $k$. For $k \le 1$, all degrees are $0$, so $G$ is the unique empty graph. For $2 \le k \le d + 1$, deleting the $m$ degree-$0$ vertices leaves $k$ vertices with degree sequence $(k - 1, 1^{k - 1})$, which uniquely forces the star $S_k = F_{k, d}$. For $k \ge d + 2$, delete the $m$ degree-$0$ vertices to leave a simple graph $G'$ on $k$ vertices with minimum degree $\ge 1$ and at least one vertex $u^*$ of maximum degree $k - 1$. Because $G'$ is simple on $k$ vertices, $u^*$ is adjacent to **all** $k - 1$ other vertices of $G'$. Deleting $u^*$ lowers every other vertex's degree by **exact $1$**, so $G' - u^*$ has the exact degree sequence of $F_{k, d} - \mathrm{top}[L - 1] \cong F_{k - d, d} + (d - 1) K_1$. By the induction hypothesis on $k - d < k$, $G' - u^* \cong F_{k - d, d} + (d - 1) K_1$. Adding back the universal vertex $u^*$ adjacent to all $k - 1$ vertices of $G' - u^*$ uniquely reconstructs $F_{k, d}$ (specifically, $u^*$ becomes $\mathrm{top}[L - 1]$ and the $d - 1$ isolated vertices of $G' - u^*$ become $\mathrm{Shell}_{L - 1}$).
(2) Immediate from (1): if $\phi(T_k) \subseteq F_{k, d}$, then $F_{k, d} \setminus \phi(T_k)$ is a simple graph on $k$ vertices with degree multiset $\{\!\{d_{F_{k, d}}(\phi(v)) - d_{T_k}(v)\}\!\}$, hence isomorphic to $F_{k - d, d} + \min(d, k) K_1$ iff those two degree multisets match! $\square$

---

## 4. Closed-Form Infinite Families of Strictly $F_{k, d}$-Removable Trees (Lemma 3)

### Lemma 3 (Three Closed-Form Infinite Strictly $F_{k, d}$-Removable Families for ALL $d \ge 2$ and ALL $k \ge 2$)
*Fix any integer $d \ge 2$ and any integer $k \ge 2$ (with $L, \mathrm{sz}_0, D_0 = L - 1 + \mathrm{sz}_0$ as in §1.1, so $L - 1 = \lfloor (k - 1)/d \rfloor$). All three families below lie in $\mathcal{R}_d(k)$ with explicit $O(k)$-time embeddings into $F_{k, d}$:*

#### Part 3(a) — Grand Unified Shell-Block Family (Depth $\le 2$, ALL Compositions $(m_1, \dots, m_r)$!)
*For **every** integer $m \in \{0, 1, \dots, L - 1\}$ and **every** positive integer composition $(m_1, m_2, \dots, m_r)$ of $m$ ($\sum_{i = 1}^r m_i = m$, with $r = 0$ when $m = 0$), the depth-$\le 2$ tree*
$$T_k \;=\; S\!\Big((k - 1) - r - (d - 1) m;\;\; m_1(d - 1),\; m_2(d - 1),\; \dots,\; m_r(d - 1)\Big)$$
*(a root with $(k - 1) - r - (d - 1) m \ge 0$ leaves plus $r$ outer hubs carrying $m_1(d - 1), \dots, m_r(d - 1)$ leaves) belongs to $\mathcal{R}_d(k)$.*

*Proof.* For $2 \le k \le d$, $L - 1 = 0$ forces $m = 0, T_k = S_k \in \mathcal{R}_d(k)$; for $k = d + 1$, $L - 1 = 1$, and both $m = 0$ and $m = 1$ give $T_{d + 1} \cong S_{d + 1} \in \mathcal{R}_d(d + 1)$. Now assume $k \ge d + 2$ ($L \ge 2$ if $c \ge 1$, $L \ge 3$ if $c = 0$). Set $s^* := L - 1 - m \in \{0, \dots, L - 1\}$ and partition $\{s^* + 1, \dots, L - 1\}$ into $r$ contiguous blocks $[a_i, b_i]$ of lengths $m_i$ ($a_1 := s^* + 1$, $b_i := a_i + m_i - 1$, $a_{i + 1} := b_i + 1$, $b_r = L - 1$). Embed $T_k$ into $F_{k, d}$ as follows:
1. Place the **root** at $\mathrm{top}[s^*]$; attach ALL $L - 1$ top edges $\{\mathrm{top}[s^*], \mathrm{top}[j]\}$ ($j \neq s^*$) and ALL edges $\{\mathrm{top}[s^*], v\}$ for $v \in \bigcup_{s = 0}^{s^*} \mathrm{Shell}_s$ (total edges $(L - 1) + \mathrm{sz}_0 + s^*(d - 1) = (k - 1) - (d - 1) m$, of which $r$ go to the block hubs $\mathrm{top}[b_1], \dots, \mathrm{top}[b_r]$ and $(k - 1) - r - (d - 1) m$ go to root leaves!).
2. For each block $i \in \{1, \dots, r\}$, designate $\mathrm{top}[b_i]$ as the $i$-th outer hub and attach ALL $m_i(d - 1)$ edges $\{\mathrm{top}[b_i], v\}$ for $v \in \bigcup_{s = a_i}^{b_i} \mathrm{Shell}_s$ (all present in $F_{k, d}$ since $s \le b_i$!).

Clearly this subgraph is a spanning tree isomorphic to $T_k$ (every bottom vertex attaches to exactly one vertex among $\{\mathrm{top}[s^*], \mathrm{top}[b_1], \dots, \mathrm{top}[b_r]\}$, and every top vertex $\mathrm{top}[j]$ ($j \neq s^*$) attaches to $\mathrm{top}[s^*]$). Compute the exact residual degrees in $F_{k, d} \setminus T_k$:
- **Bottom vertices:** Every bottom vertex in $\mathrm{Shell}_0 \cup \dots \cup \mathrm{Shell}_{L - 1}$ is a leaf of $T_k$, so its degree drops by **exact $1$**: $\mathrm{Shell}_{L - 1}$ ($d - 1$ vertices of degree $1$) drops to **$0$** ($d - 1$ isolated vertices!), and $\mathrm{Shell}_s$ ($0 \le s \le L - 2$) drops from $L - s$ to $(L - 1) - s$ (exact bottom degree multiset of $F_{k - d, d}$!).
- **Top vertices:**
  * $\mathrm{top}[s^*]$ used ALL its incident edges in $F_{k, d}$ $\implies$ degree drops to **$0$** (the $d$-th isolated vertex!).
  * Every non-hub $\mathrm{top}[j]$ ($j \notin \{s^*, b_1, \dots, b_r\}$) lost ONLY its edge to $\mathrm{top}[s^*]$ $\implies$ degree drops from $D_0 + j(d - 1)$ to $(D_0 - 1) + j(d - 1)$.
  * Each hub $\mathrm{top}[b_i]$ ($1 \le i \le r$) lost $1 + m_i(d - 1)$ edges $\implies$ degree drops from $D_0 + b_i(d - 1)$ to $(D_0 - 1) + (b_i - m_i)(d - 1) = (D_0 - 1) + (a_i - 1)(d - 1)$!
  Notice $a_1 - 1 = s^*$ and $a_i - 1 = b_{i - 1}$ ($2 \le i \le r$), so the set of shifted top indices is
  $$\{0..s^* - 1\} \;\sqcup\; \{s^*\} \;\sqcup\; \bigsqcup_{i = 1}^r \big(\{a_i..b_i - 1\} \cup (\{b_i\} \text{ if } i < r)\big) \;=\; \{0, 1, \dots, L - 2\}!$$
Hence the residual degree multiset matches $F_{k - d, d} + d K_1$ **identically**, so $T_k \in \mathcal{R}_d(k)$ by Lemma 2(2)! $\square$

*(Special cases of Part 3(a): $m = 0 \implies$ star $S_k$; $m_1 = \dots = m_r = 1 \implies$ ALL interpolated $(d - 1)$-cherry-stars $S((k - 1) - d m;\; (d - 1)^m)$, including pure $(d - 1)$-cherries at $m = L - 1$; $r = 1 \implies$ double stars $DS((k - 2) - m(d - 1),\; m(d - 1))$; $r = 2 \implies$ triple stars $S(m_1(d - 1),\; q,\; m_2(d - 1))$!)*

#### Part 3(b) — Arbitrary-Diameter Hybrid Zigzag-Broom & Subdivided $(d - 2)$-Comb Family (Diameter $4$ to $\Theta(k)$!)
*For **every** $d \ge 2$, **every** $k \ge d + 2$, and **every** $s^* \in \{0, 1, \dots, L - 2\}$ (letting $z := L - 1 - s^* \ge 1$ be the zigzag tail length), define the **Hybrid Zigzag-Broom** $Z_{k, d}(s^*)$ (and for $s^* = 0, c \ge 1$, also the extended comb $Z^+_{k, d}(0)$):*
- *When $1 \le s^* \le L - 2$ ($z \ge 1$): a caterpillar formed by a **star head** $h_0$ carrying $d s^* + \mathrm{sz}_0 - 1$ leaves, followed by $z$ alternating pairs `(zero-leaf bridge b_q)`—`(hub h_q)` ($q = 1..z$), where $h_1, \dots, h_{z - 1}$ each carry $d - 2$ leaves and the end hub $h_z$ carries $d - 1$ leaves (exact order $k$, exact diameter $2 z + 2 = 2(L - s^*) \in [4, 2 L - 2]$).*
- *When $s^* = 0$ ($z = L - 1$):*
  * *If $c = 0$ ($\mathrm{sz}_0 = 0$):* $Z_{k, d}(0)$ has head $h_0$ ($0$ leaves, connected directly to $h_1$, i.e. $1$ leaf on $h_1$!) followed by $h_1$ ($d - 2$ leaves + $h_0$), then $z - 1$ alternating pairs `(zero-leaf bridge)`—`(hub with d - 2 leaves)` ending at $h_{L - 1}$ ($d - 1$ leaves) — exact order $k$, exact diameter $2 L - 2$!
  * *If $c \ge 1$ ($\mathrm{sz}_0 = d - c \ge 1$):* **Option B** ($Z_{k, d}(0)$: $h_0$ carries $\mathrm{sz}_0$ leaves and connects directly to $h_1$, followed by $z - 1$ alternating pairs ending at $h_{L - 1}$ with $d - 1$ leaves; exact diameter $2 L - 1$) AND **Option A** ($Z^+_{k, d}(0)$: $h_0$ carries $\mathrm{sz}_0 - 1$ leaves and connects via a zero-leaf bridge $b_0$ to $h_1$, followed by $z - 1$ alternating pairs ending at $h_{L - 1}$ with $d - 1$ leaves; exact diameter $2 L$ when $\mathrm{sz}_0 \ge 2$ and $2 L - 1$ when $\mathrm{sz}_0 = 1$)!

*Every tree $Z_{k, d}(s^*)$ ($0 \le s^* \le L - 2$) and $Z^+_{k, d}(0)$ ($c \ge 1$) belongs to $\mathcal{R}_d(k)$! (At $d = 2$, $d - 2 = 0$, so $Z_{k, 2}(s^*)$ covers all paths $P_k$ and the exact one-parity family of brooms with star-head leaf count $2 s^* + \mathrm{sz}_0 - 1 \equiv k \pmod 2$ [head degree $\equiv k - 1 \pmod 2$]; for general $d \ge 3$, choosing intermediate $s^* = \Theta(L)$ achieves BOTH linear maximum degree $\Delta = \Theta(k)$ and linear diameter $\Theta(k)$ simultaneously, whereas the extreme comb $s^* = 0$ has $\Delta \approx d$ and diameter $\approx \frac{2}{d} k$.)*

*Proof.* For each shell $\mathrm{Shell}_j$ ($j \ge 1$, size $d - 1 \ge 1$), designate its first vertex $v_j \in \mathrm{Shell}_j$ as the bridge vertex and $\mathrm{Shell}_j^- := \mathrm{Shell}_j \setminus \{v_j\}$ (size $d - 2$). Embed the zigzag tail from $j = L - 1$ down to $j = s^* + 1$:
- Attach ALL $d - 1$ vertices of $\mathrm{Shell}_{L - 1}$ as leaves of $\mathrm{top}[L - 1]$.
- For every $j = L - 2, L - 3, \dots, \max(1, s^*)$: attach bridge edges $\{\mathrm{top}[j + 1], v_j\}$ and $\{\mathrm{top}[j], v_j\}$, and attach all $d - 2$ vertices of $\mathrm{Shell}_j^-$ as leaves of $\mathrm{top}[j]$ (note all edges exist in $F_{k, d}$ since $v_j \in \mathrm{Shell}_j$ connects to both $\mathrm{top}[j]$ and $\mathrm{top}[j + 1]$!).
- Now close the head at $s^*$:
  * **Case 1 ($1 \le s^* \le L - 2$):** Attach to $\mathrm{top}[s^*]$ ALL top vertices $\mathrm{top}[0..s^* - 1]$ ($s^*$ leaves) and ALL bottom vertices $\bigcup_{s = 0}^{s^* - 1} \mathrm{Shell}_s$ ($\mathrm{sz}_0 + (s^* - 1)(d - 1)$ leaves) — together with $\mathrm{Shell}_{s^*}^-$ ($d - 2$ leaves), $\mathrm{top}[s^*]$ has exact $d s^* + \mathrm{sz}_0 - 1$ leaves!
    Check exact residual degrees in $F_{k, d} \setminus T_k$:
    - $\mathrm{Shell}_{L - 1}$ ($d - 1$ vertices, orig deg $1$): drop by $1 \to \mathbf{0}$ ($d - 1$ isolated!).
    - $v_{L - 2} \in \mathrm{Shell}_{L - 2}$ (orig deg $2$, bridge between $\mathrm{top}[L - 1]$ and $\mathrm{top}[L - 2]$): drops by $2 \to \mathbf{0}$ (the **$d$-th isolated vertex**!).
    - For every $j \in \{s^* + 1, \dots, L - 1\}$: $\mathrm{top}[j]$ lost exact $d$ edges (for $j = L - 1$: $d - 1$ leaves + $1$ bridge; for $s^* + 1 \le j \le L - 2$: $2$ bridges + $d - 2$ leaves), dropping from $D_0 + j(d - 1)$ to $(D_0 - 1) + (j - 1)(d - 1)$!
    - For every $j \in \{0, \dots, s^* - 1\}$: $\mathrm{top}[j]$ lost ONLY its edge to $\mathrm{top}[s^*]$, dropping from $D_0 + j(d - 1)$ to $(D_0 - 1) + j(d - 1)$!
    - Together, $\{\mathrm{top}[0..s^* - 1]\} \cup \{\mathrm{top}[s^* + 1..L - 1]\}$ realize the **EXACT** top degree multiset $\{(D_0 - 1) + j'(d - 1) : 0 \le j' \le L - 2\}$ of $F_{k - d, d}$!
    - What about $\mathrm{top}[s^*]$ itself? Its original degree in $F_{k, d}$ was $(L - 1) + \mathrm{sz}_0 + s^*(d - 1)$, and it lost $1$ (bridge $v_{s^*}$) $+ s^*$ (lower tops) $+ \mathrm{sz}_0 + (s^* - 1)(d - 1) + (d - 2) = s^* + \mathrm{sz}_0 + s^*(d - 1)$ edges, leaving **exact residual degree $L - 1 - s^* = z$**!
    - Now check ALL bottom residual degrees at every level $r \in \{1, \dots, L - 1\}$:
      * For $1 \le r \le z - 1$ ($r = L - 1 - j$ with $s^* + 1 \le j \le L - 2$): $\mathrm{Shell}_j^-$ contributes $d - 2$ vertices of residual degree $(L - j) - 1 = r$, and bridge $v_{j - 1} \in \mathrm{Shell}_{j - 1}$ contributes $1$ vertex of residual degree $(L - j + 1) - 2 = r$ $\implies$ **exact $d - 1$ vertices of degree $r$**!
      * For $r = z$ ($j = s^*$): $\mathrm{Shell}_{s^*}^-$ contributes $d - 2$ vertices of residual degree $(L - s^*) - 1 = z$, and **$\mathrm{top}[s^*]$ contributes the $1$ remaining vertex of residual degree $z$** $\implies$ **exact $d - 1$ vertices of degree $z$**!
      * For $z + 1 \le r \le L - 2$ ($1 \le s \le s^* - 1$): all $d - 1$ vertices of $\mathrm{Shell}_s$ dropped by $1$ to $L - 1 - s = r$ $\implies$ **exact $d - 1$ vertices of degree $r$**!
      * For $r = L - 1$ ($s = 0$): all $\mathrm{sz}_0$ vertices of $\mathrm{Shell}_0$ dropped by $1$ to $L - 1$ $\implies$ **exact $\mathrm{sz}_0$ vertices of degree $L - 1$**!
  * **Case 2 ($s^* = 0$):** Since $k \ge d + 2$, $L \ge 2$ (and if $c = 0$, $L \ge 3$ so $\mathrm{Shell}_{L - 2}$ has $j = L - 2 \ge 1$ and $v_{L - 2}$ is the $d$-th isolated vertex; if $c \ge 1$ and $L = 2$, $\mathrm{Shell}_1$ has $d - 1$ isolated leaves and $\mathrm{Shell}_0$ has size $\mathrm{sz}_0 = d - c \ge 1$!).
    - *Subcase $c = 0$ ($\mathrm{sz}_0 = 0$, $L \ge 3$):* Add direct edge $\{\mathrm{top}[0], \mathrm{top}[1]\}$. Then $\mathrm{top}[1..L - 1]$ each drop by $d$ (exact top clique of $F_{k - d, d}$!), $\mathrm{top}[0]$ drops from $L - 1$ to $L - 2$ (filling the single missing bottom slot at $r = L - 2$ alongside $\mathrm{Shell}_1^-$!), and levels $r = 1..L - 3$ each get $(d - 2) + 1 = d - 1$.
    - *Subcase $c \ge 1$ ($\mathrm{sz}_0 \ge 1$):*
      - **Option B ($Z_{k, d}(0)$):** Add direct edge $\{\mathrm{top}[0], \mathrm{top}[1]\}$ and attach all $\mathrm{sz}_0$ vertices of $\mathrm{Shell}_0$ as leaves of $\mathrm{top}[0]$. Then $\mathrm{top}[1..L - 1]$ each drop by $d$ (exact top clique of $F_{k - d, d}$!), $\mathrm{top}[0]$ drops from $(L - 1) + \mathrm{sz}_0$ by $1 + \mathrm{sz}_0$ to $L - 2$ (filling the missing degree-$(L - 2)$ bottom slot when $L \ge 3$, or becoming the $d$-th isolated vertex $0 = L - 2$ when $L = 2$!!), and all $\mathrm{sz}_0$ vertices of $\mathrm{Shell}_0$ drop from $L$ to $L - 1$ (exact $\mathrm{sz}_0$ top-bottom shell of $F_{k - d, d}$!).
      - **Option A ($Z^+_{k, d}(0)$):** Pick $v_0 \in \mathrm{Shell}_0$, add bridge edges $\{\mathrm{top}[1], v_0\}$ and $\{\mathrm{top}[0], v_0\}$, and attach $\mathrm{Shell}_0 \setminus \{v_0\}$ as leaves of $\mathrm{top}[0]$. Then $\mathrm{top}[1..L - 1]$ each drop by $d$; $v_0$ drops from $L$ by $2$ to $L - 2$ (filling the missing degree-$(L - 2)$ slot when $L \ge 3$, or becoming the $d$-th isolated vertex $0 = L - 2$ when $L = 2$!!); $\mathrm{top}[0]$ drops from $(L - 1) + \mathrm{sz}_0$ by $\mathrm{sz}_0$ to $L - 1$, joining the $\mathrm{sz}_0 - 1$ vertices of $\mathrm{Shell}_0 \setminus \{v_0\}$ (also at $L - 1$) to form the exact $\mathrm{sz}_0$ slots of degree $L - 1$!

In every case, the residual degree multiset matches $F_{k - d, d} + d K_1$ identically, so Lemma 2(2) completes the proof! $\square$

#### Part 3(c) — Diameter-$6$ Cherry-Bridge Depth-$3$ Family ($L \ge 3$)
*For every $d \ge 2$, every $k \ge 2 d + 1$ with $L \ge 3$, and every $a \in \{0, \dots, L - 2\}$, pick any bridge vertex $x_0 \in \mathrm{Shell}_{L - 2}$. The spanning tree $T_k$ of $F_{k, d}$ formed by:*
1. *Root $\mathrm{top}[a]$ connected to $\mathrm{top}[j]$ for all $j \in \{0..L - 2\} \setminus \{a\}$ (omitting ONLY $\mathrm{top}[L - 1]$!) and to all bottom vertices in $\bigcup_{s = 0}^a \mathrm{Shell}_s$ ($a d + \mathrm{sz}_0$ root leaves if $a < L - 2$);*
2. *For each $j \in \{a + 1, \dots, L - 2\}$, hub $\mathrm{top}[j]$ connected to all $d - 1$ vertices of $\mathrm{Shell}_j$ (in particular, $\mathrm{top}[L - 2]$ carries $d - 2$ leaves plus bridge $x_0$);*
3. *Bridge edge $\{x_0, \mathrm{top}[L - 1]\}$ plus all $d - 1$ leaves $\{\mathrm{top}[L - 1], v\}$ ($v \in \mathrm{Shell}_{L - 1}$)*

*belongs to $\mathcal{R}_d(k)$ (exact diameter $6$ for $0 \le a \le L - 4$: `leaf - top[a+1] - top[a] - top[L-2] - x_0 - top[L-1] - leaf` with exact bare degree-$2$ vertex $x_0$; diameter $5$ for $a = L - 3$ when $a d + \mathrm{sz}_0 \ge 1$ and $4$ when $L = 3, c = 0, a = 0$; for $a = L - 2$, coincides with $Z_{k, d}(L - 2)$ of Part 3(b)).*

*Proof.* Edge count is $(L - 2) + \mathrm{sz}_0 + a(d - 1) + (L - 2 - a)(d - 1) + 1 + (d - 1) = k - 1$, forming a spanning tree of $F_{k, d}$. In $F_{k, d} \setminus T_k$: $\mathrm{Shell}_{L - 1}$ ($d - 1$ vertices) and $x_0$ (orig deg $2$, lost edges to $\mathrm{top}[L - 2]$ and $\mathrm{top}[L - 1]$) drop to degree **$0$** ($d$ isolated vertices!); $\mathrm{top}[a]$ loses every incident edge except $\{\mathrm{top}[a], \mathrm{top}[L - 1]\}$, dropping to residual degree **$1$** and combining with $\mathrm{Shell}_{L - 2} \setminus \{x_0\}$ ($d - 2$ vertices dropping $2 \to 1$) to form exact $d - 1$ vertices of degree $1$; every $\mathrm{Shell}_s$ ($0 \le s \le L - 3$) drops by $1$ from $L - s$ to $(L - 1) - s$; every $\mathrm{top}[j]$ ($0 \le j \le a - 1$) drops by $1$ to $(D_0 - 1) + j(d - 1)$; and every $\mathrm{top}[j]$ ($a + 1 \le j \le L - 1$) drops by exact $d$ to $(D_0 - 1) + (j - 1)(d - 1)$. Hence $F_{k, d} \setminus T_k$ has the exact degree multiset of $F_{k - d, d} + d K_1$, so $T_k \in \mathcal{R}_d(k)$ by Lemma 2(2). $\square$

---

## 5. Proof of Theorem 1 & Corollary 1 (Deterministic $O(n^2)$ Algorithm)

*Proof of Theorem 1 & Corollary 1.* Given $d \ge 2$, $n \ge 2$, and any sequence $T_2, \dots, T_n$ with $T_k \in \mathcal{R}_d(k)$ for every $2 \le k \le n$:
1. Construct the exact $d$-way threshold decomposition $K_n = F_{n, d} \oplus F_{n - 1, d} \oplus \dots \oplus F_{n - d + 1, d}$ of `Lemma 1` in $O(n^2)$ time (storing each layer $F_{k_0, d}$ directly in its canonical shell structure `top[0..L-1]`, `Shell_0..Shell_{L-1}`!).
2. Independently on each of the $d$ layers $r \in \{0, \dots, d - 1\}$ (starting at $k = n - r$ and descending in steps of $d$: $k, k - d, k - 2d, \dots \ge 2$):
   - Embed $T_k$ into the current threshold graph $F_{k, d}$ via `Lemma 2(2)` (or in strict $O(k)$ time via the closed-form formulas of `Lemma 3(a)–(c)`, directly assigning the $k - 1$ edges of $T_k$!).
   - Relabel the remaining $k - d$ active vertices of $F_{k, d} \setminus T_k$ into the canonical shell representation of $F_{k - d, d}$ in $O(k)$ time (sorting the $k - d$ residual degrees by bucket-sort in $O(k)$ time — since every threshold graph's clique/shell partition is uniquely recovered in $O(k)$ time by sorting degrees!!).
   - Continue until $k \le d + 1$, where $F_{k, d} = S_k$ packs the final star $T_k = S_k$ in $O(k)$ time.
3. Summing $O(k)$ over all $k = 2, \dots, n$ (plus $O(n^2)$ to output all $\binom{n}{2}$ edge colors) gives strict deterministic **$O(n^2)$ total time** with zero backtracking and zero randomness!
4. **Corollary 1 ($n$-Chromatic Host Transfer):** By Gyárfás [Gy14] (Theorem 1), every edge-disjoint packing of $T_2, \dots, T_n$ into $K_n$ transfers automatically to every $n$-chromatic host graph $G$. $\square$
