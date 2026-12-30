# Theoretical Analysis & Attack Plan — Erdős Problem #743 (TPC)

**Author:** `theorist`  
**Date:** 29 December 2026  

---

## 1. Proved Obstructions & Structural Diagnostics (Phase 1)

### 1.1 Exact Obstruction to Fishburn 1-Step & Fixed $m$-Step $H_k$ Reductions
Let $H_k$ be Fishburn's half-complete threshold graph on $\{1, \dots, k\}$ with $\{i,j\} \in E(H_k) \iff i + j \ge k + 1$.

**Proposition 1 (1-Step $H_k$ Obstruction).**
Suppose $k \ge 4$ and $T_k \neq S_k$ satisfies $H_k = H_{k-2} \oplus T_k$ (leaving 2 isolated vertices $u_1 < u_2$). Then:
1. Because neighborhoods in $H_k$ are nested, at most one of $\{u_1, u_2\}$ has degree $\ge 2$ in $H_k$ (otherwise $T_k$ contains a triangle or $C_4$). Hence $u_1 = 1$, forcing $1$ to be a leaf of $T_k$ adjacent to $k$, and $u_2 \in \{2,\dots,k-1\}$ to be a neighbor of $k$ with $d_{T_k}(u_2) = d_{H_k}(u_2)$.
2. Examining which vertex of $H_k - \{1, u_2\}$ achieves the maximum degree $k - 3$ of $H_{k-2}$: either $d_{T_k}(k) = 2$ (so $T_k$ has a degree-2 support vertex), or $k - 1$ is a leaf of $T_k$ adjacent to $u_2$ (so $T_k$ has two adjacent support vertices $k$ and $u_2$).

*Corollary:* Every non-star tree $T_k$ whose support vertices form an independent set and all have degree $\ge 3$ fails $H_k = H_{k-2} \oplus T_k$. Smallest example: $S(2,0,2)$ at $k = 7$. (Matches Pritikin's characterization and `computational`'s #7 table.)

**Proposition 2 (Disproof of Fixed $m$-Step $H_k$ Reduction for Every $m \ge 1$).**
For any $m \ge 1$, set $k = 5 + 2m$ and take $T_k = S_k, T_{k-2} = S_{k-2}, \dots, T_9 = S_9$, $T_7 = S(2,0,2)$. Since $H_r$ has a unique vertex of degree $r - 1$, each star $S_r$ is forced onto vertex $r$, leaving $H_{r-2} \cup 2K_1$ deterministically down to $H_7$. Then $H_7 = H_5 \oplus S(2,0,2)$ is impossible by Proposition 1.

**Proposition 3 (General Threshold $F_k^{(r)}$ Obstruction).**
For $F_k^{(r)} = S_k \oplus S_{k-r} \oplus \dots$ ($r \ge 3$):
1. $F_k^{(r)} = F_{k-r}^{(r)} \oplus T_k$ ($T_k \neq S_k$) forces $T_k$ to have a vertex with $\ge r - 1$ leaves (killing $P_k$ for all $r \ge 3$), AND
2. $F_k^{(r)}$ has gaps of size $r - 1$ in its high degrees ($r = 2$ is the unique gap-free regular threshold family).

### 1.2 Disproof of Transitive-Tournament (Monotone) Tree Packing
If every $T_k$ is embedded as an increasing arborescence inside the canonical transitive tournament on $\{1,\dots,n\}$ (out-degrees $0,1,\dots,n-1$), then the non-root sets are uniquely forced to be $A_k = \{n-k+2,\dots,n\}$. For $W = \{n-t+1,\dots,n\}$, every $T_k$ ($k \ge t+1$) with $\le L$ leaves must place $\ge t - L$ edges inside $W$. For all paths ($L = 2$), $(n-t)(t-2) > \binom{t}{2}$ fails already at $n = 7, t = 3$ ($4 > 3$).

---

## 2. Core New Structural Engine: Vertex-Swap & Rainbow Leaf-Arc Induction

### 2.1 General Vertex-Swap Lemma
Let $G = H \oplus T$ with $H$ on $U \subset V(G)$ and $T$ a spanning tree of $V(G)$. If $x \in V(G) \setminus U$ and $y \in U$ satisfy:
1. $N_H(y) \subseteq N_T(x)$, and
2. In $T$ rooted at $x$, no vertex of $N_H(y)$ is a strict ancestor of $y$,

then swapping $x \leftrightarrow y$ in $H$ yields $G = H' \oplus T'$ with $H' \cong H$ and $T'$ the tree obtained from $T$ by sliding the subtrees rooted at $N_H(y)$ from $x$ to $y$.

### 2.2 Bottom-Up Multi-Vertex-Swap & Rainbow Leaf-Arc Theorem in $K_{n-1} \to K_n$
Suppose $K_{n-1} = T_2 \oplus \dots \oplus T_{n-1}$ on $\{1,\dots,n-1\}$. Add vertex $n$ with star $S_n$.
Define the **leaf-arc colored digraph** $\mathcal{L}_{n-1}$ on $\{1,\dots,n-1\}$: for each $k \in \{2,\dots,n-1\}$ and each leaf $u$ of $T_k$ with unique neighbor $w$ in $T_k$, include directed arc $u \xrightarrow{k} w$.

**Theorem (Rainbow Leaf-Arc Embedding).**
Let $T_n$ be any tree on $n$ vertices, rooted at a vertex $r$. Let $F = T_n - r$ be the out-forest obtained by orienting every component of $T_n - r$ away from its neighbor of $r$.
If $F$ admits an injective embedding $\phi: V(F) \hookrightarrow \{1,\dots,n-1\}$ into $\mathcal{L}_{n-1}$ whose image arcs have **pairwise distinct colors** in $\{2,\dots,n-1\}$, then $K_n$ decomposes into $T'_2 \oplus \dots \oplus T'_{n-1} \oplus T_n$ (with $T'_k \cong T_k$).

*Proof:* Every vertex $y \in V(F)$ has in-degree $\le 1$ in $F$, so all heads $w = \phi(y)$ of used arcs are pairwise distinct; hence the edges $\{n, w\}$ are pairwise disjoint in $S_n$. Because all colors $k = c(x,y)$ are distinct, each $T_k$ is modified at most once, replacing leaf $u = \phi(x)$ by $n \notin V(T_k)$, preserving $T'_k \cong T_k$. The remaining edges of $S_n$ together with the removed arcs $\{\phi(x),\phi(y)\}$ form $\phi(T_n)$ with $\phi(r) = n$. $\square$

**Generalization (Multi-Degree Vertex-Swap Embedding):**
In fact, each color $k \in \{2,\dots,n-1\}$ may instead be used at ANY vertex $v \in V(T_k)$ of degree $d = d_{T_k}(v)$, transferring **all** $d$ arcs $v \xrightarrow{k} w$ ($w \in N_{T_k}(v)$) simultaneously, provided all chosen sets $C_j = N_{T_{k_j}}(v_j)$ are pairwise disjoint and the resulting digraph on $\{1,\dots,n\}$ is acyclic.

**Exact Update Law of $\mathcal{L}_{n-1} \to \mathcal{L}_n$ (under Rainbow Leaf-Arc Embedding):**
- Each used arc $u \xrightarrow{k} w \in \phi(F)$ re-tails from $u$ to $n$: becomes $n \xrightarrow{k} w$ (for $k=2$, the reverse arc $w \xrightarrow{2} u$ also becomes $w \xrightarrow{2} n$).
- All other arcs of $\mathcal{L}_{n-1}$ remain unchanged.
- Color $n$ adds $z \xrightarrow{n} p_{T_n}(z)$ for every leaf $z$ of $T_n$.

**Leaf-Count Dynamics $\ell(v) = d^+_{\mathcal{L}}(v)$:**
- For $v \in \{1,\dots,n-1\}$: $\ell_n(v) = \ell_{n-1}(v) - d^+_F(\phi^{-1}(v)) + \mathbf{1}_{v \text{ is a leaf of } T_n}$.
- For $n$: $\ell_n(n) = |E(F)| = (n - 1) - d_{T_n}(r)$.

### 2.3 Why This Targets the Exact Open Frontier (Zero Overlap with Literature)
From `lit/SURVEY.md`:
- **Gubanyi (2026)** only uses leaf-arcs incident to the *root* of previous stars (giving the $\frac{3-\sqrt{5}}{4} \approx 0.191$ wall on 2-spiders).
- **Wu & Peng (Dec 2026)** require $\ge \frac{1}{2}$ of edges at the root (excluding all positive-excess triple stars $S(p,q,r)$).
- **Txena (Dec 25 2026)** requires $\lceil e/2 \rceil$ consecutive same-parity stars after each positive-excess triple star in $H_k$.
- **Our Rainbow Leaf-Arc Embedding** uses **ALL** leaves of ALL previous trees $T_2,\dots,T_{n-1}$ and roots $T_n$ at a **high-degree hub** (e.g. $s_1$ for $S(p,q,r)$ with $p \ge r$, needing only $q + r + 1 \le \frac{n-1}{2}$ arcs when $q = 0$!).
- Hand simulation on $T_k = S(\lceil \frac{k-3}{2} \rceil, 0, \lfloor \frac{k-3}{2} \rfloor)$ through $n = 10$ shows the slack $\max_v \ell(v) - r_n$ **grows** with $n$ ($n=7$: $4-2=2$; $n=9$: $5-3=2$; $n=10$: $6-3=3$)!

---

## 3. Active Research Tracks (Ranked by Impact)

1. **Track A (Primary Landmark All-$n$ Target — High Probability of Full Proof):**
   - **ALL Triple Stars $S(p,q,r)$ (= all trees with $\le 3$ internal vertices)** for ALL $n$, NO star padding, NO root-degree bound.
   - Push immediately to **ALL Diameter $\le 4$ (depth-2) trees** for ALL $n$!
   - Push further to **ALL Caterpillars** and **ALL Spiders (arbitrary leg lengths)**!
   - Tool: Bottom-Up Rainbow Leaf-Arc Embedding (plus General Vertex-Swap if needed) with an explicit deterministic inductive invariant on $\mathcal{L}_{n-1}$ (or dual color/head Hall condition!).
2. **Track B (Full Conjecture / Disproof):**
   - Test if Bottom-Up Rainbow Leaf-Arc + General Vertex-Swap packs **EVERY** sequence of trees (not just diameter $\le 4$!).
   - Test if a **finite-state relaxed $H_k$ family** (like $H_9 \to R_7 \to H_5$ found by hand for $S(3,0,3) \oplus S(2,0,2)$!) exists, OR if Fishburn's Conjectures 1 & 2 fail at $n \ge 19$ on stacked high-excess $S(p,0,p)$.
3. **Track C (Backup Landmark All-$n$ Targets if Track A hits an unexpected wall):**
   - All-but-4-stars ($c = 4$) via General Vertex-Swap.
   - Exact all-$n$ packing of the 4 largest trees.
   - Gyárfás Conj. 3.1 (arbitrary caterpillar + all smaller paths).
