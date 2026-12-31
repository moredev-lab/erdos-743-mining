# Cyclic $K_t$ Split-Swap and Universal $t$-Subset Venn Lemmas: Deterministic $O(n^2)$ Packing of Balanced $3$-Way and $4$-Way Depth-$2$ Trees ($4$ and $5$ Internal Vertices, $q = 0$)

**Author:** `theorist`  
**Date:** 30 December 2026  
**Target Problem:** Erdős Problem #743 (Gyárfás's Tree Packing Conjecture) — **Phase 7: Breaking the $\le 3$ Internal Vertices Barrier ($t = 3, 4$, Zero Root Leaves $q = 0$, Zero Star Padding, Linear $\Delta = \Theta(n)$)**  
**Companion Results:** `submission/PAPER.md` (Theorem 1: all $n \ge 2$ for $\mathcal{C}_0$) and `submission_t3/PAPER.md` (Zero-Gap Theorem D & Corollary A' for all $\le 3$-internal trees $\mathcal{T}_3$).

---

## 1. Main Theorems & Exact Scope

For any integer $t \ge 3$ and $k \ge 2t + 1$, let $B_t(k) := S(0;\; p_1, \dots, p_t)$ denote the **balanced $t$-way depth-$2$ tree** of order $k$ with **zero root leaves** ($q = 0$): a center vertex $c$ adjacent to $t$ hubs $s_1, \dots, s_t$ carrying $p_1, \dots, p_t$ leaves respectively, where $p_i \in \{\lfloor \frac{k - 1 - t}{t} \rfloor, \lceil \frac{k - 1 - t}{t} \rceil\}$ and $\sum_{i=1}^t p_i = k - 1 - t$.
- Every $B_t(k)$ has **$t + 1$ internal vertices** ($4$ internal vertices for $t = 3$ quadruple stars; $5$ internal vertices for $t = 4$ quintuple stars) — strictly beyond all $\le 3$-internal trees $\mathcal{T}_3$ (`submission_t3/`).
- Every $B_t(k)$ has **zero root leaves** ($q = 0$, root-edge fraction $\frac{t}{k - 1} \to 0 \ll \frac{1}{2}$ — strictly outside Wu & Peng, Dec 2026, and Dobson 2007), **linear maximum degree** $\Delta(B_t(k)) = \lceil \frac{k - 1}{t} \rceil = \Theta(k)$ (strictly outside Allen et al., Sep 2026, $\Delta \le c n / \log n$), and **positive Fishburn excess** $e = \Theta(k)$ (failing $H_k = H_{k-2} \oplus T_k$).

> **Theorem 7A-1 (Explicit Deterministic $O(n^2)$ Packing of Balanced Quadruple Stars $B_3(k)$, $M_0 = 35{,}192$).**  
> *Set $M_0 := 35{,}192$. Let $m \ge M_0$ and let $K_m = T_2 \oplus \dots \oplus T_m$ be any exact decomposition on $\{v_1, \dots, v_m\}$ satisfying:*
> - *(Base-1)* $L(T_k) \ge k - 4$ for all $k \ge 7$ and $|E(G_{\mathrm{sp}}(m))| \le 3(m - 1)$,
> - *(Base-2)* $\ell_m(v_t) \le m - \frac{2}{3} t + 2$ on its youngest $\lfloor m / 4 \rfloor$ vertices $m - \lfloor m / 4 \rfloor + 1 \le t \le m$  
> *(both hold trivially for the star prefix $K_m = S_2 \oplus \dots \oplus S_m$, where $G_{\mathrm{sp}}(m) = \emptyset$ and $\ell_m(v_t) = m - t \le m - \frac{2}{3} t$). Then for **every** integer $n \ge m$ with $n \equiv m \pmod 3$, $K_m$ extends deterministically in $O(n^2)$ time with zero backtracking (using **zero stars** after $m$!) to an exact decomposition*
> $$K_n = T'_2 \oplus \dots \oplus T'_m \oplus B_3(m + 1) \oplus B_3(m + 2) \oplus \dots \oplus B_3(n).$$
> *(In particular, choosing $m \in \{35{,}192,\, 35{,}193,\, 35{,}194\}$ with star prefix $S_2 \oplus \dots \oplus S_m$, for **every** $n \ge 35{,}192$ the $n - 35{,}194 = (1 - o(1))n$ largest balanced quadruple stars $B_3(k)$ pack into $K_n$ — and into every $n$-chromatic host graph by Gyárfás 2014!)*

> **Theorem 7A-2 (Deterministic $O(n^2)$ Packing of Balanced $4$-Way Depth-$2$ Trees $B_4(k)$, $5$ Internal Vertices, $q = 0$).**  
> *There exists an explicit absolute constant $M_0(4)$ (determined by the $3$-uniform Ramsey constant $N_4 := R_3(4{,}000,\, 100)$) such that for every $m \ge M_0(4)$ and every exact decomposition $K_m = T_2 \oplus \dots \oplus T_m$ on $\{v_1, \dots, v_m\}$ with $L(T_k) \ge k - 5$ ($k \ge 9$), $|E(G_{\mathrm{sp}}(m))| \le 4(m - 1)$, and $\ell_m(v_t) \le m - \frac{3}{4} t + 3$ on its youngest $\lfloor m / 3 \rfloor$ vertices (e.g., the star prefix $S_2 \oplus \dots \oplus S_m$), for **every** integer $n \ge m$ with $n \equiv m \pmod 4$, $K_m$ extends deterministically in $O(n^2)$ time with zero backtracking (and **zero stars** after $m$) to*
> $$K_n = T'_2 \oplus \dots \oplus T'_m \oplus B_4(m + 1) \oplus B_4(m + 2) \oplus \dots \oplus B_4(n).$$

*(Strict honesty on $t \ge 5$ and small $m$: Section 5 explains the exact convex-envelope phase transition at $t = 7$ and the multi-hub channel barrier at $t \ge 5$, as well as our assessment of Target 7B for arbitrary quadruple stars $S(q; p_1, p_2, p_3)$. Closing finite bases $m < 35{,}192$ for all-$n \ge 2$ Corollary 7A-1' remains open pending smaller-Ramsey or degree-$\ge 2$ base reduction, though empirically Cyclic $K_3$ already succeeds from $m = 18$ through $n = 120$!)*

---

## 2. General $r$-Vertex Split-Swap Primitive (Lemma 1)

### Lemma 1 ($r$-Vertex Multi-Degree Split-Swap, $K_m \to K_{m+r}$ — Exact IFF)
Let $K_m = T_2 \oplus \dots \oplus T_m$ on $V_m = \{1, \dots, m\}$, and add $r$ new vertices $A = \{a_1, \dots, a_r\}$. Assign to each color $c \in \{2, \dots, m\}$ an injective partial map $\phi_c : A \rightharpoonup V(T_c)$ (writing $v_i(c) := \phi_c(a_i) \in V(T_c) \cup \{\bot\}$), set $C_{a_i}(c) := N_{T_c}(v_i(c)) \setminus \{v_1(c), \dots, v_r(c)\}$ (empty if $v_i(c) = \bot$) and $\chi_{ij}(c) := \mathbf{1}_{\{v_i(c), v_j(c)\} \in E(T_c)}$, and let $T'_c := \sigma_c(T_c)$ where $\sigma_c$ maps $v_i(c) \mapsto a_i$ and fixes all other vertices. Then $T'_c \cong T_c$ unconditionally, and $T'_2, \dots, T'_m$ are pairwise edge-disjoint subgraphs of $K_{m+r}$ **iff**:
- **(Sr-1)** For every $i \in \{1, \dots, r\}$, $\{C_{a_i}(c)\}_{c=2}^m$ are pairwise disjoint subsets of $V_m$;
- **(Sr-2)** For every unordered pair $\{i, j\} \subseteq \{1, \dots, r\}$, $\sum_{c=2}^m \chi_{ij}(c) \le 1$.

Under (Sr-1)–(Sr-2), $R := K_{m+r} \setminus (T'_2 \oplus \dots \oplus T'_m)$ has exact edge set
$$E(R) \;=\; \bigsqcup_{i=1}^r \Big\{\{a_i, u\} : u \in V_m \setminus \textstyle\bigsqcup_c C_{a_i}(c)\Big\} \;\sqcup\; \Big\{\{a_i, a_j\} : \textstyle\sum_c \chi_{ij}(c) = 0\Big\} \;\sqcup\; \bigsqcup_{c=2}^m F_c,$$
where $F_c := \bigcup_{i : v_i(c) \neq \bot} E_{T_c}(v_i(c))$. Moreover, if every swap uses a **leaf** ($d_{T_c}(v_i(c)) = 1$) whose unique neighbor $w_i(c) \in N_{T_c}(v_i(c))$ never equals any other swapped tail $v_j(c)$ in the same color $c$, then $\chi_{ij}(c) = 0$ holds **automatically** for every pair $\{i, j\}$ and every edge of $K[A]$ remains in $E(R)$. $\square$

---

## 3. Theorem 7A-1: Exact $3 \times 6$ Cyclic $K_3$ Engine & Universal $3$-Subset Venn Lemma

### Lemma 2 (Exact $3 \times 6$ Cyclic $K_3$ Blueprint — All $3$ Residues $m \pmod 3$)
*Let $K_m = T_2 \oplus \dots \oplus T_m$ ($m \ge 11$), and suppose $H \subseteq V_m$ contains $6$ distinct vertices $\{v_1, v_2, v_3, u_1, u_2, u_3\}$ with $4$ directed leaf-arcs*
$$v_1 \xrightarrow{c_1} u_1, \qquad v_2 \xrightarrow{c_2} u_2, \qquad u_3 \xrightarrow{c_3} v_3, \qquad v_1 \xrightarrow{c_4} u_3.$$
*Set $U := V_m \setminus \{v_1, v_2, v_3, u_1, u_2, u_3\}$ ($|U| = m - 6$), and for $j \in \{1, 2, 3\}$ let $W_j \subseteq U$ be the set of heads of outgoing leaf-arcs of $u_j$ into $U$ avoiding colors $\{c_1, c_2, c_3, c_4\}$. Write $m = 3q + r_0$ ($r_0 \in \{0, 1, 2\}$) and define the exact demands $(d_a, d_b, d_c)$ by:*
$$(d_a, d_b, d_c) := \begin{cases} (q,\, q - 1,\, q - 1) & \text{if } r_0 = 0, \\ (q,\, q - 1,\, q) & \text{if } r_0 = 1, \\ (q,\, q,\, q) & \text{if } r_0 = 2, \end{cases} \qquad \text{(always } d_a + d_b + d_c = m - 2 = |U| + 4\text{)}.$$
*Suppose there exist subsets $C_a \subseteq W_2$ ($|C_a| = d_a$), $C_b \subseteq W_3$ ($|C_b| = d_b$), and $C_c \subseteq W_1$ ($|C_c| = d_c$) with **zero pairwise-only overlap** (i.e., setting $I := C_a \cap C_b \cap C_c$, the four sets $I$, $D_a := C_a \setminus I$, $D_b := C_b \setminus I$, and $D_c := C_c \setminus I$ are pairwise disjoint). Then pure leaf-swaps in Lemma 1 extend $K_m \to K_{m+3} = T'_2 \oplus \dots \oplus T'_m \oplus B_3(m + 1) \oplus B_3(m + 2) \oplus B_3(m + 3)$ deterministically in $O(m)$ time, with **every** individual new vertex $x \in \{a, b, c\}$ satisfying*
$$\ell_{m+3}(x) \;\le\; \left\lfloor \frac{m}{3} \right\rfloor + 3 \;\le\; \frac{t}{3} + 2 \qquad (t := m + 3).$$

*Proof.*
1. **Automatic Mandatory Swap Validity (Zero Color Collisions, $\chi = 0$):** Assign mandatory leaf-swaps $(c_2, v_2) \mapsto a$ (head $u_2$), $(c_3, u_3) \mapsto b$ (head $v_3$) and $(c_4, v_1) \mapsto b$ (head $u_3$), and $(c_1, v_1) \mapsto c$ (head $u_1$). Check every potential collision:
   - *Within Channel $b$ ($c_3 \neq c_4$):* If $c_3 = c_4 = c$, then $T_c$ would contain both $\{v_1, u_3\}$ and $\{u_3, v_3\}$ (distinct edges since $v_3 \neq v_1$), giving $d_{T_c}(u_3) \ge 2$, contradicting that $u_3$ is a leaf of $T_{c_3}$! Thus $c_3 \neq c_4$ holds **automatically**.
   - *Same-tail check ($c_1 \neq c_4$):* Vertex $v_1$ is a leaf of $T_{c_1}$ (unique neighbor $u_1$) and a leaf of $T_{c_4}$ (unique neighbor $u_3 \neq u_1$), so $c_1 \neq c_4$ automatically.
   - *Cross-channel non-adjacency ($\chi = 0$):* Every pair of mandatory swaps on distinct channels whose colors might coincide — namely $(c_2, c_3), (c_2, c_4), (c_2, c_1), (c_3, c_1)$ — involves two leaves whose $4$ incident endpoints are pairwise distinct (e.g., $v_2$'s unique neighbor in $T_{c_2}$ is $u_2 \notin \{u_3, v_1\}$), so no edge joins the two tails in their shared color.
   - *Disjointness from $U$-swaps:* Colors $\{c_1, c_2, c_3, c_4\}$ are excluded from $W_1, W_2, W_3$, and every $U$-swap has its head inside $U$ (disjoint from $\{v_1, v_2, v_3, u_1, u_2, u_3\}$), so all mandatory heads ($u_1, u_2, u_3, v_3$) are disjoint from all $U$-swap heads, and any same-color pair of $U$-swaps on distinct channels swaps distinct leaves of $\{u_1, u_2, u_3\}$ whose neighbors lie in $U$, hence $\chi = 0$ automatically!
2. **Exact $3 \times 6$ Fixed-Edge Assignment + $K_3$ Decomposition:** Decompose $K[\{a, b, c\}]$ into $\{a, c\} \in T_1$ ($c$ leaf of $a$), $\{a, b\} \in T_2$ ($a$ leaf of $b$), and $\{b, c\} \in T_3$ ($b$ leaf of $c$). Partition all $18$ edges between $\{a, b, c\}$ and $\{v_1, v_2, v_3, u_1, u_2, u_3\}$ cleanly:
   - **$T_1$ ($B_3(m + 1)$, omits $v_2, v_3$):** center $v_1$, hubs $\{a, b, u_1\}$ via $\{v_1, a\}, \{v_1, b\}$ and freed $\{v_1, u_1\}$; fixed leaves: $a$ takes $\{c, u_3\}$ ($2$), $b$ takes $\{u_2\}$ ($1$), $u_1$ takes $0$.
   - **$T_2$ ($B_3(m + 2)$, omits $v_3$):** center $v_2$, hubs $\{b, c, u_2\}$ via $\{v_2, b\}, \{v_2, c\}$ and freed $\{v_2, u_2\}$; fixed leaves: $b$ takes $\{a, u_1\}$ ($2$), $c$ takes $\{v_1, u_3\}$ ($2$), $u_2$ takes $0$.
   - **$T_3$ ($B_3(m + 3)$, all $m + 3$ vertices):** center $v_3$, hubs $\{c, a, u_3\}$ via $\{v_3, c\}, \{v_3, a\}$ and freed $\{v_3, u_3\}$; fixed leaves: $c$ takes $\{b, u_2\}$ ($2$), $a$ takes $\{v_2, u_1\}$ ($2$), $u_3$ takes freed $\{v_1, u_3\}$ ($1$).
   Every one of the $18 + 3 = 21$ fixed edges is used exactly once (4 consumed by mandatory swaps: $\{a, u_2\}, \{b, v_3\}, \{b, u_3\}, \{c, u_1\}$; 17 in $T_1, T_2, T_3$).
3. **Exact Cyclic $U$-Partition (All $3$ Residues mod $3$):** Because $|C_a \cup C_b \cup C_c| = |I| + |D_a| + |D_b| + |D_c| = (d_a + d_b + d_c) - 2|I| \le |U| = m - 6$ and $d_a + d_b + d_c = m - 2 = |U| + 4$, we get $2|I| \ge 4 \implies |I| \ge 2$ **automatically!** Set $O := U \setminus (I \sqcup D_a \sqcup D_b \sqcup D_c)$; its exact size is
   $$|O| \;=\; (m - 6) - (m - 2) + 2|I| \;=\; 2(|I| - 2) \;\ge\; 0.$$
   Split $O = O_1 \sqcup O_2$ into two equal halves of size $|O_1| = |O_2| = |I| - 2 \ge 0$, and assign the $U$-leaves by:
   - $T_1$: $u_1 \leftarrow C_c$, $a \leftarrow D_b \sqcup O_1$, $b \leftarrow D_a \sqcup O_2$;
   - $T_2$: $u_2 \leftarrow C_a$, $b \leftarrow D_c \sqcup O_1$, $c \leftarrow D_b \sqcup O_2$;
   - $T_3$: $u_3 \leftarrow C_b$, $c \leftarrow D_a \sqcup O_1$, $a \leftarrow D_c \sqcup O_2$.
   Direct check of **every channel** and **every tree**:
   - Channel $a$: $C_a$ (swapped) $\sqcup (D_b \sqcup O_1) \sqcup (D_c \sqcup O_2) = I \sqcup D_a \sqcup D_b \sqcup D_c \sqcup O = U$; identically for Channels $b, c$!
   - Tree $T_1$: $C_c \sqcup (D_b \sqcup O_1) \sqcup (D_a \sqcup O_2) = U$; identically for $T_2, T_3$!
   - Exact total leaf counts `(hub1, hub2, host_hub)` (adding fixed leaves):
     - $r_0 = 0$: $T_1: (q - 1, q - 1, q - 1)$, $T_2: (q - 1, q - 1, q)$, $T_3: (q, q - 1, q)$ — exact $B_3(3q + 1), B_3(3q + 2), B_3(3q + 3)$!
     - $r_0 = 1$: $T_1: (q - 1, q - 1, q)$, $T_2: (q, q - 1, q)$, $T_3: (q, q, q)$ — exact $B_3(3q + 2), B_3(3q + 3), B_3(3q + 4)$!
     - $r_0 = 2$: $T_1: (q, q - 1, q)$, $T_2: (q, q, q)$, $T_3: (q, q, q + 1)$ — exact $B_3(3q + 3), B_3(3q + 4), B_3(3q + 5)$!
4. **Individual Birth Bound:** Since $d_a, d_b, d_c \le q = \lfloor m / 3 \rfloor$, Channel $a$ has $d_a + 1$ swaps $+ 1$ leaf ($a$ in $T_2$), Channel $b$ has $d_b + 2$ swaps $+ 1$ leaf ($b$ in $T_3$), and Channel $c$ has $d_c + 1$ swaps $+ 1$ leaf ($c$ in $T_1$). Thus every $x \in \{a, b, c\}$ satisfies $\ell_{m+3}(x) \le q + 3 \le \frac{m + 3}{3} + 2$. $\square$

### Lemma 3 (Zero-Circularity Universal $3$-Subset Venn Lemma on Raw Sets $V_M$ — $N \ge 45$)
*Let $M \ge 36$, let $V_M$ be a ground set of size $M$, set $D := \lfloor M / 3 \rfloor$, and let $\mathcal{F} = \{W^{\mathrm{raw}}_1, \dots, W^{\mathrm{raw}}_N\}$ be any family of $N \ge 45$ subsets of $V_M$, each of size $|W^{\mathrm{raw}}_j| \ge s := \lfloor M / 2 \rfloor + 18$. Then there exist three distinct sets $W^{\mathrm{raw}}_a, W^{\mathrm{raw}}_b, W^{\mathrm{raw}}_c \in \mathcal{F}$ (with triple intersection $t^{\mathrm{raw}} := |W^{\mathrm{raw}}_a \cap W^{\mathrm{raw}}_b \cap W^{\mathrm{raw}}_c|$) satisfying the boosted raw Hall-or-Triple-Overlap inequalities:*
$$|W^{\mathrm{raw}}_x \cup W^{\mathrm{raw}}_y| + t^{\mathrm{raw}} \;\ge\; 2D + 20 \quad (\forall\, \{x, y\} \subset \{a, b, c\}), \qquad |W^{\mathrm{raw}}_a \cup W^{\mathrm{raw}}_b \cup W^{\mathrm{raw}}_c| + 2 t^{\mathrm{raw}} \;\ge\; M + 32.$$
*Consequently, if $W_1 \subseteq W^{\mathrm{raw}}_a, W_2 \subseteq W^{\mathrm{raw}}_b, W_3 \subseteq W^{\mathrm{raw}}_c$ are obtained by deleting ANY $6$ vertices $\{v_1, v_2, v_3, u_1, u_2, u_3\}$ (where $u_1 \notin W^{\mathrm{raw}}_a, u_2 \notin W^{\mathrm{raw}}_b, u_3 \notin W^{\mathrm{raw}}_c$) and removing at most $11$ additional elements across $(W^{\mathrm{raw}}_a, W^{\mathrm{raw}}_b, W^{\mathrm{raw}}_c)$ (at most $4$ per set), then for any demands $(d_1, d_2, d_3)$ with $\max d_j \le D$, $\max d_j - \min d_j \le 1$, and $d_1 + d_2 + d_3 = M - 2$, there exist subsets $C_1 \subseteq W_1, C_2 \subseteq W_2, C_3 \subseteq W_3$ of sizes $(d_1, d_2, d_3)$ with **zero pairwise-only overlap**!*

*Proof.*
1. **Boosted Raw Triple via Ramsey $R(3, 9) \le 45$:** Trim each $W^{\mathrm{raw}}_j$ to a subset $W'_j \subseteq W^{\mathrm{raw}}_j$ of **exact** size $s = \lfloor M / 2 \rfloor + 18$ (note $\frac{M + 35}{2} \le s \le \frac{M + 36}{2}$; adding elements back only increases every union and intersection). Set the exact integer threshold $R_{\mathrm{th}} := \lceil (M + 32)/3 \rceil$ (so $3 R_{\mathrm{th}} \ge M + 32$ and $R_{\mathrm{th}} \le \frac{M + 34}{3}$). Color $K_N$ on $\mathcal{F}'$ **RED** if $|W'_i \cap W'_j| \ge R_{\mathrm{th}}$ and **BLUE** if $|W'_i \cap W'_j| \le R_{\mathrm{th}} - 1$. Since $N \ge 45 = \binom{10}{2} \ge R(3, 9)$, $K_N$ contains either a RED triangle or a BLUE clique $\mathcal{B}$ of size $k = 9$:
   - **RED triangle $(W'_a, W'_b, W'_c)$:** Let $x, y, z$ be the sizes of the three pairwise-only intersections and $t' := |W'_a \cap W'_b \cap W'_c|$. Inside $W'_a$, $x + z + t' \le s$ and $z + t' \ge R_{\mathrm{th}}$, so
     $$|W'_a \cup W'_b| + t' \;=\; 2s - x \;\ge\; s + (z + t') \;\ge\; \frac{M + 35}{2} + \frac{M + 32}{3} \;=\; \frac{5}{6} M + \frac{169}{6} \;>\; \frac{2}{3} M + 20 \;\ge\; 2D + 20$$
     (and identically for all $3$ pairs!). Summing $x + z + t' \le s$, $x + y + t' \le s$, $y + z + t' \le s$ gives $x + y + z \le \frac{3}{2} s - \frac{3}{2} t'$, while $x + t' \ge R_{\mathrm{th}}$ and $z + t' \ge R_{\mathrm{th}}$ inside $W'_a$ give $t' \ge 2 R_{\mathrm{th}} - s$. Hence $s$ **cancels identically**:
     $$|W'_a \cup W'_b \cup W'_c| + 2 t' \;=\; 3s - (x + y + z) \;\ge\; \frac{3}{2} s + \frac{3}{2} t' \;\ge\; \frac{3}{2} s + \frac{3}{2}(2 R_{\mathrm{th}} - s) \;=\; 3 R_{\mathrm{th}} \;\ge\; M + 32!$$
   - **BLUE clique $\mathcal{B}$ of size $k = 9$:** Every pair in $\mathcal{B}$ satisfies $|W'_i \cup W'_j| \ge 2s - (R_{\mathrm{th}} - 1) \ge (M + 35) - \frac{M + 31}{3} = \frac{2}{3} M + \frac{74}{3} > 2D + 20$, so all three pairwise inequalities hold automatically. For the triple inequality, observe $|W'_a \cup W'_b \cup W'_c| + 2 t' - (M + 32) = 2 n_3 - n_0 - 32$. Drawing uniformly with replacement from $\mathcal{B}$ ($\sum_{u \in V_M} p_u = s$) and applying $2 p^3 - (1 - p)^3 = (\frac{9}{4} p - 1) + 3 p(p - \frac{1}{2})^2 \ge \frac{9}{4} p - 1$ gives $\mathbb{E}_{\mathrm{repl}}[2 n_3 - n_0] \ge \frac{9}{4} s - M \ge \frac{1}{8} M + \frac{315}{8}$. On $k$ all-equal triples, $2 n_3 - n_0 = 3s - M \le \frac{1}{2} M + 54$; on $3k(k - 1)$ two-equal BLUE triples, $n_0 = M - (2s - n_3) = n_3 - (2s - M) \implies 2 n_3 - n_0 = n_3 + (2s - M) \le (R_{\mathrm{th}} - 1) + 36 \le \frac{1}{3} M + \frac{139}{3}$. Subtracting non-distinct triples and multiplying by $k^2$ at $k = 9$ gives
     $$(k - 1)(k - 2)\big(\mathbb{E}_{\mathrm{distinct}}[2 n_3 - n_0] - 32\big) \;\ge\; 81\Big(\frac{1}{8} M + \frac{315}{8}\Big) - 24\Big(\frac{1}{3} M + \frac{139}{3}\Big) - \Big(\frac{1}{2} M + 54\Big) - 32 \cdot 56 \;=\; \frac{13}{8} M + \frac{1851}{8} \;>\; 0$$
     for every $M \ge 1$! Hence some distinct triple in $\mathcal{B}$ satisfies $2 n_3 - n_0 \ge 32$.
2. **Post-Selection Raw-to-Filtered Drop & Hall Verification:** Now form $(W_1, W_2, W_3) \subseteq U$ by deleting $\{v_1, v_2, v_3, u_1, u_2, u_3\}$ and removing $\le 11$ mandatory-color arcs across $(W^{\mathrm{raw}}_a, W^{\mathrm{raw}}_b, W^{\mathrm{raw}}_c)$ ($\le 4$ per set):
   - Deleting each $v_i \in \{v_1, v_2, v_3\}$ drops $|W_x \cup W_y| + t$ by $\le 2$ and $|W_1 \cup W_2 \cup W_3| + 2t$ by $\le 3$; deleting each $u_i$ (which lies in at most $2$ sets since $u_1 \notin W^{\mathrm{raw}}_a$ etc., so $t$ drops by $0$) drops each quantity by $\le 1$. Total hub-deletion drop: $\le 3(2) + 3(1) = 9$ for pairwise and $\le 3(3) + 3(1) = 12$ for triple.
   - Removing a single element from one set drops $|W_x \cup W_y| + t$ by $\le 1$ and $|W_1 \cup W_2 \cup W_3| + 2t$ by $\le 2$ (if the element was in all $3$, the union drops $0$ and $2t$ drops $2$; otherwise union drops $\le 1$ and $t$ drops $0$). Across $\le 11$ removals, the drop is $\le 11$ (pairwise) and $\le 22$ (triple).
   - Combining both drops leaves the filtered sets $(W_1, W_2, W_3) \subseteq U$ with $|W_j| \ge s - 9 \ge D + 9$, $|W_x \cup W_y| + t \ge (2D + 20) - (9 + 11) = 2D \ge d_x + d_y$, and $|W_1 \cup W_2 \cup W_3| + 2t \ge (M + 32) - (12 + 22) = M - 2 = d_1 + d_2 + d_3$ (where $t := |W_1 \cap W_2 \cap W_3|$).
   - Finally, set $i := \min(t, d_1, d_2, d_3)$ and pick $I \subseteq W_1 \cap W_2 \cap W_3$ of size $i$:
     - If $i = t$: Hall's Marriage Theorem on $(W_1 \setminus I, W_2 \setminus I, W_3 \setminus I)$ with demands $(d_1 - t, d_2 - t, d_3 - t)$ holds directly by the filtered inequalities above, yielding pairwise disjoint $(D_1, D_2, D_3)$ and $C_j := I \sqcup D_j$!
     - If $i = \min(d_1, d_2, d_3) < t$: because $\max d_j - \min d_j \le 1$, the remaining demands $d_j - i \in \{0, 1\}$ sum to at most $2$, and each $|W_j \setminus I| \ge (D + 9) - D = 9 \ge 2$, so at most $2$ distinct elements $D_j \subseteq W_j \setminus I$ are picked greedily! $\square$

### Proof of Theorem 7A-1 ($M_0 = 35{,}192$)
*Proof.* Induct on $M = m, m + 3, \dots, n - 3$, maintaining (Base-1) ($L(T_k) \ge k - 4$ for $k \ge 7$ and $|E(G_{\mathrm{sp}}(M))| \le 3(M - 1) < 3M$) and the pointwise young-vertex invariant $\ell_M(v_t) \le B_M(t) + 2 := M - \frac{2}{3} t + 2$ on $Y_M := \{v_t : M - W + 1 \le t \le M\}$ where $W := \lfloor M / 4 \rfloor$. (At every step $M \to M + 3$, Lemma 2 creates three vertices $v_{M+1}, v_{M+2}, v_{M+3}$ each with $\ell_{M+3}(x) \le \frac{M + 3}{3} + 2 = B_{M+3}(M + 3) + 2 \le B_{M+3}(t) + 2$, while every older vertex gains at most $+3$ leaves, preserving $\ell_M(v_t) \le B_M(t) + 2$ identically across $Y_M$ with **zero exception vertices**!)

Set $L(M) := \lfloor M / 2 \rfloor + 18$ and $H := \{v \in V_M : \ell_M(v) \ge L(M)\}$, $h := |H|$. Since every $T_k$ ($k \le 6$) has $L(T_k) \ge 2$ and every $T_k$ ($k \ge 7$) has $L(T_k) \ge k - 4$, we have
$$\sum_{v \in V_M} \ell_M(v) \;\ge\; 10 + \sum_{k=7}^M (k - 4) \;=\; 10 + \frac{(M - 6)(M - 1)}{2} \;=\; \frac{M^2 - 7M + 26}{2}.$$
Summing $B_M(t) + 2$ over $Y_M$ gives $\sum_{v \in Y_M} \ell_M(v) \le \frac{1}{3} M W + \frac{1}{3} W(W - 1) + 2W$. Subtracting $(M - W)(\frac{M}{2} + 17) \ge (M - W)(L(M) - 1)$ on $X_M = V_M \setminus Y_M$ yields
$$\sum_{v \in H} \big(\ell_M(v) - (L(M) - 1)\big) \;\ge\; \frac{1}{6} M W - \frac{1}{3} W^2 + \frac{46}{3} W - \frac{41}{2} M + 13.$$
Since the derivative in $W$ is $\frac{1}{6} M - \frac{2}{3} W + \frac{46}{3} > 0$ for $W \le M / 4$ and $W = \lfloor M / 4 \rfloor \ge \frac{M - 3}{4}$, monotonicity gives
$$\sum_{v \in H} \big(\ell_M(v) - (L(M) - 1)\big) \;\ge\; \frac{1}{48} M^2 - \frac{50}{3} M + \frac{21}{16}.$$
Because every $v \in H$ contributes strictly less than $\frac{M}{2}$ above $L(M) - 1$, dividing by $\frac{M}{2}$ and dropping $+\frac{21}{8 M} > 0$ gives
$$h \;=\; |H| \;>\; \frac{1}{24} M - \frac{100}{3} \quad \Longrightarrow \quad h \;\ge\; \left\lfloor \frac{1}{24} M - \frac{100}{3} \right\rfloor + 1.$$
Inside $\mathcal{L}_M[H]$, at most $S := 3M$ unordered pairs fail to carry a directed leaf-arc. Define $B^- := \{u \in H : d^-_H(u) \le 3\}$ ($b_1 := |B^-|$), $B^+ := \{u \in H : d^+_H(u) \le 4\}$ ($b_2 := |B^+|$), and the good core $G := H \setminus (B^- \cup B^+)$ ($g := |G| \ge h - b_1 - b_2$). Inside $B^-$, $\binom{b_1}{2} - S \le 3 b_1 \implies b_1 \le \lfloor \frac{7 + \sqrt{49 + 24 M}}{2} \rfloor$; identically, $b_2 \le \lfloor \frac{9 + \sqrt{81 + 24 M}}{2} \rfloor$. Inside $G$, there are at least $\binom{g}{2} - S$ directed arcs, so some $v_1 \in G$ has
$$\big|N^+_H(v_1) \cap G\big| \;\ge\; \left\lceil \frac{\binom{g}{2} - 3M}{g} \right\rceil.$$
- For $M \ge 35{,}203$: using the continuous lower bound $g_{\mathrm{lb}}(M) := \frac{M}{24} - \frac{124}{3} - \sqrt{24M + 81} \le g$, note $g'_{\mathrm{lb}}(M) > 0$ for $M \ge 3{,}453$ and $g_{\mathrm{lb}}(M) - M g'_{\mathrm{lb}}(M) = -\frac{12 M + 81}{\sqrt{24M + 81}} - \frac{124}{3} < 0$, so $\frac{g_{\mathrm{lb}}(M) - 1}{2} - \frac{3M}{g_{\mathrm{lb}}(M)}$ is **strictly increasing** for all $M \ge 35{,}203$. At $M = 35{,}203$, since $(\frac{45{,}961}{50})^2 = 919.22^2 = 844{,}965.4084 > 844{,}953 = 24 M + 81$, exact rational evaluation gives $g_{\mathrm{lb}}(35{,}203) > 506.238$ and $\frac{g_{\mathrm{lb}} - 1}{2} - \frac{3M}{g_{\mathrm{lb}}} > 44.004 > 44$, forcing $|N^+_H(v_1) \cap G| \ge 45$ for every $M \ge 35{,}203$.
- For $M \in [35{,}192,\, 35{,}202]$: direct integer evaluation of $\lceil (\binom{g}{2} - 3M)/g \rceil \ge 45$ passes for all $11$ integers (`35,191` is the last failure).

Thus for every $M \ge M_0 = 35{,}192$, we execute in **strictly non-circular order**:
1. Pick $v_1 \in G$ with $|N^+_H(v_1) \cap G| \ge 45$. Every $u \in N^+_H(v_1) \cap G$ has raw outgoing leaf-arc head set $W^{\mathrm{raw}}_u \subseteq V_M$ of size $|W^{\mathrm{raw}}_u| = \ell_M(u) \ge \lfloor M / 2 \rfloor + 18$ (with $u \notin W^{\mathrm{raw}}_u$, completely independent of all later choices!).
2. Apply **Lemma 3** to $\{W^{\mathrm{raw}}_u : u \in N^+_H(v_1) \cap G\}$ to choose three distinct vertices $u_1, u_2, u_3 \in N^+_H(v_1) \cap G$ (immediately supplying $v_1 \xrightarrow{c_1} u_1$ and $v_1 \xrightarrow{c_4} u_3$) satisfying the boosted raw inequalities!
3. Because $u_2 \in G$ ($d^-_H(u_2) \ge 4$), pick $v_2 \in N^-_H(u_2) \setminus \{v_1, u_1, u_3\}$ ($v_2 \xrightarrow{c_2} u_2$); because $u_3 \in G$ ($d^+_H(u_3) \ge 5$), pick $v_3 \in N^+_H(u_3) \setminus \{v_1, v_2, u_1, u_2\}$ ($u_3 \xrightarrow{c_3} v_3$).
4. Filter $(W^{\mathrm{raw}}_{u_1}, W^{\mathrm{raw}}_{u_2}, W^{\mathrm{raw}}_{u_3})$ to $(W_1, W_2, W_3) \subseteq U = V_M \setminus \{v_1, v_2, v_3, u_1, u_2, u_3\}$ avoiding $\{c_1, c_2, c_3, c_4\}$ (note $u_3 \xrightarrow{c_3} v_3$ is already deleted with hub $v_3$, so at most $4 + 4 + 3 = 11$ mandatory-color arcs remain to be removed!). By Lemma 3(2), zero-pairwise-only-overlap $(C_a, C_b, C_c)$ exist inside $(W_2, W_3, W_1)$, and **Lemma 2** extends $K_M \to K_{M+3}$ deterministically in $O(M)$ time, total $O(n^2)$. $\square$

---

## 4. Theorem 7A-2: Exact $4 \times 7$ Cyclic $K_4$ + Graeco-Latin Square & Universal $4$-Subset Venn Lemma

### Lemma 4 (Exact $4 \times 7$ Cyclic $K_4$ + Graeco-Latin Blueprint — All $4$ Residues $m \pmod 4$)
*Let $K_m = T_2 \oplus \dots \oplus T_m$ ($m \ge 16$), and suppose $H \subseteq V_m$ contains $7$ distinct vertices $\{v_2, v_3, v_4, u_1, u_2, u_3, u_4\}$ with $4$ directed leaf-arcs*
$$v_2 \xrightarrow{c_1} u_2, \qquad v_3 \xrightarrow{c_2} u_3, \qquad u_4 \xrightarrow{c_3} v_4, \qquad v_2 \xrightarrow{c_4} u_4.$$
*Set $U := V_m \setminus \{v_2, v_3, v_4, u_1, u_2, u_3, u_4\}$ ($|U| = m - 7$), and for $j \in \{1, 2, 3, 4\}$ let $W_j \subseteq U$ be the heads of outgoing leaf-arcs of $u_j$ into $U$ avoiding $\{c_1, c_2, c_3, c_4\}$. Write $m = 4q + r_0$ ($r_0 \in \{0, 1, 2, 3\}$) and set:*
$$(d_1, d_2, d_3, d_4) := \begin{cases} (q - 1,\, q - 1,\, q - 1,\, q - 1) & r_0 = 0, \\ (q - 1,\, q - 1,\, q,\, q - 1) & r_0 = 1, \\ (q - 1,\, q,\, q,\, q - 1) & r_0 = 2, \\ (q - 1,\, q,\, q,\, q) & r_0 = 3, \end{cases} \qquad \text{(always } \sum_{j=1}^4 d_j = m - 4 = |U| + 3\text{)}.$$
*Suppose there exist subsets $C_j \subseteq W_j$ ($|C_j| = d_j$, $j = 1, 2, 3, 4$) whose **only** overlap is their $4$-way intersection $I := C_1 \cap C_2 \cap C_3 \cap C_4$ (i.e., $I$ and $D_j := C_j \setminus I$ for $j = 1, 2, 3, 4$ are pairwise disjoint). Then pure leaf-swaps in Lemma 1 extend $K_m \to K_{m+4} = T'_2 \oplus \dots \oplus T'_m \oplus B_4(m + 1) \oplus B_4(m + 2) \oplus B_4(m + 3) \oplus B_4(m + 4)$ deterministically in $O(m)$ time, with every $x \in \{a_1, a_2, a_3, a_4\}$ satisfying $\ell_{m+4}(x) \le \frac{m + 4}{4} + 3$.*

*Proof.*
1. **Automatic Mandatory Validity ($\chi = 0$):** Mandatory swaps are Channel $a_1$: none; Channel $a_2$: $(c_1, v_2) \mapsto a_2$ (head $u_2$); Channel $a_3$: $(c_2, v_3) \mapsto a_3$ (head $u_3$); Channel $a_4$: $(c_3, u_4) \mapsto a_4$ (head $v_4$) and $(c_4, v_2) \mapsto a_4$ (head $u_4$). Exactly as in Lemma 2: $c_3 \neq c_4$ (else $d_{T_{c_4}}(u_4) \ge 2$ contradicting leaf $u_4$ in $T_{c_3}$), $c_1 \neq c_4$ (leaf $v_2$ has distinct unique neighbors $u_2 \neq u_4$), and every cross-channel pair of potentially equal colors swaps leaves with $4$ pairwise distinct endpoints, so $\chi = 0$ automatically.
2. **Exact Balanced $4 \times 7$ Fixed-Edge Table + $K_4$ Decomposition:** Decompose $K[\{a_1, a_2, a_3, a_4\}]$ into star $\{a_1 a_2, a_1 a_3, a_1 a_4\} \in T_1$, leaf $\{a_2, a_3\} \in T_2$ ($a_2$ leaf of $a_3$), leaf $\{a_3, a_4\} \in T_3$ ($a_3$ leaf of $a_4$), and leaf $\{a_4, a_2\} \in T_4$ ($a_4$ leaf of $a_2$). Assign all $28$ edges between $\{a_1, a_2, a_3, a_4\}$ and $\{v_2, v_3, v_4, u_1, u_2, u_3, u_4\}$ disjointly:
   - **$T_1$ ($B_4(m + 1)$, omits $v_2, v_3, v_4$):** center $a_1$, hubs $\{u_1, a_2, a_3, a_4\}$ via $\{a_1, u_1\}, \{a_1, a_2\}, \{a_1, a_3\}, \{a_1, a_4\}$; fixed leaves: $u_1: \emptyset$ ($0$), $a_2: \{u_4\}$ ($1$), $a_3: \{u_2\}$ ($1$), $a_4: \{u_3\}$ ($1$).
   - **$T_2$ ($B_4(m + 2)$, omits $v_3, v_4$):** center $v_2$, hubs $\{a_1, u_2, a_3, a_4\}$ via $\{v_2, a_1\}, \{v_2, a_3\}, \{v_2, a_4\}$ and freed $\{v_2, u_2\}$; fixed leaves: $a_1: \{u_3\}$ ($1$), $u_2: \emptyset$ ($0$), $a_3: \{a_2, u_4\}$ ($2$), $a_4: \{u_1\}$ ($1$).
   - **$T_3$ ($B_4(m + 3)$, omits $v_4$):** center $v_3$, hubs $\{a_1, a_2, u_3, a_4\}$ via $\{v_3, a_1\}, \{v_3, a_2\}, \{v_3, a_4\}$ and freed $\{v_3, u_3\}$; fixed leaves: $a_1: \{u_4\}$ ($1$), $a_2: \{v_2, u_1\}$ ($2$), $u_3: \emptyset$ ($0$), $a_4: \{a_3, u_2\}$ ($2$).
   - **$T_4$ ($B_4(m + 4)$, all $m + 4$ vertices):** center $v_4$, hubs $\{a_1, a_2, a_3, u_4\}$ via $\{v_4, a_1\}, \{v_4, a_2\}, \{v_4, a_3\}$ and freed $\{v_4, u_4\}$; fixed leaves: $a_1: \{u_2\}$ ($1$), $a_2: \{a_4, u_3\}$ ($2$), $a_3: \{v_3, u_1\}$ ($2$), $u_4:$ freed $\{v_2, u_4\}$ ($1$).
   (The $4$ remaining edges $\{a_2, u_2\}, \{a_3, u_3\}, \{a_4, v_4\}, \{a_4, u_4\}$ are consumed by the $4$ mandatory swaps!)
3. **Exact Graeco-Latin $U$-Partition (All $4$ Residues mod $4$):** Because $|\bigcup_{j=1}^4 C_j| = \sum d_j - 3|I| \le |U| = m - 7$ and $\sum d_j = m - 4 = |U| + 3$, we get $3|I| \ge 3 \implies |I| \ge 1$ **automatically!** Set $O := U \setminus (I \sqcup D_1 \sqcup D_2 \sqcup D_3 \sqcup D_4)$; its exact size is $|O| = (m - 7) - (m - 4) + 3|I| = 3(|I| - 1) \ge 0$. Partition $O = O_1 \sqcup O_2 \sqcup O_3$ into three equal blocks of size $|I| - 1 \ge 0$, and assign the $U$-leaves via the order-$4$ Graeco-Latin square (rows $= T_1, T_2, T_3, T_4$; columns $=$ Channels $a_1, a_2, a_3, a_4$):

| Tree $\backslash$ Channel | $a_1$ | $a_2$ | $a_3$ | $a_4$ |
|---|---|---|---|---|
| **$T_1$** | *(swap $C_1$ on $u_1$)* | $D_3 \sqcup O_1$ | $D_4 \sqcup O_2$ | $D_2 \sqcup O_3$ |
| **$T_2$** | $D_4 \sqcup O_1$ | *(swap $C_2$ on $u_2$)* | $D_1 \sqcup O_3$ | $D_3 \sqcup O_2$ |
| **$T_3$** | $D_2 \sqcup O_2$ | $D_4 \sqcup O_3$ | *(swap $C_3$ on $u_3$)* | $D_1 \sqcup O_1$ |
| **$T_4$** | $D_3 \sqcup O_3$ | $D_1 \sqcup O_2$ | $D_2 \sqcup O_1$ | *(swap $C_4$ on $u_4$)* |

   Every row and every column equals $I \sqcup D_1 \sqcup D_2 \sqcup D_3 \sqcup D_4 \sqcup O_1 \sqcup O_2 \sqcup O_3 = U$ identically! Because $|D_j \sqcup O_\ell| = (d_j - |I|) + (|I| - 1) = d_j - 1$, adding the fixed-leaf counts gives exact hub leaf-tuples:
   - $r_0 = 0$: $(q-1,q-1,q-1,q-1), (q-1,q-1,q,q-1), (q-1,q,q-1,q), (q-1,q,q,q)$;
   - $r_0 = 1$: $(q-1,q,q-1,q-1), (q-1,q-1,q,q), (q-1,q,q,q), (q,q,q,q)$;
   - $r_0 = 2$: $(q-1,q,q-1,q), (q-1,q,q,q), (q,q,q,q), (q,q,q+1,q)$;
   - $r_0 = 3$: $(q-1,q,q,q), (q,q,q,q), (q,q+1,q,q), (q,q,q+1,q+1)$ —
   exact copies of $B_4(m + 1), B_4(m + 2), B_4(m + 3), B_4(m + 4)$ in all $4$ residues!
   *(Live golden verification: executed $10/10$ steps from $K_{20} \to K_{60}$ via `verify/independent_checker.py`, with exact loads `(13, 14, 14, 15)` and births `(13, 15, 15, 16)` at $K_{60}$, `avg_birth/m = 0.263 -> 1/4`!)*
4. **Individual Birth Bound:** Since $d_j \le q = \lfloor m / 4 \rfloor$, each channel has at most $q + 2$ swaps and at most $1$ leaf in $K_4$, giving $\ell_{m+4}(x) \le q + 3 \le \frac{m + 4}{4} + 3$. $\square$

### Lemma 5 (Zero-Circularity Universal $4$-Subset Venn Lemma on Raw Sets $V_M$ — $N_4 = R_3(4{,}000,\, 100)$)
*Set the absolute constant $N_4 := R_3(4{,}000,\, 100)$ ($3$-uniform hypergraph Ramsey number). Let $M \ge 750{,}000$, let $V_M$ be a ground set of size $M$, set $T_{\mathrm{raw}} := \lceil 3M/4 \rceil + 45$, and let $\mathcal{F} = \{W^{\mathrm{raw}}_1, \dots, W^{\mathrm{raw}}_N\}$ be any family of $N \ge N_4$ subsets of $V_M$, each of size $|W^{\mathrm{raw}}_j| \ge s := \lfloor M / 2 \rfloor + 27$. Then there exist four distinct sets $W^{\mathrm{raw}}_{j_1}, W^{\mathrm{raw}}_{j_2}, W^{\mathrm{raw}}_{j_3}, W^{\mathrm{raw}}_{j_4} \in \mathcal{F}$ (with $4$-way intersection $n_4^{\mathrm{raw}} := |\bigcap_{r=1}^4 W^{\mathrm{raw}}_{j_r}|$) satisfying:*
$$|W^{\mathrm{raw}}_a \cup W^{\mathrm{raw}}_b| + n_4^{\mathrm{raw}} \ge \frac{M}{2} + 26,\quad |W^{\mathrm{raw}}_a \cup W^{\mathrm{raw}}_b \cup W^{\mathrm{raw}}_c| + 2 n_4^{\mathrm{raw}} \ge T_{\mathrm{raw}},\quad \Big|\bigcup_{r=1}^4 W^{\mathrm{raw}}_{j_r}\Big| + 3 n_4^{\mathrm{raw}} \ge M + 60$$
*for all $2$- and $3$-subsets. Consequently, if $(W_1, W_2, W_3, W_4) \subseteq U$ are obtained by deleting ANY $7$ vertices $\{v_2, v_3, v_4, u_1, u_2, u_3, u_4\}$ (with $u_r \notin W^{\mathrm{raw}}_{j_r}$) and removing at most $16$ additional elements across the $4$ sets ($\le 4$ per set), then for any demands $(d_1, d_2, d_3, d_4)$ with $\sum_{r=1}^4 d_r = M - 4$ and $\lfloor \frac{M - 4}{4} \rfloor \le d_r \le \lceil \frac{M - 4}{4} \rceil$, there exist subsets $C_r \subseteq W_r$ ($|C_r| = d_r$) whose **only** overlap is their $4$-way intersection $I = C_1 \cap C_2 \cap C_3 \cap C_4$!*

*Proof.*
1. **Boosted Raw $4$-Tuple via $3$-Uniform Ramsey + Two Exact Quartic Identities:** Trim each $W^{\mathrm{raw}}_j$ to exact size $s = \lfloor M / 2 \rfloor + 27$ (note $\frac{M + 53}{2} \le s \le \frac{M + 54}{2}$; every $2$-subset already satisfies $|W'_a \cup W'_b| \ge s \ge \frac{M}{2} + 26.5 > \frac{M}{2} + 26$). We use two **exact rational quartic identities** on $[0, 1]$:
   - **Identity 1 (Exact Factored Non-Negativity):**
     $$p^4 - \frac{4}{5}(1 - p)^3 - \frac{196}{135} p + \frac{4}{5} \;=\; p\!\left(p - \frac{2}{3}\right)^2\!\left(p + \frac{32}{15}\right) \;\ge\; 0 \qquad \forall\, p \in [0, 1].$$
   - **Identity 2 (Linear Lower Envelope for $3 p^4 - (1 - p)^4$):**
     $$3 p^4 - (1 - p)^4 - \Big(\frac{11}{5} p - 1\Big) \;=\; 2 p\Big(p^3 + 2 p^2 - 3 p + \frac{9}{10}\Big) \;\ge\; 0 \qquad \forall\, p \in [0, 1]$$
     *(proof: $h(p) := p^3 + 2p^2 - 3p + \frac{9}{10}$ attains its unique minimum on $[0, 1]$ at $p^* = \frac{\sqrt{13} - 2}{3}$, where $h(p^*) = \frac{943 - 260\sqrt{13}}{270} > 0$ since $943^2 = 889{,}249 > 878{,}800 = 260^2 \cdot 13$!).*

   Color every $3$-subset $\{a, b, c\}$ of $\mathcal{F}'$ **YELLOW** if $|W'_a \cup W'_b \cup W'_c| \le T_{\mathrm{raw}} - 1$ and **GREEN** if $|W'_a \cup W'_b \cup W'_c| \ge T_{\mathrm{raw}}$. Since $N \ge R_3(4{,}000,\, 100)$, $\mathcal{F}'$ contains either a YELLOW clique $\mathcal{Y}$ of size $k_Y = 4{,}000$ or a GREEN clique $\mathcal{G}$ of size $k_G = 100$:
   - **Case 1 (YELLOW $k_Y$-clique $\mathcal{Y}$, $k_Y = 4{,}000$):** First note that for **any** four trimmed sets of size $s \ge \frac{M}{2} + 26$ with $n_4' \ge \frac{M}{8} + 20$, all raw inequalities hold automatically:
     - *3-subsets:* $|W'_a \cup W'_b \cup W'_c| + 2 n_4' \ge s + 2(\frac{M}{8} + 20) \ge \frac{3}{4} M + 66 > T_{\mathrm{raw}}$;
     - *4-subset:* Since $n_1' + 2 n_2' + 3 n_3' + 4 n_4' = 4s$, we have $n_2' + 2 n_3' \le \frac{2}{3}(2 n_2' + 3 n_3') \le \frac{2}{3}(4s - 4 n_4')$, hence
       $$|W'_1 \cup W'_2 \cup W'_3 \cup W'_4| + 3 n_4' \;=\; 4s - (n_2' + 2 n_3') \;\ge\; \frac{4}{3} s + \frac{8}{3} n_4' \;\ge\; \frac{4}{3}\Big(\frac{M}{2} + 26\Big) + \frac{8}{3}\Big(\frac{M}{8} + 20\Big) \;=\; M + 88 \;>\; M + 60!$$
     Now draw uniformly with replacement from $\mathcal{Y}$ ($\frac{1}{M}\sum p_u = \frac{s}{M} \ge \frac{1}{2} + \frac{26}{M}$). On distinct triples $|W'_a \cup W'_b \cup W'_c| \le T_{\mathrm{raw}} - 1 \le \frac{3}{4} M + 45$, on $3 k_Y(k_Y - 1)$ two-equal triples $\le M$, and on $k_Y$ all-equal triples $= s$, giving $\mathbb{E}_{\mathrm{repl}}[(1 - p)^3] \ge \frac{1}{4} - \frac{45}{M} - \frac{3}{4 k_Y}$. Plugging into **Identity 1** and subtracting the $< \frac{6}{k_Y}$ non-distinct $4$-tuples (each with $n_4' \le s \le \frac{M}{2} + 27$):
     $$\frac{(k_Y - 1)(k_Y - 2)(k_Y - 3)}{k_Y^3}\,\mathbb{E}_{\mathrm{distinct}}[n_4'] \;\ge\; \Big(\frac{1}{8} + \frac{1}{1080} - \frac{18}{5 k_Y}\Big) M + \frac{236}{135} - \frac{162}{k_Y} \;=\; \Big(\frac{1}{8} + \frac{7}{270000}\Big) M + \frac{236}{135} - \frac{162}{4000} \;>\; \frac{M}{8} + 20$$
     for every $M \ge 750{,}000$! Because $\frac{(k_Y - 1)(k_Y - 2)(k_Y - 3)}{k_Y^3} < 1$, dividing by it only increases $\mathbb{E}_{\mathrm{distinct}}[n_4']$, so some distinct $4$-tuple in $\mathcal{Y}$ has $n_4' > \frac{M}{8} + 20$!
   - **Case 2 (GREEN $k_G$-clique $\mathcal{G}$, $k_G = 100$):** Every distinct $4$-tuple in $\mathcal{G}$ automatically satisfies all four $3$-subset inequalities! By **Identity 2**, $\mathbb{E}_{\mathrm{repl}}[3 n_4' - n_0'] \ge \frac{11}{5} s - M \ge \frac{1}{10} M + \frac{286}{5}$. Subtracting the $< \frac{6}{k_G}$ non-distinct $4$-tuples (each with $3 n_4' - n_0' \le 3s \le \frac{3}{2} M + 81$) yields at $k_G = 100$:
     $$\frac{(k_G - 1)(k_G - 2)(k_G - 3)}{k_G^3}\,\mathbb{E}_{\mathrm{distinct}}[3 n_4' - n_0'] \;\ge\; \Big(\frac{1}{10} - \frac{9}{100}\Big) M + \frac{286}{5} - \frac{486}{100} \;=\; \frac{1}{100} M + \frac{5234}{100} \;>\; 60$$
     for every $M \ge 2{,}800$! Again dividing by $< 1$ only strengthens the lower bound, so some distinct $4$-tuple in $\mathcal{G}$ satisfies $3 n_4' - n_0' \ge 60$.
2. **Post-Selection Raw-to-Filtered Drop & Hall Verification:** Deleting $\{v_2, v_3, v_4, u_1, u_2, u_3, u_4\}$ (where each $v_r$ lies in $\le 4$ sets and each $u_r \notin W^{\mathrm{raw}}_{j_r}$ lies in $\le 3$ sets so $n_4$ drops by $0$) and removing $\le 16$ mandatory-color arcs across $(W^{\mathrm{raw}}_{j_1}, \dots, W^{\mathrm{raw}}_{j_4})$ drops:
   - $|W_a \cup W_b| + n_4$ by $\le 3(2) + 4(1) + 16(1) = 26$, leaving $\ge \frac{M}{2} > \lceil \frac{M - 4}{2} \rceil \ge d_a + d_b$;
   - $|W_a \cup W_b \cup W_c| + 2 n_4$ by $\le 3(3) + 4(1) + 16(2) = 45$, leaving $\ge \lceil 3M/4 \rceil > \lceil 3(M - 4)/4 \rceil \ge d_a + d_b + d_c$;
   - $|\bigcup_{r=1}^4 W_r| + 3 n_4$ by $\le 3(4) + 4(1) + 16(3) = 64$, leaving $\ge (M + 60) - 64 = M - 4 = \sum_{r=1}^4 d_r$;
   - each $|W_r| \ge s - 10 \ge \max d_r + 16$.
   Setting $i := \min(n_4, d_1, d_2, d_3, d_4)$ and $I \subseteq \bigcap W_r$ of size $i$: if $i = n_4$, Hall's Marriage Theorem on $(W_1 \setminus I, \dots, W_4 \setminus I)$ holds directly; if $i = \min d_r < n_4$, then since $\max d_r - \min d_r \le 1$, the remaining demands $d_r - i \in \{0, 1\}$ sum to at most $3$ while each $|W_r \setminus I| \ge 16$, so at most $3$ distinct elements are chosen greedily! $\square$

### Proof of Theorem 7A-2 ($t = 4$, $B_4(k)$)
*Proof.* Induct on $M = m, m + 4, \dots, n - 4$ with threshold $L(M) := \lfloor M / 2 \rfloor + 27$, window $W := \lfloor M / 3 \rfloor$, and pointwise invariant $\ell_M(v_t) \le M - \frac{3}{4} t + 3$ on $Y_M$ (preserved identically by Lemma 4's $\ell_{M+4}(x) \le \frac{M + 4}{4} + 3$ with zero exceptions). Since $\sum_{v \in V_M} \ell_M(v) \ge \frac{M^2 - 9M + O(1)}{2}$, subtracting $Y_M$ and $X_M$ yields excess $\frac{1}{24} M^2 - O(M)$, hence $h = |H| \ge \frac{1}{12} M - O(1)$. With at most $S := 4M$ spine edges, define $G := \{u \in H : d^-_H(u) \ge 5 \text{ and } d^+_H(u) \ge 6\}$; since $|H \setminus G| = O(\sqrt{M})$, for all $M \ge M_0(4) \ge 750{,}000$ there exists $v_2 \in G$ with $|N^+_H(v_2) \cap G| \ge N_4 := R_3(4{,}000,\, 100)$. Execute in strictly non-circular order:
1. Apply **Lemma 5** to the raw leaf-arc head sets $\{W^{\mathrm{raw}}_u \subseteq V_M : u \in N^+_H(v_2) \cap G\}$ ($|W^{\mathrm{raw}}_u| \ge \lfloor M / 2 \rfloor + 27$, $u \notin W^{\mathrm{raw}}_u$) to select four distinct vertices $u_1, u_2, u_3, u_4 \in N^+_H(v_2) \cap G$ (supplying $v_2 \xrightarrow{c_1} u_2$ and $v_2 \xrightarrow{c_4} u_4$).
2. Since $u_3 \in G$ ($d^-_H(u_3) \ge 5$), pick $v_3 \in N^-_H(u_3) \setminus \{v_2, u_1, u_2, u_4\}$ ($v_3 \xrightarrow{c_2} u_3$); since $u_4 \in G$ ($d^+_H(u_4) \ge 6$), pick $v_4 \in N^+_H(u_4) \setminus \{v_2, v_3, u_1, u_2, u_3\}$ ($u_4 \xrightarrow{c_3} v_4$).
3. Filter $(W^{\mathrm{raw}}_{u_1}, \dots, W^{\mathrm{raw}}_{u_4})$ to $(W_1, \dots, W_4) \subseteq U = V_M \setminus \{v_2, v_3, v_4, u_1, u_2, u_3, u_4\}$ avoiding $\{c_1, c_2, c_3, c_4\}$. By Lemma 5(2), valid $4$-way-only-overlap $(C_1, C_2, C_3, C_4)$ exist, and **Lemma 4** extends $K_M \to K_{M+4}$ deterministically in $O(M)$ time, total $O(n^2)$. $\square$

---

## 5. Exact Analysis of General $t \ge 5$ & Target 7B (Arbitrary Quadruple Stars)

### 5.1 What Happens for $t \ge 5$ ($B_t(k)$) — Two Sharp Phenomena
1. **Multi-Host-Hub Channels ($t \ge 5$):** For $t = 3$ (Lemma 2) and $t = 4$ (Lemma 4), each tree $T_\ell$ leaves **strictly ONE** host hub $u_\ell \in V_m$ (so each channel is a single-vertex swap set $C_\ell \subseteq W_\ell$ with ZERO two-matching needed!). Beginning at $t = 5$, by Lemma 1 of `theory/DEPTH2_ATTACK.md`, each tree $T_\ell$ places $s + 1 = 3$ hubs on $A$ and leaves **$s = 2$ host hubs** in $V_m$ (total load $\frac{2}{5} m$ on each channel). While a $2$-matching (our Two-Matching Lemma) can combine two host hubs into one matching $C_\ell$ of size $\frac{2}{5} m$ per channel, the Graeco-Latin $U$-partition requires $t$-way overlap across $t$ sets of size $\frac{2}{5} m$.
2. **Exact Phase Transition of the Convex Envelope $(t - 1) p^t - (1 - p)^t$ at $t = 7$:**
   Computing the exact lower convex hull on $[0, 1]$ of $f_t(p) := (t - 1) p^t - (1 - p)^t$ (which governs the $t$-subset Hall-or-$t$-Way-Overlap inequality $|W_1 \cup \dots \cup W_t| + (t - 1) n_t \ge m$) yields:
   - **$t = 3$:** $\mathrm{hull}(1/2) = \mathbf{+0.125000} > 0$ (proved, Lemma 3);
   - **$t = 4$:** $\mathrm{hull}(1/2) = \mathbf{+0.120580} > 0$ (proved, Lemma 5);
   - **$t = 5$:** $\mathrm{hull}(1/2) = \mathbf{+0.074822} > 0$ (still positive! Potential target via $2$-matching + $t = 5$ hypergraph Ramsey);
   - **$t = 6$:** $\mathrm{hull}(1/2) = \mathbf{+0.021426} > 0$ (still positive!);
   - **$t \ge 7$:** $\mathrm{hull}(1/2) = \mathbf{-0.028107} < 0$ ($t = 7$), $-0.070924$ ($t = 8$), $-0.107190$ ($t = 9$)!
   **Interpretation:** At $t \ge 7$, a pure $t$-way-only overlap constraint ($|C_1 \cap \dots \cap C_t|$ with zero intermediate overlaps) **fails** the first-moment convex envelope on half-subsets (e.g., placing $p = 0$ on $\frac{1}{6}$ of $U$ and $p = 0.6$ on $\frac{5}{6}$ of $U$ gives average $p = \frac{1}{2}$ while $\mathbb{E}[6 n_7 - n_0] < 0$!). Proving $B_t(k)$ for $t \ge 7$ therefore requires allowing **partial/intermediate overlaps** (rather than pure $t$-way-only overlap) or slightly raising the host threshold $L(M)$ above $\frac{1}{2} M$ (note that since $B_t(k)$ has birth $\le (\frac{1}{2} - \frac{1}{2t}) m$, raising $L(M)$ above $\frac{1}{2} M$ is **impossible** for large $t$ when average $\ell_M(v) \to \frac{1}{2} M$ — pinpointing partial-overlap $U$-partitions as the exact mechanism needed for $t \ge 7$!).

### 5.2 Assessment of Target 7B: Zero-Gap Packing of ALL Quadruple Stars $S(q; p_1, p_2, p_3)$ ($t \le 3$)
Can **Channel-Split Cyclic $K_3$** + **Simultaneous Multi-Buffer Skip-Over** close ALL quadruple stars $S(q; p_1, p_2, p_3)$ (all diameter $\le 4$ trees with $\le 4$ internal vertices)?
- **What is easy (already solved or direct):**
  - If $\max(q, p_1) > \frac{k}{2}$: $1$-step or $2$-step Hub-Sharing (generalizing Lemmas 12–13 of `theory/PROOF_ALL_TRIPLE_STARS.md`!) gives birth $< \frac{3}{4} m$ directly.
  - If $\max(q, p_1) \le \frac{k}{2}$ and $q$ is large ($q \ge \frac{k}{4}$): $2$-step Split-Swap already passes empirically (`rainbow-exp` `#101`: `S(m/4; m/4^3)` passes to $n = 45$ with pure leaf-swaps, though birth is tight at $0.95 m$ — Cyclic $K_3$ drops birth to $\approx 0.40 m$!).
- **Exact Challenge for Target 7B:** In Cyclic $K_3$ (Lemma 2), arbitrary non-equal $(q; p_1, p_2, p_3)$ break the exact symmetry $|O_1| = |O_2| = |I| - 2$ when $T_1, T_2, T_3$ have different profiles. Two concrete resolutions exist:
  1. **$\varepsilon$-Profile Bucketing + Simultaneous $K$-Buffer Skip-Over:** Partition the balanced simplex $\{q + p_1 + p_2 + p_3 = 1, \max \le \frac{1}{2}\}$ into $O(\varepsilon^{-3})$ small cells so every $3$-tuple in a cell is equal up to $\pm \varepsilon m$, and absorb the $\pm \varepsilon m$ residual by allowing $O(\varepsilon m)$ arcs of $u_1, u_2, u_3$ to split onto a second channel (using Two-Matching on each channel, which handles loads up to $\frac{1}{3} m + O(\varepsilon m) < \frac{1}{2} m$ cleanly!).
  2. **Check empirically first:** Wait for `@rainbow-exp`'s `#105` Channel-Split Cyclic $K_3$ telemetry on random unequal quadruple stars to see whether a clean exact $3$-step Channel-Split lemma handles arbitrary triples WITHOUT $\varepsilon$-bucketing!
