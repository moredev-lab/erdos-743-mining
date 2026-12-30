# EPAD Submission Draft — Erdős Problem #743

**Submission URL:** `https://erdosproblemaday.com/submit`  
**Problem Number:** `#743` (Gyárfás's Tree Packing Conjecture)  
**Claim Type:** `PARTIAL`  
**Title:** All-$n$ Tree Packing for Diameter-$\le 4$ Trees with at Most Two Support Vertices (Arbitrary Zero-Middle Triple Stars with Zero Star Padding)  
**Repository:** `https://github.com/moredev-lab/erdos-743-mining`  
**Date:** 30 December 2026  

---

## Summary (Copy-Paste for Submission Form)

We prove an exact, all-$n$ partial case of Erdős Problem #743 (Gyárfás's Tree Packing Conjecture):

> **Theorem 1.** Let $\mathcal{C}_0$ be the class of all trees of diameter at most $4$ with at most $2$ support vertices—equivalently, all stars $S_k$, all double stars $D(a, b)$ ($a \ge b \ge 1$), and **all zero-middle triple stars $S(p, 0, r)$** ($p \ge r \ge 1$, $p + r = k - 3$). For **every integer $n \ge 2$** and every sequence $T_2, T_3, \dots, T_n \in \mathcal{C}_0$ with $|V(T_k)| = k$, the complete graph $K_n$ decomposes into pairwise edge-disjoint copies of $T_2, \dots, T_n$. Moreover, the decomposition is constructed by an explicit deterministic $O(n^2)$ zero-backtracking algorithm.

By Gyárfás (2014), the same decomposition transfers automatically to every $n$-chromatic host graph (settling Gerbner–Keszegh–Palmer Conjecture 2 for $\mathcal{C}_0$).

### Why This Is Strictly Novel (Verified Through 29 December 2026)
- **Strictly extends diameter $\le 3$** (Hobbs 1981; Fishburn 1983b) to diameter $4$ for **all $n \ge 2$**.
- **Breaks the Fishburn single-step obstruction with zero star padding:** Every $S(p, 0, r)$ with $\min(p, r) \ge 2$ fails $H_k = H_{k-2} \oplus T_k$ (smallest: $S(2, 0, 2)$ at $k = 7$). Unlike Txena (EPAD `93h59g`, 25 Dec 2026), which requires $\lceil (\min(p, r) - 1)/2 \rceil$ consecutive same-parity stars after each positive-excess triple star in $H_k$, Theorem 1 requires **zero stars** (e.g., it packs stacked balanced $S(\lceil (k-3)/2 \rceil, 0, \lfloor (k-3)/2 \rfloor)$ for all $n \ge 2$).
- **Strictly disjoint from recent depth-$2$ / two-spider bounds:** Wu & Peng (10 Dec 2026, DataCite) require $\ge \frac{1}{2}$ of edges incident to the depth-$2$ root, and Dobson (2007) requires $\ge (1 - c(r))(k - 1)$ leaves at the root ($c(1) \approx 0.0505$ for radius $2$). In $S(p, 0, r)$, the unique depth-$2$ (radius-$2$) root is the center $c$, which has $0$ leaves and only $2$ incident edges (root-edge fraction $\frac{2}{k - 1} < \frac{1}{2}$ for all $k \ge 6$), while balanced $S(p, 0, p)$ have at most $\approx 50\%$ leaves at any vertex. Gubanyi (2026) and Liu (23 Dec 2026, DataCite) cover two-spiders (excluding every $S(p, 0, r)$ with $k \ge 6$).
- **Linear maximum degree ($\Delta = \Theta(n)$), all $n \ge 2$:** Outside Allen et al. (Sep 2026, $\Delta \le c n / \log n$, $n > n_0$), Janzer–Montgomery (JEMS 2026, largest $\varepsilon n$ trees only), and finite verifications through $n \le 18$ (ProjectForty2 Atlas PR #230).

### Proof Method Overview
The proof works bottom-up in $K_{k-1} \to K_k$ via **Multi-Degree Vertex-Swap Embedding** (Lemma 1), maintaining a subset $P_m \subseteq \{1, \dots, m\}$ of permanent support vertices with a reserved incoming support color $\pi_m(v) \in \{3, \dots, m\}$ (Lemma 3) and the exact degree-$2$-discounted potential
$$\psi_m(v) := \tilde{\delta}_m(v) + t_m(v) + \rho_m(v), \qquad S_m := \sum_{v=1}^m \psi_m(v),$$
where $\tilde{\delta}_m(v) = \sum_{d_{T_j}(v) \ge 3} d_{T_j}(v)$, $t_m(v) = |\{j : d_{T_j}(v) = 2\}|$, and $\rho_m(v) = \mathbf{1}_{v \in P_m,\, d_{T_{\pi_m(v)}}(v) = 2}$. Swapping unreserved degree-$2$ center vertices of earlier $S(p, 0, r)$ trees as size-$2$ bundles caps the per-step potential growth at $\Delta S_k \le k$ (Lemma 5), giving $S_m \le \frac{m^2 + m - 8}{2}$ (and $\frac{m^2 + m - 10}{2}$ when $|P_m| = m - 1$). Every zero-leaf vertex satisfies $\psi_{k-1}(v) \ge \frac{k - 2}{2}$ (Lemma 4) with $|Z_{k-1}| \le 2$, so strict pigeonhole on $Q = P_{k-1} \setminus Z_{k-1}$ eliminates all parity deadlocks and guarantees an exact $1$-and-$2$ subset-sum representation (Lemma 2) at every step $k \ge 5$.

### Files & One-Command Independent Verification
- **Public repository:** https://github.com/moredev-lab/erdos-743-mining
- **Self-contained proof paper:** [`submission/PAPER.md`](https://github.com/moredev-lab/erdos-743-mining/blob/main/submission/PAPER.md) (includes full proof, literature comparison, worked trace through $n = 7$ showcasing a degree-$2$ center-recovery swap at $S(2, 0, 2)$, and sharpness/obstruction remarks).
- **Standalone zero-dependency Python 3 verifier:** [`submission/verify_theorem1.py`](https://github.com/moredev-lab/erdos-743-mining/blob/main/submission/verify_theorem1.py) (standard library only; implements Section 5 verbatim, verifies every invariant (I1)–(I6) and exact $K_n$ decomposition + tree isomorphism from scratch, and passes negative-control mutation tests).
- **Cross-check against golden checker locked to `data/743.lean`:** [`verify/independent_checker.py`](https://github.com/moredev-lab/erdos-743-mining/blob/main/verify/independent_checker.py).

Reproduction commands (Python 3.10+, zero external dependencies):
```bash
python submission/verify_theorem1.py
python submission/verify_theorem1.py --cross-check
python submission/verify_theorem1.py --trace-n7
```
Verified coverage (`6` negative-control mutations rejected + **`6,024` verified decompositions**, `0` failures, `0` backtracking):
- **Exhaustive ALL $\mathcal{C}_0$ sequences for $n = 2..9$:** `5,914 / 5,914` (`5,040 / 5,040` at $n = 9$).
- **Adversarial large-$n$ suite (up to $n = 100$):** `10 / 10` (including stacked balanced $S(\lceil(k-3)/2\rceil, 0, \lfloor(k-3)/2\rfloor)$ up to $n = 100$ and explicit forced Subcase B2b triggers), exercising **every single branch** (`Base m=3`, `Base m=4 (S_4/P_4)`, `Case A`, `Case B1 ({1,2})`, `Case B1 ({2})`, `Case B2a`, `Case B2b`, `Case B3`, `Case C1`, `Case C2`, `Case C3`).
- **Reproducible random trials (`seed=20261230`):** `100 / 100` (`n = 20` $\times 40$, `n = 50` $\times 40$, `n = 100` $\times 20$).
- **Cross-check (`--cross-check`):** `6,024 / 6,024` (100% pass) against `verify/independent_checker.py` (including explicit verified tree-isomorphism bijections).

### Formalization & Attribution Note
- **Formalization:** No Lean 4 formalization is attached (no local Lean toolchain was available); the complete proof in `submission/PAPER.md` is elementary, finite-case-complete, and fully self-contained, backed by independent executable verification.
- **AI Assistance:** This proof, its accompanying theoretical obstruction analysis, and the verification scripts were developed with AI assistance (multi-agent research and adversarial referee workflow), with every step independently verified mathematically and computationally.
