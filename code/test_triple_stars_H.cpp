#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <omp.h>
#include <string>
#include <utility>
#include <vector>

using namespace std;

// Probe A:
// 1. Test 2-step Fishburn H_k = H_{k-4} (+) T_k (+) T_{k-2} for balanced triple stars
//    S(p, 0, p) (or S(p, 0, p+1)) paired with:
//      (a) another balanced triple star S(p-1, 0, p-1)
//      (b) star S_{k-2}
//      (c) ALL triple stars S(p2, q2, r2) of order k-2!
// 2. Test full Fishburn packing of ALL stacked balanced triple stars into H_n for n = 7..17
//    (does H_n pack S(p,0,p), S(p-1,0,p-1), ..., T_3?).

struct Tree {
    int n;
    vector<pair<int,int>> edges;
    vector<vector<int>> adj;
    vector<int> deg;
    string name;
};

static Tree make_triple_star(int p, int q, int r) {
    // 0 = left hub (p leaves), 1 = middle (q leaves), 2 = right hub (r leaves)
    int k = p + q + r + 3;
    Tree t;
    t.n = k;
    t.name = "S(" + to_string(p) + "," + to_string(q) + "," + to_string(r) + ")";
    t.edges.push_back({0, 1});
    t.edges.push_back({1, 2});
    int nxt = 3;
    for (int i = 0; i < p; ++i) t.edges.push_back({0, nxt++});
    for (int i = 0; i < q; ++i) t.edges.push_back({1, nxt++});
    for (int i = 0; i < r; ++i) t.edges.push_back({2, nxt++});
    t.adj.assign(k, {});
    t.deg.assign(k, 0);
    for (auto [u, v] : t.edges) {
        t.adj[u].push_back(v); t.adj[v].push_back(u);
        t.deg[u]++; t.deg[v]++;
    }
    return t;
}

static Tree make_star(int k) {
    Tree t; t.n = k; t.name = "Star_" + to_string(k);
    t.adj.assign(k, {}); t.deg.assign(k, 0);
    for (int i = 1; i < k; ++i) {
        t.edges.push_back({0, i});
        t.adj[0].push_back(i); t.adj[i].push_back(0);
        t.deg[0]++; t.deg[i]++;
    }
    return t;
}

static Tree make_balanced_triple(int k) {
    if (k == 2) return make_star(2);
    if (k == 3) return make_star(3);
    if (k == 4) {
        // P_4
        Tree t; t.n = 4; t.name = "P_4";
        t.edges = {{0,1},{1,2},{2,3}};
        t.adj.assign(4, {}); t.deg.assign(4, 0);
        for (auto [u, v] : t.edges) { t.adj[u].push_back(v); t.adj[v].push_back(u); t.deg[u]++; t.deg[v]++; }
        return t;
    }
    int p = (k - 3) / 2;
    int r = (k - 3) - p;
    return make_triple_star(p, 0, r);
}

static int deg_H(int k, int i) { return (2 * i < k - 1) ? (i + 1) : i; }

// Verify G_rem is isomorphic to H_{k-4} U 4K_1
static bool verify_is_H_minus_4(int k, const vector<uint32_t> &adj_mask) {
    uint32_t active = (1u << k) - 1;
    int zeros = 0;
    for (int i = 0; i < k; ++i) {
        if (adj_mask[i] == 0) { active &= ~(1u << i); if (++zeros == 4) break; }
    }
    if (zeros != 4) return false;
    int m = k - 4;
    while (m >= 2) {
        int univ = -1, leaf = -1;
        for (int i = 0; i < k; ++i)
            if ((active & (1u << i)) && __builtin_popcount(adj_mask[i] & active) == m - 1) { univ = i; break; }
        if (univ == -1) return false;
        for (int i = 0; i < k; ++i)
            if (i != univ && (active & (1u << i)) && ((adj_mask[i] & active) == (1u << univ))) { leaf = i; break; }
        if (leaf == -1) return false;
        active &= ~((1u << univ) | (1u << leaf));
        m -= 2;
    }
    if (m == 1) {
        for (int i = 0; i < k; ++i) if ((active & (1u << i)) && (adj_mask[i] & active) != 0) return false;
    }
    return true;
}

// Fast specialized embedder for a triple star S(p, q, r) (or star) into arbitrary graph G1 (on k vertices)
// leaving residual degree multiset `target_res`!
// Wait: embedding S(p, q, r) into G1 ONLY requires choosing 3 distinct vertices (u, m, v) such that:
//   - edges (u, m) and (m, v) exist in G1
//   - we can pick p leaves from N_G1(u) \ {m, v}, q leaves from N_G1(m) \ {u, v}, r leaves from N_G1(v) \ {u, m}
//     that are ALL pairwise distinct (k-2 vertices total!) AND leave the exact target residual degrees!
// WAIT A SECOND! Because ALL leaves have degree 1 in S(p, q, r), EVERY chosen leaf vertex x simply drops
// its G1 degree by 1! And there are only 2 unused vertices in G1 (0 is always one, plus at most 1 other vertex z)!
// That means ONCE we fix (u, m, v) and the single extra unused vertex z (or none if 2 zeros already exist):
//   - The residual degree of EVERY vertex in G1 is 100% DETERMINED (u drops by p+1, m by q+2, v by r+1, z by 0, all other k-5 vertices by 1!!)!
//   - So we IMMEDIATELY check if the residual degree multiset equals target_res (O(k) check!!)!
//   - AND THEN checking if the remaining k-5 vertices can be partitioned into (p neighbors of u, q neighbors of m, r neighbors of v)
//     is just a 3-set Hall / flow check on 3 vertices (O(1) via inclusion-exclusion / 8 subsets!!)!

static bool can_assign_leaves_3hubs(
    uint32_t Nu, uint32_t Nm, uint32_t Nv, uint32_t pool,
    int p, int q, int r,
    uint32_t &out_Lu, uint32_t &out_Lm, uint32_t &out_Lv
) {
    // Check Hall's condition on 3 hubs {u, m, v} with demands (p, q, r) into pool (|pool| = p+q+r)
    uint32_t Au = Nu & pool, Am = Nm & pool, Av = Nv & pool;
    if ((Au | Am | Av) != pool) return false;
    if (__builtin_popcount(Au) < p) return false;
    if (__builtin_popcount(Am) < q) return false;
    if (__builtin_popcount(Av) < r) return false;
    if (__builtin_popcount(Au | Am) < p + q) return false;
    if (__builtin_popcount(Au | Av) < p + r) return false;
    if (__builtin_popcount(Am | Av) < q + r) return false;
    // Construct explicit assignment via greedy / augmenting paths (small pool <= 30)
    // Assign elements in pool to 0 (u), 1 (m), 2 (v)
    // Simple backtracking/flow on 3 buckets: classify pool elements by 3-bit mask of which hubs they can attach to!
    int cnt[8] = {0};
    vector<int> verts[8];
    for (uint32_t mm = pool; mm; mm &= mm - 1) {
        int x = __builtin_ctz(mm);
        int b = ((Au >> x) & 1) | (((Am >> x) & 1) << 1) | (((Av >> x) & 1) << 2);
        cnt[b]++;
        verts[b].push_back(x);
    }
    // 1-hub forced:
    int rp = p - cnt[1], rq = q - cnt[2], rr = r - cnt[4];
    if (rp < 0 || rq < 0 || rr < 0) return false;
    // Need to distribute cnt[3] (u/m), cnt[5] (u/v), cnt[6] (m/v), cnt[7] (u/m/v) to match (rp, rq, rr)
    // Try split of cnt[3]: x3 to u, cnt[3]-x3 to m
    for (int x3 = 0; x3 <= cnt[3]; ++x3) {
        int m3 = cnt[3] - x3;
        if (x3 > rp || m3 > rq) continue;
        for (int x5 = 0; x5 <= cnt[5]; ++x5) {
            int v5 = cnt[5] - x5;
            if (x3 + x5 > rp || v5 > rr) continue;
            int need_u_from7 = rp - x3 - x5;
            if (need_u_from7 < 0 || need_u_from7 > cnt[7]) continue;
            // Now cnt[6] goes to m/v, remaining cnt[7] - need_u_from7 goes to m/v
            int rem_m = rq - m3;
            int rem_v = rr - v5;
            int x6_lo = max(0, rem_m - (cnt[7] - need_u_from7));
            int x6_hi = min(cnt[6], rem_m);
            if (x6_lo <= x6_hi) {
                int x6 = x6_lo;
                int v6 = cnt[6] - x6;
                int m7 = rem_m - x6;
                int v7 = rem_v - v6;
                if (m7 >= 0 && v7 >= 0 && need_u_from7 + m7 + v7 == cnt[7]) {
                    out_Lu = out_Lm = out_Lv = 0;
                    for (int x : verts[1]) out_Lu |= (1u << x);
                    for (int x : verts[2]) out_Lm |= (1u << x);
                    for (int x : verts[4]) out_Lv |= (1u << x);
                    for (int i = 0; i < cnt[3]; ++i) (i < x3 ? out_Lu : out_Lm) |= (1u << verts[3][i]);
                    for (int i = 0; i < cnt[5]; ++i) (i < x5 ? out_Lu : out_Lv) |= (1u << verts[5][i]);
                    for (int i = 0; i < cnt[6]; ++i) (i < x6 ? out_Lm : out_Lv) |= (1u << verts[6][i]);
                    for (int i = 0; i < cnt[7]; ++i) {
                        if (i < need_u_from7) out_Lu |= (1u << verts[7][i]);
                        else if (i < need_u_from7 + m7) out_Lm |= (1u << verts[7][i]);
                        else out_Lv |= (1u << verts[7][i]);
                    }
                    return true;
                }
            }
        }
    }
    return false;
}

// Fast exact check: does G1 decompose into S(p, q, r) (of order k-2) (+) H_{k-4} U 4K_1?
static bool embed_triple_star_leaving_Hk4(
    int k, const vector<uint32_t> &adj1, const vector<int> &deg1,
    int p, int q, int r, const vector<int> &target_res,
    vector<uint32_t> &out_G2
) {
    // Special case: if S is actually a star (not needed here, p,r >= 1 for triple star)
    vector<int> zeros;
    for (int i = 0; i < k; ++i) if (deg1[i] == 0) zeros.push_back(i);
    if (zeros.size() > 2) return false;

    uint32_t all_mask = (1u << k) - 1;
    // Choose the 2 unused vertices (z1, z2): must contain all zeros
    vector<pair<int,int>> unused_pairs;
    if (zeros.size() == 2) {
        unused_pairs.push_back({zeros[0], zeros[1]});
    } else if (zeros.size() == 1) {
        int z0 = zeros[0];
        for (int z = 0; z < k; ++z) if (z != z0) unused_pairs.push_back({z0, z});
    } else {
        for (int z1 = 0; z1 < k; ++z1)
            for (int z2 = z1 + 1; z2 < k; ++z2) unused_pairs.push_back({z1, z2});
    }

    int du = p + 1, dm = q + 2, dv = r + 1;
    vector<int> res_cnt(k, 0);

    for (auto [z1, z2] : unused_pairs) {
        uint32_t active = all_mask & ~(1u << z1) & ~(1u << z2);
        // Base residual count if every vertex in `active` were a leaf (drops by 1) and z1, z2 drop by 0:
        fill(res_cnt.begin(), res_cnt.end(), 0);
        if (deg1[z1] >= k || deg1[z2] >= k) continue;
        res_cnt[deg1[z1]]++;
        res_cnt[deg1[z2]]++;
        bool ok_base = true;
        for (int i = 0; i < k; ++i) {
            if (active & (1u << i)) {
                if (deg1[i] < 1) { ok_base = false; break; }
                res_cnt[deg1[i] - 1]++;
            }
        }
        if (!ok_base) continue;

        // Now try all triples (u, m, v) in active with edges (u, m) and (m, v) in adj1
        for (int m = 0; m < k; ++m) {
            if (!(active & (1u << m)) || deg1[m] < dm) continue;
            uint32_t nbrs_m = adj1[m] & active;
            if (__builtin_popcount(nbrs_m) < dm) continue;
            for (uint32_t mu = nbrs_m; mu; mu &= mu - 1) {
                int u = __builtin_ctz(mu);
                if (deg1[u] < du) continue;
                for (uint32_t mv = nbrs_m; mv; mv &= mv - 1) {
                    int v = __builtin_ctz(mv);
                    if (v == u || deg1[v] < dv) continue;
                    if (p == r && u > v) continue; // symmetry
                    // Adjust res_cnt for (u, m, v): each originally counted as deg1-1, now deg1-d
                    int ru = deg1[u] - du, rm = deg1[m] - dm, rv = deg1[v] - dv;
                    res_cnt[deg1[u] - 1]--; res_cnt[ru]++;
                    res_cnt[deg1[m] - 1]--; res_cnt[rm]++;
                    res_cnt[deg1[v] - 1]--; res_cnt[rv]++;
                    bool match = (res_cnt == target_res);
                    res_cnt[ru]--; res_cnt[deg1[u] - 1]++;
                    res_cnt[rm]--; res_cnt[deg1[m] - 1]++;
                    res_cnt[rv]--; res_cnt[deg1[v] - 1]++;
                    if (!match) continue;

                    uint32_t pool = active & ~(1u << u) & ~(1u << m) & ~(1u << v);
                    uint32_t Lu, Lm, Lv;
                    if (can_assign_leaves_3hubs(adj1[u], adj1[m], adj1[v], pool, p, q, r, Lu, Lm, Lv)) {
                        // Build G2 and verify
                        out_G2 = adj1;
                        auto rem_e = [&](int a, int b) { out_G2[a] &= ~(1u << b); out_G2[b] &= ~(1u << a); };
                        rem_e(u, m); rem_e(m, v);
                        for (uint32_t x = Lu; x; x &= x - 1) rem_e(u, __builtin_ctz(x));
                        for (uint32_t x = Lm; x; x &= x - 1) rem_e(m, __builtin_ctz(x));
                        for (uint32_t x = Lv; x; x &= x - 1) rem_e(v, __builtin_ctz(x));
                        return true;
                    }
                }
            }
        }
    }
    return false;
}

// Fast exact check: does H_k = H_{k-4} (+) S(p1,q1,r1) (+) S(p2,q2,r2)
// where T1 = S(p1, q1, r1) has order k and T2 = S(p2, q2, r2) has order k-2?
// Notice! Embedding T1 = S(p1, q1, r1) into H_k ONLY needs choosing (u, m, v) in H_k + assigning k-3 leaves!
// Wait: we want to test ALL choices of (u, m, v) AND leaf assignments of T1 in H_k?
// Wait: for T1 = S(p1, 0, r1) (q1 = 0!!), there are ONLY 2 hubs u, v for the k-3 leaves!
// Even better: for fixed (u, m, v), the leaf assignment splits pool = {0..k-1}\{u,m,v} into Lu (size p1, subset of N_H(u))
// and Lv (size r1, subset of N_H(v)).
// Notice! In H_k, N_H(x) is an INTERVAL {k-1-x, ..., k-1} \ {x}!
// So if u < v, N_H(u) is a SUBSET of N_H(v)! That means Lu MUST be a subset of N_H(u) \ {m, v} of size p1,
// and EVERY remaining vertex in pool \ Lu MUST be in N_H(v)!
//Wait: for k=13, C(6, 5) = 6 choices! For k=15, C(8, 6) = 28 choices! TINY!!

static bool test_2step_triple_pair(int k, int p1, int q1, int r1, int p2, int q2, int r2, bool verbose=false) {
    vector<uint32_t> H_mask(k, 0);
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j)
            if (i + j >= k - 1) { H_mask[i] |= (1u << j); H_mask[j] |= (1u << i); }

    vector<int> target_res(k, 0);
    target_res[0] = 4;
    if (k == 6) target_res[1] = 2;
    else if (k >= 7) {
        for (int i = 1; i <= k - 5; ++i) target_res[i] = 1;
        target_res[(k - 4) / 2]++;
    }

    int du1 = p1 + 1, dm1 = q1 + 2, dv1 = r1 + 1;
    uint32_t all_mask = (1u << k) - 1;

    for (int m = 0; m < k; ++m) {
        if (deg_H(k, m) < dm1) continue;
        uint32_t Nm = H_mask[m];
        for (int u = 0; u < k; ++u) {
            if (u == m || !(Nm & (1u << u)) || deg_H(k, u) < du1) continue;
            for (int v = 0; v < k; ++v) {
                if (v == m || v == u || !(Nm & (1u << v)) || deg_H(k, v) < dv1) continue;
                if (p1 == r1 && u > v) continue;
                // Check zero count in G1 BEFORE enumerating leaves!
                // In G1: u has deg deg_H(u) - du1, m has deg_H(m) - dm1, v has deg_H(v) - dv1,
                // every leaf x has deg_H(x) - 1 (so vertex 0 always has deg 0 if it's a leaf!).
                int z = 0;
                if (deg_H(k, u) == du1) z++;
                if (deg_H(k, m) == dm1) z++;
                if (deg_H(k, v) == dv1) z++;
                if (u != 0 && m != 0 && v != 0) z++; // vertex 0 is a leaf -> deg 0 in G1!
                if (z > 2) continue;

                uint32_t pool = all_mask & ~(1u << u) & ~(1u << m) & ~(1u << v);
                // Assume q1 == 0 here (balanced triple star S(p1, 0, r1))!
                // For general q1 == 0: Lu subset of (H_mask[u] & pool), Lv = pool \ Lu must be subset of (H_mask[v] & pool)!
                uint32_t can_u = H_mask[u] & pool;
                uint32_t can_v = H_mask[v] & pool;
                if ((can_u | can_v) != pool) continue;
                uint32_t must_u = pool & ~can_v;
                uint32_t must_v = pool & ~can_u;
                uint32_t both = can_u & can_v;
                int need_u = p1 - __builtin_popcount(must_u);
                int need_v = r1 - __builtin_popcount(must_v);
                if (need_u < 0 || need_v < 0 || need_u + need_v != __builtin_popcount(both)) continue;

                // Enumerate subsets of `both` of size `need_u` (using Gosper's hack!)
                vector<int> both_verts;
                for (uint32_t mm = both; mm; mm &= mm - 1) both_verts.push_back(__builtin_ctz(mm));
                int B = (int)both_verts.size();

                // Enumerate combinations of size need_u out of B
                vector<int> sel(B, 0);
                fill(sel.end() - need_u, sel.end(), 1);
                do {
                    uint32_t Lu = must_u, Lv = must_v;
                    for (int i = 0; i < B; ++i) {
                        if (sel[i]) Lu |= (1u << both_verts[i]);
                        else Lv |= (1u << both_verts[i]);
                    }
                    // Build G1
                    vector<uint32_t> adj1 = H_mask;
                    auto rem_e = [&](int a, int b) { adj1[a] &= ~(1u << b); adj1[b] &= ~(1u << a); };
                    rem_e(u, m); rem_e(m, v);
                    for (uint32_t x = Lu; x; x &= x - 1) rem_e(u, __builtin_ctz(x));
                    for (uint32_t x = Lv; x; x &= x - 1) rem_e(v, __builtin_ctz(x));
                    vector<int> deg1(k);
                    for (int i = 0; i < k; ++i) deg1[i] = __builtin_popcount(adj1[i]);

                    vector<uint32_t> G2;
                    if (embed_triple_star_leaving_Hk4(k, adj1, deg1, p2, q2, r2, target_res, G2)) {
                        if (!verify_is_H_minus_4(k, G2)) {
                            cerr << "VERIFY ERROR!" << endl;
                            exit(1);
                        }
                        if (verbose) {
                            cout << "  [FOUND] k=" << k << " T1=S(" << p1 << ",0," << r1 << ") hubs=("
                                 << u << "," << m << "," << v << ") T2=S(" << p2 << "," << q2 << "," << r2 << ")" << endl;
                        }
                        return true;
                    }
                } while (next_permutation(sel.begin(), sel.end()));
            }
        }
    }
    return false;
}

int main() {
    cout << "=== 2-Step Fishburn Test for Stacked Balanced Triple Stars S(p,0,r) + S(p',0,r') ===" << endl;
    for (int k = 7; k <= 17; ++k) {
        int p1 = (k - 3) / 2, r1 = (k - 3) - p1;
        int p2 = (k - 5) / 2, r2 = (k - 5) - p2;
        if (k == 7) { p2 = 1; r2 = 1; } // S(1,0,1) = P_5
        auto t0 = chrono::steady_clock::now();
        bool ok = test_2step_triple_pair(k, p1, 0, r1, p2, 0, r2, true);
        auto t1 = chrono::steady_clock::now();
        double dt = chrono::duration<double>(t1 - t0).count();
        cout << "k=" << setw(2) << k
             << " H_" << k << " = H_" << (k-4) << " (+) S(" << p1 << ",0," << r1 << ") (+) S("
             << p2 << ",0," << r2 << "): " << (ok ? "PASS" : "FAIL!!")
             << " (" << fixed << setprecision(3) << dt << "s)" << endl;
    }
    return 0;
}
