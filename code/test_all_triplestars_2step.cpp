#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <omp.h>
#include <string>
#include <utility>
#include <vector>

using namespace std;

// Exhaustively test 2-step Fishburn H_k = H_{k-4} (+) T_1 (+) T_2
// where T_1 is ANY triple star S(p1, q1, r1) of order k with excess e1 >= 1,
// and T_2 is ANY tree with <= 3 internal vertices (star, double star, or triple star) of order k-2!

static int deg_H(int k, int i) { return (2 * i < k - 1) ? (i + 1) : i; }

struct Tree3Int {
    int k;
    int type; // 0 = star, 1 = double star D(a, b) (a<=b, a+b=k-2), 2 = triple star S(p, q, r) (p<=r, p+q+r=k-3)
    int p, q, r;
    int excess;
    string name;
};

static vector<Tree3Int> gen_all_le3_internal(int k) {
    vector<Tree3Int> res;
    // Star (1 internal vertex for k>=3)
    res.push_back({k, 0, k - 1, 0, 0, 0, "Star_" + to_string(k)});
    // Double stars (2 internal vertices, a >= 1, b >= 1, a <= b, a+b = k-2)
    for (int a = 1; 2 * a <= k - 2; ++a) {
        int b = (k - 2) - a;
        res.push_back({k, 1, a, 0, b, 0, "D(" + to_string(a) + "," + to_string(b) + ")"});
    }
    // Triple stars (3 internal vertices, p >= 1, r >= 1, q >= 0, p <= r, p+q+r = k-3)
    for (int q = 0; q <= k - 5; ++q) {
        int rem = (k - 3) - q;
        for (int p = 1; 2 * p <= rem; ++p) {
            int r = rem - p;
            int ex = max(0, min(p, r) - q - 1);
            res.push_back({k, 2, p, q, r, ex, "S(" + to_string(p) + "," + to_string(q) + "," + to_string(r) + ")"});
        }
    }
    return res;
}

static bool can_assign_leaves_3hubs(
    uint32_t Nu, uint32_t Nm, uint32_t Nv, uint32_t pool,
    int p, int q, int r
) {
    uint32_t Au = Nu & pool, Am = Nm & pool, Av = Nv & pool;
    if ((Au | Am | Av) != pool) return false;
    if (__builtin_popcount(Au) < p) return false;
    if (__builtin_popcount(Am) < q) return false;
    if (__builtin_popcount(Av) < r) return false;
    if (__builtin_popcount(Au | Am) < p + q) return false;
    if (__builtin_popcount(Au | Av) < p + r) return false;
    if (__builtin_popcount(Am | Av) < q + r) return false;
    return true; // Hall's condition is BOTH necessary and sufficient for 3 hubs!
}

static bool can_assign_leaves_2hubs(uint32_t Nu, uint32_t Nv, uint32_t pool, int a, int b) {
    uint32_t Au = Nu & pool, Av = Nv & pool;
    if ((Au | Av) != pool) return false;
    if (__builtin_popcount(Au) < a) return false;
    if (__builtin_popcount(Av) < b) return false;
    return true;
}

// Check if G1 (k vertices) decomposes into T2 (order k-2, <=3 internal verts) (+) H_{k-4} U 4K_1
static bool embed_T2_into_G1(
    int k, const vector<uint32_t> &adj1, const vector<int> &deg1,
    const Tree3Int &t2, const vector<int> &target_res
) {
    vector<int> zeros;
    for (int i = 0; i < k; ++i) if (deg1[i] == 0) zeros.push_back(i);
    if (zeros.size() > 2) return false;

    uint32_t all_mask = (1u << k) - 1;
    vector<pair<int,int>> unused_pairs;
    if (zeros.size() == 2) unused_pairs.push_back({zeros[0], zeros[1]});
    else if (zeros.size() == 1) {
        int z0 = zeros[0];
        for (int z = 0; z < k; ++z) if (z != z0) unused_pairs.push_back({z0, z});
    } else {
        for (int z1 = 0; z1 < k; ++z1)
            for (int z2 = z1 + 1; z2 < k; ++z2) unused_pairs.push_back({z1, z2});
    }

    vector<int> rc(k, 0);
    for (auto [z1, z2] : unused_pairs) {
        uint32_t active = all_mask & ~(1u << z1) & ~(1u << z2);
        fill(rc.begin(), rc.end(), 0);
        if (deg1[z1] >= k || deg1[z2] >= k) continue;
        rc[deg1[z1]]++; rc[deg1[z2]]++;
        bool ok_base = true;
        for (int i = 0; i < k; ++i) if (active & (1u << i)) {
            if (deg1[i] < 1) { ok_base = false; break; }
            rc[deg1[i] - 1]++;
        }
        if (!ok_base) continue;

        if (t2.type == 0) {
            // Star of order k-2 (degree k-3 at hub u)
            int du = k - 3;
            for (int u = 0; u < k; ++u) {
                if (!(active & (1u << u)) || deg1[u] < du) continue;
                uint32_t pool = active & ~(1u << u);
                if ((adj1[u] & pool) != pool) continue;
                int ru = deg1[u] - du;
                rc[deg1[u] - 1]--; rc[ru]++;
                bool match = (rc == target_res);
                rc[ru]--; rc[deg1[u] - 1]++;
                if (match) return true;
            }
        } else if (t2.type == 1) {
            // Double star D(a, b)
            int a = t2.p, b = t2.r, du = a + 1, dv = b + 1;
            for (int u = 0; u < k; ++u) {
                if (!(active & (1u << u)) || deg1[u] < du) continue;
                uint32_t nu = adj1[u] & active;
                for (uint32_t mv = nu; mv; mv &= mv - 1) {
                    int v = __builtin_ctz(mv);
                    if (deg1[v] < dv) continue;
                    if (a == b && u > v) continue;
                    int ru = deg1[u] - du, rv = deg1[v] - dv;
                    rc[deg1[u] - 1]--; rc[ru]++;
                    rc[deg1[v] - 1]--; rc[rv]++;
                    bool match = (rc == target_res);
                    rc[ru]--; rc[deg1[u] - 1]++;
                    rc[rv]--; rc[deg1[v] - 1]++;
                    if (!match) continue;
                    uint32_t pool = active & ~(1u << u) & ~(1u << v);
                    if (can_assign_leaves_2hubs(adj1[u], adj1[v], pool, a, b)) return true;
                }
            }
        } else {
            // Triple star S(p, q, r)
            int p = t2.p, q = t2.q, r = t2.r;
            int du = p + 1, dm = q + 2, dv = r + 1;
            for (int m = 0; m < k; ++m) {
                if (!(active & (1u << m)) || deg1[m] < dm) continue;
                uint32_t nm = adj1[m] & active;
                if (__builtin_popcount(nm) < dm) continue;
                for (uint32_t mu = nm; mu; mu &= mu - 1) {
                    int u = __builtin_ctz(mu);
                    if (deg1[u] < du) continue;
                    for (uint32_t mv = nm; mv; mv &= mv - 1) {
                        int v = __builtin_ctz(mv);
                        if (v == u || deg1[v] < dv) continue;
                        if (p == r && u > v) continue;
                        int ru = deg1[u] - du, rm = deg1[m] - dm, rv = deg1[v] - dv;
                        rc[deg1[u] - 1]--; rc[ru]++;
                        rc[deg1[m] - 1]--; rc[rm]++;
                        rc[deg1[v] - 1]--; rc[rv]++;
                        bool match = (rc == target_res);
                        rc[ru]--; rc[deg1[u] - 1]++;
                        rc[rm]--; rc[deg1[m] - 1]++;
                        rc[rv]--; rc[deg1[v] - 1]++;
                        if (!match) continue;
                        uint32_t pool = active & ~(1u << u) & ~(1u << m) & ~(1u << v);
                        if (can_assign_leaves_3hubs(adj1[u], adj1[m], adj1[v], pool, p, q, r)) return true;
                    }
                }
            }
        }
    }
    return false;
}

// Enumerate all embeddings of triple star T1 = S(p1, q1, r1) into H_k (with <=2 zeros in G1)
// and mark which T2 in T2_list succeed!
static void solve_for_T1(int k, const Tree3Int &t1, const vector<Tree3Int> &t2_list, vector<int> &solved) {
    vector<uint32_t> H_mask(k, 0);
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j)
            if (i + j >= k - 1) { H_mask[i] |= (1u << j); H_mask[j] |= (1u << i); }

    vector<int> target_res(k, 0);
    target_res[0] = 4;
    for (int i = 1; i <= k - 5; ++i) target_res[i] = 1;
    target_res[(k - 4) / 2]++;

    int p1 = t1.p, q1 = t1.q, r1 = t1.r;
    int du1 = p1 + 1, dm1 = q1 + 2, dv1 = r1 + 1;
    uint32_t all_mask = (1u << k) - 1;
    int rem_unsolved = (int)t2_list.size();

    auto test_G1 = [&](int u, int m, int v, uint32_t Lu, uint32_t Lm, uint32_t Lv) {
        vector<uint32_t> adj1 = H_mask;
        auto re = [&](int a, int b) { adj1[a] &= ~(1u << b); adj1[b] &= ~(1u << a); };
        re(u, m); re(m, v);
        for (uint32_t x = Lu; x; x &= x - 1) re(u, __builtin_ctz(x));
        for (uint32_t x = Lm; x; x &= x - 1) re(m, __builtin_ctz(x));
        for (uint32_t x = Lv; x; x &= x - 1) re(v, __builtin_ctz(x));
        vector<int> deg1(k);
        for (int i = 0; i < k; ++i) deg1[i] = __builtin_popcount(adj1[i]);
        for (size_t j = 0; j < t2_list.size(); ++j) {
            if (solved[j]) continue;
            if (embed_T2_into_G1(k, adj1, deg1, t2_list[j], target_res)) {
                solved[j] = 1;
                rem_unsolved--;
            }
        }
    };

    // Order hubs: try high hubs first (k-1, k-2, ...) to find solutions super fast!
    for (int m = 0; m < k && rem_unsolved > 0; ++m) {
        if (deg_H(k, m) < dm1) continue;
        uint32_t Nm = H_mask[m];
        for (int u = k - 1; u >= 0 && rem_unsolved > 0; --u) {
            if (u == m || !(Nm & (1u << u)) || deg_H(k, u) < du1) continue;
            for (int v = k - 1; v >= 0 && rem_unsolved > 0; --v) {
                if (v == m || v == u || !(Nm & (1u << v)) || deg_H(k, v) < dv1) continue;
                if (p1 == r1 && u > v) continue;
                int z = (deg_H(k, u) == du1) + (deg_H(k, m) == dm1) + (deg_H(k, v) == dv1) + (u != 0 && m != 0 && v != 0);
                if (z > 2) continue;

                uint32_t pool = all_mask & ~(1u << u) & ~(1u << m) & ~(1u << v);
                if (!can_assign_leaves_3hubs(H_mask[u], H_mask[m], H_mask[v], pool, p1, q1, r1)) continue;

                // Recursive assignment of pool elements to u (p1), m (q1), v (r1)
                vector<int> pv;
                for (uint32_t mm = pool; mm; mm &= mm - 1) pv.push_back(__builtin_ctz(mm));
                int P = (int)pv.size();
                // Precompute suffix availability masks for pruning
                vector<int> suf_u(P + 1, 0), suf_m(P + 1, 0), suf_v(P + 1, 0);
                for (int i = P - 1; i >= 0; --i) {
                    int x = pv[i];
                    suf_u[i] = suf_u[i + 1] + ((H_mask[u] >> x) & 1);
                    suf_m[i] = suf_m[i + 1] + ((H_mask[m] >> x) & 1);
                    suf_v[i] = suf_v[i + 1] + ((H_mask[v] >> x) & 1);
                }
                auto assign = [&](auto &&self, int idx, int ru, int rm, int rv, uint32_t Lu, uint32_t Lm, uint32_t Lv) -> void {
                    if (rem_unsolved == 0) return;
                    if (ru > suf_u[idx] || rm > suf_m[idx] || rv > suf_v[idx]) return;
                    if (idx == P) {
                        test_G1(u, m, v, Lu, Lm, Lv);
                        return;
                    }
                    int x = pv[idx];
                    if (ru > 0 && ((H_mask[u] >> x) & 1)) self(self, idx + 1, ru - 1, rm, rv, Lu | (1u << x), Lm, Lv);
                    if (rm > 0 && ((H_mask[m] >> x) & 1)) self(self, idx + 1, ru, rm - 1, rv, Lu, Lm | (1u << x), Lv);
                    if (rv > 0 && ((H_mask[v] >> x) & 1)) self(self, idx + 1, ru, rm, rv - 1, Lu, Lm, Lv | (1u << x));
                };
                assign(assign, 0, p1, q1, r1, 0, 0, 0);
            }
        }
    }
}

int main() {
    for (int k : {9, 10, 11, 12, 13}) {
        auto t0 = chrono::steady_clock::now();
        auto t1_all = gen_all_le3_internal(k);
        auto t2_all = gen_all_le3_internal(k - 2);
        vector<Tree3Int> pos_ex;
        for (auto &t : t1_all) if (t.excess >= 1) pos_ex.push_back(t);

        cout << "\n=== k=" << k << ": " << pos_ex.size() << " positive-excess T1 x " << t2_all.size() << " all (<=3-internal) T2 ===" << endl;
        int tot_pairs = 0, fail_pairs = 0;
        #pragma omp parallel for schedule(dynamic, 1) reduction(+:tot_pairs,fail_pairs)
        for (int i = 0; i < (int)pos_ex.size(); ++i) {
            vector<int> solved(t2_all.size(), 0);
            solve_for_T1(k, pos_ex[i], t2_all, solved);
            for (size_t j = 0; j < t2_all.size(); ++j) {
                tot_pairs++;
                if (!solved[j]) {
                    fail_pairs++;
                    #pragma omp critical
                    cout << "  FAIL: T1=" << pos_ex[i].name << " (e=" << pos_ex[i].excess << ") + T2=" << t2_all[j].name
                         << " (e2=" << t2_all[j].excess << ")" << endl;
                }
            }
        }
        auto t1 = chrono::steady_clock::now();
        cout << "SUMMARY k=" << k << ": " << (tot_pairs - fail_pairs) << "/" << tot_pairs
             << " PASS, " << fail_pairs << " FAIL (" << fixed << setprecision(3)
             << chrono::duration<double>(t1 - t0).count() << "s)" << endl;
    }
    return 0;
}
