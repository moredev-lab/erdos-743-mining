#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <utility>
#include <vector>

using namespace std;

// Test ALL 2-spiders T_{a, b} (a legs of length 2, b legs of length 1, hub = 0, k = 2a + b + 1)
// for H_k = H_{k-2} (+) T_{a, b}

static int deg_H(int k, int i) {
    return (2 * i < k - 1) ? (i + 1) : i;
}

struct Tree {
    int n;
    vector<pair<int, int>> edges;
    vector<vector<int>> adj;
    vector<int> deg;
};

static Tree make_2spider(int a, int b) {
    int k = 2 * a + b + 1;
    Tree t;
    t.n = k;
    t.adj.assign(k, {});
    t.deg.assign(k, 0);
    int nxt = 1;
    for (int i = 0; i < a; ++i) {
        int m = nxt++;
        int l = nxt++;
        t.edges.push_back({0, m});
        t.edges.push_back({m, l});
    }
    for (int i = 0; i < b; ++i) {
        int l = nxt++;
        t.edges.push_back({0, l});
    }
    for (auto [u, v] : t.edges) {
        t.adj[u].push_back(v);
        t.adj[v].push_back(u);
        t.deg[u]++;
        t.deg[v]++;
    }
    return t;
}

static bool verify_H_decomp(const Tree &t, const vector<int> &pi) {
    int k = t.n;
    vector<vector<int>> adj(k, vector<int>(k, 0));
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j)
            if (i + j >= k - 1) adj[i][j] = adj[j][i] = 1;
    for (auto [u, v] : t.edges) {
        int a = pi[u], b = pi[v];
        if (!adj[a][b]) return false;
        adj[a][b] = adj[b][a] = 0;
    }
    vector<int> active(k, 1), cur_deg(k, 0);
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < k; ++j) cur_deg[i] += adj[i][j];
    int zeros = 0;
    for (int i = 0; i < k; ++i) if (cur_deg[i] == 0) { active[i] = 0; if (++zeros == 2) break; }
    if (zeros != 2) return false;
    int m = k - 2;
    while (m >= 2) {
        int univ = -1, leaf = -1;
        for (int i = 0; i < k; ++i) if (active[i] && cur_deg[i] == m - 1) { univ = i; break; }
        if (univ == -1) return false;
        for (int i = 0; i < k; ++i) if (active[i] && i != univ && cur_deg[i] == 1 && adj[i][univ]) { leaf = i; break; }
        if (leaf == -1) return false;
        for (int i = 0; i < k; ++i) if (active[i] && i != univ && !adj[univ][i]) return false;
        active[univ] = active[leaf] = 0;
        for (int i = 0; i < k; ++i) if (active[i]) cur_deg[i] -= (adj[i][univ] + adj[i][leaf]);
        m -= 2;
    }
    if (m == 1) {
        for (int i = 0; i < k; ++i) if (active[i] && cur_deg[i] != 0) return false;
    }
    return true;
}

// Fast exact peeling solver with symmetry breaking for 2-spiders!
// Vertex types in a 2-spider:
// 0 = hub (deg a+b)
// 1..2a: (mid, leaf) pairs of length-2 legs (all isomorphic!)
// 2a+1..2a+b: leaves of length-1 legs (all isomorphic!)
struct TwoSpiderSolver {
    int k, half, a, b;
    const Tree &t;
    vector<int> rem_res, pi, placed, rem_deg;
    uint64_t nodes = 0;
    uint64_t node_limit = 50000000ULL;
    bool hit_limit = false;

    TwoSpiderSolver(int a_, int b_, const Tree &tree)
        : k(tree.n), half(tree.n / 2), a(a_), b(b_), t(tree) {
        rem_res.assign(k, 0);
        if (k == 2) rem_res[0] = 2;
        else if (k == 3) rem_res[0] = 3;
        else {
            rem_res[0] = 2;
            for (int r = 1; r <= k - 3; ++r) rem_res[r] = 1;
            rem_res[(k - 2) / 2]++;
        }
        pi.assign(k, -1);
        placed.assign(k, 0);
        rem_deg = t.deg;
    }

    inline int vtype(int v) const {
        if (v == 0) return 0; // hub
        if (v <= 2 * a) {
            int pair_id = (v - 1) / 2;
            int m = 1 + 2 * pair_id;
            int l = m + 1;
            if (v == m) return placed[l] ? 1 : 2; // mid with leaf placed vs unplaced
            else return placed[m] ? 3 : 4;        // leg2-leaf with mid placed vs unplaced
        }
        return 5; // leg1-leaf
    }

    inline void place_v(int v, int pos) {
        pi[v] = pos;
        placed[v] = 1;
        for (int u : t.adj[v]) if (!placed[u]) rem_deg[u]--;
    }
    inline void unplace_v(int v) {
        for (int u : t.adj[v]) if (!placed[u]) rem_deg[u]++;
        placed[v] = 0;
        pi[v] = -1;
    }

    bool dfs(int step) {
        if (++nodes > node_limit) { hit_limit = true; return false; }
        if (step == half) {
            if (k % 2 == 1) {
                int v = -1;
                for (int i = 0; i < k; ++i) if (!placed[i]) { v = i; break; }
                int r = deg_H(k, half) - t.deg[v];
                if (r < 0 || rem_res[r] == 0) return false;
                pi[v] = half;
                return true;
            }
            return true;
        }
        int pos_lo = step, pos_hi = k - 1 - step;
        int dH_lo = deg_H(k, pos_lo), dH_hi = deg_H(k, pos_hi);
        int second_max = (pos_hi - 1 >= pos_lo) ? deg_H(k, pos_hi - 1) : -1;
        int forced_cnt = 0, forced_v = -1;
        for (int u = 0; u < k; ++u) {
            if (!placed[u]) {
                if (t.deg[u] > dH_hi) return false;
                if (t.deg[u] > second_max) { forced_cnt++; forced_v = u; }
            }
        }
        if (forced_cnt > 1) return false;

        int tried_vtype = 0;
        for (int v = 0; v < k; ++v) {
            if (placed[v] || rem_deg[v] > 1) continue;
            int r_lo = dH_lo - t.deg[v];
            if (r_lo < 0 || rem_res[r_lo] == 0) continue;
            int vt = vtype(v);
            if (tried_vtype & (1 << vt)) continue;
            tried_vtype |= (1 << vt);

            if (rem_deg[v] == 1) {
                int w = -1;
                for (int u : t.adj[v]) if (!placed[u]) { w = u; break; }
                if (forced_cnt == 1 && forced_v != w) continue;
                int r_hi = dH_hi - t.deg[w];
                if (r_hi < 0) continue;
                rem_res[r_lo]--;
                if (rem_res[r_hi] > 0) {
                    rem_res[r_hi]--;
                    place_v(v, pos_lo);
                    place_v(w, pos_hi);
                    if (dfs(step + 1)) return true;
                    unplace_v(w);
                    unplace_v(v);
                    rem_res[r_hi]++;
                }
                rem_res[r_lo]++;
            } else {
                if (forced_cnt == 1 && forced_v == v) continue;
                rem_res[r_lo]--;
                place_v(v, pos_lo);
                int w_start = (forced_cnt == 1) ? forced_v : 0;
                int w_end = (forced_cnt == 1) ? forced_v + 1 : k;
                int tried_wtype = 0;
                for (int w = w_start; w < w_end; ++w) {
                    if (placed[w]) continue;
                    int r_hi = dH_hi - t.deg[w];
                    if (r_hi < 0 || rem_res[r_hi] == 0) continue;
                    int wt = vtype(w);
                    if (tried_wtype & (1 << wt)) continue;
                    tried_wtype |= (1 << wt);
                    rem_res[r_hi]--;
                    place_v(w, pos_hi);
                    if (dfs(step + 1)) return true;
                    unplace_v(w);
                    rem_res[r_hi]++;
                }
                unplace_v(v);
                rem_res[r_lo]++;
            }
            if (hit_limit) return false;
        }
        return false;
    }
};

int main() {
    cout << "Testing ALL 2-spiders T_{a,b} (k = 2a+b+1) for H_k = H_{k-2} (+) T_{a,b}:" << endl;
    int fails = 0, total = 0, limits = 0;
    for (int k = 3; k <= 26; ++k) {
        int k_fail = 0, k_lim = 0, k_tot = 0;
        for (int a = 0; 2 * a <= k - 1; ++a) {
            int b = k - 1 - 2 * a;
            Tree t = make_2spider(a, b);
            TwoSpiderSolver solver(a, b, t);
            bool ok = solver.dfs(0);
            k_tot++; total++;
            if (ok) {
                if (!verify_H_decomp(t, solver.pi)) {
                    cout << "VERIFY ERROR at k=" << k << " a=" << a << " b=" << b << endl;
                    return 1;
                }
                if (k <= 15 && a >= 2 && b <= 2) {
                    cout << "  [EX] k=" << k << " (a=" << a << ",b=" << b << ") hub@" << solver.pi[0]
                         << " leg2=";
                    for (int i = 0; i < a; ++i) {
                        cout << "(" << solver.pi[1 + 2 * i] << "-" << solver.pi[2 + 2 * i] << ")";
                    }
                    cout << " leg1=[";
                    for (int i = 0; i < b; ++i) {
                        if (i) cout << ",";
                        cout << solver.pi[1 + 2 * a + i];
                    }
                    cout << "]" << endl;
                }
            } else if (solver.hit_limit) {
                k_lim++; limits++;
                cout << "  LIMIT k=" << k << " a=" << a << " b=" << b << endl;
            } else {
                k_fail++; fails++;
                cout << "  FAIL! k=" << k << " a=" << a << " b=" << b << " (nodes=" << solver.nodes << ")" << endl;
            }
        }
        cout << "k=" << setw(2) << k << ": tested " << k_tot << " 2-spiders, fails=" << k_fail << ", limits=" << k_lim << endl;
    }
    cout << "TOTAL: " << total << " tested, " << fails << " fails, " << limits << " limits." << endl;
    return 0;
}
