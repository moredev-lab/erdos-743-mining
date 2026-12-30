#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <omp.h>
#include <queue>
#include <string>
#include <utility>
#include <vector>

using namespace std;

// Exact 2-step Fishburn reduction test:
// For a failing tree T_k (fails 1-step H_k = H_{k-2} (+) T_k) and EVERY tree T_{k-2},
// does H_k decompose into H_{k-4} (+) T_k (+) T_{k-2}?

struct RootedTree { int n; vector<int> children, child_sizes; };
struct FreeTree { int n; vector<pair<int,int>> edges; vector<vector<int>> adj; vector<int> deg; };

static int build_rooted_edges(int sz, int idx, int par, int &nxt, const vector<vector<RootedTree>> &rb, vector<pair<int,int>> &es) {
    int id = nxt++;
    if (par != -1) es.push_back({par, id});
    const auto &rt = rb[sz][idx];
    for (size_t i = 0; i < rt.children.size(); ++i)
        build_rooted_edges(rt.child_sizes[i], rt.children[i], id, nxt, rb, es);
    return id;
}

static void enum_subtrees(int rem, int max_sz, int min_idx, const vector<vector<RootedTree>> &rb,
                          vector<int> &cs, vector<int> &ci, vector<RootedTree> &out, int tot) {
    if (rem == 0) { out.push_back({tot, ci, cs}); return; }
    for (int s = min(rem, max_sz); s >= 1; --s) {
        int lo = (s == max_sz) ? min_idx : 0;
        for (int idx = lo; idx < (int)rb[s].size(); ++idx) {
            cs.push_back(s); ci.push_back(idx);
            enum_subtrees(rem - s, s, idx, rb, cs, ci, out, tot);
            cs.pop_back(); ci.pop_back();
        }
    }
}

static vector<vector<RootedTree>> gen_rooted(int max_n) {
    vector<vector<RootedTree>> r(max_n + 1);
    r[1].push_back({1, {}, {}});
    for (int n = 2; n <= max_n; ++n) { vector<int> cs, ci; enum_subtrees(n - 1, n - 1, 0, r, cs, ci, r[n], n); }
    return r;
}

static vector<FreeTree> gen_free(int k, const vector<vector<RootedTree>> &r) {
    vector<FreeTree> res;
    if (k == 1) { FreeTree f; f.n = 1; f.adj.resize(1); f.deg = {0}; res.push_back(f); return res; }
    {
        vector<RootedTree> uc; vector<int> cs, ci;
        enum_subtrees(k - 1, (k - 1) / 2, 0, r, cs, ci, uc, k);
        for (const auto &rt : uc) {
            FreeTree f; f.n = k; int nxt = 1;
            for (size_t i = 0; i < rt.children.size(); ++i) build_rooted_edges(rt.child_sizes[i], rt.children[i], 0, nxt, r, f.edges);
            f.adj.assign(k, {}); f.deg.assign(k, 0);
            for (auto [u, v] : f.edges) { f.adj[u].push_back(v); f.adj[v].push_back(u); f.deg[u]++; f.deg[v]++; }
            res.push_back(move(f));
        }
    }
    if (k % 2 == 0) {
        int h = k / 2, cnt = (int)r[h].size();
        for (int a = 0; a < cnt; ++a) for (int b = a; b < cnt; ++b) {
            FreeTree f; f.n = k; int nxt = 0;
            int r1 = build_rooted_edges(h, a, -1, nxt, r, f.edges);
            int r2 = build_rooted_edges(h, b, -1, nxt, r, f.edges);
            f.edges.push_back({r1, r2});
            f.adj.assign(k, {}); f.deg.assign(k, 0);
            for (auto [u, v] : f.edges) { f.adj[u].push_back(v); f.adj[v].push_back(u); f.deg[u]++; f.deg[v]++; }
            res.push_back(move(f));
        }
    }
    return res;
}

static string ahu_rooted(int u, int p, const vector<vector<int>> &adj) {
    vector<string> s; for (int v : adj[u]) if (v != p) s.push_back(ahu_rooted(v, u, adj));
    sort(s.begin(), s.end()); string out = "("; for (auto &x : s) out += x; out += ")"; return out;
}

static vector<int> vertex_orbits(const FreeTree &t) {
    map<string, int> mp; vector<int> orb(t.n); int nxt = 0;
    for (int i = 0; i < t.n; ++i) {
        string s = ahu_rooted(i, -1, t.adj);
        auto it = mp.find(s);
        if (it == mp.end()) { mp[s] = nxt; orb[i] = nxt++; } else orb[i] = it->second;
    }
    return orb;
}

static int deg_H(int k, int i) { return (2 * i < k - 1) ? (i + 1) : i; }

// Quick 1-step check
static bool passes_1step(const FreeTree &t) {
    int k = t.n, half = k / 2;
    auto orb = vertex_orbits(t);
    vector<int> rem_res(k, 0), placed(k, 0), rem_deg = t.deg;
    if (k == 2) rem_res[0] = 2;
    else if (k == 3) rem_res[0] = 3;
    else { rem_res[0] = 2; for (int r = 1; r <= k - 3; ++r) rem_res[r] = 1; rem_res[(k - 2) / 2]++; }

    auto place_v = [&](int v) { placed[v] = 1; for (int u : t.adj[v]) if (!placed[u]) rem_deg[u]--; };
    auto unplace_v = [&](int v) { for (int u : t.adj[v]) if (!placed[u]) rem_deg[u]++; placed[v] = 0; };

    auto dfs = [&](auto &&self, int step) -> bool {
        if (step == half) {
            if (k % 2 == 1) {
                int v = -1; for (int i = 0; i < k; ++i) if (!placed[i]) { v = i; break; }
                int r = deg_H(k, half) - t.deg[v];
                return r >= 0 && rem_res[r] > 0;
            }
            return true;
        }
        int pos_lo = step, pos_hi = k - 1 - step;
        int dH_lo = deg_H(k, pos_lo), dH_hi = deg_H(k, pos_hi);
        int smax = (pos_hi - 1 >= pos_lo) ? deg_H(k, pos_hi - 1) : -1;
        int fc = 0, fv = -1;
        for (int u = 0; u < k; ++u) if (!placed[u]) {
            if (t.deg[u] > dH_hi) return false;
            if (t.deg[u] > smax) { fc++; fv = u; }
        }
        if (fc > 1) return false;
        uint64_t tried = 0;
        for (int v = 0; v < k; ++v) {
            if (placed[v] || rem_deg[v] > 1) continue;
            int r_lo = dH_lo - t.deg[v];
            if (r_lo < 0 || rem_res[r_lo] == 0) continue;
            if (step == 0 && orb[v] < 64) { if (tried & (1ULL << orb[v])) continue; tried |= (1ULL << orb[v]); }
            if (rem_deg[v] == 1) {
                int w = -1; for (int u : t.adj[v]) if (!placed[u]) { w = u; break; }
                if (fc == 1 && fv != w) continue;
                int r_hi = dH_hi - t.deg[w]; if (r_hi < 0) continue;
                rem_res[r_lo]--;
                if (rem_res[r_hi] > 0) {
                    rem_res[r_hi]--; place_v(v); place_v(w);
                    if (self(self, step + 1)) return true;
                    unplace_v(w); unplace_v(v); rem_res[r_hi]++;
                }
                rem_res[r_lo]++;
            } else {
                if (fc == 1 && fv == v) continue;
                rem_res[r_lo]--; place_v(v);
                int ws = (fc == 1) ? fv : 0, we = (fc == 1) ? fv + 1 : k;
                for (int w = ws; w < we; ++w) {
                    if (placed[w]) continue;
                    int r_hi = dH_hi - t.deg[w]; if (r_hi < 0 || rem_res[r_hi] == 0) continue;
                    rem_res[r_hi]--; place_v(w);
                    if (self(self, step + 1)) return true;
                    unplace_v(w); rem_res[r_hi]++;
                }
                unplace_v(v); rem_res[r_lo]++;
            }
        }
        return false;
    };
    return dfs(dfs, 0);
}

// Explicitly verify G_rem (on k vertices) is isomorphic to H_{k-4} U 4K_1
static bool verify_is_H_minus_4(int k, const vector<uint32_t> &adj_mask) {
    vector<int> deg(k, 0);
    for (int i = 0; i < k; ++i) deg[i] = __builtin_popcount(adj_mask[i]);
    uint32_t active = (1u << k) - 1;
    int zeros = 0;
    for (int i = 0; i < k; ++i) {
        if (deg[i] == 0) {
            active &= ~(1u << i);
            if (++zeros == 4) break;
        }
    }
    if (zeros != 4) return false;
    int m = k - 4;
    while (m >= 2) {
        int univ = -1, leaf = -1;
        for (int i = 0; i < k; ++i) {
            if ((active & (1u << i)) && __builtin_popcount(adj_mask[i] & active) == m - 1) { univ = i; break; }
        }
        if (univ == -1) return false;
        for (int i = 0; i < k; ++i) {
            if (i != univ && (active & (1u << i)) && ((adj_mask[i] & active) == (1u << univ))) { leaf = i; break; }
        }
        if (leaf == -1) return false;
        active &= ~((1u << univ) | (1u << leaf));
        m -= 2;
    }
    if (m == 1) {
        for (int i = 0; i < k; ++i) {
            if ((active & (1u << i)) && (adj_mask[i] & active) != 0) return false;
        }
    }
    return true;
}

// Precompute DFS ordering of T2 for fast subgraph embedding into G1
struct TreeOrder {
    int m;
    vector<int> order;     // tree vertices in BFS/DFS order from max-deg root
    vector<int> parent;    // parent in `order` (index in `order`, or -1 for 0)
    vector<int> deg_in_T;  // degree of order[idx] in T2
    vector<int> orig_v;
    vector<int> orb;
};

static TreeOrder make_order(const FreeTree &t) {
    TreeOrder to;
    to.m = t.n;
    // Root at highest-degree vertex
    int root = 0;
    for (int i = 1; i < t.n; ++i) if (t.deg[i] > t.deg[root]) root = i;
    vector<int> vis(t.n, 0);
    // Order children by decreasing degree
    vector<int> par_orig(t.n, -1);
    auto dfs = [&](auto &&self, int u) -> void {
        vis[u] = 1;
        to.order.push_back(u);
        vector<int> ch;
        for (int v : t.adj[u]) if (!vis[v]) ch.push_back(v);
        sort(ch.begin(), ch.end(), [&](int a, int b) { return t.deg[a] > t.deg[b]; });
        for (int v : ch) { par_orig[v] = u; self(self, v); }
    };
    dfs(dfs, root);
    vector<int> inv(t.n, -1);
    for (int i = 0; i < t.n; ++i) inv[to.order[i]] = i;
    to.parent.resize(t.n);
    to.deg_in_T.resize(t.n);
    for (int i = 0; i < t.n; ++i) {
        int u = to.order[i];
        to.parent[i] = (par_orig[u] == -1) ? -1 : inv[par_orig[u]];
        to.deg_in_T[i] = t.deg[u];
    }
    to.orb = vertex_orbits(t);
    return to;
}

// Check if G1 (on k vertices, represented by bitmask adj1) decomposes as T2 (+) H_{k-4}
// (where T2 has k-2 vertices, leaving 2 vertices of G1 untouched by T2 -> those 2 vertices keep their G1 degree!)
static bool embed_T2_leaving_Hk4(
    int k, const vector<uint32_t> &adj1, const vector<int> &deg1,
    const TreeOrder &to, const vector<int> &target_res,
    vector<int> &out_map // out_map[order_idx] = host vertex in 0..k-1
) {
    int m = to.m; // k - 2
    // Necessary condition: host vertex 0 always has deg1[0] == 0, so it is unused by T2 and contributes residual 0!
    // One MORE host vertex z in {1..k-1} will be unused by T2 and contributes residual deg1[z].
    // Quick check: count vertices in {0..k-1} with deg1 == 0. Cannot exceed 4 (and at most 2 can be unused by T2 -> actually any vertex used by T2 has deg1 >= deg_T2 >= 1, so ALL vertices with deg1 == 0 MUST be unused by T2! Since T2 leaves exactly 2 unused vertices, G1 can have AT MOST 2 vertices of deg1 == 0!).
    int zero_cnt = 0;
    for (int i = 0; i < k; ++i) if (deg1[i] == 0) zero_cnt++;
    if (zero_cnt > 2) return false;

    vector<int> rem_res = target_res;
    // Host vertex 0 is always unused (deg1[0]==0): consume one 0 right away!
    // Wait: what if we just let the "unused" loop pick any 2 unused vertices (must include all deg1==0 vertices)?
    // Even simpler: embed all m = k-2 vertices of T2 into vertices of G1 with deg1 >= 1,
    // maintaining rem_res for the m placed vertices; at depth == m, check that the 2 unplaced vertices
    // have deg1 matching the remaining 2 counts in rem_res!
    // AND even better: at depth 0, if zero_cnt == 2, both deg1==0 vertices are unused -> pre-consume their 2 zeros!
    // If zero_cnt == 1 (just vertex 0), vertex 0 is unused -> pre-consume one 0, and at depth == m check the 1 remaining unused vertex!
    vector<int> used(k, 0);
    for (int i = 0; i < k; ++i) {
        if (deg1[i] == 0) {
            used[i] = 1; // cannot be used by T2
            if (rem_res[0] == 0) return false;
            rem_res[0]--;
        }
    }
    int need_extra_unused = 2 - zero_cnt; // 0 or 1

    vector<int> pos(m, -1);

    auto dfs2 = [&](auto &&self, int idx) -> bool {
        if (idx == m) {
            if (need_extra_unused == 0) return true;
            // Find the single remaining unused vertex z in G1
            for (int z = 0; z < k; ++z) {
                if (!used[z]) {
                    int r = deg1[z];
                    if (r < (int)rem_res.size() && rem_res[r] > 0) return true;
                    return false;
                }
            }
            return false;
        }
        int dt = to.deg_in_T[idx];
        uint32_t cand_mask;
        if (idx == 0) {
            cand_mask = ((1u << k) - 1);
        } else {
            int p_host = pos[to.parent[idx]];
            cand_mask = adj1[p_host];
        }
        for (uint32_t mm = cand_mask; mm; mm &= mm - 1) {
            int h = __builtin_ctz(mm);
            if (used[h]) continue;
            int r = deg1[h] - dt;
            if (r < 0 || rem_res[r] == 0) continue;
            used[h] = 1;
            rem_res[r]--;
            pos[idx] = h;
            if (self(self, idx + 1)) {
                out_map = pos;
                return true;
            }
            pos[idx] = -1;
            rem_res[r]++;
            used[h] = 0;
        }
        return false;
    };
    return dfs2(dfs2, 0);
}

int main(int argc, char **argv) {
    int max_k = 9;
    if (argc >= 2) max_k = stoi(argv[1]);
    auto rooted = gen_rooted(max_k / 2 + 1);

    for (int k = 7; k <= max_k; ++k) {
        auto t0 = chrono::steady_clock::now();
        auto Tk_all = gen_free(k, rooted);
        auto Tk2_all = gen_free(k - 2, rooted);

        // Find all Tk that FAIL 1-step reduction
        vector<int> fail_Tk_idxs;
        for (int i = 0; i < (int)Tk_all.size(); ++i) {
            if (!passes_1step(Tk_all[i])) fail_Tk_idxs.push_back(i);
        }

        // Precompute TreeOrder for all T_{k-2}
        vector<TreeOrder> orders2(Tk2_all.size());
        for (size_t j = 0; j < Tk2_all.size(); ++j) orders2[j] = make_order(Tk2_all[j]);

        // Target residual degree multiset for H_{k-4} U 4K_1
        vector<int> target_res(k, 0);
        target_res[0] = 4;
        if (k == 6) { target_res[1] = 2; }
        else if (k >= 7) {
            for (int r = 1; r <= k - 5; ++r) target_res[r] = 1;
            target_res[(k - 4) / 2]++;
        }

        // Base H_k mask
        vector<uint32_t> H_mask(k, 0);
        for (int i = 0; i < k; ++i)
            for (int j = i + 1; j < k; ++j)
                if (i + j >= k - 1) { H_mask[i] |= (1u << j); H_mask[j] |= (1u << i); }

        int total_pairs = (int)fail_Tk_idxs.size() * (int)Tk2_all.size();
        int solved_pairs = 0;
        int failed_pairs = 0;
        int verify_errs = 0;

        cout << "\n=== 2-Step Fishburn Test H_" << k << " = H_" << (k - 4)
             << " (+) T_" << k << " (+) T_" << (k - 2) << " ===" << endl;
        cout << "Failing 1-step T_" << k << ": " << fail_Tk_idxs.size()
             << ", all T_" << (k - 2) << ": " << Tk2_all.size()
             << " -> " << total_pairs << " pairs." << endl;

        #pragma omp parallel for schedule(dynamic, 1) reduction(+:solved_pairs,failed_pairs,verify_errs)
        for (int fi = 0; fi < (int)fail_Tk_idxs.size(); ++fi) {
            int ti = fail_Tk_idxs[fi];
            const FreeTree &t1 = Tk_all[ti];
            auto orb1 = vertex_orbits(t1);
            int half = k / 2;

            vector<int> solved_j(Tk2_all.size(), 0);
            int rem_to_solve = (int)Tk2_all.size();

            vector<int> pi1(k, -1), placed(k, 0), rem_deg = t1.deg;
            auto place_v = [&](int v, int pos) { pi1[v] = pos; placed[v] = 1; for (int u : t1.adj[v]) if (!placed[u]) rem_deg[u]--; };
            auto unplace_v = [&](int v) { for (int u : t1.adj[v]) if (!placed[u]) rem_deg[u]++; placed[v] = 0; pi1[v] = -1; };

            // Enumerate valid spanning embeddings of T_k into H_k (allowing at most 2 zeros in G1)
            auto dfs1 = [&](auto &&self, int step, int zero_cnt) -> void {
                if (rem_to_solve == 0) return;
                if (zero_cnt > 2) return;
                if (step == half) {
                    int last_v = -1;
                    if (k % 2 == 1) {
                        for (int i = 0; i < k; ++i) if (!placed[i]) { last_v = i; break; }
                        int d_rem = deg_H(k, half) - t1.deg[last_v];
                        if (d_rem < 0) return;
                        if (d_rem == 0 && zero_cnt + 1 > 2) return;
                        pi1[last_v] = half;
                    }
                    // Build G1 = H_k \ pi1(T_k)
                    vector<uint32_t> adj1 = H_mask;
                    for (auto [u, v] : t1.edges) {
                        int a = pi1[u], b = pi1[v];
                        adj1[a] &= ~(1u << b);
                        adj1[b] &= ~(1u << a);
                    }
                    vector<int> deg1(k);
                    for (int i = 0; i < k; ++i) deg1[i] = __builtin_popcount(adj1[i]);

                    // Test all not-yet-solved T_{k-2}
                    for (size_t j = 0; j < Tk2_all.size(); ++j) {
                        if (solved_j[j]) continue;
                        vector<int> map2;
                        if (embed_T2_leaving_Hk4(k, adj1, deg1, orders2[j], target_res, map2)) {
                            // Explicitly verify G2 = G1 \ T2 is isomorphic to H_{k-4} U 4K_1!
                            vector<uint32_t> adj2 = adj1;
                            const auto &to = orders2[j];
                            bool edge_ok = true;
                            for (int idx = 1; idx < to.m; ++idx) {
                                int a = map2[idx], b = map2[to.parent[idx]];
                                if (!(adj2[a] & (1u << b))) { edge_ok = false; break; }
                                adj2[a] &= ~(1u << b);
                                adj2[b] &= ~(1u << a);
                            }
                            if (!edge_ok || !verify_is_H_minus_4(k, adj2)) {
                                verify_errs++;
                            } else {
                                solved_j[j] = 1;
                                rem_to_solve--;
                            }
                        }
                    }
                    if (last_v != -1) pi1[last_v] = -1;
                    return;
                }

                int pos_lo = step, pos_hi = k - 1 - step;
                int dH_lo = deg_H(k, pos_lo), dH_hi = deg_H(k, pos_hi);
                // Quick degree bound: no unplaced vertex can have deg > dH_hi
                for (int u = 0; u < k; ++u) if (!placed[u] && t1.deg[u] > dH_hi) return;

                uint64_t tried = 0;
                for (int v = 0; v < k; ++v) {
                    if (placed[v] || rem_deg[v] > 1) continue;
                    int r_lo = dH_lo - t1.deg[v];
                    if (r_lo < 0) continue;
                    int z1 = zero_cnt + (r_lo == 0 ? 1 : 0);
                    if (z1 > 2) continue;
                    if (step == 0 && orb1[v] < 64) {
                        if (tried & (1ULL << orb1[v])) continue;
                        tried |= (1ULL << orb1[v]);
                    }
                    if (rem_deg[v] == 1) {
                        int w = -1; for (int u : t1.adj[v]) if (!placed[u]) { w = u; break; }
                        int r_hi = dH_hi - t1.deg[w];
                        if (r_hi < 0) continue;
                        int z2 = z1 + (r_hi == 0 ? 1 : 0);
                        if (z2 > 2) continue;
                        place_v(v, pos_lo); place_v(w, pos_hi);
                        self(self, step + 1, z2);
                        unplace_v(w); unplace_v(v);
                    } else {
                        place_v(v, pos_lo);
                        for (int w = 0; w < k; ++w) {
                            if (placed[w]) continue;
                            int r_hi = dH_hi - t1.deg[w];
                            if (r_hi < 0) continue;
                            int z2 = z1 + (r_hi == 0 ? 1 : 0);
                            if (z2 > 2) continue;
                            place_v(w, pos_hi);
                            self(self, step + 1, z2);
                            unplace_v(w);
                            if (rem_to_solve == 0) break;
                        }
                        unplace_v(v);
                    }
                    if (rem_to_solve == 0) return;
                }
            };

            dfs1(dfs1, 0, 0);

            int ok_here = 0;
            for (size_t j = 0; j < Tk2_all.size(); ++j) {
                if (solved_j[j]) ok_here++;
                else {
                    #pragma omp critical
                    cout << "  2-STEP FAIL! k=" << k << " Tk_idx=" << ti << " Tk2_idx=" << j << endl;
                }
            }
            solved_pairs += ok_here;
            failed_pairs += ((int)Tk2_all.size() - ok_here);
        }

        auto t1 = chrono::steady_clock::now();
        double elapsed = chrono::duration<double>(t1 - t0).count();
        cout << "RESULT k=" << k << ": solved=" << solved_pairs << "/" << total_pairs
             << ", failed=" << failed_pairs << ", verify_errs=" << verify_errs
             << ", time=" << fixed << setprecision(3) << elapsed << "s" << endl;
    }
    return 0;
}
