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

struct RootedTree {
    int n;
    vector<int> children;
    vector<int> child_sizes;
};

struct FreeTree {
    int n;
    vector<pair<int, int>> edges;
    vector<vector<int>> adj;
    vector<int> deg;
};

static int build_rooted_edges(
    int sz, int idx, int parent_id, int &next_id,
    const vector<vector<RootedTree>> &rooted_by_size,
    vector<pair<int, int>> &edges
) {
    int my_id = next_id++;
    if (parent_id != -1) edges.push_back({parent_id, my_id});
    const auto &rt = rooted_by_size[sz][idx];
    for (size_t i = 0; i < rt.children.size(); ++i)
        build_rooted_edges(rt.child_sizes[i], rt.children[i], my_id, next_id, rooted_by_size, edges);
    return my_id;
}

static void enum_subtrees(
    int rem_size, int max_sz, int min_idx,
    const vector<vector<RootedTree>> &rooted_by_size,
    vector<int> &cur_sizes, vector<int> &cur_idxs,
    vector<RootedTree> &out, int total_n
) {
    if (rem_size == 0) {
        out.push_back(RootedTree{total_n, cur_idxs, cur_sizes});
        return;
    }
    int start_sz = min(rem_size, max_sz);
    for (int s = start_sz; s >= 1; --s) {
        int lo = (s == max_sz) ? min_idx : 0;
        int cnt = (int)rooted_by_size[s].size();
        for (int idx = lo; idx < cnt; ++idx) {
            cur_sizes.push_back(s);
            cur_idxs.push_back(idx);
            enum_subtrees(rem_size - s, s, idx, rooted_by_size, cur_sizes, cur_idxs, out, total_n);
            cur_sizes.pop_back();
            cur_idxs.pop_back();
        }
    }
}

static vector<vector<RootedTree>> generate_rooted_trees(int max_n) {
    vector<vector<RootedTree>> rooted(max_n + 1);
    rooted[1].push_back(RootedTree{1, {}, {}});
    for (int n = 2; n <= max_n; ++n) {
        vector<int> cs, ci;
        enum_subtrees(n - 1, n - 1, 0, rooted, cs, ci, rooted[n], n);
    }
    return rooted;
}

static vector<FreeTree> generate_free_trees(int k, const vector<vector<RootedTree>> &rooted) {
    vector<FreeTree> res;
    if (k == 1) { FreeTree ft; ft.n = 1; ft.adj.resize(1); ft.deg = {0}; res.push_back(ft); return res; }
    {
        vector<RootedTree> unicentroid;
        vector<int> cs, ci;
        enum_subtrees(k - 1, (k - 1) / 2, 0, rooted, cs, ci, unicentroid, k);
        for (const auto &rt : unicentroid) {
            FreeTree ft; ft.n = k; int next_id = 1;
            for (size_t i = 0; i < rt.children.size(); ++i)
                build_rooted_edges(rt.child_sizes[i], rt.children[i], 0, next_id, rooted, ft.edges);
            ft.adj.assign(k, {}); ft.deg.assign(k, 0);
            for (auto [u, v] : ft.edges) { ft.adj[u].push_back(v); ft.adj[v].push_back(u); ft.deg[u]++; ft.deg[v]++; }
            res.push_back(move(ft));
        }
    }
    if (k % 2 == 0) {
        int half = k / 2, cnt = (int)rooted[half].size();
        for (int a = 0; a < cnt; ++a)
            for (int b = a; b < cnt; ++b) {
                FreeTree ft; ft.n = k; int next_id = 0;
                int r1 = build_rooted_edges(half, a, -1, next_id, rooted, ft.edges);
                int r2 = build_rooted_edges(half, b, -1, next_id, rooted, ft.edges);
                ft.edges.push_back({r1, r2});
                ft.adj.assign(k, {}); ft.deg.assign(k, 0);
                for (auto [u, v] : ft.edges) { ft.adj[u].push_back(v); ft.adj[v].push_back(u); ft.deg[u]++; ft.deg[v]++; }
                res.push_back(move(ft));
            }
    }
    return res;
}

static string ahu_rooted(int u, int p, const vector<vector<int>> &adj) {
    vector<string> subs;
    for (int v : adj[u]) if (v != p) subs.push_back(ahu_rooted(v, u, adj));
    sort(subs.begin(), subs.end());
    string s = "("; for (const auto &sub : subs) s += sub; s += ")";
    return s;
}

static vector<int> vertex_orbit_ids(const FreeTree &t) {
    vector<string> sigs(t.n);
    for (int i = 0; i < t.n; ++i) sigs[i] = ahu_rooted(i, -1, t.adj);
    map<string, int> mp;
    vector<int> orb(t.n);
    int nxt = 0;
    for (int i = 0; i < t.n; ++i) {
        auto it = mp.find(sigs[i]);
        if (it == mp.end()) { mp[sigs[i]] = nxt; orb[i] = nxt++; }
        else orb[i] = it->second;
    }
    return orb;
}

static int deg_H(int k, int i) { return (2 * i < k - 1) ? (i + 1) : i; }

struct FishburnSolver {
    int k, half;
    const FreeTree &t;
    vector<int> orb, rem_res, pi, placed, rem_deg;
    FishburnSolver(const FreeTree &tree) : k(tree.n), half(tree.n / 2), t(tree) {
        orb = vertex_orbit_ids(t);
        rem_res.assign(k, 0);
        if (k == 2) rem_res[0] = 2;
        else if (k == 3) rem_res[0] = 3;
        else { rem_res[0] = 2; for (int r = 1; r <= k - 3; ++r) rem_res[r] = 1; rem_res[(k - 2) / 2]++; }
        pi.assign(k, -1); placed.assign(k, 0); rem_deg = t.deg;
    }
    inline void place_v(int v, int pos) { pi[v] = pos; placed[v] = 1; for (int u : t.adj[v]) if (!placed[u]) rem_deg[u]--; }
    inline void unplace_v(int v) { for (int u : t.adj[v]) if (!placed[u]) rem_deg[u]++; placed[v] = 0; pi[v] = -1; }
    bool dfs(int step) {
        if (step == half) {
            if (k % 2 == 1) {
                int v = -1; for (int i = 0; i < k; ++i) if (!placed[i]) { v = i; break; }
                int r = deg_H(k, half) - t.deg[v];
                return (r >= 0 && rem_res[r] > 0);
            }
            return true;
        }
        int pos_lo = step, pos_hi = k - 1 - step;
        int dH_lo = deg_H(k, pos_lo), dH_hi = deg_H(k, pos_hi);
        int second_max = (pos_hi - 1 >= pos_lo) ? deg_H(k, pos_hi - 1) : -1;
        int forced_cnt = 0, forced_v = -1;
        for (int u = 0; u < k; ++u) if (!placed[u]) {
            if (t.deg[u] > dH_hi) return false;
            if (t.deg[u] > second_max) { forced_cnt++; forced_v = u; }
        }
        if (forced_cnt > 1) return false;
        uint64_t tried = 0;
        for (int v = 0; v < k; ++v) {
            if (placed[v] || rem_deg[v] > 1) continue;
            int r_lo = dH_lo - t.deg[v];
            if (r_lo < 0 || rem_res[r_lo] == 0) continue;
            if (step == 0 && orb[v] < 64) { if (tried & (1ULL << orb[v])) continue; tried |= (1ULL << orb[v]); }
            if (rem_deg[v] == 1) {
                int w = -1; for (int u : t.adj[v]) if (!placed[u]) { w = u; break; }
                if (forced_cnt == 1 && forced_v != w) continue;
                int r_hi = dH_hi - t.deg[w]; if (r_hi < 0) continue;
                rem_res[r_lo]--;
                if (rem_res[r_hi] > 0) {
                    rem_res[r_hi]--; place_v(v, pos_lo); place_v(w, pos_hi);
                    if (dfs(step + 1)) return true;
                    unplace_v(w); unplace_v(v); rem_res[r_hi]++;
                }
                rem_res[r_lo]++;
            } else {
                if (forced_cnt == 1 && forced_v == v) continue;
                rem_res[r_lo]--; place_v(v, pos_lo);
                int ws = (forced_cnt == 1) ? forced_v : 0, we = (forced_cnt == 1) ? forced_v + 1 : k;
                for (int w = ws; w < we; ++w) {
                    if (placed[w]) continue;
                    int r_hi = dH_hi - t.deg[w]; if (r_hi < 0 || rem_res[r_hi] == 0) continue;
                    rem_res[r_hi]--; place_v(w, pos_hi);
                    if (dfs(step + 1)) return true;
                    unplace_v(w); rem_res[r_hi]++;
                }
                unplace_v(v); rem_res[r_lo]++;
            }
        }
        return false;
    }
};

struct ClassFlags {
    bool diam_le3, diam_eq4, is_cat, is_spider, is_2spider, is_lobster, nl_le3, nl_le4, is_unimodal_3star;
};

static ClassFlags classify(const FreeTree &t) {
    auto bfs = [&](int s) {
        vector<int> d(t.n, -1); queue<int> q; d[s] = 0; q.push(s); int far = s;
        while (!q.empty()) { int u = q.front(); q.pop(); if (d[u] > d[far]) far = u;
            for (int v : t.adj[u]) if (d[v] == -1) { d[v] = d[u] + 1; q.push(v); } }
        return make_pair(far, d);
    };
    auto [u1, d0] = bfs(0);
    auto [u2, d1] = bfs(u1);
    int diam = d1[u2];

    int nonleaves = 0, deg_ge3 = 0;
    for (int d : t.deg) { if (d >= 2) nonleaves++; if (d >= 3) deg_ge3++; }

    bool is_cat = true;
    for (int i = 0; i < t.n; ++i) if (t.deg[i] >= 2) {
        int c = 0; for (int v : t.adj[i]) if (t.deg[v] >= 2) c++;
        if (c > 2) { is_cat = false; break; }
    }

    // Lobster: deleting leaves twice leaves a path (every vertex of deg>=2 in T-leaves has <=2 neighbors of deg>=2 in T-leaves)
    vector<int> alive(t.n, 0);
    for (int i = 0; i < t.n; ++i) if (t.deg[i] >= 2) alive[i] = 1;
    vector<int> d1_rem(t.n, 0);
    for (int i = 0; i < t.n; ++i) if (alive[i]) for (int v : t.adj[i]) if (alive[v]) d1_rem[i]++;
    bool is_lobster = true;
    for (int i = 0; i < t.n; ++i) if (alive[i] && d1_rem[i] >= 2) {
        int c = 0; for (int v : t.adj[i]) if (alive[v] && d1_rem[v] >= 2) c++;
        if (c > 2) { is_lobster = false; break; }
    }

    bool is_spider = (deg_ge3 <= 1);
    bool is_2spider = false;
    if (is_spider) {
        if (deg_ge3 == 0) is_2spider = (diam <= 4);
        else {
            int hub = -1; for (int i = 0; i < t.n; ++i) if (t.deg[i] >= 3) hub = i;
            auto [f, dh] = bfs(hub);
            is_2spider = (dh[f] <= 2);
        }
    }

    // Unimodal 3-interior-vertex tree: exactly 3 non-leaves forming path a - b - c with deg(b) >= min(deg(a), deg(c))?
    // Actually unimodal means leaf counts (l_a, l_b, l_c) satisfy l_b >= min(l_a, l_c) or deg(b) >= ...
    // Let's check exact Fishburn condition: middle nonleaf has at least 1 leaf (deg(b) >= 3) vs 0 leaves!
    bool is_uni3 = false;
    if (nonleaves == 3) {
        int mid = -1;
        for (int i = 0; i < t.n; ++i) if (t.deg[i] >= 2) {
            int c = 0; for (int v : t.adj[i]) if (t.deg[v] >= 2) c++;
            if (c == 2) mid = i;
        }
        if (mid != -1) {
            int nbs[2], idx = 0;
            for (int v : t.adj[mid]) if (t.deg[v] >= 2) nbs[idx++] = v;
            int la = t.deg[nbs[0]] - 1, lb = t.deg[mid] - 2, lc = t.deg[nbs[1]] - 1;
            // unimodal: not (lb < la && lb < lc)
            is_uni3 = !(lb < la && lb < lc);
        }
    }

    return {diam <= 3, diam == 4, is_cat, is_spider, is_2spider, is_lobster, nonleaves <= 3, nonleaves <= 4, is_uni3};
}

int main() {
    int max_k = 14;
    auto rooted = generate_rooted_trees(max_k / 2 + 1);
    const char *names[] = {"ALL", "diam<=3", "diam==4", "2-spider", "spider", "caterpillar", "nl<=3", "uni3star", "nl<=4"};
    cout << "k   ";
    for (auto nm : names) cout << setw(13) << nm;
    cout << endl;

    for (int k = 2; k <= max_k; ++k) {
        auto trees = generate_free_trees(k, rooted);
        int N = (int)trees.size();
        vector<int> pass(N, 0);
        vector<ClassFlags> cf(N);
        #pragma omp parallel for schedule(dynamic, 4)
        for (int i = 0; i < N; ++i) {
            cf[i] = classify(trees[i]);
            FishburnSolver s(trees[i]);
            pass[i] = s.dfs(0) ? 1 : 0;
        }
        int tot[9] = {0}, ok[9] = {0};
        for (int i = 0; i < N; ++i) {
            bool flags[9] = {true, cf[i].diam_le3, cf[i].diam_eq4, cf[i].is_2spider,
                             cf[i].is_spider, cf[i].is_cat, cf[i].nl_le3, cf[i].is_unimodal_3star, cf[i].nl_le4};
            for (int c = 0; c < 9; ++c) if (flags[c]) { tot[c]++; ok[c] += pass[i]; }
        }
        cout << left << setw(4) << k;
        for (int c = 0; c < 9; ++c) {
            string cell = to_string(ok[c]) + "/" + to_string(tot[c]);
            cout << right << setw(13) << cell;
        }
        cout << endl;
    }
    return 0;
}
