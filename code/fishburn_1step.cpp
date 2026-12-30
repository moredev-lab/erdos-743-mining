#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <omp.h>
#include <queue>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

using namespace std;

// ============================================================================
// 1. Exact Non-Isomorphic Rooted & Free Tree Generator (Centroid Bijection)
// ============================================================================

struct RootedTree {
    int n;
    vector<int> children; // indices into rooted[child_size]
    vector<int> child_sizes;
};

struct FreeTree {
    int n;
    vector<pair<int, int>> edges;
    vector<vector<int>> adj;
    vector<int> deg;
};

// Recursively build edges for a rooted tree given its size & index in rooted_by_size
static int build_rooted_edges(
    int sz, int idx, int parent_id, int &next_id,
    const vector<vector<RootedTree>> &rooted_by_size,
    vector<pair<int, int>> &edges
) {
    int my_id = next_id++;
    if (parent_id != -1) {
        edges.push_back({parent_id, my_id});
    }
    const auto &rt = rooted_by_size[sz][idx];
    for (size_t i = 0; i < rt.children.size(); ++i) {
        build_rooted_edges(rt.child_sizes[i], rt.children[i], my_id, next_id, rooted_by_size, edges);
    }
    return my_id;
}

// Enumerate non-decreasing sequences of (size, idx) summing to rem_size
// with size <= max_sz, and if size == max_sz then idx >= min_idx_for_max_sz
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
    if (k == 1) {
        FreeTree ft;
        ft.n = 1;
        ft.adj.resize(1);
        ft.deg = {0};
        res.push_back(ft);
        return res;
    }
    // Case 1: unique centroid, all subtrees have size <= (k - 1) / 2
    {
        vector<RootedTree> unicentroid;
        vector<int> cs, ci;
        int max_branch = (k - 1) / 2;
        enum_subtrees(k - 1, max_branch, 0, rooted, cs, ci, unicentroid, k);
        for (const auto &rt : unicentroid) {
            FreeTree ft;
            ft.n = k;
            int next_id = 1;
            for (size_t i = 0; i < rt.children.size(); ++i) {
                build_rooted_edges(rt.child_sizes[i], rt.children[i], 0, next_id, rooted, ft.edges);
            }
            ft.adj.assign(k, {});
            ft.deg.assign(k, 0);
            for (auto [u, v] : ft.edges) {
                ft.adj[u].push_back(v);
                ft.adj[v].push_back(u);
                ft.deg[u]++;
                ft.deg[v]++;
            }
            res.push_back(move(ft));
        }
    }
    // Case 2: bicentroid (only when k is even)
    if (k % 2 == 0) {
        int half = k / 2;
        int cnt = (int)rooted[half].size();
        for (int a = 0; a < cnt; ++a) {
            for (int b = a; b < cnt; ++b) {
                FreeTree ft;
                ft.n = k;
                int next_id = 0;
                int r1 = build_rooted_edges(half, a, -1, next_id, rooted, ft.edges);
                int r2 = build_rooted_edges(half, b, -1, next_id, rooted, ft.edges);
                ft.edges.push_back({r1, r2});
                ft.adj.assign(k, {});
                ft.deg.assign(k, 0);
                for (auto [u, v] : ft.edges) {
                    ft.adj[u].push_back(v);
                    ft.adj[v].push_back(u);
                    ft.deg[u]++;
                    ft.deg[v]++;
                }
                res.push_back(move(ft));
            }
        }
    }
    return res;
}

// Canonical AHU string for a free tree (used for double-checking uniqueness & reporting)
static string ahu_rooted(int u, int p, const vector<vector<int>> &adj) {
    vector<string> subs;
    for (int v : adj[u]) {
        if (v != p) subs.push_back(ahu_rooted(v, u, adj));
    }
    sort(subs.begin(), subs.end());
    string s = "(";
    for (const auto &sub : subs) s += sub;
    s += ")";
    return s;
}

static vector<int> tree_centers(const FreeTree &t) {
    int n = t.n;
    if (n <= 2) {
        vector<int> c(n);
        iota(c.begin(), c.end(), 0);
        return c;
    }
    vector<int> deg = t.deg;
    vector<int> leaves;
    for (int i = 0; i < n; ++i) if (deg[i] == 1) leaves.push_back(i);
    int rem = n;
    while (rem > 2) {
        rem -= (int)leaves.size();
        vector<int> nleaves;
        for (int u : leaves) {
            for (int v : t.adj[u]) {
                if (--deg[v] == 1) nleaves.push_back(v);
            }
        }
        leaves = move(nleaves);
    }
    return leaves;
}

static string canonical_ahu(const FreeTree &t) {
    auto centers = tree_centers(t);
    string best;
    for (int c : centers) {
        string s = ahu_rooted(c, -1, t.adj);
        if (best.empty() || s < best) best = s;
    }
    return best;
}

// Compute automorphism orbit representatives of vertices in a tree (exact via rooted AHU from each vertex)
static vector<int> vertex_orbit_ids(const FreeTree &t) {
    vector<string> sigs(t.n);
    for (int i = 0; i < t.n; ++i) sigs[i] = ahu_rooted(i, -1, t.adj);
    map<string, int> mp;
    vector<int> orb(t.n);
    int nxt = 0;
    for (int i = 0; i < t.n; ++i) {
        auto it = mp.find(sigs[i]);
        if (it == mp.end()) {
            mp[sigs[i]] = nxt;
            orb[i] = nxt++;
        } else {
            orb[i] = it->second;
        }
    }
    return orb;
}

// ============================================================================
// 2. Tree Structural Properties
// ============================================================================

struct TreeProps {
    int k;
    int diameter;
    int max_deg;
    int num_leaves;
    int bipart_small, bipart_large;
    int max_indep;
    bool is_caterpillar;
    bool is_spider;
    bool is_2spider; // spider with legs of length <= 2
    vector<int> deg_seq; // descending
    vector<int> nonleaf_deg_seq; // descending
    string edge_str;
};

static TreeProps analyze_tree(const FreeTree &t) {
    TreeProps p;
    p.k = t.n;
    p.deg_seq = t.deg;
    sort(p.deg_seq.rbegin(), p.deg_seq.rend());
    p.max_deg = p.deg_seq[0];
    p.num_leaves = 0;
    int deg_ge3 = 0;
    for (int d : t.deg) {
        if (d == 1) p.num_leaves++;
        else p.nonleaf_deg_seq.push_back(d);
        if (d >= 3) deg_ge3++;
    }
    sort(p.nonleaf_deg_seq.rbegin(), p.nonleaf_deg_seq.rend());

    // Diameter via 2 BFS
    auto bfs = [&](int start) {
        vector<int> dist(t.n, -1);
        queue<int> q;
        dist[start] = 0;
        q.push(start);
        int far = start;
        while (!q.empty()) {
            int u = q.front(); q.pop();
            if (dist[u] > dist[far]) far = u;
            for (int v : t.adj[u]) {
                if (dist[v] == -1) {
                    dist[v] = dist[u] + 1;
                    q.push(v);
                }
            }
        }
        return make_pair(far, dist);
    };
    auto [u1, d0] = bfs(0);
    auto [u2, d1] = bfs(u1);
    p.diameter = d1[u2];

    // Bipartition
    int c0 = 0, c1 = 0;
    for (int i = 0; i < t.n; ++i) {
        if (d0[i] % 2 == 0) c0++;
        else c1++;
    }
    p.bipart_small = min(c0, c1);
    p.bipart_large = max(c0, c1);

    // Max independent set via tree DP
    vector<int> dp0(t.n, 0), dp1(t.n, 0);
    auto dfs_mis = [&](auto &&self, int u, int par) -> void {
        dp0[u] = 0;
        dp1[u] = 1;
        for (int v : t.adj[u]) {
            if (v == par) continue;
            self(self, v, u);
            dp0[u] += max(dp0[v], dp1[v]);
            dp1[u] += dp0[v];
        }
    };
    dfs_mis(dfs_mis, 0, -1);
    p.max_indep = max(dp0[0], dp1[0]);

    // Caterpillar: deleting all leaves leaves a path (or empty/single vertex), i.e. every non-leaf has <= 2 non-leaf neighbors
    p.is_caterpillar = true;
    for (int i = 0; i < t.n; ++i) {
        if (t.deg[i] >= 2) {
            int nl_nbrs = 0;
            for (int v : t.adj[i]) if (t.deg[v] >= 2) nl_nbrs++;
            if (nl_nbrs > 2) {
                p.is_caterpillar = false;
                break;
            }
        }
    }

    // Spider: at most one vertex of degree >= 3
    p.is_spider = (deg_ge3 <= 1);

    // 2-spider: spider where all distances from hub (or some vertex if path) are <= 2
    p.is_2spider = false;
    if (p.is_spider) {
        if (deg_ge3 == 0) {
            p.is_2spider = (p.diameter <= 4);
        } else {
            int hub = -1;
            for (int i = 0; i < t.n; ++i) if (t.deg[i] >= 3) hub = i;
            auto [far, dh] = bfs(hub);
            p.is_2spider = (dh[far] <= 2);
        }
    }

    ostringstream oss;
    for (size_t i = 0; i < t.edges.size(); ++i) {
        if (i) oss << ",";
        oss << t.edges[i].first << "-" << t.edges[i].second;
    }
    p.edge_str = oss.str();
    return p;
}

// ============================================================================
// 3. Independent Verifier for H_k = H_{k-2} (+) pi(T_k)
// ============================================================================

static int deg_H(int k, int i) {
    return (2 * i < k - 1) ? (i + 1) : i;
}

static bool verify_fishburn_decomposition(const FreeTree &t, const vector<int> &pi) {
    int k = t.n;
    if ((int)pi.size() != k) return false;
    vector<int> seen(k, 0);
    for (int i = 0; i < k; ++i) {
        if (pi[i] < 0 || pi[i] >= k || seen[pi[i]]) return false;
        seen[pi[i]] = 1;
    }
    // Build adjacency matrix of H_k
    vector<vector<int>> adj(k, vector<int>(k, 0));
    for (int i = 0; i < k; ++i) {
        for (int j = i + 1; j < k; ++j) {
            if (i + j >= k - 1) {
                adj[i][j] = adj[j][i] = 1;
            }
        }
    }
    // Remove edges of pi(T_k)
    for (auto [u, v] : t.edges) {
        int a = pi[u], b = pi[v];
        if (!adj[a][b]) return false; // edge not in H_k or duplicate!
        adj[a][b] = adj[b][a] = 0;
    }
    // Explicitly check that remaining graph is isomorphic to H_{k-2} U 2K_1
    // by iterative threshold peeling:
    // Step 0: remove 2 vertices of degree 0.
    // Then for m = k-2 down to 2 by 2: must find a vertex of degree m-1 (universal among remaining)
    // and a vertex of degree 1 (adjacent ONLY to that universal vertex), remove both!
    vector<int> active(k, 1);
    vector<int> cur_deg(k, 0);
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < k; ++j) cur_deg[i] += adj[i][j];

    int zeros = 0;
    for (int i = 0; i < k; ++i) {
        if (cur_deg[i] == 0) {
            active[i] = 0;
            zeros++;
            if (zeros == 2) break;
        }
    }
    if (zeros != 2) return false;

    int m = k - 2;
    while (m >= 2) {
        int univ = -1, leaf = -1;
        for (int i = 0; i < k; ++i) {
            if (!active[i]) continue;
            if (cur_deg[i] == m - 1 && univ == -1) univ = i;
        }
        if (univ == -1) return false;
        for (int i = 0; i < k; ++i) {
            if (!active[i] || i == univ) continue;
            if (cur_deg[i] == 1 && adj[i][univ]) {
                leaf = i;
                break;
            }
        }
        if (leaf == -1) return false;
        // Verify univ is adjacent to all other active vertices
        for (int i = 0; i < k; ++i) {
            if (active[i] && i != univ && !adj[univ][i]) return false;
        }
        // Remove univ and leaf
        active[univ] = 0;
        active[leaf] = 0;
        for (int i = 0; i < k; ++i) {
            if (active[i]) {
                cur_deg[i] -= adj[i][univ];
                cur_deg[i] -= adj[i][leaf];
            }
        }
        m -= 2;
    }
    // If m == 1, the single remaining vertex must have degree 0
    if (m == 1) {
        for (int i = 0; i < k; ++i) {
            if (active[i] && cur_deg[i] != 0) return false;
        }
    }
    return true;
}

// ============================================================================
// 4. Exact Peeling Backtracker for H_k = H_{k-2} (+) T_k
// ============================================================================

struct FishburnSolver {
    int k;
    int half; // floor(k / 2)
    const FreeTree &t;
    vector<int> orb; // vertex automorphism orbits (for step 0 symmetry breaking)
    vector<int> rem_res; // remaining target residual degree multiplicities
    vector<int> pi; // pi[v] = host position (or -1)
    vector<int> placed; // placed[v] = 1 if assigned
    vector<int> rem_deg; // number of currently unplaced neighbors of v in T_k
    uint64_t nodes_visited = 0;

    FishburnSolver(const FreeTree &tree) : k(tree.n), half(tree.n / 2), t(tree) {
        orb = vertex_orbit_ids(t);
        rem_res.assign(k, 0);
        if (k == 2) {
            rem_res[0] = 2;
        } else if (k == 3) {
            rem_res[0] = 3;
        } else {
            rem_res[0] = 2;
            for (int r = 1; r <= k - 3; ++r) rem_res[r] = 1;
            rem_res[(k - 2) / 2]++;
        }
        pi.assign(k, -1);
        placed.assign(k, 0);
        rem_deg = t.deg;
    }

    inline void place_v(int v, int pos) {
        pi[v] = pos;
        placed[v] = 1;
        for (int u : t.adj[v]) {
            if (!placed[u]) rem_deg[u]--;
        }
    }

    inline void unplace_v(int v) {
        for (int u : t.adj[v]) {
            if (!placed[u]) rem_deg[u]++;
        }
        placed[v] = 0;
        pi[v] = -1;
    }

    // Exact pruning check on remaining residual degrees vs remaining max/min possible degrees:
    // Not even needed if fast, or cheap check: none of the remaining unplaced vertices can have
    // degree > max remaining host degree = k - 1 - step!
    // Wait: at step `step`, remaining host positions are `step .. k - 1 - step`,
    // whose maximum H_k degree is `k - 1 - step`!
    // Wait: if any unplaced vertex v has t.deg[v] > k - 1 - step, IMPOSSIBLE!
    bool dfs(int step) {
        nodes_visited++;
        if (step == half) {
            if (k % 2 == 1) {
                // Find the unique remaining unplaced vertex for position half
                int v = -1;
                for (int i = 0; i < k; ++i) if (!placed[i]) { v = i; break; }
                int r = deg_H(k, half) - t.deg[v];
                if (r < 0 || rem_res[r] == 0) return false;
                pi[v] = half;
                return true;
            }
            return true;
        }

        int pos_lo = step;
        int pos_hi = k - 1 - step;
        int dH_lo = deg_H(k, pos_lo); // = step + 1
        int dH_hi = deg_H(k, pos_hi); // = k - 1 - step

        // Exact quick feasibility check:
        // Every remaining unplaced vertex must fit in some remaining host degree <= dH_hi.
        // In particular, if any unplaced vertex has t.deg[v] > dH_hi, fail immediately!
        // Also, if a vertex has t.deg[v] == dH_hi, it can ONLY go to pos_hi (since all other remaining
        // positions have dH <= dH_hi - 1, wait: for k even and step == half-1, pos_lo = m-1 has dH = m
        // and pos_hi = m has dH = m! So check carefully: max dH among {pos_lo..pos_hi} is ALWAYS dH_hi!).
        int forced_hi_cnt = 0;
        int forced_hi_v = -1;
        for (int u = 0; u < k; ++u) {
            if (!placed[u]) {
                if (t.deg[u] > dH_hi) return false;
                // Can u fit at any position < pos_hi? The max dH among pos_lo .. pos_hi-1 is:
                int second_max_dH = (pos_hi - 1 >= pos_lo) ? deg_H(k, pos_hi - 1) : -1;
                if (t.deg[u] > second_max_dH) {
                    forced_hi_cnt++;
                    forced_hi_v = u;
                }
            }
        }
        if (forced_hi_cnt > 1) return false;

        // Try candidates v for pos_lo:
        // Must have !placed[v], rem_deg[v] <= 1, and valid residual degree r_lo = dH_lo - t.deg[v]
        // Symmetry breaking at step == 0: only try one vertex per automorphism orbit!
        uint64_t tried_orbits = 0;

        for (int v = 0; v < k; ++v) {
            if (placed[v]) continue;
            if (rem_deg[v] > 1) continue;
            int r_lo = dH_lo - t.deg[v];
            if (r_lo < 0 || rem_res[r_lo] == 0) continue;

            if (step == 0) {
                if (orb[v] < 64) {
                    if (tried_orbits & (1ULL << orb[v])) continue;
                    tried_orbits |= (1ULL << orb[v]);
                }
            }

            if (rem_deg[v] == 1) {
                // Find the unique unplaced neighbor w of v -> FORCED to pos_hi!
                int w = -1;
                for (int u : t.adj[v]) {
                    if (!placed[u]) { w = u; break; }
                }
                if (forced_hi_cnt == 1 && forced_hi_v != w) continue;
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
                // rem_deg[v] == 0: w can be any other unplaced vertex (or forced_hi_v if forced)
                if (forced_hi_cnt == 1 && forced_hi_v == v) continue;
                rem_res[r_lo]--;
                place_v(v, pos_lo);

                int w_start = (forced_hi_cnt == 1) ? forced_hi_v : 0;
                int w_end = (forced_hi_cnt == 1) ? forced_hi_v + 1 : k;
                for (int w = w_start; w < w_end; ++w) {
                    if (placed[w]) continue;
                    int r_hi = dH_hi - t.deg[w];
                    if (r_hi < 0 || rem_res[r_hi] == 0) continue;
                    rem_res[r_hi]--;
                    place_v(w, pos_hi);
                    if (dfs(step + 1)) return true;
                    unplace_v(w);
                    rem_res[r_hi]++;
                }

                unplace_v(v);
                rem_res[r_lo]++;
            }
        }
        return false;
    }

    bool solve(vector<int> &out_pi) {
        if (dfs(0)) {
            out_pi = pi;
            return true;
        }
        return false;
    }
};

// ============================================================================
// Main Driver
// ============================================================================

int main(int argc, char **argv) {
    int max_k = 13;
    if (argc >= 2) max_k = stoi(argv[1]);

    // Known OEIS A000081 (rooted) and A000055 (free) for k=1..16
    const vector<long long> A000081 = {0, 1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766, 12486, 32973, 87811, 235381};
    const vector<long long> A000055 = {0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320};

    int gen_rooted_max = max(max_k / 2 + 1, 10);
    auto rooted = generate_rooted_trees(gen_rooted_max);

    cout << "=== OEIS A000081 Rooted Tree Verification ===" << endl;
    for (int m = 1; m <= gen_rooted_max; ++m) {
        cout << "m=" << m << ": " << rooted[m].size();
        if (m < (int)A000081.size()) {
            cout << " (expected " << A000081[m] << ") "
                 << ((long long)rooted[m].size() == A000081[m] ? "OK" : "MISMATCH!");
        }
        cout << endl;
    }

    cout << "\n=== Fishburn 1-Step Reduction H_k = H_{k-2} (+) T_k (k=2.." << max_k << ") ===" << endl;
    cout << left << setw(4) << "k"
         << setw(8) << "A000055"
         << setw(8) << "Pass"
         << setw(8) << "Fail"
         << setw(12) << "VerifyErr"
         << setw(14) << "MaxNodes"
         << setw(10) << "Time(s)" << endl;

    ofstream fail_log("/home/antigravity/mathmining/erdos743/code/fishburn_1step_failures.txt");

    for (int k = 2; k <= max_k; ++k) {
        auto t0 = chrono::steady_clock::now();
        auto trees = generate_free_trees(k, rooted);
        if (k < (int)A000055.size() && (long long)trees.size() != A000055[k]) {
            cerr << "FATAL: Tree count mismatch at k=" << k << ": got " << trees.size()
                 << " expected " << A000055[k] << endl;
            return 1;
        }
        // For k <= 11, also verify AHU canonical uniqueness explicitly!
        if (k <= 11) {
            vector<string> ahus(trees.size());
            for (size_t i = 0; i < trees.size(); ++i) ahus[i] = canonical_ahu(trees[i]);
            sort(ahus.begin(), ahus.end());
            auto it = unique(ahus.begin(), ahus.end());
            if (it != ahus.end()) {
                cerr << "FATAL: Duplicate free tree detected at k=" << k << endl;
                return 1;
            }
        }

        int N = (int)trees.size();
        vector<int> ok(N, 0);
        vector<int> verr(N, 0);
        vector<uint64_t> nodes(N, 0);

        #pragma omp parallel for schedule(dynamic, 4)
        for (int i = 0; i < N; ++i) {
            FishburnSolver solver(trees[i]);
            vector<int> pi;
            bool solved = solver.solve(pi);
            nodes[i] = solver.nodes_visited;
            if (solved) {
                ok[i] = 1;
                if (!verify_fishburn_decomposition(trees[i], pi)) {
                    verr[i] = 1;
                }
            }
        }

        int pass_cnt = 0, fail_cnt = 0, err_cnt = 0;
        uint64_t max_nodes = 0;
        vector<int> failed_idxs;
        for (int i = 0; i < N; ++i) {
            if (ok[i]) pass_cnt++;
            else { fail_cnt++; failed_idxs.push_back(i); }
            err_cnt += verr[i];
            max_nodes = max(max_nodes, nodes[i]);
        }

        auto t1 = chrono::steady_clock::now();
        double elapsed = chrono::duration<double>(t1 - t0).count();

        cout << left << setw(4) << k
             << setw(8) << N
             << setw(8) << pass_cnt
             << setw(8) << fail_cnt
             << setw(12) << err_cnt
             << setw(14) << max_nodes
             << fixed << setprecision(3) << elapsed << endl;

        if (!failed_idxs.empty()) {
            fail_log << "=== k = " << k << " (" << failed_idxs.size() << " / " << N << " failing trees) ===\n";
            for (int idx : failed_idxs) {
                auto p = analyze_tree(trees[idx]);
                fail_log << "  idx=" << idx
                         << " diam=" << p.diameter
                         << " maxdeg=" << p.max_deg
                         << " leaves=" << p.num_leaves
                         << " bipart=(" << p.bipart_small << "," << p.bipart_large << ")"
                         << " alpha=" << p.max_indep
                         << " cat=" << p.is_caterpillar
                         << " spider=" << p.is_spider
                         << " 2spider=" << p.is_2spider
                         << " deg=[";
                for (size_t j = 0; j < p.deg_seq.size(); ++j) {
                    if (j) fail_log << ",";
                    fail_log << p.deg_seq[j];
                }
                fail_log << "] nonleaf=[";
                for (size_t j = 0; j < p.nonleaf_deg_seq.size(); ++j) {
                    if (j) fail_log << ",";
                    fail_log << p.nonleaf_deg_seq[j];
                }
                fail_log << "] edges={" << p.edge_str << "}\n";
            }
            fail_log.flush();
        }
    }
    fail_log.close();
    return 0;
}
