#include <algorithm>
#include <iostream>
#include <queue>
#include <vector>
using namespace std;

struct RootedTree { int n; vector<int> children, child_sizes; };
struct FreeTree { int n; vector<pair<int,int>> edges; vector<vector<int>> adj; vector<int> deg; };

static int build_rooted_edges(int sz, int idx, int par, int &nxt, const vector<vector<RootedTree>> &rb, vector<pair<int,int>> &es) {
    int id = nxt++; if (par != -1) es.push_back({par, id});
    for (size_t i = 0; i < rb[sz][idx].children.size(); ++i)
        build_rooted_edges(rb[sz][idx].child_sizes[i], rb[sz][idx].children[i], id, nxt, rb, es);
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
    vector<vector<RootedTree>> r(max_n + 1); r[1].push_back({1, {}, {}});
    for (int n = 2; n <= max_n; ++n) { vector<int> cs, ci; enum_subtrees(n - 1, n - 1, 0, r, cs, ci, r[n], n); }
    return r;
}
static vector<FreeTree> gen_free(int k, const vector<vector<RootedTree>> &r) {
    vector<FreeTree> res;
    vector<RootedTree> uc; vector<int> cs, ci;
    enum_subtrees(k - 1, (k - 1) / 2, 0, r, cs, ci, uc, k);
    for (const auto &rt : uc) {
        FreeTree f; f.n = k; int nxt = 1;
        for (size_t i = 0; i < rt.children.size(); ++i) build_rooted_edges(rt.child_sizes[i], rt.children[i], 0, nxt, r, f.edges);
        f.adj.assign(k, {}); f.deg.assign(k, 0);
        for (auto [u, v] : f.edges) { f.adj[u].push_back(v); f.adj[v].push_back(u); f.deg[u]++; f.deg[v]++; }
        res.push_back(move(f));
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
static void show(const string &label, const FreeTree &t) {
    vector<int> d = t.deg; sort(d.rbegin(), d.rend());
    cout << label << " (k=" << t.n << ") deg=[";
    for (size_t i = 0; i < d.size(); ++i) cout << (i ? "," : "") << d[i];
    cout << "] edges={";
    for (size_t i = 0; i < t.edges.size(); ++i) cout << (i ? "," : "") << t.edges[i].first << "-" << t.edges[i].second;
    cout << "}" << endl;
}
int main() {
    auto r = gen_rooted(6);
    auto t8 = gen_free(8, r);
    auto t10 = gen_free(10, r);
    show("T10[38]", t10[38]);
    show("T10[86]", t10[86]);
    show("T8[11]", t8[11]);
    show("T8[12]", t8[12]);
}
