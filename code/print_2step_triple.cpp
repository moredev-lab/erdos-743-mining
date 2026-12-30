#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

static int deg_H(int k, int i) { return (2 * i < k - 1) ? (i + 1) : i; }

static bool can_assign_leaves_3hubs(
    uint32_t Nu, uint32_t Nm, uint32_t Nv, uint32_t pool,
    int p, int q, int r,
    uint32_t &out_Lu, uint32_t &out_Lm, uint32_t &out_Lv
) {
    uint32_t Au = Nu & pool, Am = Nm & pool, Av = Nv & pool;
    if ((Au | Am | Av) != pool) return false;
    int cnt[8] = {0}; vector<int> verts[8];
    for (uint32_t mm = pool; mm; mm &= mm - 1) {
        int x = __builtin_ctz(mm);
        int b = ((Au >> x) & 1) | (((Am >> x) & 1) << 1) | (((Av >> x) & 1) << 2);
        cnt[b]++; verts[b].push_back(x);
    }
    int rp = p - cnt[1], rq = q - cnt[2], rr = r - cnt[4];
    if (rp < 0 || rq < 0 || rr < 0) return false;
    for (int x3 = 0; x3 <= cnt[3]; ++x3) {
        int m3 = cnt[3] - x3; if (x3 > rp || m3 > rq) continue;
        for (int x5 = 0; x5 <= cnt[5]; ++x5) {
            int v5 = cnt[5] - x5; if (x3 + x5 > rp || v5 > rr) continue;
            int n7 = rp - x3 - x5; if (n7 < 0 || n7 > cnt[7]) continue;
            int rm = rq - m3, rv = rr - v5;
            int x6_lo = max(0, rm - (cnt[7] - n7)), x6_hi = min(cnt[6], rm);
            if (x6_lo <= x6_hi) {
                int x6 = x6_lo, v6 = cnt[6] - x6, m7 = rm - x6, v7 = rv - v6;
                if (m7 >= 0 && v7 >= 0 && n7 + m7 + v7 == cnt[7]) {
                    out_Lu = out_Lm = out_Lv = 0;
                    for (int x : verts[1]) out_Lu |= (1u << x);
                    for (int x : verts[2]) out_Lm |= (1u << x);
                    for (int x : verts[4]) out_Lv |= (1u << x);
                    for (int i = 0; i < cnt[3]; ++i) (i < x3 ? out_Lu : out_Lm) |= (1u << verts[3][i]);
                    for (int i = 0; i < cnt[5]; ++i) (i < x5 ? out_Lu : out_Lv) |= (1u << verts[5][i]);
                    for (int i = 0; i < cnt[6]; ++i) (i < x6 ? out_Lm : out_Lv) |= (1u << verts[6][i]);
                    for (int i = 0; i < cnt[7]; ++i) {
                        if (i < n7) out_Lu |= (1u << verts[7][i]);
                        else if (i < n7 + m7) out_Lm |= (1u << verts[7][i]);
                        else out_Lv |= (1u << verts[7][i]);
                    }
                    return true;
                }
            }
        }
    }
    return false;
}

static void print_mask(uint32_t m) {
    cout << "{"; bool first = true;
    for (int i = 0; i < 32; ++i) if (m & (1u << i)) { if (!first) cout << ","; cout << i; first = false; }
    cout << "}";
}

int main() {
    for (int k : {7, 9, 11, 13}) {
        int p1 = (k - 3) / 2, r1 = (k - 3) - p1;
        int p2 = (k - 5) / 2, r2 = (k - 5) - p2;
        vector<uint32_t> H(k, 0);
        for (int i = 0; i < k; ++i) for (int j = i + 1; j < k; ++j) if (i + j >= k - 1) { H[i] |= (1u<<j); H[j] |= (1u<<i); }
        vector<int> target(k, 0);
        target[0] = 4;
        for (int i = 1; i <= k - 5; ++i) target[i] = 1;
        target[(k - 4) / 2]++;

        int u1 = k - 2, m1 = 1, v1 = k - 1;
        uint32_t all = (1u << k) - 1;
        uint32_t pool1 = all & ~(1u << u1) & ~(1u << m1) & ~(1u << v1);
        uint32_t must_v1 = 1u << 0; // 0 only adjacent to k-1
        uint32_t both = pool1 & ~must_v1;
        vector<int> bv; for (uint32_t mm = both; mm; mm &= mm - 1) bv.push_back(__builtin_ctz(mm));
        vector<int> sel(bv.size(), 0); fill(sel.end() - p1, sel.end(), 1);
        bool done = false;
        do {
            uint32_t Lu1 = 0, Lv1 = must_v1;
            for (size_t i = 0; i < bv.size(); ++i) (sel[i] ? Lu1 : Lv1) |= (1u << bv[i]);
            vector<uint32_t> adj1 = H;
            auto re = [&](int a, int b) { adj1[a] &= ~(1u<<b); adj1[b] &= ~(1u<<a); };
            re(u1, m1); re(m1, v1);
            for (uint32_t x = Lu1; x; x &= x - 1) re(u1, __builtin_ctz(x));
            for (uint32_t x = Lv1; x; x &= x - 1) re(v1, __builtin_ctz(x));
            vector<int> deg1(k); for (int i = 0; i < k; ++i) deg1[i] = __builtin_popcount(adj1[i]);
            // Note 0 and 1 have deg1 == 0! So T2 uses ALL of {2..k-1}!
            uint32_t active = all & ~(1u << 0) & ~(1u << 1);
            vector<int> rc(k, 0); rc[0] = 2;
            for (int i = 2; i < k; ++i) rc[deg1[i] - 1]++;
            int du2 = p2 + 1, dm2 = 2, dv2 = r2 + 1;
            for (int m2 = 2; m2 < k && !done; ++m2) if (deg1[m2] >= dm2) {
                for (int u2 = 2; u2 < k && !done; ++u2) if (u2 != m2 && (adj1[m2] & (1u<<u2)) && deg1[u2] >= du2) {
                    for (int v2 = u2 + 1; v2 < k && !done; ++v2) if (v2 != m2 && (adj1[m2] & (1u<<v2)) && deg1[v2] >= dv2) {
                        int ru = deg1[u2] - du2, rm = deg1[m2] - dm2, rv = deg1[v2] - dv2;
                        rc[deg1[u2]-1]--; rc[ru]++;
                        rc[deg1[m2]-1]--; rc[rm]++;
                        rc[deg1[v2]-1]--; rc[rv]++;
                        bool match = (rc == target);
                        rc[ru]--; rc[deg1[u2]-1]++;
                        rc[rm]--; rc[deg1[m2]-1]++;
                        rc[rv]--; rc[deg1[v2]-1]++;
                        if (!match) continue;
                        uint32_t pool2 = active & ~(1u<<u2) & ~(1u<<m2) & ~(1u<<v2);
                        uint32_t Lu2, Lm2, Lv2;
                        if (can_assign_leaves_3hubs(adj1[u2], adj1[m2], adj1[v2], pool2, p2, 0, r2, Lu2, Lm2, Lv2)) {
                            vector<uint32_t> adj2 = adj1;
                            auto re2 = [&](int a, int b) { adj2[a] &= ~(1u<<b); adj2[b] &= ~(1u<<a); };
                            re2(u2, m2); re2(m2, v2);
                            for (uint32_t x = Lu2; x; x &= x - 1) re2(u2, __builtin_ctz(x));
                            for (uint32_t x = Lv2; x; x &= x - 1) re2(v2, __builtin_ctz(x));
                            cout << "=== k=" << k << " ===" << endl;
                            cout << "  T1=S("<<p1<<",0,"<<r1<<"): u1="<<u1<<" m1="<<m1<<" v1="<<v1<<" Lu1="; print_mask(Lu1); cout<<" Lv1="; print_mask(Lv1); cout<<endl;
                            cout << "  T2=S("<<p2<<",0,"<<r2<<"): u2="<<u2<<" m2="<<m2<<" v2="<<v2<<" Lu2="; print_mask(Lu2); cout<<" Lv2="; print_mask(Lv2); cout<<endl;
                            cout << "  G2 residual degs: ";
                            for (int i = 0; i < k; ++i) cout << i << ":" << __builtin_popcount(adj2[i]) << " ";
                            cout << endl;
                            done = true;
                        }
                    }
                }
            }
        } while (!done && next_permutation(sel.begin(), sel.end()));
    }
}
