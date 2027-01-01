// Classical channels on d symbols, by support, up to relabelling (rows sorted by number of outputs), at most E edges.
// For m >= Lmin-1 looks for two channels with the same confusability graphs G_1..G_m and different G_{m+1}.
// Usage: classical_sparse d E Lmin [filter]   (OpenMP; filter 1: every symbol recurrent, 2: doubly stochastic support). Output: longest strict chain and the largest m+1, with examples.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <string>
#include <map>
#include <set>
#include <unordered_map>
#include <algorithm>
#include <numeric>
#include <omp.h>
using namespace std; typedef uint32_t u; int d, E, L, Fil = 0; int id[10][10];
typedef vector<u> Seq;
static int run(const int* a, u* G) {            // fills G[0..], returns the number of distinct systems
  int adj[10]; for (int x = 0; x < d; x++) adj[x] = 1 << x; u prev = 0; int n = 0;
  while (true) {
    int nb[10]; for (int x = 0; x < d; x++) { int r = 0, s = a[x]; while (s) { r |= adj[__builtin_ctz(s)]; s &= s-1; } nb[x] = r; }
    u g = 0; for (int x = 1; x < d; x++) for (int y = 0; y < x; y++) if (nb[x] & a[y]) g |= 1u << id[x][y];
    if (n && g == prev) return n; if (!n && !g) { G[0] = 0; return 1; }
    G[n++] = prev = g; for (int x = 0; x < d; x++) adj[x] = 1 << x;
    for (int x = 1; x < d; x++) for (int y = 0; y < x; y++) if (g >> id[x][y] & 1) { adj[x] |= 1 << y; adj[y] |= 1 << x; }
  }
}
static bool recurrent(const int* a) { int R[10]; for (int x = 0; x < d; x++) R[x] = a[x]; for (int k = 0; k < d; k++) for (int x = 0; x < d; x++) if (R[x] >> k & 1) R[x] |= R[k];
  for (int x = 0; x < d; x++) for (int y = 0; y < d; y++) if ((a[x] >> y & 1) && !(R[y] >> x & 1)) return false; return true; }
static bool total(const int* a) { // every edge lies in a permutation: F = partial matchings of the first rows, B = completions
  static thread_local vector<char> F, B; int f = 1 << d; F.assign(f, 0); B.assign(f, 0); F[0] = B[f-1] = 1;
  for (int s = 0; s < f; s++) if (F[s] && s != f-1) for (int y = 0, x = __builtin_popcount(s); y < d; y++) if ((a[x] >> y & 1) && !(s >> y & 1)) F[s | 1 << y] = 1;
  for (int s = f-2; s >= 0; s--) for (int y = 0, x = __builtin_popcount(s); y < d; y++) if ((a[x] >> y & 1) && !(s >> y & 1) && B[s | 1 << y]) B[s] = 1;
  int ok[10] = {0}; for (int s = 0; s < f-1; s++) if (F[s]) for (int y = 0, x = __builtin_popcount(s); y < d; y++) if ((a[x] >> y & 1) && !(s >> y & 1) && B[s | 1 << y]) ok[x] |= 1 << y;
  for (int x = 0; x < d; x++) if (ok[x] != a[x]) return false; return true; }
static u act(const vector<int>& p, u g) { u r = 0; while (g) { int b = __builtin_ctz(g); g &= g-1; static thread_local int X[45], Y[45]; static thread_local bool in = false;
  if (!in) { for (int x = 1; x < d; x++) for (int y = 0; y < x; y++) { X[id[x][y]] = x; Y[id[x][y]] = y; } in = true; } r |= 1u << id[p[X[b]]][p[Y[b]]]; } return r; }
int main(int c, char** v) {
  d = atoi(v[1]); E = atoi(v[2]); L = atoi(v[3]); if (c > 4) Fil = atoi(v[4]); int b = 0; for (int x = 0; x < d; x++) for (int y = 0; y < x; y++) id[x][y] = id[y][x] = b++;
  vector<vector<int>> by(d+1); for (int s = 1; s < 1 << d; s++) by[__builtin_popcount(s)].push_back(s);
  vector<vector<int>> degs; vector<int> cur; auto rec = [&](auto&& self, int mx, int left) -> void { if ((int)cur.size() == d) { degs.push_back(cur); return; }
    int rest = d - (int)cur.size() - 1; for (int k = 1; k <= mx && k + rest <= left; k++) { cur.push_back(k); self(self, k, left-k); cur.pop_back(); } }; rec(rec, d, E);
  map<Seq, vector<int>> all; int longest = 0; long long tot = 0; vector<int> bl;
  for (auto& dg : degs) { long long N = 1; for (int k : dg) N *= by[k].size(); tot += N;
    #pragma omp parallel
    { map<Seq, vector<int>> loc; int ll = 0; vector<int> lb;
      #pragma omp for schedule(dynamic, 4096)
      for (long long i = 0; i < N; i++) { int a[10]; long long r = i; for (int x = 0; x < d; x++) { auto& B = by[dg[x]]; a[x] = B[r % B.size()]; r /= B.size(); }
        if ((Fil == 1 && !recurrent(a)) || (Fil == 2 && !total(a))) continue; u G[64]; int n = run(a, G); if (n > ll) { ll = n; lb.assign(a, a+d); } if (n >= L-1) { Seq s(G, G+n); if (!loc.count(s)) loc[s] = vector<int>(a, a+d); } }
      #pragma omp critical
      { for (auto& e : loc) all.insert(e); if (ll > longest) { longest = ll; bl = lb; } } } }
  printf("filter %d: d=%d E<=%d supports %lld longest strict chain %d (", Fil, d, E, tot, longest); for (int x : bl) printf(" %d", x); printf(" ) sequences kept %zu\n", all.size()); fflush(stdout);
  vector<vector<int>> perms; vector<int> p(d); iota(p.begin(), p.end(), 0); do perms.push_back(p); while (next_permutation(p.begin(), p.end()));
  vector<pair<Seq, vector<int>>> A(all.begin(), all.end()); map<Seq, vector<int>> canon; int best = 0; vector<int> e1, e2; u full = (d*(d-1)/2 == 32) ? ~0u : (1u << d*(d-1)/2) - 1;
  #pragma omp parallel for schedule(dynamic, 16)
  for (size_t i = 0; i < A.size(); i++) { Seq s = A[i].first; vector<const vector<int>*> st; Seq m; 
    st.reserve(perms.size()); for (auto& q : perms) st.push_back(&q);
    for (size_t k = 0; k < s.size(); k++) { u mn = ~0u; vector<u> im(st.size()); for (size_t j = 0; j < st.size(); j++) { im[j] = act(*st[j], s[k]); mn = min(mn, im[j]); }
      bool moved = false; vector<const vector<int>*> t; for (size_t j = 0; j < st.size(); j++) { if (im[j] == mn) t.push_back(st[j]); else moved = true; }
      if (k && moved && (int)k+1 > best) {
        #pragma omp critical
        if ((int)k+1 > best) { best = k+1; e1 = A[i].second; e2.clear(); } }
      st = t; m.push_back(mn); }
    m.push_back(full+1u); // end marker: constant from here on
    #pragma omp critical
    canon.insert({m, A[i].second}); }
  map<Seq, map<u, vector<int>>> next; for (auto& e : canon) for (size_t k = 1; k < e.first.size(); k++) { u nx = e.first[k]; next[Seq(e.first.begin(), e.first.begin()+k)].insert({nx, e.second}); }
  for (auto& e : next) if (e.second.size() > 1 && (int)e.first.size()+1 > best) { best = e.first.size()+1; auto it = e.second.begin(); e1 = it->second; ++it; e2 = it->second; }
  printf("   canonical %zu  powers needed (if >= %d): %d   example A = (", canon.size(), L, best); for (int x : e1) printf(" %d", x); printf(" )  B = ("); for (int x : e2) printf(" %d", x); printf(" )%s\n", e2.empty() ? " B = relabelled A" : " up to relabelling");
}
