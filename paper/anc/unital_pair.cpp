// Theorem 15 (GROWTH.md): first difference of the unital pair for larger parameters with i = j = 1, computed from the graphs.
// g++ -O3 -march=native -fopenmp -o unital_pair unital_pair.cpp;  usage: unital_pair rmax
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef bitset<1600> Bt; typedef vector<vector<int>> G;
static int first(const G& a, int s, int q) { int d = a.size(); vector<Bt> p(d), n(d); vector<vector<int>> open(d); for (int i = 0; i < d; i++) { p[i][i] = 1; for (int j = 0; j < i; j++) open[i].push_back(j); }
  for (int k = 1;; k++) { for (int x = 0; x < d; x++) { n[x].reset(); for (int y : a[x]) n[x] |= p[y]; } for (int z = 0; z < d; z++) if (z != s) { bool h = false, g = false; for (int e : a[z]) h |= p[q][e], g |= n[s][e]; if (h && !g) return k; }
    bool ch = false; vector<pair<int,int>> add; for (int x = 0; x < d; x++) { size_t w = 0; for (int y : open[x]) { bool m = false; for (int e : a[y]) if (n[x][e]) { m = true; break; } if (m) { add.push_back({x, y}); ch = true; } else open[x][w++] = y; } open[x].resize(w); } if (!ch) return 0; for (auto& [x, y] : add) p[x][y] = p[y][x] = 1; } }




int main(int c, char** v) { int R = atoi(v[1]); 
  #pragma omp parallel for schedule(dynamic)
  for (int q = 2*R+1; q >= 2; q--) { int r = q/2, x = q % 2 ? r : r-1, M = x+2, l = (2*r+1)*M; vector<int> L = {l, l-1, l+x}; for (int t = 0; t < r; t++) L.push_back(1); int k = L.size(), n = 0; vector<int> S(k), E(k); for (int t = 0; t < k; t++) { S[t] = n; n += L[t]; E[t] = n-1; } if (n > 1600) continue; G g(n);
    for (int t = 0; t < k; t++) for (int y = S[t]; y < E[t]; y++) g[y].push_back(y+1); g[E[0]].push_back(S[0]); for (int t = 3; t < k; t++) { g[E[0]].push_back(S[t]); g[E[t]].push_back(S[0]); if (t+1 < k) g[E[t]].push_back(S[t+1]); } g[E[k-1]].push_back(S[2]); g[E[1]] = {S[1], S[3], S[2]}; g[E[2]] = {S[1], S[0]};
    int f = first(g, E[0], S[2]);
    #pragma omp critical
    { printf("r=%d x=%d l=%d: d=%d first difference %d predicted %d %s  2d-2=%d  f/d^1.5=%.3f\n", r, x, l, n, f, M*l, f == M*l ? "ok" : "NO", 2*n-2, f/pow(n, 1.5)); fflush(stdout); } } }
