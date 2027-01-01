// Classical channels on d symbols, given by their support: col[x] = set of outputs of x (nonempty).
// G_k = confusability graph of the k-th power. Prints, over all supports, the longest strict chain
// G_1 < G_2 < ... and the largest k at which two channels with equal G_1..G_{k-1} first differ.
#include <cstdio>
#include <cstdlib>
#include <set>
#include <map>
#include <vector>
#include <unordered_set>
#include <string>
using namespace std;
int main(int c, char** v) {
  int d = atoi(v[1]), full = (1 << d) - 1, len = d*(d-1)/2 + 2;
  unordered_set<string> seqs; vector<int> col(d, 1), best; int longest = 0;
  while (true) {
    vector<int> p(col); string s; int chain = 1;
    for (int k = 0; k < len; k++) {
      int g = 0, b = 0;
      for (int x = 0; x < d; x++) for (int y = 0; y < x; y++, b++) if (p[x] & p[y]) g |= 1 << b;
      s += char(g & 255); s += char(g >> 8);
      if (k && (s[2*k] != s[2*k-2] || s[2*k+1] != s[2*k-1])) chain = k + 1;
      vector<int> q(d, 0);
      for (int x = 0; x < d; x++) for (int y = 0; y < d; y++) if (p[x] >> y & 1) q[x] |= col[y];
      p = q;
    }
    if (chain > longest) { longest = chain; best = col; }
    seqs.insert(s);
    int i = 0; while (i < d && col[i] == full) col[i++] = 1;
    if (i == d) break; col[i]++;
  }
  int depth = 1;
  for (int k = 1; k < len; k++) {
    map<string, set<string>> next;
    for (auto& s : seqs) next[s.substr(0, 2*k)].insert(s.substr(2*k, 2));
    for (auto& e : next) if (e.second.size() > 1) { depth = k + 1; break; }
  }
  printf("d=%d: sequences %zu, longest strict chain %d (supports", d, seqs.size(), longest);
  for (int x : best) printf(" %d", x);
  printf("), powers needed to separate %d, edge-count bound %d\n", depth, d*(d-1)/2);
}
