// Necessary conditions for MF-25 at an exact number of irredundant gates.
// Each invocation checks ALL degrees >= L. Rule out shorter programs
// separately. Read WINDOW-CUT.md for the price and merging arguments.
// A nonempty terminal set has no sufficiency interpretation.
#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int maxm = 16;
using D = array<uint16_t, maxm>;
struct H {
  size_t operator()(D const &v) const {
    uint64_t x = 17;
    for (auto d : v)
      x = (x ^ d) * 1099511628211ULL;
    return x;
  }
};
int M, L, C;
bool original_back = false;
int nclip = 7;
constexpr size_t cap = 2000000;
using Table = unordered_map<D, int, H>;
array<Table, maxm + 1> tab;
array<array<Table, 20>, maxm + 1> windows;
array<int64_t, maxm + 1> probes;
int high(const D &d, int n, int a) {
  int h = 0;
  while (h < n && d[h] > a)
    ++h;
  return h;
}
bool has(const D &d, int n, int a) {
  if (a < 1)
    return false;
  return binary_search(d.begin(), d.begin() + n, a, greater<int>());
}
D insert_at(const D &d, int n, int z) {
  auto p = d;
  int j = n;
  if (z > 65535 || n >= maxm)
    throw runtime_error("input too large");
  while (j > 0 && p[j - 1] < z) {
    p[j] = p[j - 1];
    --j;
  }
  p[j] = (uint16_t)z;
  return p;
}
// n is the number of old positive pivots, t the number of gates still
// available. With B charge units left, L+B bounds the target degree.
bool room(const D &d, int n, int len, int B) {
  int t = M + 1 - n, X = d[0];
  if (B < 0 || (X << t) < L)
    return false;
  int h = high(d, len, L + B);
  if (h) {
    int c1 = 3 * h + (t - 1) * min({2 * h, n, 3});
    int c2 = M + max(2, h + t - 1);
    if (B < min(c1, c2))
      return false;
  }
  if (B >= M + 2)
    return true;
  if (X > L) {
    int hh = 0;
    while (hh < len && d[hh] > L) {
      if (hh && d[hh] + 3 * hh <= L + B - 2 * (t - 1))
        return true;
      ++hh;
    }
    if (3 * hh <= B - 2 * (t - 1))
      return true;
  }
  int r = max(L, X);
  if (r > L + B)
    return false;
  int u = 2 * t - B + (r - L);
  return u <= 0 || (int64_t(X) << (u / 2)) * (u % 2 ? 3 : 2) <= 2 * r;
}
int extra(const D &d, int n, int i, int j, int z) {
  int fee = 0;
  for (int p = j + 1; p < n && d[i] + d[p] > z; ++p)
    if (!has(d, n, d[i] + d[p]))
      ++fee;
  if (i != j)
    for (int p = i + 1; p < n && d[j] + d[p] > z; ++p) {
      int s = d[j] + d[p];
      if (!has(d, n, s) && !(s > d[i] && has(d, n, s - d[i])))
        ++fee;
    }
  return fee;
}
bool finish(const D &d, int n, int z, int B) {
  if (z >= L && z + high(d, n, z) <= L + B)
    return true;
  int h = high(d, n, max(z, L) - 1);
  return h > 0 && d[h - 1] + h - 1 <= L + B;
}
// Only use a compressed suffix with B < n. A product with loss at
// most B has both heads visible and z >= a+d[B], even after cancellation.
bool possible(D d, int n, int B) {
  int len = B + 1, t = M - n + 1;
  if (!room(d, n, len, B))
    return false;
  fill(d.begin() + len, d.end(), uint16_t(0));
  Table &seen = windows[n][B];
  if (auto it = seen.find(d); it != seen.end())
    return it->second != 0;
  auto ok = [&]() {
    ++probes[n];
    for (int i = 0; 2 * i <= B; ++i)
      for (int j = i; i + j <= B; ++j) {
        int a = d[i], s = a + d[j], u = i + j;
        bool rep = has(d, len, s);
        int lo = rep ? a + d[B] : s;
        int hi = rep ? s - 1 : s;
        if (t == 1) {
          if (d[0] < L && hi < L)
            continue;
          hi = min(hi, L + B - u);
        }
        for (int z = hi; z >= lo; --z)
          if (!has(d, len, z)) {
            int e = u + (rep ? extra(d, len, i, j, z) : 0);
            if (e > B)
              break;
            e = max(e, 3 * n - 1 - z - high(d, len, z));
            if (e > B)
              continue;
            if (t == 1) {
              if (finish(d, len, z, B - e))
                return true;
            } else if (possible(insert_at(d, len, z), n + 1, B - e))
              return true;
          }
      }
    return false;
  }();
  if (seen.size() < cap / 2)
    seen.emplace(d, ok);
  return ok;
}
bool allowed(const D &d, int n, int B) {
  if (B < n && B <= nclip)
    return possible(d, n, B);
  if (!room(d, n, n, B))
    return false;
  if (n == M) {
    for (int i = 0; i < n && 2 * i <= B; ++i)
      for (int j = i; j < n && i + j <= B; ++j) {
        int s = d[i] + d[j];
        if (has(d, n, s)) {
          if (d[0] >= L)
            return true;
        } else if (finish(d, n, s, B - i - j))
          return true;
      }
    return false;
  }
  return true;
}

int defect(vector<int> v) {
  sort(v.begin(), v.end());
  int q = 0;
  for (int k = 0; k < (int)v.size(); ++k)
    q = max(q, k + 1 - v[k]);
  return q; // The caller includes pivot 1 in this second multiset.
}
// Compute the two product-space bounds of BELLMAN section 2 just once
// per factor pair. The old-pair downset is a suffix in every row.
struct PairPrice {
  vector<int> weights;
  int rho = -1, vmax = 0;
  vector<int> union_vals;
  void init(const D &d, int n, int i, int j) {
    int lower = n;
    vector<int> all;
    for (int p = 0; p < n; ++p) {
      for (int q = p; q < lower; ++q)
        if (has(d, n, d[p] + d[q])) {
          lower = q;
          break;
        }
      for (int q = p; q < n; ++q) {
        bool E = p >= i && q >= j;
        int val = d[p] + d[q];
        if (E && !has(d, n, val))
          weights.push_back(val);
        if (E)
          all.push_back(val);
        if (E || q >= lower)
          union_vals.push_back(val);
      }
    }
    sort(weights.begin(), weights.end());
    weights.erase(unique(weights.begin(), weights.end()), weights.end());
    sort(union_vals.begin(), union_vals.end());
    // The first multiset starts at 2. Include the cut h=1.
    int u = int(union_vals.size()), du = -1;
    for (int k = 0; k < u; ++k) {
      du = max(du, k + 1 - union_vals[k]);
      if (k && union_vals[k] == union_vals[k - 1])
        vmax = union_vals[k];
    }
    int ne = int(all.size());
    all.insert(all.end(), d.begin(), d.begin() + n);
    rho = min(u - du - n, ne - defect(all));
  }
  int eval(const D &d, int n, int i, int j, int z) {
    if (rho < 0)
      init(d, n, i, j);
    if (z > vmax && !binary_search(union_vals.begin(), union_vals.end(), z))
      return 100000;
    int e = int(weights.end() - upper_bound(weights.begin(), weights.end(), z));
    return 2 * n - 1 - rho + e;
  }
};
// Union of missing high rows followed by the low-coordinate saving.
int core(const D &d, int n, int i, int j, int z, int q) {
  int v = max(q, 3 * n - 1 - z - high(d, n, z));
  if (n >= 4 && i == 1 && j == 1 && d[0] == 2 * d[1] &&
      2 * d[2] > max(z, d[1] + d[3]))
    v = max(v, 4);
  int p = n - 1, s = n - 1, count = 0;
  while (p > j || s > i) {
    int a = p > j ? d[p] + d[i] : 1000000;
    int b = s > i ? d[s] + d[j] : 1000000;
    int u = min(a, b);
    if (u >= z)
      break;
    if (a <= b)
      --p;
    else
      --s;
    ++count;
    v = max(v, q + count - u + n - high(d, n, u));
  }
  return v;
}
template <typename F> bool edges(const D &d, int n, int B, int need, F emit) {
  if (B < 0)
    return false;
  for (int i = 0; i < n && 2 * i <= B; ++i)
    for (int j = i; j < n && i + j <= B; ++j) {
      int a = d[i], b = d[j], s = a + b;
      if (need && s < need)
        continue;
      bool rep = has(d, n, s);
      int hi = s, lo = s;
      if (rep) {
        hi = s - 1;
        lo = B < n ? a + d[B] : 3;
        if (s == d[0]) {
          int c = 0;
          for (int p = 1; p < n && 2 * d[p] >= s; ++p)
            if (has(d, n, s - d[p]))
              ++c;
          if (c == 1)
            hi = min(hi, max(a + (j + 1 < n ? d[j + 1] : 0),
                             b + (i + 1 < n ? d[i + 1] : 0)));
        }
      }
      if (need) {
        if (need < lo || need > hi)
          continue;
        hi = need;
        lo = need;
      }
      if (n == M) {
        if (d[0] < L)
          lo = max(lo, L);
        hi = min(hi, L + B - i - j);
      }
      PairPrice price;
      for (int z = hi; z >= lo; --z)
        if (!has(d, n, z)) {
          int q = i + j + (rep ? extra(d, n, i, j, z) : 0);
          if (q > B)
            break;
          int e = core(d, n, i, j, z, q);
          if (e > B)
            continue;
          e = max(e, price.eval(d, n, i, j, z));
          if (e <= B && emit(a, b, z, e))
            return true;
        }
    }
  return false;
}
// Reconstruct a possible path. After parallelity is lost we still
// need the ordering test at each preceding transition.
bool back(const D &d, int n, int A, int Z, int r, int B, int tail,
          int lastsum) {
  auto f = tab[n].find(d);
  if (f == tab[n].end() || f->second > B)
    return false;
  if (original_back && A >= Z)
    return true;
  if (tail >= 2 && A < Z) {
    int q = min(2 * tail, n), p = q * n - q * (q - 1) / 2;
    if (n >= 2 && d[0] <= r && r < 2 * d[0]) {
      int j = 1;
      for (int i = 1; i < n; ++i)
        j += d[0] + d[i] > max(2 * d[1], r);
      p -= min(q, j);
    }
    // A high principal 2 by 2 zero block, valid for every rank stratum.
    if (!original_back && n >= 3 && 2 * d[1] > max(d[0] + d[2], r)) {
      int N = n - 2, mx = 0;
      auto cost = [](int x, int y) { return x * y - y * (y - 1) / 2; };
      for (int s = 0; s <= min({2, N, q / 2}); ++s) {
        // A full row rank rectangular block pays for its leading zero.
        int save = (s == 2 && d[0] + d[2] > r) ? 1 : 0;
        mx = max(mx, s * (n - s) - save + cost(N, s)
                         + cost(N - s, min(N - s, q - 2 * s)));
      }
      p = min(p, mx);
    }
    if ((n - 1) * (n - 2) - f->second + n + p < r)
      return false;
  }
  if (n == 1)
    return true;
  for (int i = 0; i < n - 1; ++i) {
    int w = d[i];
    if (original_back ? (tail == 1 && w > r && w > lastsum) : w > lastsum)
      continue;
    D v = d;
    for (int h = i; h < n - 1; ++h)
      v[h] = d[h + 1];
    v[n - 1] = 0;
    auto g = tab[n - 1].find(v);
    if (g == tab[n - 1].end() || g->second > B)
      continue;
    if (edges(v, n - 1, B - g->second, w, [&](int a, int b, int z, int e) {
          return back(v, n - 1, max(A, a), min(Z, z), r, B - e, tail + 1,
                      a + b);
        }))
      return true;
  }
  return false;
}

int scan() {
  D ini{};
  ini[0] = 1;
  tab[1][ini] = 0;
  map<int, int> last, pass;
  for (int n = 1; n <= M; ++n) {
    for (auto &it : tab[n]) {
      const auto &d = it.first;
      int e = it.second;
      edges(d, n, C - L - e, 0, [&](int a, int b, int z, int fee) {
        if (n == M) {
          auto test = [&](int r) {
            int B = C - r - fee - high(d, n, r);
            if (B >= e && r >= L && z <= r) {
              ++last[r];
              if (back(d, n, a, z, r, B, 1, a + b)) {
                int cnt = ++pass[r];
                if (cnt <= 3) {
                  cout << "candidate " << r << " { ";
                  for (int i = 0; i < n; ++i)
                    cout << d[i] << " ";
                  cout << "} " << a << " " << b << " " << z << " loss " << e
                       << "+" << fee << endl;
                }
              }
            }
          };
          test(z);
          for (int i = 0; i < n && d[i] >= max(z, L); ++i)
            test(d[i]);
          return false;
        }
        int next = e + fee;
        auto w = insert_at(d, n, z);
        if (!allowed(w, n + 1, C - L - next))
          return false;
        auto entry = tab[n + 1].emplace(w, next);
        if (!entry.second && entry.first->second > next)
          entry.first->second = next;
        if (tab[n + 1].size() > cap)
          throw runtime_error("state limit");
        return false;
      });
    }
    if (n < M)
      cout << n << " prefix states " << tab[n + 1].size() << " suffix queries "
           << probes[n + 1] << endl;
  }
  for (auto p : last)
    cout << "degree " << p.first << " exposed " << p.second << " remaining "
         << pass[p.first] << endl;
  for (auto p : pass)
    if (p.second > 0)
      return p.first;
  return 0;
}
int main(int argc, char **argv) {
  if (argc < 3 || argc > 5)
    throw runtime_error("usage: window_cut m lower [width] [--old-back]");
  M = stoi(argv[1]);
  L = stoi(argv[2]);
  if (argc > 3)
    nclip = stoi(argv[3]);
  if (argc == 5) {
    if (string(argv[4]) != "--old-back")
      throw runtime_error("unknown option");
    original_back = true;
  }
  if (M < 3 || M > maxm || L < 3 || L > 65536 || nclip > maxm || nclip < -1)
    throw runtime_error("bad input");
  C = M * M + 1;
  cout << "m " << M << " filter >= " << L << " window budget " << nclip
       << " backward rule " << (original_back ? "old" : "new") << endl;
  int answer = scan();
  cout << (answer ? "UNRESOLVED" : "EXCLUDED") << endl;
  return answer ? 1 : 0;
}
