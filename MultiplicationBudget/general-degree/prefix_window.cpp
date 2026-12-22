// Build next to window_cut.cpp. Only the additional necessary test and
// a scan that records EVERY passing terminal transition are new here.
#define main window_reference_entry
#include "window_cut.cpp"
#undef main

// Width 15 disables the new growth estimate and the recursive order test.
int horizon(int X, int n, int B) {
  if (nclip == 15)
    return B;
  if (B >= M + 2 || n < 2)
    return B;
  int H = 0;
  if (X < L) {
    int x = X;
    while (x * 2 <= L) {
      x *= 2;
      H += 2;
    }
    if (x * 3 <= 2 * L)
      ++H;
  }
  return min(B, max(0, B - 2 * (M + 1 - n) + H + 3));
}
// A cache is only a speed improvement. On collision compare the entire key.
struct MemoEntry {
  D d;
  uint16_t tag;
  bool result;
};
vector<MemoEntry> memo;
constexpr int HASHBITS = 24;
bool possible_cut(D d, int n, int B, int visible, bool need_top = false) {
  int len = min(visible, horizon(d[0], n, B) + 1), t = M - n + 1;
  if (!room(d, n, len, B))
    return false;
  fill(d.begin() + len, d.end(), uint16_t(0));
  if (t == 1 && d[0] < L) {
    for (int i = 0; i < len && 2 * i <= B && 2 * d[i] >= L; i++)
      for (int j = i; j < len && i + j <= B && d[i] + d[j] >= L; j++)
        if (d[i] + d[j] + i + j <= L + B)
          return true;
    return false;
  }
  if (memo.empty())
    memo.resize(1ULL << HASHBITS);
  uint16_t tag = uint16_t((n * 32 + B) * 2 + need_top);
  uint64_t k = tag;
  for (int i = 0; i < len; ++i)
    k = (k ^ d[i]) * 0x9E3779B185EBCA87ULL;
  MemoEntry &save = memo[k >> (64 - HASHBITS)];
  if (save.tag == tag && save.d == d)
    return save.result;
  // Never use a cache hit on a partial key. Hidden pivots are
  // below the last retained pivot, which stays below every new pivot.
  auto ok = [&]() {
    ++probes[n];
    for (int i = 0; i < len && 2 * i <= B; ++i)
      for (int j = i; j < len && i + j <= B; ++j) {
        int a = d[i], s = a + d[j], u = i + j;
        if (need_top && s < d[0])
          break;
        bool rep = has(d, len, s);
        int lo = rep ? a + d[len - 1] : s;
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
            } else if (possible_cut(insert_at(d, len, z), n + 1, B - e, len + 1,
                                    nclip != 15 && z > d[0]))
              return true;
          }
      }
    return false;
  }();
  save.d = d;
  save.tag = tag;
  save.result = ok;
  return ok;
}
bool allowed_cut(const D &d, int n, int B) {
  if (B >= 0 && n >= M - 5 && B <= (nclip == 15 ? 14 : 12) &&
      horizon(d[0], n, B) < n && horizon(d[0], n, B) <= nclip)
    return possible_cut(d, n, B, n);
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

int scan_all() {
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
                ++pass[r];
                cout << "candidate " << r << " { ";
                for (int i = 0; i < n; ++i)
                  cout << d[i] << " ";
                cout << "} " << a << " " << b << " " << z << " loss " << e
                     << "+" << fee << endl;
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
        if (auto it2 = tab[n + 1].find(w);
            it2 != tab[n + 1].end() && it2->second <= next)
          return false;
        if (!allowed_cut(w, n + 1, C - L - next))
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
  if (argc != 1 && argc != 2)
    throw runtime_error("usage: prefix_window [width]");
  M = 15;
  L = 201;
  C = M * M + 1;
  nclip = argc == 2 ? stoi(argv[1]) : 9;
  if (nclip != 9 && nclip != 15)
    throw runtime_error("invalid window");
  cout << "products " << M << " minimum " << L << " window " << nclip << endl;
  int result = scan_all();
  cout << (result ? "REQUIRES TERMINAL TEST" : "EXCLUDED") << endl;
  return 0;
}
