// Range validation for the cubic transverse model. Based on tail_tube.cpp.
// Read CUBIC-COVER.md. A process checks one parameter box at a time.
// Floating point supplies candidate polynomial coefficients and diagnostics.
// Only outward dyadic bounds take part in the final mathematical test.
#ifdef _WIN32
#define API extern "C" __declspec(dllexport)
#if defined(TUBE_BARE)
API int DllMain(void *, int, void *) { return 1; }
#endif
#else
#define API extern "C"
#endif
using S = long long;
using U = unsigned long long;
using I = __int128;
using B = unsigned __int128;
static_assert(sizeof(S) == 8 && sizeof(int) == 4 && sizeof(double) == 8);
constexpr int NMAX = 10,
              CAP = (NMAX + 1) * (NMAX + 2) * (NMAX + 3) * (NMAX + 4) / 24,
              ROW = 2800, PREC_BITS = 61;
int N, dim, top, fail;
int lo[NMAX + 2], pw[CAP][4], where0[NMAX + 1][NMAX + 1][NMAX + 1][NMAX + 1];
int addpos[CAP][CAP], axes[4], order0[CAP];
void setup(int n, int nd) {
  N = n;
  dim = nd;
  int nr = 0;
  for (int k = 0; k <= N; k++) {
    lo[k] = nr;
    for (int i = 0; i <= k; i++)
      for (int j = 0; j <= k - i; j++)
        for (int l = 0; l <= k - i - j; l++) {
          int q = k - i - j - l;
          if ((nd < 4 && q) || (nd < 3 && l) || (nd < 2 && j))
            continue;
          pw[nr][0] = i;
          pw[nr][1] = j;
          pw[nr][2] = l;
          pw[nr][3] = q;
          where0[i][j][l][q] = nr;
          order0[nr] = k;
          if (k == 1)
            axes[i ? 0 : j ? 1 : l ? 2 : 3] = nr;
          nr++;
        }
  }
  top = lo[N + 1] = nr;
  for (int a = 0; a < top; a++)
    for (int b = 0; b < lo[N + 1 - order0[a]]; b++)
      addpos[a][b] = where0[pw[a][0] + pw[b][0]][pw[a][1] + pw[b][1]]
                           [pw[a][2] + pw[b][2]][pw[a][3] + pw[b][3]];
}
inline int max0(int a) { return a > 0 ? a : 0; }
inline B mag(I x) { return x < 0 ? B(-x) : B(x); }
inline int bits(B x) {
  U h = U(x >> 64);
  return h ? 128 - __builtin_clzll(h) : x ? 64 - __builtin_clzll(U(x)) : 0;
}
struct Pos {
  U m;
  int e;
  // Always zero or exactly PREC_BITS significant bits, rounded up.
  static Pos upper(B a, int e) {
    if (!a)
      return {0, 0};
    int q = bits(a) - PREC_BITS;
    if (q > 0) {
      B v = (a >> q) + int((a & ((B(1) << q) - 1)) != 0);
      if (v == (B(1) << PREC_BITS)) {
        v >>= 1;
        q++;
      }
      return {U(v), e + q};
    }
    return {U(a << (-q)), e + q};
  }
  Pos operator+(Pos y) const {
    if (!m)
      return y;
    if (!y.m)
      return *this;
    if (e < y.e)
      return y + *this;
    int h = e - y.e;
    if (h > 62)
      return upper(m + 1, e);
    return upper((B(m) << h) + y.m, y.e);
  }
  Pos operator*(Pos y) const { return upper(B(m) * y.m, e + y.e); }
  bool operator<(Pos y) const {
    if (!m)
      return y.m != 0;
    return y.m && (e < y.e || (e == y.e && m < y.m));
  }
  double approx() const { return __builtin_ldexp(double(m), e); }
};
inline Pos value(U a, int e = 0) { return Pos::upper(a, e); }
inline Pos larger(Pos x, Pos y) { return x < y ? y : x; }
// For all points of [-1,1]^dim the exact value differs from
// sum a[i] 2^e X^pw[i] by at most err. The integer L1 norm is below
// 2^61, so products and convolution sums are below 2^122.
struct Poly {
  S a[CAP];
  U norm[NMAX + 1], sum;
  int e;
  Pos err;
  Pos size() const { return value(sum, e); }
  Pos full() const { return size() + err; }
  void zero() {
    for (int i = 0; i < top; i++)
      a[i] = 0;
    for (int k = 0; k <= N; k++)
      norm[k] = 0;
    sum = 0;
    e = 0;
    err = value(0);
  }
  void seal() {
    sum = 0;
    for (int k = 0; k <= N; k++) {
      U h = 0;
      for (int i = lo[k]; i < lo[k + 1]; i++)
        h += U(mag(a[i]));
      sum += h;
      norm[k] = h;
    }
    if (sum >= (U(1) << PREC_BITS)) {
      fail = 1;
      return;
    }
    if (sum && bits(sum) < PREC_BITS) {
      int d = PREC_BITS - bits(sum);
      e -= d;
      sum <<= d;
      for (int k = 0; k <= N; k++)
        norm[k] <<= d;
      for (int i = 0; i < top; i++)
        a[i] *= S(1) << d;
    }
  }
  void compress(const I *raw, int ex, Pos lost) {
    B n = 0;
    for (int i = 0; i < top; i++)
      n += mag(raw[i]);
    int q = max0(bits(n) - PREC_BITS);
    e = ex + q;
    B tail = 0;
    for (int i = 0; i < top; i++) {
      B s = mag(raw[i]);
      S w = S(s >> q);
      a[i] = raw[i] < 0 ? -w : w;
      tail += s & ((B(1) << q) - 1);
    }
    err = lost + Pos::upper(tail, ex);
    seal();
  }
  void join(const Poly &x, const Poly &y) {
    if (!x.sum || !y.sum || x.e > y.e + 62 || y.e > x.e + 62) {
      bool right = !x.sum || (y.sum && y.e > x.e);
      const Poly &z = right ? y : x;
      for (int i = 0; i < top; i++)
        a[i] = z.a[i];
      for (int k = 0; k <= N; k++)
        norm[k] = z.norm[k];
      sum = z.sum;
      e = z.e;
      err = z.err + (right ? x.full() : y.full());
      return;
    }
    int ex = x.e < y.e ? x.e : y.e;
    I dx = I(1) << (x.e - ex), dy = I(1) << (y.e - ex);
    I raw[CAP];
    for (int i = 0; i < top; i++)
      raw[i] = I(x.a[i]) * dx + I(y.a[i]) * dy;
    compress(raw, ex, x.err + y.err);
  }
  void negate(const Poly &x) {
    sum = x.sum;
    e = x.e;
    err = x.err;
    for (int i = 0; i < top; i++)
      a[i] = -x.a[i];
    for (int k = 0; k <= N; k++)
      norm[k] = x.norm[k];
  }
  void mul(const Poly &x, const Poly &y) {
    I raw[CAP];
    B tail = 0;
    U cum = 0;
    for (int i = 0; i < top; i++)
      raw[i] = 0;
    for (int k = 0; k <= N; k++) {
      if (k)
        cum += y.norm[N + 1 - k];
      if (!x.norm[k])
        continue;
      tail += B(cum) * x.norm[k];
      int jend = lo[N + 1 - k];
      for (int i = lo[k]; i < lo[k + 1]; i++)
        if (x.a[i]) {
          S z = x.a[i];
          for (int j = 0; j < jend; j++)
            raw[addpos[i][j]] += I(z) * y.a[j];
        }
    }
    compress(raw, x.e + y.e,
             x.err * y.full() + x.size() * y.err + Pos::upper(tail, x.e + y.e));
  }
  void small(S k, int exp) {
    zero();
    a[0] = k;
    e = exp;
    seal();
  }
  // Any approximant works. Re-quantize it to a dyadic polynomial.
  void accept(const double *p, int n) {
    int inv = -2000;
    for (int i = 0; i < n; i++) {
      U z;
      __builtin_memcpy(&z, p + i, 8);
      int a = int(z >> 52) & 2047;
      if (a > 1300) {
        fail = 2;
        zero();
        return;
      }
      if (a > inv)
        inv = a;
    }
    e = inv - 1023 - 55;
    for (int j = 0; j < 2; j++) {
      if (j)
        e += 7;
      U sum0 = 0;
      for (int i = 0; i < top; i++) {
        S s = (i < n) ? S(__builtin_ldexp(p[i], -e)) : 0;
        if (mag(s) >= (U(1) << 57)) {
          fail = 2;
          zero();
          return;
        }
        a[i] = s;
        if (sum0 < (U(1) << PREC_BITS))
          sum0 += U(mag(s));
      }
      if (sum0 < (U(1) << PREC_BITS)) {
        seal();
        err = value(0);
        return;
      }
    }
    fail = 2;
    zero();
  }
};
struct Float {
  double a[CAP];
};
Poly pool[ROW + 121];

Float jet[ROW + 121];
struct Node {
  int op, a, b;
};
double iv[11][11];
int adjust;
// Candidate generation only. None of the floating-point residuals are
// used in the test. The rounded candidates are taken
// as exact dyadics and evaluated again by the code below.
void sweep(int k, const Node *tape, int size) {
  for (int i = 17; i < size; i++) {
    auto [op, u, v] = tape[i];
    auto *z = jet[i].a;
    if (!op) {
      for (int j = lo[k]; j < lo[k + 1]; j++)
        z[j] = k ? 0 : 0.125 * u;
      continue;
    }
    auto *x = jet[u].a, *y = jet[v].a;
    if (op == 1) {
      for (int j = lo[k]; j < lo[k + 1]; j++)
        z[j] = x[j] + y[j];
    } else if (op == -1) {
      for (int j = lo[k]; j < lo[k + 1]; j++)
        z[j] = -x[j];
    } else {
      for (int j = lo[k]; j < lo[k + 1]; j++)
        z[j] = 0;
      for (int l = 0; l <= k; l++)
        for (int j = lo[l]; j < lo[l + 1]; j++)
          if (x[j])
            for (int t = lo[k - l]; t < lo[k - l + 1]; t++)
              z[addpos[j][t]] += x[j] * y[t];
    }
  }
}

void predict(int degree, int m, const Node *tape, int size, int head,
             const int *out) {
  sweep(0, tape, head);
  for (int k = 1; k <= degree; k++) {
    sweep(k, tape, head);
    for (int i = 0; i < 11; i++)
      for (int l = lo[k]; l < lo[k + 1]; l++) {
        double z = 0;
        for (int j = 0; j < 11; j++)
          z -= iv[i][j] * jet[out[j]].a[l];
        jet[i].a[l] = z;
      }
    static const int w[11] = {3, 6, 9, 3, 6, 7, 4, 1, 5, 2, -1};
    // Project each jet coefficient off the infinitesimal weighted scaling.
    // Variable 16 is an extra independent scaling polynomial, fixed in the
    // later Newton test. The integer check only needs it to be nonzero.
    double h[11], length = 0;
    for (int i = 0; i < 11; i++) {
      h[i] = jet[i].a[0] * w[i];
      length += h[i] * h[i];
    }
    if (adjust && length > 0)
      for (int l = lo[k]; l < lo[k + 1]; l++) {
        double y = 0;
        for (int i = 0; i < 11; i++)
          y += h[i] * jet[i].a[l];
        y = -y / length;
        jet[16].a[l] = y;
        for (int i = 0; i < 11; i++)
          jet[i].a[l] += h[i] * y;
      }
    if (k < degree)
      sweep(k, tape, head);
  }
  static double res[121][CAP];
  for (int k = 0; k <= m; k++) {
    sweep(k, tape, size);
    for (int i = 0; i < 11; i++)
      for (int j = 0; j < 11; j++) {
        double *z = jet[ROW + i * 11 + j].a;
        if (!k) {
          z[0] = iv[i][j];
          continue;
        }
        double *v = res[i * 11 + j];
        for (int n = lo[k]; n < lo[k + 1]; n++)
          v[n] = 0;
        for (int a = 0; a < 11; a++) {
          auto x = jet[out[11 + 11 * i + a]].a, y = jet[ROW + 11 * a + j].a;
          for (int l = 1; l <= k; l++)
            for (int s = lo[l]; s < lo[l + 1]; s++)
              if (x[s])
                for (int t = lo[k - l]; t < lo[k - l + 1]; t++)
                  v[addpos[s][t]] += x[s] * y[t];
        }
      }
    if (!k)
      continue;
    for (int i = 0; i < 11; i++)
      for (int j = 0; j < 11; j++)
        for (int n = lo[k]; n < lo[k + 1]; n++) {
          double z = 0;
          for (int a = 0; a < 11; a++)
            z -= iv[i][a] * res[11 * a + j][n];
          jet[ROW + i * 11 + j].a[n] = z;
        }
  }
}
// Evaluate the eleven equations and 121 derivatives.
void polygraph(const Node *tape, int size) {
  for (int i = 17; i < size; i++) {
    auto [op, x, y] = tape[i];
    Poly &z = pool[i];
    if (op == 0)
      z.small(x, -3);
    else if (op == 1)
      z.join(pool[x], pool[y]);
    else if (op == -1)
      z.negate(pool[x]);
    else
      z.mul(pool[x], pool[y]);
  }
}
// d bounds the linear term under |dx_i|<=rad_i.
// h bounds half the sum of degrees times absolute values at orders >=2.
// Use actual computed value bounds for the constants at every node.
struct MajD {
  Pos d = value(0), h = value(0);
};
MajD mm[ROW];
void weighted(const Node *tape, int head, const Pos *rad) {
  for (int i = 0; i < 17; i++) {
    mm[i].d = i < 11 ? rad[i] : value(0);
    mm[i].h = value(0);
  }
  for (int i = 17; i < head; i++) {
    auto [op, x, y] = tape[i];
    if (!op) {
      mm[i] = MajD{};
      continue;
    }
    if (op == 1) {
      mm[i] = {mm[x].d + mm[y].d, mm[x].h + mm[y].h};
    } else if (op == -1)
      mm[i] = mm[x];
    else {
      Pos u = pool[x].full(), v = pool[y].full();
      const auto l = mm[x], r = mm[y];
      mm[i].d = u * r.d + v * l.d;
      mm[i].h = u * r.h + v * l.h +
                value(1, -1) * ((l.d + l.h) * (r.d + value(2) * r.h) +
                                (r.d + r.h) * (l.d + value(2) * l.h));
    }
  }
}
// Row i of B F for j=-1 or entry i,j of B J - I for j>=0.
Pos normerr(int i, int j, const int *out) {
  Poly s[2], tmp;
  s[0].small(i == j ? -1 : 0, 0);
  for (int l = 0; l < 11; l++) {
    tmp.mul(pool[ROW + 11 * i + l], pool[out[j < 0 ? l : 11 + 11 * l + j]]);
    s[(l + 1) & 1].join(s[l & 1], tmp);
  }
  return s[1].full();
}
API int test(int n, int degree, int m, int nd, int size, int head,
             const int *nodes, const int *out, const int *para,
             const double *seed, const double *inv, int which, double *info) {
  fail = 0;
  if (m < 1 || m > degree || degree > n || n > NMAX || nd > 4 || nd < 1 ||
      size > ROW || head < 17 || head > size)
    return -1;
  Node tape[ROW];
  int weight[ROW];
  for (int i = 0; i < size; i++) {
    tape[i] = {nodes[3 * i], nodes[3 * i + 1], nodes[3 * i + 2]};
    weight[i] = 1;
  }
  if (which < 0 || which > 1)
    return -1;
  for (int i = 17; i < size; i++) {
    auto [op, a, b] = tape[i];
    if (op == 0) {
      if (a < -8192 || a > 8192)
        return -1;
      continue;
    }
    if ((op != -1 && op != 1 && op != 2) || a < 0 || b < 0 || a >= i || b >= i)
      return -1;
    weight[i] = 1 + (op == 2 ? weight[a] + weight[b]
                             : (op == -1 || weight[a] > weight[b] ? weight[a]
                                                                  : weight[b]));
    if (weight[i] > 115)
      return -1;
  }
  for (int i = 0; i < 132; i++) {
    if (out[i] < 0 || out[i] >= (i < 11 ? head : size))
      return -1;
  }
  if (n != N || dim != nd)
    setup(n, nd);
  for (int i = 0; i < 17; i++)
    for (int j = 0; j < top; j++)
      jet[i].a[j] = 0;
  for (int i = 0; i < 11; i++) {
    jet[i].a[0] = seed[i];
    for (int j = 0; j < 11; j++)
      iv[i][j] = inv[11 * i + j];
  }
  for (int i = 0; i < 5; i++) {
    Poly &p = pool[11 + i];
    p.zero();
    p.e = -23;
    p.a[0] = para[5 * i];
    for (int j = 0; j < nd; j++)
      p.a[axes[j]] = para[5 * i + 1 + j];
    p.seal();
    for (int j = 0; j < top; j++)
      jet[11 + i].a[j] = __builtin_ldexp(double(p.a[j]), p.e);
  }
  adjust = which;
  jet[16].a[0] = 1;
  predict(degree, m, tape, size, head, out);
  for (int i = 0; i < 11; i++)
    pool[i].accept(jet[i].a, lo[degree + 1]);
  for (int i = 0; i < 121; i++)
    pool[ROW + i].accept(jet[ROW + i].a, lo[m + 1]);
  if (fail)
    return 0;
  pool[16].accept(jet[16].a, lo[degree + 1]);
  const auto &scale = pool[16];
  if (fail || scale.a[0] <= 0 ||
      !(value(scale.sum - scale.norm[0], scale.e) <
        value(scale.norm[0], scale.e)))
    return 0;
  // From here, proposals have already been rounded. info[] is diagnostic.
  polygraph(tape, size);
  Pos eps[11], rad[11], a[11][11], mb[11][11];
  Pos mx = value(0);
  for (int i = 0; i < 11; i++) {
    eps[i] = normerr(i, -1, out) + value(1, -80);
    rad[i] = eps[i];
    mx = larger(mx, eps[i]);
  }
  info[0] = mx.approx();
  if (fail || !(mx < value(1, -4)))
    return 0;
  for (int i = 0; i < 11; i++)
    for (int j = 0; j < 11; j++) {
      a[i][j] = normerr(i, j, out);
      mb[i][j] = pool[ROW + 11 * i + j].full();
      if (i == j && !(a[i][j] < value(1)))
        return 0;
    }
  if (fail)
    return 0;
  for (int iter = 0; iter < 18; iter++) {
    weighted(tape, head, rad);
    Pos next[11];
    bool ok = true;
    double stretch = 0;
    for (int i = 0; i < 11; i++) {
      Pos zd = value(0), zh = value(0);
      for (int j = 0; j < 11; j++) {
        zd = zd + a[i][j] * rad[j];
        zh = zh + mb[i][j] * mm[out[j]].h;
      }
      Pos want = zd + larger(eps[i] + zh, value(2) * zh);
      double t = want.approx() / rad[i].approx();
      stretch = stretch > t ? stretch : t;
      if (!(want < rad[i]))
        ok = false;
      next[i] =
          larger(rad[i], want * value(iter < 4 ? 17 : 65, iter < 4 ? -4 : -6));
      if (!(next[i] < value(1, -3))) {
        info[1] = -2;
        info[2] = stretch;
        return 0;
      }
    }
    info[1] = iter;
    info[2] = stretch;
    if (ok) {
      if (fail)
        return 0;
      // Optional stronger test for the fourth product. Guard = 1+10*k*n.
      Poly prod, ten, one, v, t;
      prod.mul(pool[7], pool[10]);
      ten.small(10, 0);
      one.small(1, 0);
      v.mul(ten, prod);
      t.join(one, v);
      Pos spread = value(t.sum - t.norm[0], t.e) + t.err +
                   value(10) * (rad[7] * pool[10].full() +
                                rad[10] * pool[7].full() + rad[7] * rad[10]);
      if (fail)
        return 0;
      return (spread < value(t.norm[0], t.e)) ? 2 : 1;
    }
    for (int i = 0; i < 11; i++)
      rad[i] = next[i];
  }
  return 0;
}
