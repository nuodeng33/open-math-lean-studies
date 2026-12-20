// Dyadic polynomial bounds. Each coefficient vector has one common binary
// exponent. Floating point is used for proposed jets and diagnostics, never for
// validation.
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
constexpr int NMAX = 14, CAP = (NMAX + 1) * (NMAX + 2) * (NMAX + 3) / 6,
              ROW = 900, PREC_BITS = 61;
// A worker calls the checker serially. Each parameter cube has three axes.
// Powers are indexed in increasing total degree. lo[k] starts degree k.
int N, dim, top, fail;
int lo[NMAX + 2], pw[CAP][3], where0[NMAX + 1][NMAX + 1][NMAX + 1];
int addpos[CAP][CAP], axes[3], order0[CAP];
void setup(int n, int nd) {
  N = n;
  dim = nd;
  int nr = 0;
  for (int k = 0; k <= N; k++) {
    lo[k] = nr;
    for (int i = 0; i <= k; i++)
      for (int j = 0; j <= k - i; j++) {
        int l = k - i - j;
        if ((nd == 2 && l) || (nd == 1 && (j || l)))
          continue;
        pw[nr][0] = i;
        pw[nr][1] = j;
        pw[nr][2] = l;
        where0[i][j][l] = nr;
        order0[nr] = k;
        if (k == 1)
          axes[i ? 0 : j ? 1 : 2] = nr;
        nr++;
      }
  }
  top = lo[N + 1] = nr;
  for (int a = 0; a < top; a++)
    for (int b = 0; b < lo[N + 1 - order0[a]]; b++) {
      addpos[a][b] =
          where0[pw[a][0] + pw[b][0]][pw[a][1] + pw[b][1]][pw[a][2] + pw[b][2]];
    }
}

inline B mag(I x) { return x < 0 ? B(-x) : B(x); }
inline int bits(B x) {
  U h = U(x >> 64);
  return h ? 128 - __builtin_clzll(h) : x ? 64 - __builtin_clzll(U(x)) : 0;
}
inline int max0(int a) { return a > 0 ? a : 0; }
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
// Absolute expression with unknowns replaced by size + radius + z.
// Track degrees zero, one and two for guard and Hessian bounds.
struct Maj {
  Pos c, d, h;
  Maj operator+(Maj b) const { return {c + b.c, d + b.d, h + b.h}; }
  Maj operator*(Maj b) const {
    return {c * b.c, c * b.d + d * b.c, c * b.h + h * b.c + d * b.d};
  }
};
Poly pool[ROW + 49];
Maj mj[ROW];
Float jet[ROW + 49];
struct Node {
  int op, a, b;
};
double iv[7][7];
// Candidate generation only. None of the floating-point residuals are
// used in the test. The two rounded candidate polynomials are taken
// as exact dyadics and evaluated again by the code below.
void sweep(int k, const Node *tape, int size) {
  for (int i = 11; i < size; i++) {
    auto [op, u, v] = tape[i];
    auto *z = jet[i].a;
    if (!op) {
      for (int j = lo[k]; j < lo[k + 1]; j++)
        z[j] = k ? 0 : 0.5 * u;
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
    for (int i = 0; i < 7; i++)
      for (int l = lo[k]; l < lo[k + 1]; l++) {
        double z = 0;
        for (int j = 0; j < 7; j++)
          z -= iv[i][j] * jet[out[j]].a[l];
        jet[i].a[l] = z;
      }
    if (k < degree)
      sweep(k, tape, head);
  }
  double res[49][CAP];
  for (int k = 0; k <= m; k++) {
    sweep(k, tape, size);
    for (int i = 0; i < 7; i++)
      for (int j = 0; j < 7; j++) {
        double *z = jet[ROW + i * 7 + j].a;
        if (!k) {
          z[0] = iv[i][j];
          continue;
        }
        double *v = res[i * 7 + j];
        for (int n = lo[k]; n < lo[k + 1]; n++)
          v[n] = 0;
        for (int a = 0; a < 7; a++) {
          auto x = jet[out[15 + 7 * i + a]].a, y = jet[ROW + 7 * a + j].a;
          for (int l = 1; l <= k; l++)
            for (int s = lo[l]; s < lo[l + 1]; s++)
              if (x[s])
                for (int t = lo[k - l]; t < lo[k - l + 1]; t++)
                  v[addpos[s][t]] += x[s] * y[t];
        }
      }
    if (!k)
      continue;
    for (int i = 0; i < 7; i++)
      for (int j = 0; j < 7; j++)
        for (int n = lo[k]; n < lo[k + 1]; n++) {
          double z = 0;
          for (int a = 0; a < 7; a++)
            z -= iv[i][a] * res[7 * a + j][n];
          jet[ROW + i * 7 + j].a[n] = z;
        }
  }
}
// Evaluate the seven equations, eight guards and 49 derivatives.
void polygraph(const Node *tape, int size) {
  for (int i = 11; i < size; i++) {
    auto [op, x, y] = tape[i];
    Poly &z = pool[i];
    if (op == 0)
      z.small(x, -1);
    else if (op == 1)
      z.join(pool[x], pool[y]);
    else if (op == -1)
      z.negate(pool[x]);
    else
      z.mul(pool[x], pool[y]);
  }
}
void curvature(const Node *tape, int head, Pos radius) {
  for (int i = 0; i < 11; i++)
    mj[i] = i < 7 ? Maj{pool[i].full() + radius, value(1), value(0)}
                  : Maj{pool[i].full(), value(0), value(0)};
  for (int i = 11; i < head; i++) {
    auto [op, x, y] = tape[i];
    if (op == 0)
      mj[i] = {pool[i].full(), value(0), value(0)};
    else if (op == 1)
      mj[i] = mj[x] + mj[y];
    else if (op == -1)
      mj[i] = mj[x];
    else
      mj[i] = mj[x] * mj[y];
  }
}
// Row i of B F for j=-1 or entry i,j of B J - I for j>=0.
Pos normerr(int i, int j, const int *out) {
  Poly s[2], tmp;
  s[0].small(i == j ? -1 : 0, 0);
  for (int l = 0; l < 7; l++) {
    tmp.mul(pool[ROW + 7 * i + l], pool[out[j < 0 ? l : 15 + 7 * l + j]]);
    s[(l + 1) & 1].join(s[l & 1], tmp);
  }
  return s[1].full();
}
API int test(int n, int degree, int m, int nd, int size, int head,
             const int *nodes, const int *out, const int *para,
             const double *seed, const double *inv, int which, double *info) {
  fail = 0;
  if (m < 1 || m > degree || degree > n || n > NMAX || nd > 3 || nd < 1 ||
      size > ROW || head < 11 || head > size)
    return -1;
  Node tape[ROW];
  int weight[ROW];
  for (int i = 0; i < size; i++) {
    tape[i] = {nodes[3 * i], nodes[3 * i + 1], nodes[3 * i + 2]};
    weight[i] = 1;
  }
  if (which != 1 && which != 2)
    return -1;
  for (int i = 11; i < size; i++) {
    auto [op, a, b] = tape[i];
    if (op == 0) {
      if (a < -200 || a > 200)
        return -1;
      continue;
    }
    if ((op != -1 && op != 1 && op != 2) || a < 0 || b < 0 || a >= i || b >= i)
      return -1;
    weight[i] = 1 + (op == 2 ? weight[a] + weight[b]
                             : (op == -1 || weight[a] > weight[b] ? weight[a]
                                                                  : weight[b]));
    if (weight[i] > 64)
      return -1;
  }
  for (int i = 0; i < 64; i++) {
    if (out[i] < 0 || out[i] >= (i < 15 ? head : size))
      return -1;
  }
  if (n != N || dim != nd)
    setup(n, nd);
  for (int i = 0; i < 11; i++)
    for (int j = 0; j < top; j++)
      jet[i].a[j] = 0;
  for (int i = 0; i < 7; i++) {
    jet[i].a[0] = seed[i];
    for (int j = 0; j < 7; j++)
      iv[i][j] = inv[7 * i + j];
  }
  for (int i = 0; i < 4; i++) {
    Poly &p = pool[7 + i];
    p.zero();
    p.e = -24;
    p.a[0] = para[4 * i];
    for (int j = 0; j < nd; j++)
      p.a[axes[j]] = para[4 * i + 1 + j];
    p.seal();
    for (int j = 0; j < top; j++)
      jet[7 + i].a[j] = __builtin_ldexp(double(p.a[j]), p.e);
  }
  predict(degree, m, tape, size, head, out);
  for (int i = 0; i < 7; i++)
    pool[i].accept(jet[i].a, lo[degree + 1]);
  for (int i = 0; i < 49; i++)
    pool[ROW + i].accept(jet[ROW + i].a, lo[m + 1]);
  if (fail)
    return 0;
  // From here, proposals have already been rounded. info[] is diagnostic.
  polygraph(tape, size);
  Pos eta = value(0);
  for (int i = 0; i < 7; i++)
    eta = larger(eta, normerr(i, -1, out));
  Pos rad = eta * value(4) + value(1, -80);
  info[0] = rad.approx();
  if (fail || !(rad < value(1, -5)))
    return 0;
  curvature(tape, head, rad);
  int covered = 1, guard = 0;
  for (int j = 0; j < 8; j++) {
    int h = out[7 + j];
    const auto &v = pool[h];
    Pos r = value(v.sum - v.norm[0], v.e) + v.err + rad * mj[h].d;
    if (!(r < value(v.norm[0], v.e)) || (j == 7 && v.a[0] <= 0)) {
      covered = 0;
      guard |= 1 << j;
      if (j == 0 || j == which || j == 3 || j == 7) {
        info[1] = guard;
        return 0;
      }
    }
  }
  Pos maxd = value(0);
  for (int i = 0; i < 7; i++) {
    Pos bound = value(0);
    for (int j = 0; j < 7; j++) {
      bound = bound + normerr(i, j, out) +
              value(2) * rad * pool[ROW + i * 7 + j].full() * mj[out[j]].h;
    }
    maxd = larger(maxd, bound);
    info[2] = maxd.approx();
    if (!(bound < value(11, -4)))
      return 0;
  }
  if (fail)
    return 0;
  return covered ? 2 : 1;
}
