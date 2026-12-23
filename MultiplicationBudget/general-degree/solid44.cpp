// Dyadic replay for physical quartic powers at seven products.
// See SOLID-44.md. Run one call at a time per process.
// The chart and explicit derivative are adapted from quartic_power44.cpp.
// The enclosure arithmetic extends the design of qface_series.hpp.
#if defined(_WIN32)
#define API extern "C" __declspec(dllexport)
#else
#define API extern "C"
#endif
using I = __int128;
using Big = _BitInt(256);
static_assert(sizeof(I) == 16 && sizeof(Big) == 32);

constexpr int DEG = 14, NC = (DEG + 1) * (DEG + 2) / 2;
constexpr int no(int i) { return i * (i + 1) / 2; }
constexpr int SHIFT = 96, CAP_BIT = 121;
static_assert(sizeof(long long) == 8);

constexpr I UNIT = I(1) << SHIFT, CAP = I(1) << CAP_BIT;
static int ord = DEG;
static bool failed;
inline I check(Big x) {
  if (x > CAP || x < -CAP) {
    failed = true;
    return 0;
  }
  return I(x);
}
inline I pos(I x) { return x < 0 ? -x : x; }
inline I ceilq(Big x) {
  if (x < 0) {
    failed = true;
    return 0;
  }
  return check((x + UNIT - 1) >> SHIFT);
}
inline int bigger(int a, int b) { return a > b ? a : b; }

// Sum of absolute coefficients in the cube, plus a remainder radius.
// During predictor construction ord truncates earlier. In the proof ord=DEG.
struct Series {
  I a[NC]{};
  I err = 0;
  // -1 means exact zero. All stored central coefficients above degree hi
  // vanish.
  int hi = -1;
  Series(int v = 0) {
    if (v) {
      hi = 0;
      a[0] = check(Big(v) * UNIT);
    }
  }
  void put(int d, int i, I v) {
    a[i] = v;
    if (v && hi < d)
      hi = d;
  }
  I mag() const {
    Big s = err;
    for (int i = 0; i < no(hi + 1); ++i)
      s += pos(a[i]);
    return check(s);
  }
  I variation() const { return check(Big(mag()) - pos(a[0])); }
  Series operator-() const {
    Series w = *this;
    for (int i = 0; i < no(hi + 1); ++i)
      w.a[i] = -a[i];
    return w;
  }
  Series &operator+=(const Series &y) {
    if (y.hi < 0)
      return *this;
    if (hi < 0) {
      *this = y;
      return *this;
    }
    hi = bigger(hi, y.hi);
    for (int i = 0; i < no(y.hi + 1); ++i)
      a[i] += y.a[i];
    err += y.err;
    if (!mag())
      *this = Series();
    return *this;
  }
  Series &operator-=(const Series &y) { return (*this) += (-y); }
  void finish(const Big *z, Big tail) {
    int loss = 0;
    for (int i = 0; i < no(hi + 1); ++i) {
      a[i] = check(z[i] / UNIT);
      loss += (z[i] % UNIT != 0);
    }
    err = check(Big(ceilq(tail)) + loss);
    if (!mag())
      *this = Series();
  }
};
inline Series operator+(Series a, const Series &b) { return a += b; }
inline Series operator-(Series a, const Series &b) { return a -= b; }
inline Series operator*(const Series &x, int c) {
  if (!c || x.hi < 0)
    return Series();
  if (c == 1)
    return x;
  if (c == -1)
    return -x;
  Series z;
  z.hi = x.hi;
  for (int k = 0; k < no(x.hi + 1); ++k)
    z.a[k] = check(Big(x.a[k]) * c);
  z.err = check(Big(x.err) * pos(c));
  if (!z.mag())
    return Series();
  return z;
}
inline Series operator*(int c, const Series &x) { return x * c; }
inline Series operator/(const Series &x, int c) {
  if (x.hi < 0)
    return Series();
  Series z;
  z.hi = x.hi;
  int loss = 0;
  for (int k = 0; k < no(x.hi + 1); ++k) {
    z.a[k] = x.a[k] / c;
    loss += x.a[k] % c != 0;
  }
  z.err = check((Big(x.err) + c - 1) / c + loss);
  if (!z.mag())
    return Series();
  return z;
}
// Compute products exactly by splitting each small input into two signed
// base-2^59 digits. See the accumulator bounds in SOLID-44.md.
struct Triple {
  I a{}, b{}, c{};
};
constexpr I RAD = I(1) << 59;
struct Pair {
  long long h, l;
};
inline void split(Pair *p, const I *a, int n) {
  for (int i = 0; i < n; i++) {
    p[i].h = static_cast<long long>(a[i] / RAD);
    p[i].l = static_cast<long long>(a[i] % RAD);
  }
}
inline void calc_fast(Big *out, const I *x, const I *y, const I *px,
                      const I *py, int ix, int iy) {
  Pair a[NC], b[NC];
  Triple z[NC]{};
  split(a, x, no(ix + 1));
  split(b, y, no(iy + 1));
  for (int i = 0; i <= ix; i++) {
    if (!px[i])
      continue;
    for (int l = 0; l <= iy && i + l <= ord; ++l) {
      if (!py[l])
        continue;
      for (int j = 0; j <= i; ++j) {
        const Pair v = a[no(i) + j];
        for (int k = 0; k <= l; k++) {
          const Pair w = b[no(l) + k];
          auto &u = z[no(i + l) + j + k];
          u.a += I(v.h) * w.h;
          u.b += I(v.h + v.l) * (w.h + w.l);
          u.c += I(v.l) * w.l;
        }
      }
    }
  }
  for (int i = 0; i < no(ord + 1); i++)
    out[i] = Big(z[i].a) * (Big(RAD) * RAD) +
             Big(z[i].b - z[i].a - z[i].c) * RAD + z[i].c;
}
inline Series operator*(const Series &x, const Series &y) {
  if (x.hi < 0 || y.hi < 0)
    return Series();
  if (!x.hi && !x.err) {
    if (x.a[0] == UNIT)
      return y;
    if (x.a[0] == -UNIT)
      return -y;
  }
  if (!y.hi && !y.err) {
    if (y.a[0] == UNIT)
      return x;
    if (y.a[0] == -UNIT)
      return -x;
  }
  Big omitted = 0;
  I nx = 0, ny = 0, px[DEG + 1]{}, py[DEG + 1]{};
  const int ix = x.hi < ord ? x.hi : ord, iy = y.hi < ord ? y.hi : ord;
  for (int i = 0; i <= ix; i++) {
    for (int j = no(i); j < no(i + 1); j++)
      px[i] += pos(x.a[j]);
    nx += px[i];
  }
  for (int i = 0; i <= iy; i++) {
    for (int j = no(i); j < no(i + 1); j++)
      py[i] += pos(y.a[j]);
    ny += py[i];
  }
  Big z[NC]{};
  I above = ny;
  int cut = 0;
  for (int i = ix; i >= 0; --i) {
    while (cut <= iy && i + cut <= ord)
      above -= py[cut++];
    if (above)
      omitted += Big(px[i]) * above;
  }
  if (nx < (I(1) << 117) && ny < (I(1) << 117) && ix + iy >= 9 && ix >= 2 &&
      iy >= 2)
    calc_fast(z, x.a, y.a, px, py, ix, iy);
  else
    for (int i = 0; i <= ix; i++) {
      if (!px[i])
        continue;
      for (int l = 0; l <= iy; ++l) {
        if (!py[l])
          continue;
        if (i + l > ord)
          break;
        for (int a = 0; a <= i; ++a) {
          const I v = x.a[no(i) + a];
          if (!v)
            continue;
          for (int b = 0; b <= l; b++)
            z[no(i + l) + a + b] += Big(v) * y.a[no(l) + b];
        }
      }
    }
  Series out;
  out.hi = ix + iy < ord ? ix + iy : ord;
  out.finish(z, omitted + Big(x.err) * (ny + y.err) + Big(nx) * y.err);
  return out;
}

// Bounds at orders zero, one, and at least two in the independent error.
struct Dev {
  I a, b, c;
  Dev(int u = 0) : a(check(Big(pos(u)) * UNIT)), b(0), c(0) {}
  Dev(I u, I v, I w) : a(u), b(v), c(w) {}
  Dev operator-() const { return *this; }
  Dev &operator+=(const Dev &x) {
    a = check(a + x.a);
    b = check(b + x.b);
    c = check(c + x.c);
    return *this;
  }
  Dev &operator-=(const Dev &x) { return (*this) += x; }
};
inline Dev operator+(Dev a, const Dev &b) { return a += b; }
inline Dev operator-(Dev a, const Dev &b) { return a += b; }
inline Dev operator*(const Dev &x, const Dev &y) {
  return Dev(
      ceilq(Big(x.a) * y.a), ceilq(Big(x.a) * y.b + Big(x.b) * y.a),
      ceilq(Big(x.a) * y.c + Big(x.c) * y.a + Big(x.b + x.c) * (y.b + y.c)));
}
inline Dev operator/(const Dev &x, int k) {
  return Dev((x.a + k - 1) / k, (x.b + k - 1) / k, (x.c + k - 1) / k);
}

// Slot 4i+k stores Z^i U^k, where U^4 = Z + AA U^2 + BB U + CC.
// Collect U^0 through U^6 in each block, then reduce in descending order.

constexpr int N = 36, D = 49, FIXED = 5;
inline int idx(int i) { return i + (i >= FIXED); }
inline bool zero(const Series &t) { return t.hi < 0; }
inline bool zero(const Dev &t) { return !(t.a || t.b || t.c); }
template <class Scalar> struct System {
  struct Poly {
    int n;
    Scalar a[D]{};
    explicit Poly(int q = 0) : n(q) {}
    Scalar &operator[](int j) { return a[j]; }
    const Scalar &operator[](int j) const { return a[j]; }
    Poly &add(const Poly &q, Scalar s = 1) {
      n = bigger(n, q.n);
      for (int j = 0; j <= q.n; j++)
        if (!zero(q[j]))
          a[j] += s * q[j];
      return *this;
    }
  };
  Scalar AA, BB, CC;
  inline Poly mul(const Poly &a, const Poly &b) {
    if (a.n + b.n >= D || a.n % 4 || b.n % 4) {
      failed = true;
      return Poly(0);
    }
    Poly out(a.n + b.n);
    Scalar raw[(D + 3) / 4][7]{};
    for (int i = 0; i <= a.n; i++)
      if (!zero(a[i]))
        for (int j = 0; j <= b.n; j++)
          if (!zero(b[j]))
            raw[i / 4 + j / 4][i % 4 + j % 4] += a[i] * b[j];
    for (int l = 0; l < out.n / 4; l++) {
      auto *t = raw[l];
      for (int k = 6; k >= 4; k--)
        if (!zero(t[k])) {
          t[k - 2] += AA * t[k];
          t[k - 3] += BB * t[k];
          t[k - 4] += CC * t[k];
          raw[l + 1][k - 4] += t[k];
        }
      for (int k = 0; k < 4; k++)
        out[4 * l + k] = t[k];
    }
    out[out.n] = raw[out.n / 4][0];
    return out;
  }

  inline void get(const Scalar *x, Scalar *y, Scalar J[][N]) {
    // x[5] is the fixed zero slot. It is excluded from the inverse.
    Scalar h = x[0], v = x[4];
    Poly H(8), T(12);
    H[8] = 1;
    H[6] = h;
    H[5] = v;
    H[3] = h * (7 * v) / 3;
    T[12] = 1;
    T[10] = -h / 3;
    T[9] = -v / 3;
    T[7] = -h * v / 3;

    T[6] = x[1];
    T[5] = x[2];
    T[3] = x[3];
    auto mix = [&](Poly &p, int b, int i) {
      if (b <= 0)
        p.add(T, x[i++]);
      if (b <= 1)
        p.add(H, x[i++]);
      p[4] += x[i++];
      p[2] += x[i++];
      p[1] += x[i++];
      if (b == 0)
        p[0] += x[i];
    };
    Poly M = T, R = H, P, Q;
    mix(M, 1, 6);
    mix(R, 2, 10);
    mix(P, 1, 13);
    mix(Q, 1, 17);
    Poly E = mul(R, R);
    E.add(mul(Q, Q), -1);
    Poly B = mul(M, R);
    B.add(mul(P, Q), -1);
    Poly F = mul(M, M);
    F.add(mul(P, P), -1).add(E, x[21]).add(B, x[22]);
    mix(F, 0, 23);
    Poly G = B;
    mix(G, 0, 29);
    Poly Y = mul(F, G);
    Y.add(T, x[35]).add(H, x[36]);
    int ix = 0;
    for (int j = 40; j >= 3; j--)
      if (j != 39 && j != 4)
        y[ix++] = Y[j];

    if (!J)
      return;
    // Transposed derivative. Z here denotes F + beta G, not a slot basis
    // element.
    Poly Z = F;
    Z.add(G, x[22]);
    auto two = [&](const Poly &A, const Poly &B, Scalar p, Scalar q) {
      Poly u;
      u.add(mul(G, A), p).add(mul(Z, B), q);
      return u;
    };
    Poly DM = two(M, R, 2, 1);
    Poly DR = two(R, M, 2 * x[21], 1);
    Poly DP = two(P, Q, -2, -1);
    Poly DQ = two(Q, P, -2 * x[21], -1);
    Poly DT = DM;
    DT.add(G, x[23]).add(F, x[29]);
    DT[0] += x[35];
    Poly DH = DR;
    DH.add(DM, x[6]).add(DP, x[13]).add(DQ, x[17]).add(G, x[24]).add(F, x[30]);
    DH[0] += x[36];
    auto col = [&](int i, const Poly &p, int sh, Scalar sc = 1,
                   bool acc = false) {
      Poly e(((sh + 3) / 4) * 4);
      e[sh] = sc;
      auto w = mul(p, e);
      int k = 0;
      for (int j = 40; j >= 3; j--)
        if (j != 39 && j != 4) {
          if (acc)
            J[i][k] += w[j];
          else
            J[i][k] = w[j];
          k++;
        }
    };
    col(0, DH, 6);
    col(0, DH, 3, 7 * v / 3, true);
    col(0, DT, 10, -Scalar(1) / 3, true);
    col(0, DT, 7, -v / 3, true);
    col(1, DT, 6);
    col(2, DT, 5);
    col(3, DT, 3);
    col(4, DH, 5);
    col(4, DH, 3, 7 * h / 3, true);
    col(4, DT, 9, -Scalar(1) / 3, true);
    col(4, DT, 7, -h / 3, true);

    auto block = [&](int j, const Poly &p, int b) {
      if (b <= 0)
        col(j++, mul(p, T), 0);
      if (b <= 1)
        col(j++, mul(p, H), 0);
      col(j++, p, 4);
      col(j++, p, 2);
      col(j++, p, 1);
      if (b == 0)
        col(j, p, 0);
    };
    block(6, DM, 1);
    block(10, DR, 2);
    block(13, DP, 1);
    block(17, DQ, 1);
    col(21, mul(G, E), 0);
    col(22, mul(G, B), 0);
    block(23, G, 0);
    block(29, F, 0);
    col(35, T, 0);
    col(36, H, 0);
  }
};

// Proposal only. DAG retains the lower-order coefficients between steps.
namespace Predict {
constexpr int MAX = 8192;
enum Kind { ADD, SUB, PRODUCT, CONSTANT, DIV };
struct Entry {
  Kind op;
  int l, r;
};
static Entry ops[MAX];
static int sz;
static I vals[MAX][NC];
static Pair pairv[MAX][NC];
static bool wide;
struct Node {
  int i = 0;
  static Node make(Kind k, int a, int b) {
    Node t;
    if (sz >= MAX) {
      failed = true;
      return t;
    }
    t.i = sz;
    ops[sz++] = {k, a, b};
    return t;
  }
  Node(int n = 0) {
    if (n)
      i = make(CONSTANT, n, 0).i;
  }
  Node &operator+=(Node t) {
    if (t.i)
      i = (i ? make(ADD, i, t.i).i : t.i);
    return *this;
  }
  Node &operator-=(Node t) {
    if (t.i)
      i = make(SUB, i, t.i).i;
    return *this;
  }
  Node operator-() const {
    Node t;
    return t -= *this;
  }
};
inline bool zero(Node t) { return !t.i; }
inline Node operator+(Node a, Node b) { return a += b; }
inline Node operator-(Node a, Node b) { return a -= b; }
inline Node operator*(Node a, Node b) {
  return a.i && b.i ? Node::make(PRODUCT, a.i, b.i) : Node();
}
inline Node operator/(Node a, int k) {
  return a.i ? Node::make(DIV, a.i, k) : Node();
}
static void refresh(int i, int d) {
  for (int j = no(d); j < no(d + 1); j++)
    if (pos(vals[i][j]) >= (I(1) << 117))
      wide = true;
  if (!wide)
    split(pairv[i] + no(d), vals[i] + no(d), d + 1);
}
static void calc(int id, int d, int a, int b) {
  I *out = vals[id] + no(d);
  if (wide) {
    Big res[DEG + 1]{};
    for (int l = 0; l <= d; l++)
      for (int j = 0; j <= l; j++)
        for (int k = 0; k <= d - l; k++)
          res[j + k] += Big(vals[a][no(l) + j]) * vals[b][no(d - l) + k];
    for (int j = 0; j <= d; j++)
      out[j] = check(res[j] / UNIT);
    return;
  }
  Triple u[DEG + 1]{};
  for (int l = 0; l <= d; l++)
    for (int j = 0; j <= l; j++) {
      Pair v = pairv[a][no(l) + j];
      auto *x = pairv[b] + no(d - l);
      for (int k = 0; k <= d - l; k++) {
        Pair w = x[k];
        auto &r = u[j + k];
        r.a += I(v.h) * w.h;
        r.b += I(v.h + v.l) * (w.h + w.l);
        r.c += I(v.l) * w.l;
      }
    }
  for (int j = 0; j <= d; j++)
    out[j] = check((Big(u[j].a) * (Big(RAD) * RAD) +
                    Big(u[j].b - u[j].a - u[j].c) * RAD + u[j].c) /
                   UNIT);
}
// This graph proposes the coefficients only. The full map and derivative
// will be evaluated from scratch using Series at order DEG.
static void eval(int first, int d) {
  for (int i = first; i < sz; i++) {
    auto [kind, a, b] = ops[i];
    if (kind == PRODUCT)
      calc(i, d, a, b);
    else {
      for (int k = no(d); k < no(d + 1); k++) {
        switch (kind) {
        case ADD:
          vals[i][k] = check(vals[a][k] + vals[b][k]);
          break;
        case SUB:
          vals[i][k] = check(vals[a][k] - vals[b][k]);
          break;
        case CONSTANT:
          vals[i][k] = k == 0 ? check(Big(a) * UNIT) : 0;
          break;
        case DIV:
          vals[i][k] = vals[a][k] / b;
          break;
        default:
          failed = true;
          return;
        }
      }
    }
    refresh(i, d);
  }
}
static void build(Series *X, const System<Series> &eq, const I *B) {
  System<Node> model;
  Node y[N], x[N + 1];
  sz = 1;
  wide = false;
  for (int i = 0; i <= N; i++)
    x[i].i = sz++;
  model.AA.i = sz++;
  model.BB.i = sz++;
  model.CC.i = sz++;
  const int first = sz;
  model.get(x, y, nullptr);
  if (failed)
    return;
  for (int i = 0; i <= N; i++)
    for (int k = 0; k < NC; k++)
      vals[x[i].i][k] = X[i].a[k];
  for (int k = 0; k < NC; k++) {
    vals[model.AA.i][k] = eq.AA.a[k];
    vals[model.BB.i][k] = eq.BB.a[k];
    vals[model.CC.i][k] = eq.CC.a[k];
  }
  for (int d = 0; d <= DEG; d++) {
    for (int i = 1; i < first; i++)
      refresh(i, d);
    eval(first, d);
    if (!d)
      continue;
    if (failed)
      return;
    for (int i = 0; i < N; i++) {
      for (int k = no(d); k < no(d + 1); k++) {
        Big z = 0;
        for (int j = 0; j < N; j++)
          z -= Big(B[i * N + j]) * vals[y[j].i][k];
        I v = check(z / UNIT);
        X[idx(i)].put(d, k, v);
        vals[x[idx(i)].i][k] = v;
      }
      X[idx(i)].mag();
      refresh(x[idx(i)].i, d);
    }
    if (failed)
      return;
    if (d != DEG)
      eval(first, d);
  }
}
} // namespace Predict

// Series, derivatives and nonlinear radii are in units of 2^-96.
// Use a second grid only for the approximate inverse and the linear defect.
constexpr int COR = 4, CX = no(COR + 1), FULL = no(DEG + COR + 1);
constexpr int QD = 30;
constexpr I CAP_B = I(1) << 125, CAP_R = I(1) << 126;
static int QJ, QP;
using S = long long;
constexpr S LIM = S(1) << 56;
static_assert(SHIFT == 96 && DEG == 14 && N == 36);
struct Thin {
  S a[NC];
  I err;
  int last;
};
static Thin J0[N][N];
static S Bp[N][N][CX], D0[N][N][CX];
static Series jac[N + 1][N];
static I defect[N][N], absi[N][N], residual[N];
static int degOf[NC], offset[CX][DEG + 1];

inline S divide_small(I t, int bits) {
  I u = ((t < 0 ? -t : t) + (I(1) << (bits - 1))) >> bits;
  if (u > LIM) {
    failed = true;
    return 0;
  }
  return t < 0 ? -S(u) : S(u);
}

inline int precision(I max, int bits) {
  while (bits > 26 && max > (I(1) << (SHIFT - bits + 55)))
    --bits;
  return bits;
}
static void make_preconditioner(const I *B) {
  I m = 0, n = 0;
  for (int i = 0; i < N; i++)
    for (int j = 0; j < N; j++) {
      I a = jac[idx(j)][i].mag();
      if (a > m)
        m = a;
      if (pos(B[i * N + j]) > n)
        n = pos(B[i * N + j]);
    }
  if (failed)
    return;
  QJ = precision(m, 54);
  QP = precision(n, SHIFT - QJ);
  for (int d = 0; d <= DEG; d++)
    for (int j = 0; j <= d; j++)
      degOf[no(d) + j] = d;
  for (int k = 0; k < CX; k++)
    for (int d = 0; d <= DEG; d++)
      offset[k][d] = no(d + degOf[k]) + k - no(degOf[k]);
  for (int i = 0; i < N; i++)
    for (int j = 0; j < N; j++) {
      const Series &a = jac[idx(j)][i];
      Thin &b = J0[i][j];
      I err = a.err;
      b.last = -1;
      for (int h = 0; h < NC; h++) {
        b.a[h] = divide_small(a.a[h], SHIFT - QJ);
        err += pos(a.a[h] - I(b.a[h]) * (I(1) << (SHIFT - QJ)));
      }
      b.err = check(err);
      for (int h = 0; h < NC; ++h)
        if (b.a[h])
          b.last = degOf[h];
    }
  if (failed)
    return;
  for (; QP >= 22; QP -= 3) {
    failed = false;
    for (int i = 0; i < N; i++)
      for (int j = 0; j < N; j++)
        Bp[i][j][0] = divide_small(B[i * N + j], SHIFT - QP);
    if (failed)
      continue;
    for (int i = 0; i < N; i++)
      for (int j = 0; j < N; j++) {
        I t[CX]{};
        for (int k = 0; k < N; k++) {
          S b = Bp[i][k][0];
          for (int h = 1; h < CX; h++)
            t[h] -= I(b) * J0[k][j].a[h];
        }
        for (int h = 1; h < CX; h++)
          D0[i][j][h] = divide_small(t[h], QJ + QP - QD);
      }
    for (int d = 1; d <= COR; d++) {
      for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++) {
          I u[COR + 1]{};
          for (int k = 0; k < N; k++) {
            for (int l = 1; l <= d; l++)
              for (int a = 0; a <= l; a++)
                for (int b = 0; b <= d - l; b++)
                  u[a + b] += I(D0[i][k][no(l) + a]) * Bp[k][j][no(d - l) + b];
          }
          for (int k = 0; k <= d; k++)
            Bp[i][j][no(d) + k] = divide_small(u[k], QD);
        }
    }
    if (!failed)
      return;
  }
  failed = true;
}

template <int d = 0>
inline __attribute__((always_inline)) void mul_dense(I *v, const int *it,
                                                     const S *y, S p) {
#pragma clang loop unroll(full)
  for (int k = 0; k <= d; k++)
    v[it[d] + k] -= I(p) * y[no(d) + k];
  if constexpr (d < DEG)
    mul_dense<d + 1>(v, it, y, p);
}
// Form every signed coefficient of I - R J through degree 18 before
// taking absolute values. The Jacobian rounding radius is then added.
static void bound_linear(const Series *Y) {
  for (int i = 0; i < N; i++)
    for (int j = 0; j < N; j++) {
      I sum = 0;
      for (int h = 0; h < CX; h++)
        sum += pos(Bp[i][j][h]);
      Big magnitude = Big(sum) * (Big(1) << (SHIFT - QP));
      if (magnitude > CAP_R) {
        failed = true;
        return;
      }
      absi[i][j] = I(magnitude);
    }
  if (failed)
    return;
  I rhs[N];
  for (int j = 0; j < N; j++)
    rhs[j] = Y[j].mag();
  for (int i = 0; i < N; i++) {
    Big res = 0;
    for (int j = 0; j < N; j++) {
      res += Big(absi[i][j]) * rhs[j];
      I vec[FULL]{};
      vec[0] = (i == j ? (I(1) << (QJ + QP)) : 0);
      Big err = 0;
      for (int k = 0; k < N; k++) {
        const Thin &y = J0[k][j];
        err += Big(absi[i][k]) * y.err;
        if (y.last < 0)
          continue;
        for (int h = 0; h < CX; h++) {
          S p = Bp[i][k][h];
          if (!p)
            continue;
          if (y.last >= DEG - 1)
            mul_dense(vec, offset[h], y.a, p);
          else
            for (int d = 0; d <= y.last; d++) {
              I *v = vec + offset[h][d];
              const S *z = y.a + no(d);
              for (int l = 0; l <= d; l++)
                v[l] -= I(p) * z[l];
            }
        }
      }
      Big sum = 0;
      for (int k = 0; k < FULL; k++)
        sum += pos(vec[k]);
      defect[i][j] = check(sum * (Big(1) << (SHIFT - QJ - QP)) + ceilq(err));
    }
    residual[i] = ceilq(res);
  }
}

static bool init(const I *x, const I *p, Series *X, System<Series> &eq) {
  failed = false;
  ord = 0;
  Series *coeff[3] = {&eq.AA, &eq.BB, &eq.CC};
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++)
      coeff[i]->put(j ? 1 : 0, j, check(p[3 * i + j]));
  for (auto q : coeff)
    q->mag();
  for (int i = 0; i <= N; i++)
    X[i].put(0, 0, check(x[i]));
  return !failed && x[5] == 0;
}

API int linearize(const I *x, const I *p, I *result) {
  Series X[N + 1], Y[N];
  System<Series> eq;
  if (!init(x, p, X, eq))
    return -1;
  for (auto &row : jac)
    for (auto &q : row)
      q = Series();
  eq.get(X, Y, jac);
  for (int i = 0; i < N; i++) {
    for (int j = 0; j < N; j++)
      result[i * N + j] = jac[idx(j)][i].a[0];
    result[N * N + i] = Y[i].a[0];
  }
  return failed ? -1 : 1;
}

API int verify(const I *x, const I *p, const I *B, I *out) {
  Series X[N + 1], Y[N];
  System<Series> eq;
  if (!init(x, p, X, eq))
    return -1;
  for (int i = 0; i < N * N; i++)
    if (B[i] < -CAP_B || B[i] > CAP_B)
      return -2;
  Predict::build(X, eq, B);
  if (failed)
    return -3;
  ord = DEG;
  for (auto &row : jac)
    for (auto &q : row)
      q = Series();
  eq.get(X, Y, jac);
  if (failed)
    return -4;
  make_preconditioner(B);
  if (failed)
    return -5;
  bound_linear(Y);
  if (failed)
    return -6;
  System<Dev> model{Dev(eq.AA.mag(), 0, 0), Dev(eq.BB.mag(), 0, 0),
                    Dev(eq.CC.mag(), 0, 0)};
  Dev P[N + 1], D[N];
  for (int i = 0; i <= N; i++)
    P[i] = Dev(X[i].mag(), 0, 0);
  I r[N]{}, v[N];
  for (int step = 0; step < 60; step++) {
    out[1] = pos(X[0].a[0]) - X[0].variation() - r[0];
    out[2] = pos(X[4].a[0]) - X[4].variation() - r[4];
    out[3] = X[21].a[0] - X[21].variation() - r[20];
    if (failed || out[1] <= 0 || out[2] <= 0 || out[3] <= 0)
      return -7;
    if (step) {
      for (int i = 0; i < N; i++)
        P[idx(i)].b = r[i];
      model.get(P, D, nullptr);
    }
    if (failed)
      return -8;
    bool pass = step != 0;
    I ratio = 0;
    for (int i = 0; i < N; i++) {
      Big t = Big(residual[i]) * UNIT;
      for (int j = 0; j < N; j++)
        t += Big(defect[i][j]) * r[j] + Big(absi[i][j]) * D[j].c;
      v[i] = ceilq(t);
      if (failed || v[i] > UNIT / 2)
        return -9;
      if (v[i] >= r[i])
        pass = false;
      else {
        I q = I((Big(v[i]) * 1000000000 + r[i] - 1) / r[i]);
        if (q > ratio)
          ratio = q;
      }
    }
    if (pass) {
      out[0] = ratio;
      return step;
    }
    for (int i = 0; i < N; i++) {
      I t = (v[i] * 114 + 99) / 100 + 7500000000;
      if (t > r[i])
        r[i] = t;
    }
  }
  return -10;
}
