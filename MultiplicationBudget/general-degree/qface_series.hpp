// Integer Taylor verification on a two-dimensional quartic parameter face.
// The nilpotent and physical variants use wider integers.
#if defined(_WIN32)
#define API extern "C" __declspec(dllexport)
#else
#define API extern "C"
#endif
#if defined(NIL_TARGET) || defined(PURE_CENTER)
using I = __int128;
using Big = _BitInt(256);
static_assert(sizeof(I) == 16 && sizeof(Big) == 32);
#else
using I = long long;
using Big = __int128;
static_assert(sizeof(I) == 8 && sizeof(Big) == 16);
#endif
constexpr int DEG = 8, NC = (DEG + 1) * (DEG + 2) / 2;
constexpr int no(int i) { return i * (i + 1) / 2; }
#if defined(NIL_TARGET) || defined(PURE_CENTER)
constexpr int SHIFT = 96, CAP_BIT = 121;
#else
constexpr int SHIFT = 50, CAP_BIT = 61;
#endif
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
  Series(int v = 0) { a[0] = check(Big(v) * UNIT); }
  I mag() const {
    Big s = err;
    for (auto v : a)
      s += pos(v);
    return check(s);
  }
  I variation() const { return check(Big(mag()) - pos(a[0])); }
  Series operator-() const {
    Series w = *this;
    for (auto &z : w.a)
      z = -z;
    return w;
  }
  Series &operator+=(const Series &y) {
    for (int i = 0; i < NC; i++)
      a[i] += y.a[i];
    err += y.err;
    if (!mag() && failed)
      *this = Series();
    return *this;
  }
  Series &operator-=(const Series &y) { return (*this) += (-y); }
  void finish(const Big *z, Big tail) {
    int loss = 0;
    for (int i = 0; i < NC; i++) {
      a[i] = check(z[i] / UNIT);
      loss += (z[i] % UNIT != 0);
    }
    err = check(Big(ceilq(tail)) + loss);
    if (!mag() && failed)
      *this = Series();
  }
};
inline Series operator+(Series a, const Series &b) { return a += b; }
inline Series operator-(Series a, const Series &b) { return a -= b; }
inline Series operator*(const Series &x, int c) {
  Series z;
  for (int k = 0; k < NC; k++)
    z.a[k] = check(Big(x.a[k]) * c);
  z.err = check(Big(x.err) * pos(c));
  if (!z.mag() && failed)
    return Series();
  return z;
}
inline Series operator*(int c, const Series &x) { return x * c; }
inline Series operator/(const Series &x, int c) {
  Series z;
  int loss = 0;
  for (int k = 0; k < NC; k++) {
    z.a[k] = x.a[k] / c;
    loss += x.a[k] % c != 0;
  }
  z.err = check((Big(x.err) + c - 1) / c + loss);
  if (!z.mag() && failed)
    return Series();
  return z;
}
inline Series operator*(const Series &x, const Series &y) {
  Big omitted = 0;
  I nx = 0, ny = 0, px[DEG + 1]{}, py[DEG + 1]{};
  for (int i = 0; i <= ord; i++) {
    for (int j = no(i); j < no(i + 1); j++) {
      px[i] += pos(x.a[j]);
      py[i] += pos(y.a[j]);
    }
    nx += px[i];
    ny += py[i];
  }
  Big z[NC]{};
  for (int i = 0; i <= ord; i++) {
    if (px[i] == 0)
      continue;
    for (int l = 0; l <= ord; l++) {
      if (py[l] == 0)
        continue;
      if (i + l > ord) {
        omitted += Big(px[i]) * py[l];
        continue;
      }
      for (int a = 0; a <= i; a++) {
        const I v = x.a[no(i) + a];
        for (int b = 0; b <= l; b++)
          z[no(i + l) + a + b] += Big(v) * y.a[no(l) + b];
      }
    }
  }
  Series out;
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
