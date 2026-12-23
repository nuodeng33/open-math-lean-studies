// Slots 4i+k denote Z^i U^k. By default U^4 = AA U^2 + BB U + CC.
// PURE_CENTER adds Z to this right side. NIL_TARGET uses U^4=0.
// The second factor always ends at an index divisible by four.
#if defined(NIL_TARGET) && defined(PURE_CENTER)
#error Choose only one table.
#endif
struct Poly {
  int n;
  Scalar a[D]{};
  explicit Poly(int q = 0) : n(q) {}
  Scalar &operator[](int j) { return a[j]; }
  const Scalar &operator[](int j) const { return a[j]; }
  Poly &add(const Poly &q, Scalar s = 1) {
    n = bigger(n, q.n);
    for (int j = 0; j <= q.n; j++)
      a[j] += s * q[j];
    return *this;
  }
};
#if defined(NIL_TARGET)
Scalar rhs[N]{};
#else
Scalar AA, BB, CC;
#endif
inline Poly mul(const Poly &a, const Poly &b) {
  if (a.n + b.n >= D || b.n % 4) {
    failed = true;
    return Poly(0);
  }
  Poly o(a.n + b.n);
  for (int i = 0; i <= a.n; i++) {
#if defined(NIL_TARGET)
    for (int j = 0; j <= b.n; ++j)
      if (i % 4 + j % 4 < 4)
        o[i + j] += a[i] * b[j];
#else
    int end = b.n;
    for (int j = 0; j <= end; j += 4) {
      Scalar v0 = a[i] * b[j];
      o[i + j] += v0;
      if (j == end)
        break;
      Scalar v1 = a[i] * b[j + 1], v2 = a[i] * b[j + 2], v3 = a[i] * b[j + 3];
      int k = i + j;
      switch (i % 4) {
      case 0:
        o[k + 1] += v1;
        o[k + 2] += v2;
        o[k + 3] += v3;
        break;
      case 1:
#if defined(PURE_CENTER)
        o[k + 3] += v3;
#endif
        o[k + 1] += v1;
        o[k + 2] += v2;
        o[k + 1] += AA * v3;
        o[k] += BB * v3;
        o[k - 1] += CC * v3;
        break;
      case 2:
#if defined(PURE_CENTER)
        o[k + 2] += v2;
        o[k + 3] += v3;
#endif
        o[k + 1] += v1;
        o[k] += AA * v2 + BB * v3;
        o[k - 1] += BB * v2 + CC * v3;
        o[k - 2] += CC * v2;
        o[k + 1] += AA * v3;
        break;
      case 3:
        Scalar r = v1 + AA * v3;
#if defined(PURE_CENTER)
        o[k + 1] += r;
        o[k + 2] += v2;
        o[k + 3] += v3;
#endif
        o[k - 3] += CC * r;
        o[k - 2] += BB * r + CC * v2;
        o[k - 1] += AA * r + BB * v2 + CC * v3;
        o[k] += AA * v2 + BB * v3;
      }
    }
#endif
  }
  return o;
}
