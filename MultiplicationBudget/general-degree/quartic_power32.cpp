// Six products in the quartic algebra, using the B chart.
#include "qface_series.hpp"
constexpr int N = 24, D = 36, FIXED = 5;
inline int idx(int i) { return i + (i >= FIXED); }
template <class Scalar> struct System {
#include "qface_product.hpp"
  inline void get(const Scalar *x, Scalar *y, Scalar J[][N], int alt) {
    Scalar h = x[0], v = x[4];
    Poly H(8), T(12);
    H[8] = 1;
    H[6] = h;
    H[5] = v;
    H[3] = h * 5 * v / 2;
    T[12] = 1;
    T[10] = -h / 2;
    T[9] = -v / 2;
    T[7] = -h * v / 2;
#if defined(NIL_TARGET)
    H[3] += 1;
    T[7] += 1;
#endif
    T[6] = x[1];
    T[5] = x[2];
    T[3] = x[3];
    auto mix = [&](Poly &p, int i) {
      p[4] += x[i];
      p[2] += x[i + 1];
      p[1] += x[i + 2];
      p[0] += x[i + 3];
    };
    Poly M = T, K = H, R(8), V(4);
    M.add(H, x[6]);
    mix(M, 7);
    mix(K, 11);
    R.add(H, x[15]);
    mix(R, 16);
    mix(V, 20);
    Poly DK = mul(M, M);
    DK.add(mul(R, R), -1);
    DK[0] += x[24];
    Poly sum = M;
    sum.add(R);
    Poly Y = mul(K, DK);
    Y.add(mul(sum, V));
    int ix = 0;
    for (int j = 28; j >= 3; j--)
      if (j != 27 && j != 4)
        y[ix++] = Y[j];
#if defined(NIL_TARGET)
    for (int i = 0; i < N; ++i)
      y[i] -= rhs[i];
#else
    y[alt] -= x[5];
#endif
    if (!J)
      return;
    Poly DM;
    DM.add(mul(K, M), 2).add(V);
    Poly DR;
    DR.add(mul(K, R), -2).add(V);
    Poly DH = DK;
    DH.add(DM, x[6]).add(DR, x[15]);
    auto col = [&](int i, const Poly &p, int sh, Scalar sc = 1,
                   bool acc = false) {
      Poly e(((sh + 3) / 4) * 4);
      e[sh] = sc;
      auto w = mul(p, e);
      int k = 0;
      for (int j = 28; j >= 3; j--)
        if (j != 27 && j != 4) {
          if (acc)
            J[i][k] += w[j];
          else
            J[i][k] = w[j];
          k++;
        }
    };
    col(0, DH, 6);
    col(0, DH, 3, 5 * v / 2, true);
    col(0, DM, 10, -Scalar(1) / 2, true);
    col(0, DM, 7, -v / 2, true);
    col(1, DM, 6);
    col(2, DM, 5);
    col(3, DM, 3);
    col(4, DH, 5);
    col(4, DH, 3, 5 * h / 2, true);
    col(4, DM, 9, -Scalar(1) / 2, true);
    col(4, DM, 7, -h / 2, true);
    for (int i = 0; i < N; i++)
      J[5][i] = (i == alt ? -1 : 0);
    auto block = [&](int j, const Poly &p) {
      col(j++, p, 4);
      col(j++, p, 2);
      col(j++, p, 1);
      col(j, p, 0);
    };
    col(6, mul(DM, H), 0);
    block(7, DM);
    block(11, DK);
    col(15, mul(DR, H), 0);
    block(16, DR);
    block(20, sum);
    col(24, K, 0);
  }
};
static bool guards(Series *X, I *r, I *out) {
#if defined(NIL_TARGET)
  Series g = X[0] * X[4] * 10 + 1;
  I dv = check(10 * Big(ceilq(Big(X[0].mag()) * r[4] + Big(X[4].mag()) * r[0] +
                    Big(r[0]) * r[4])));
  out[1] = pos(g.a[0]) - g.variation() - dv;
  out[2] = UNIT;
  return !failed && out[1] > 0 && out[2] > 0;
#else
  out[1] = pos(X[0].a[0]) - X[0].variation() - r[0];
  out[2] = pos(X[4].a[0]) - X[4].variation() - r[4];
#if defined(PURE_CENTER)
  out[3] = UNIT;
#else
  out[3] = pos(X[5].a[0]);
#endif
  return out[1] > 0 && out[2] > 0 && out[3] > 0;
#endif
}
#include "qface_verify.hpp"
