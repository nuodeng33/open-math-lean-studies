// Integer Taylor checks in ordinary X. NIL_TARGET selects the wide
// integer backend, three RHS coefficients per row and a fixed x[5]=0.
// Multiplication below is ordinary convolution, with U^4=Z.
#define NIL_TARGET
#include "qface_series.hpp"
#if defined(ORDINARY_SIX)
constexpr int N = 24, D = 36, FIXED = 5;
#else
constexpr int N = 36, D = 49, FIXED = 5;
#endif
inline int idx(int i) { return i + (i >= FIXED); }
template<class Scalar> struct System {
  Scalar rhs[N]{};
  struct Poly {
    int n;
    Scalar a[D]{};
    explicit Poly(int len = 0): n(len) {}
    Scalar &operator[](int j) { return a[j]; }
    const Scalar &operator[](int j) const { return a[j]; }
    Poly &add(const Poly &p, Scalar c=1) {
       n = bigger(n,p.n);
       for(int i=0;i<=p.n;++i) a[i]+=p[i]*c;
       return *this;
    }
  };
  static Poly mul(const Poly& p,const Poly& q) {
     if(p.n+q.n>=D) {failed=true;return Poly(0);}
     Poly r(p.n+q.n);
     for(int i=0;i<=p.n;++i)
       for(int j=0;j<=q.n;++j)
         r[i+j]+=p[i]*q[j];
     return r;
  }
#if defined(ORDINARY_SIX)
  inline void get(const Scalar *x, Scalar *y, Scalar J[][N], int) {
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
    for (int i = 0; i < N; ++i)
      y[i] -= rhs[i];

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
      J[5][i] = 0;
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
#else
  inline void get(const Scalar *x, Scalar *y, Scalar J[][N], int) {

    Scalar xi = 0, a = 0;
    Scalar h = x[0], v = x[4];
    Poly H(8), T(12);
    H[8] = 1;
    H[6] = h;
    H[5] = v;
    H[3] = h * (7 * v - a) / 3 + xi / 4;
    T[12] = 1;
    T[10] = -h / 3;
    T[9] = (a - v) / 3;
    T[7] = -h * v / 3 + xi / 4;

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
    for (int i = 0; i < N; ++i)
      y[i] -= rhs[i];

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
    col(0, DH, 3, (7 * v - a) / 3, true);
    col(0, DT, 10, -Scalar(1) / 3, true);
    col(0, DT, 7, -v / 3, true);
    col(1, DT, 6);
    col(2, DT, 5);
    col(3, DT, 3);
    col(4, DH, 5);
    col(4, DH, 3, 7 * h / 3, true);
    col(4, DT, 9, -Scalar(1) / 3, true);
    col(4, DT, 7, -h / 3, true);
    for (int i = 0; i < N; i++)
      J[5][i] = 0;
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
#endif
};
static bool guards(Series *X, I *r,I *out) {
  out[1] = pos(X[0].a[0]) - X[0].variation() - r[0];
  out[2] = pos(X[4].a[0]) - X[4].variation() - r[4];
#if defined(ORDINARY_SIX)
  out[3] = UNIT;
#else
  out[3] = X[21].a[0] - X[21].variation() - r[20];
#endif
  return !failed && out[1] > 0 && out[2] > 0 && out[3] > 0;
}
#include "qface_verify.hpp"
