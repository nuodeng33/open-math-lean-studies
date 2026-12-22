// Two normalized products with common leading term TH.
// Include qface_series.hpp, qface_product.hpp and qface_verify.hpp from
// general-degree.
#include "qface_series.hpp"
constexpr int N = 35, D = 49, FIXED = 35;
inline int idx(int i) { return i; }
template <class Scalar> struct System {
#include "qface_product.hpp"
  void get(const Scalar *x, Scalar *y, Scalar J[][N], int alt) {
    const Scalar h = x[0], v = x[4], m = x[19], t = x[20];
    Poly H(8), T(12);
    H[8] = 1;
    H[6] = h;
    H[5] = v;
    H[3] = 7 * h * v / 3;
    T[12] = 1;
    T[10] = -h / 3;
    T[9] = -v / 3;
    T[7] = -h * v / 3;
    T[6] = x[1];
    T[5] = x[2];
    T[3] = x[3];
    auto mix = [&](Poly &p, int i, int off) {
      if (off <= 0)
        p.add(T, x[i++]);
      if (off <= 1)
        p.add(H, x[i++]);
      p[4] += x[i++];
      p[2] += x[i++];
      p[1] += x[i++];
      if (off == 0)
        p[0] += x[i];
    };
    Poly P = T, Q = H, L = T, R = H;
    mix(P, 5, 1);
    mix(Q, 9, 2);
    mix(L, 12, 1);
    mix(R, 16, 2);
    Poly V = mul(P, Q), W = mul(L, R), diff = V;
    diff.add(W, -1);
    Poly F, G = W;
    F.add(diff, m);
    G.add(diff, t);
    mix(F, 21, 0);
    mix(G, 27, 0);
    Poly Y = mul(F, G);
    Y.add(T, x[33]).add(H, x[34]);
    Poly TT = mul(T, T), GG = mul(G, G), K = mul(TT, G);
    Scalar a = K[40];
    K.add(GG, -a);
    auto emit = [&](const Poly &lo, const Poly &hi, Scalar *w, Scalar scale = 1,
                    bool acc = false) {
      int l = 0;
      auto put = [&](Scalar val) {
        if (acc)
          w[l] += scale * val;
        else
          w[l] = scale * val;
        ++l;
      };
      for (int i = 38; i >= 35; i--)
        if (i != 36)
          put(hi[i] - GG[i] * hi[40]);
      for (int i = 36; i >= 3; i--)
        if (i != 35 && i != 4)
          put(lo[i]);
    };
    int k = 0;
    for (int i = 38; i >= 35; i--)
      if (i != 36)
        y[k++] = K[i];
    for (int i = 36; i >= 3; i--)
      if (i != 35 && i != 4)
        y[k++] = Y[i];
    y[3] -= 1;
    y[alt] -= x[35];
    if (!J)
      return;
    // dK = 2TG dT + (T^2-2aG) dG - GG [slot 40](2TG dT + T^2 dG).
    // The extra slot 40 of G dG vanishes since the leading entry of G is
    // constant.
    Poly KG = TT;
    KG.add(G, -2 * a);
    Poly YV, YW, KV, KW;
    YV.add(G, m).add(F, t);
    YW.add(G, -m).add(F, 1 - t);
    KV.add(KG, t);
    KW.add(KG, 1 - t);
    Poly YP = mul(YV, Q), YQ = mul(YV, P), YL = mul(YW, R), YR = mul(YW, L);
    Poly KP = mul(KV, Q), KQ = mul(KV, P), KL = mul(KW, R), KR = mul(KW, L);
    Poly YT = YP, KT = KP, YH = YQ, KH = KQ;
    YT.add(YL).add(G, x[21]).add(F, x[27]);
    YT[0] += x[33];
    KT.add(KL).add(KG, x[27]).add(mul(T, G), 2);
    YH.add(YR).add(YP, x[5]).add(YL, x[12]).add(G, x[22]).add(F, x[28]);
    YH[0] += x[34];
    KH.add(KR).add(KP, x[5]).add(KL, x[12]).add(KG, x[28]);
    auto col = [&](int i, const Poly &Y0, const Poly &K0, int sh, Scalar sc = 1,
                   bool acc = false) {
      Poly p(((sh + 3) / 4) * 4);
      p[sh] = 1;
      emit(mul(Y0, p), mul(K0, p), J[i], sc, acc);
    };
    col(0, YH, KH, 6);
    col(0, YH, KH, 3, 7 * v / 3, true);
    col(0, YT, KT, 10, -Scalar(1) / 3, true);
    col(0, YT, KT, 7, -v / 3, true);
    col(1, YT, KT, 6);
    col(2, YT, KT, 5);
    col(3, YT, KT, 3);
    col(4, YH, KH, 5);
    col(4, YH, KH, 3, 7 * h / 3, true);
    col(4, YT, KT, 9, -Scalar(1) / 3, true);
    col(4, YT, KT, 7, -h / 3, true);
    auto block = [&](int i, const Poly &Y0, const Poly &K0, int off) {
      if (off <= 0)
        emit(mul(Y0, T), mul(K0, T), J[i++]);
      if (off <= 1)
        emit(mul(Y0, H), mul(K0, H), J[i++]);
      col(i++, Y0, K0, 4);
      col(i++, Y0, K0, 2);
      col(i++, Y0, K0, 1);
      if (off == 0)
        emit(Y0, K0, J[i]);
    };
    block(5, YP, KP, 1);
    block(9, YQ, KQ, 2);
    block(12, YL, KL, 1);
    block(16, YR, KR, 2);
    Poly zero;
    emit(mul(G, diff), zero, J[19]);
    emit(mul(F, diff), mul(KG, diff), J[20]);
    block(21, G, zero, 0);
    block(27, F, KG, 0);
    emit(T, zero, J[33]);
    emit(H, zero, J[34]);
  }
};
// At h = 0, a nonzero value forces the physical fourth-product guard off zero.
template <class Scalar> static Scalar obstruction(const Scalar *X) {
  const Scalar t = X[20], v = X[4];
  auto avg = [&](int i) { return t * X[i] + (1 - t) * X[i + 7]; };
  const Scalar rv = avg(9) * v, u = avg(10), p = avg(11);
  return u * (2 * p - 14 * rv / 3) + v * v * (70 * rv / 27 - 7 * p / 3);
}
static bool guards(Series *X, I *r, I *out) {
  out[1] = pos(X[19].a[0]) - X[19].variation() - r[19];
  out[2] = pos(X[4].a[0]) - X[4].variation() - r[4];
  out[3] = pos(X[0].a[0]) - X[0].variation() - r[0];
  if (out[3] <= 0) {
    Series s = obstruction(X);
    Dev box[N];
    for (int i = 0; i < N; i++)
      box[i] = Dev(X[i].mag(), r[i], 0);
    Dev d = obstruction(box);
    out[3] = pos(s.a[0]) - s.variation() - d.b - d.c;
  }
  return !failed && out[1] > 0 && out[2] > 0 && out[3] > 0;
}
#include "qface_verify.hpp"
