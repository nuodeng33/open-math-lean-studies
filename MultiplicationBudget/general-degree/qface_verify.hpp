
// Buffers persist between calls. Use one verifier at a time per process.
static Series jac[(N + 1)][N], DD[N][N];
static I M[N][N], RR[N][N];

static I load_inputs(const I *x, const I *p, Series X[(N + 1)],
                     System<Series> &eq) {
  failed = false;
#if defined(POWER_LINE)
#if !defined(PURE_CENTER)
#error POWER_LINE requires PURE_CENTER
#endif
  // Three table entries and the cubic target depend on one parameter.
  // Each entry has DEG+1 power coefficients followed by an l1 error.
  for (int i = 0; i <= N; ++i)
    X[i].a[0] = check(x[i]);
  Series *params[4] = {&eq.AA, &eq.BB, &eq.CC, &X[FIXED]};
  for (int i = 0; i < 4; ++i) {
    const I *b = p + i * (DEG + 2);
    for (int j = 0; j <= DEG; ++j)
      params[i]->a[no(j)] = check(b[j]);
    params[i]->err = check(b[DEG + 1]);
    if (params[i]->err < 0)
      return false;
    params[i]->mag();
  }
  return !failed && x[FIXED] == 0;
#else
#if defined(NIL_TARGET)
  for (int i = 0; i < N; ++i) {
    for (int j = 0; j < 3; ++j)
      eq.rhs[i].a[j] = check(p[3 * i + j]);
    eq.rhs[i].mag();
  }
#else
  Series *co[3] = {&eq.AA, &eq.BB, &eq.CC};
  for (int i = 0; i < 3; i++) {
    for (int j = 0; j < 3; j++)
      co[i]->a[j] = check(p[3 * i + j]);
    co[i]->mag();
  }
#endif
  for (int i = 0; i < (N + 1); i++)
    X[i].a[0] = check(x[i]);
#if defined(NIL_TARGET) || defined(PURE_CENTER)
  return !failed && x[FIXED] == 0;
#else
  return !failed && x[FIXED] != 0;
#endif
#endif
}

API int proposal_jac(const I *x, const I *p, I *out) {
  Series X[(N + 1)], Y[N];
  System<Series> eq;
  if (!load_inputs(x, p, X, eq))
    return -1;
  ord = 0;
  eq.get(X, Y, jac, N - 1);
  for (int i = 0; i < N; i++)
    for (int j = 0; j < N; j++)
      out[N * i + j] = jac[idx(j)][i].a[0];
  return failed ? -1 : 1;
}

API int certify(const I *x, const I *p, const I *B, I *out) {
  Series X[(N + 1)], Y[N];
  System<Series> eq;
  if (!load_inputs(x, p, X, eq))
    return -1;
  for (int i = 0; i < N; i++) {
    Big a = 0;
    for (int j = 0; j < N; j++)
      a += pos(check(B[N * i + j]));
    if (failed || a >= (Big(1) << (CAP_BIT + 2)))
      return -2;
  }
  // No accuracy hypothesis on this predictor. Reset for verification below.
  for (ord = 1; ord <= DEG; ord++) {
    eq.get(X, Y, nullptr, N - 1);
    for (int i = 0; i < N; i++) {
      for (int k = no(ord); k < no(ord + 1); k++) {
        Big s = 0;
        for (int j = 0; j < N; j++)
          s -= Big(B[N * i + j]) * Y[j].a[k];
        X[idx(i)].a[k] = check(s / UNIT);
      }
      X[idx(i)].mag();
      if (failed)
        return -3;
    }
  }
  ord = DEG;
  eq.get(X, Y, jac, N - 1);
  if (failed)
    return -4;
  // D = I - B J at the polynomial predictor.
  for (int i = 0; i < N; i++)
    for (int j = 0; j < N; j++) {
      Big coeff[NC]{}, tail = 0;
      if (i == j)
        coeff[0] = Big(UNIT) * UNIT;
      for (int m = 0; m < N; m++) {
        I v = B[i * N + m];
        const auto &e = jac[idx(j)][m];
        for (int k = 0; k < NC; k++)
          coeff[k] -= Big(v) * e.a[k];
        tail += Big(pos(v)) * e.err;
      }
      DD[i][j].finish(coeff, tail);
    }
  if (failed)
    return -5;
  // D1 consists of the stored first-degree coefficients of D.
  // Enclose I - (I+D1) B J = D - D1 + D1 D, and |(I+D1) B|.
  I residual[N]{};
  for (int i = 0; i < N; i++) {
    for (int j = 0; j < N; j++) {
      Series s = DD[i][j];
      s.a[1] = s.a[2] = 0;
      Big b = Big(pos(B[N * i + j])) * UNIT;
      for (int k = 0; k < N; k++) {
        Series d;
        d.a[1] = DD[i][k].a[1];
        d.a[2] = DD[i][k].a[2];
        s += d * DD[k][j];
        b += Big(d.mag()) * pos(B[N * k + j]);
        if (b > Big(CAP) * UNIT)
          return -6;
      }
      M[i][j] = s.mag();
      RR[i][j] = ceilq(b);
    }
    Big e = 0, sum = 0;
    for (int j = 0; j < N; j++) {
      sum += RR[i][j];
      if (sum >= (Big(1) << (CAP_BIT + 3)))
        return -6;
      e += Big(RR[i][j]) * Y[j].mag();
    }
    residual[i] = ceilq(e);
  }
  if (failed)
    return -7;
  // The derivative handles all linear dependence on the error.
#if defined(NIL_TARGET)
  // A target is constant in the error variables and has no nonlinear part.
  System<Dev> nonlinear{};
#else
  System<Dev> nonlinear{Dev(eq.AA.mag(), 0, 0), Dev(eq.BB.mag(), 0, 0),
                        Dev(eq.CC.mag(), 0, 0)};
#endif
  Dev Z[(N + 1)], W[N];
  for (int i = 0; i < (N + 1); i++)
    Z[i] = Dev(X[i].mag(), 0, 0);
  I r[N]{}, v[N];
  for (int it = 0; it < 50; it++) {
    if (!guards(X, r, out))
      return -8;
    if (it) {
      for (int i = 0; i < N; i++)
        Z[idx(i)].b = r[i];
      nonlinear.get(Z, W, nullptr, N - 1);
    }
    if (failed)
      return -9;
    bool pass = it > 0;
    I q = 0;
    for (int i = 0; i < N; i++) {
      Big s = Big(residual[i]) * UNIT;
      for (int j = 0; j < N; j++) {
        s += Big(M[i][j]) * r[j] + Big(RR[i][j]) * W[j].c;
      }
      v[i] = ceilq(s);
      if (failed || v[i] > UNIT / 4)
        return -10;
      if (v[i] >= r[i])
        pass = false;
      else {
        I a = I((Big(v[i]) * 1000000000 + r[i] - 1) / r[i]);
        if (a > q)
          q = a;
      }
    }
    if (pass) {
      out[0] = q;
      return it;
    }
    for (int i = 0; i < N; i++) {
      I t = (v[i] * 114 + 99) / 100 + 2;
      if (t > r[i])
        r[i] = t;
    }
  }
  return -11;
}
