# O4 — coherence thresholds in arbitrary dimension

AI-assisted extension of [PROOF.md](PROOF.md), 2026-12-10. For every m>n>=2 and 0<S<1, put q=1-S and v=q(4-3q)/12.

The exact plateau holds for all 0<=c<1/n:
$$P_{m,n,S}(c)=(m-n)v.$$
Indeed any r>=n+1 nonzero normalized columns have coherence at least sqrt((r-n)/(n(r-1)))>=1/n by Welch. Thus at most n features can be stored. The bound for dropped features is achieved by orthogonal storage of n features and constant-mean predictions for the others.

At c=1/n choose n+1 unit regular-simplex columns in R^n, with pairwise dot products -1/n, zero stored biases, and drop the other m-n-1 features at their mean. For any stored coordinate the reconstruction is ReLU(X_i-(1/n) sum_{j!=i} X_j), so the squared error is at most 1_{X_i>0}(sum_{j!=i} X_j)^2/n^2. Independence and the first two moments give
$$
P_{m,n,S}(1/n)\le (m-n-1)v+B_n(q),
\quad B_n(q)=\frac{n+1}{3n}q^2+\frac{(n+1)(n-1)}{4n}q^3.
$$
Consequently whenever B_n(q)<v the frontier has a genuine downward jump at 1/n and c*>=1/n. For example at q=1/(4n) the gap is bounded below by
$$
v-B_n(q)=\frac{64n^3-31n^2-16n+3}{768n^4}>0.
$$
Positivity follows by substituting n=j+2, j>=0, whose numerator has positive coefficients. Dividing B_n(q) and v by q shows the inequality remains true for every 0<q<=1/(4n): B_n(q)/q is increasing, v/q decreasing. This proves discontinuity in every bottleneck dimension and every input count m>n at sufficiently high explicit sparsity, not just the earlier planar example. It does not evaluate the entire frontier, prove exact c*, or resolve the stronger endpoint-analytic extension assertion. Constants checked by verify_stage3.py.
