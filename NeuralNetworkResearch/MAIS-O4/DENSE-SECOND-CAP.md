# A dense-regime jump at the second planar packing cap

The [exact four-line comparison](DENSE-FOUR-LINE-CAP.md) determines the dense global minimizer at this cap and its continuation to sufficiently small positive sparsity.

Put \(r=1/\sqrt2\). For \(0<S\le10^{-6}\), the planar
frontier with \(m\ge4\) features has a strict downward jump at \(c=r\).
In particular this applies to the five-feature frontier. The proof compares
a rational Gram matrix with four stored features against a certified
three-feature lower bound. Both comparisons start at \(S=0\), where each
coordinate is uniform on \([0,1]\).

## Four-feature trial

In projective order \(0,\pi/4,\pi/2,3\pi/4\), take squared lengths
\(a,b,a,b\), where
\[
\tau=\frac{1013}{1000},\qquad
a=\frac{9\tau}{11},\qquad b=\frac{2\tau}{11},\qquad
g=\frac{3\tau}{11}.
\]
The magnitude of each adjacent Gram entry is \(g=\sqrt{ab/2}\).
Opposite columns are orthogonal. The two nonzero Gram eigenvalues
are both \(\tau\). Choose row biases so the affine preactivation has mean
\(1/2-e\) on the \(a\) rows and mean \(1/2\) on the \(b\) rows, where
\(e=1/500\). Before rectification the error is
\(1/6+(\tau-1)^2/6+2e^2\). Indeed, the centered input covariance is \(I/12\),
and the trace of \((I-G)^2\) is \(2+2(\tau-1)^2\).

Reflecting either off-target uniform absorbs the sign of that entry into
its row bias. The \(b\) rows then never clip, since \(b+2g<1\). On an \(a\) row
the preactivation is distributed as \(aX+gY+gZ-d\), where
\(d=(a+2g-1)/2+e\) satisfies \(0<d<\min(a,g)\). Integrating over
\(aX+gY+gZ<d\) gives negative-part square moment \(d^5/(60ag^2)\).
Differentiating this moment in the own coefficient at fixed \(d\)
gives twice the mixed moment with a minus sign. Hence the clipping saving
on that row is \((a+1)d^5/(60a^2g^2)\). With \(\Gamma=272/10^6\), the
[verifier](verify_dense_second_cap.cjs) checks
\[
L_4=\frac16+\frac{(\tau-1)^2}{6}+2e^2
        -\frac{2(a+1)d^5}{60a^2g^2}<\frac16-\Gamma .
\]

## Three-feature bound at every cap when \(S=0\)

A dropped column already costs \(1/12\). Assume all three columns are
nonzero and let \(\xi\) be the coordinatewise magnitudes of a unit vector
in the Gram nullspace. For row \(i\), let \(u,v\) denote the magnitudes
of its two off coefficients divided by its own squared length. Its score
can be reflected and recentered as
\[
R=X+u(Y-1/2)+v(Z-1/2)+\beta .
\]
With \(H=\mathbb E R_+^2\) and \(C=\mathbb E[XR_+]\), optimizing an independent
nonnegative output scale gives gain \(C^2/H\), interpreted as zero if
\(H=0\). Relaxing the scale separately in each row can only lower the
model loss. Write \(p_i=1/(1+u^2+v^2)\) for the row's affine efficiency and
\(\Delta_i\) for the improvement in its optimized gain above
\(1/4+p_i/12\). The best affine score prediction gives gain \(1/4+p_i/12\)
by least squares. Clipping that affine predictor cannot increase its
error, so \(\Delta_i\ge0\).

Set \(s_i=1-\xi_i^2\). If \(j,k\) are the two partners of row \(i\), the null
equation gives \(u\xi_j+v\xi_k\ge\xi_i\). Thus \(p_i\le s_i\) and
\[
\left\|(u,v)-\frac{\xi_i}{s_i}(\xi_j,\xi_k)\right\|^2
  \le u^2+v^2-\frac{\xi_i^2}{s_i}
  =\frac{s_i-p_i}{s_ip_i}.
\]
Here \(s_i>0\) because the Gram row has a positive own entry. It follows
that \(D=2-\sum_i p_i=\sum_i(s_i-p_i)\ge0\). A model with loss at most
\(1/12-\Gamma\) would require
\[
\sum_i\Delta_i\ge\Gamma+\frac D{12}. \tag{1}
\]

### Weak own coefficient

If either normalized off coefficient is at least one, rescale the raw
score as \(aX+bY+Z-t\), with \(0<a\le1\) and \(0\le b\le1\). The verifier
checks \(C^2/H\le 1/4+p_i/12+6/10^6\) for all intercepts. Here are the
domain and remainder bounds used for that check.

Conditioning on \(Y\) and applying the
[two-input smaller-target gain bound](DENSE-CRITICAL-CAP.md#2-a-lower-bound-for-a-collinear-pair)
gives \(C^2/H\le 1/4+a^2/[12(1+a^2)]\). This suffices if either \(a\)
or \(b\) is at most \(3/400\), since the omitted variance correction is
at most \(\min(a^2,b^2)/12\). For \(t\le0\) the score is affine. For
\(t\ge a+b+3/4\) its positive support has probability at most \(1/4\),
so Cauchy–Schwarz bounds the gain by \(1/4\).

On the remaining compact boxes, conditional cube moments give \(H,C\)
and their gradients at the midpoint. Set \(T=1/4+p_i/12+6/10^6\).
Convexity gives \(H(z+\eta)\ge H(z)+DH(z)\eta\). For the companion
upper bound on \(C\), condition on \(X,Y\) and integrate the linearization
error of the positive part over \(Z\), whose coefficient is one. The error
is supported where the score crosses its hinge. Its integral is bounded
by half the square of the change in score, which is constant conditional
on \(X,Y\). Multiplication by \(0\le X\le1\) preserves this bound. Thus
\[
C(z+\eta)\le C(z)+DC(z)\eta+R_C,\qquad
R_C=\frac12\left[
 \left(r_t+\frac{r_a+r_b}{2}\right)^2+\frac{r_a^2+r_b^2}{12}
 \right],
\]
for coordinate radii \(r_a,r_b,r_t\). If \(R_T\) bounds the quadratic
remainder for \(T\), the downward error after linearizing \(TH-C^2\) is at
most
\[
H R_T+(|DT\,\eta|+R_T)|DH\,\eta|
       +2C R_C+(|DC\,\eta|+R_C)^2.
\]
This uses \(T>0\) and a nonnegative upper bound on \(C\).
The verifier bounds each term outward and verifies strict positivity
of \(TH-C^2\) on the remaining boxes.

### Bounded off coefficients and null comparison

When \(u,v\le1\), the [dense row argument](DENSE-FIRST-CAP.md#2-equalizing-the-two-off-coefficients)
permits \(\beta\ge0\). At fixed \(u^2+v^2\), it also shows that the optimized
gain is nonincreasing in the off-coefficient imbalance \(d=|u-v|\).
The conclusion for a vanishing off coefficient follows by continuity.
Write \(\lambda=u^2+v^2\), \(\tau_0=\sqrt{2\lambda-d^2}\) and
\(\beta_0=\lambda/2\). In the clipped chamber, the needed moments are
\[
B=\frac{(\tau_0/2-\beta)_+^5-(d/2-\beta)_+^5}{60uv},
\quad uv=\frac{\lambda-d^2}{2},\quad
H_0=(\beta+1/2)^2+\frac{1+\lambda}{12},\quad
C_0=\frac13+\frac{\beta}{2}.
\]
Here \(H=H_0-B\) and \(C=C_0+B/2\). The untruncated chamber cannot
improve on the affine gain \(G_0=1/4+p_i/12\). In the clipped chamber
subtracting the affine gain in completed-square form gives the stable
expression
\[
\frac{C^2}{H}-G_0
=\frac{B(G_0+C_0)+B^2/4-(p_i/12)(\beta-\beta_0)^2}{H_0-B}.
\tag{2}
\]
The scalar interval check encloses (2) across each efficiency box and
across the whole feasible clipped-offset interval. The last efficiency
bin uses \(B\le u^3/60\) for \(u=v<0.032\) to avoid division by a
vanishing \(uv\).

The comparison uses 500 equal bins for the \(p_i\). In each bin it first
bounds \(\Delta_i\) by (2) with \(d=0\), or by the weak bound, whichever
applies. For a triple of boxes containing the ordered efficiencies
\(p_0\le p_1\le p_2\), suppose their current upper bounds are \(e_i\).
By (1), any counterexample has \(D\le12(\sum_i e_i-\Gamma)\). If row
\(t\in\{1,2\}\) has efficiency bounded strictly above \(1/2\), both its off
coefficients are below one. Let \(j\) be the other index in \(\{1,2\}\).
For any upper bound \(D_{\rm hi}\) on \(D\), the null-vector distance
inequality yields the following lower bound on this row's imbalance:
\[
\left[
 \frac{\sqrt{(1-p_t^{\rm hi}-D_{\rm hi})_+}}{p_t^{\rm hi}+D_{\rm hi}}
 \left(\sqrt{(1-p_0^{\rm hi}-D_{\rm hi})_+}
              -\sqrt{1-p_j^{\rm lo}}\right)_+
  -\frac{\sqrt{2D_{\rm hi}}}{p_t^{\rm lo}}
\right]_+ .
\]
It follows by comparing \(|u-v|\) to
\(\xi_t|\xi_0-\xi_j|/s_t\) and bounding the difference by
\(\sqrt{2D/(p_t s_t)}\). Round this lower imbalance down to a multiple
of \(1/200\) and recompute the bound in (2). Going down in imbalance
can only raise the row bound. The verifier repeats this refinement up
to three times and excludes every triple by (1).

This establishes \(P_{3,2,0}(c)>1/12-\Gamma\) for every cap, including
\(c=1\). The strict inequality for the minimum uses compact attainment.

## Continuation to positive sparsity

For \(c<r\), at most three columns are nonzero by projective packing.
Take their feature coordinates and pad the set to three if necessary.
The other \(m-3\) coordinates contribute at least \((m-3)v\). The event
that all three selected coordinates come from the continuous component
has probability \(q^3\). On this event their row losses are bounded below
by the dense three-feature bound, without any restriction on their
conditional biases. All remaining row errors are nonnegative. Thus
\[
P_{m,2,S}(c)\ge(m-3)v+q^3(1/12-\Gamma)
\qquad(c<r).
\]
At \(c=r\), padding the four-feature trial adds \((m-4)v\).
The verifier evaluates the trial's loss \(L_4(S)\) with the same fixed
biases as at \(S=0\), by integrating each conditional cube. A support
of cardinality \(k\) has weight \((1-S)^kS^{4-k}\), so the result is
a polynomial in \(S\). The verifier checks
\[
v+q^3(1/12-\Gamma)-L_4(S)>0
\qquad(0\le S\le 10^{-6}).
\]
It uses the lower interval bound on the constant coefficient and
subtracts the magnitude of each negative lower coefficient times
the corresponding power of \(10^{-6}\). This explicit comparison
proves the claimed jump.

Run the verifier with Node.js from the repository root:

    node NeuralNetworkResearch/MAIS-O4/verify_dense_second_cap.cjs

The verifier uses outward interval arithmetic for the gain and null
bounds. Numerical maximization in the scalar profile only proposes
a stopping threshold for subdivision. Each accepted upper bound is
computed from the outward interval, and square-root endpoints are
checked by outward squaring. The two-input weak-target inequality used
in the proof is checked by verify_dense_critical_cap.py.
