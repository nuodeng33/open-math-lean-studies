# Audit of the sixth-coordinate continuation at 56

## 1. Interval comparison in the verifier

Python's usual max does not certify an upper bound for a
list of Arb balls. A comparison of overlapping balls can
return false in both directions. For instance, with
$x=\operatorname{arb}(1)$ and $y=\operatorname{arb}(0,2)$,
the expression `max(abs(x),abs(y))` is one on this runtime.
The resulting test against $3/2$ passes although the second
interval reaches two. This affects the initial local draft of
[sixth_paths.py](sixth_paths.py) in the coefficient bounds of sample_count,
the nested max of mt, and both row-sum maxima of verify.

The corrected version compares point upper endpoints for
nonnegative lists and checks that they are finite and exact. The upper
endpoints returned by python-flint are exact point balls
on this runtime. The helper `mt` flattens both loops, taking
the upper endpoints of the absolute values. The maxima
of the printed float approximations are diagnostic only.
The [full replay](sixth-paths-replay.txt) records a new run
after the correction. The [independent checks](sixth-audit-replay.txt)
include the overlapping-ball test.

## 2. The map and the polynomial bounds

An independent agent checked the 55 columns of the reverse tape against
eight actual products evaluated by forward coefficient
extraction in [sixth_audit.py](sixth_audit.py). The test uses exact rational
arithmetic for the physical products at three integer
inputs, with squared spacing equal to 1,4,9. For the
derivative of the spacing square the extra factor is
twice the physical square root. All 9075 derivative
comparisons and all 165 output comparisons pass. The tape
also agrees directly with LOW-PLANE-56, including
$H_8=2u-t^2-a(a+t)$ and the last readout positions 50,51.

The coordinate map $\Phi$ has total degree at most 14.
Indeed $H,T$ have bounds 2,3, $M,R,N,K$ have bounds
3,2,3,3, the two high classes have bounds 7,6 and the
last two operands both have degree at most 7.
For $Z,B$ of degree at most $p-1$ and a fixed offset
$\eta$ of maximum norm at most $r=2^{-50}$, the three
polynomials
$$
 B,\qquad B(\Phi(Z)-y),\qquad I-B D\Phi(Z+\eta)
$$
have degrees at most $15(p-1)$. The fallback interpolation
with $15(p-1)+1$ nodes is exact. The offset is frozen when
interpolating. At every node the Arb Jacobian enclosure
holds uniformly over all such offsets, so the resulting
bound is uniform as well.

For an ellipse test, put $\rho=2^{\mathrm{power}/p}$.
The coded integer ceilings bound $|T_j|\le\rho^j$ on
that ellipse. Thus $\|Z\|_\infty<127,\ \|B\|_\infty<2^{32}$
in vector and row-sum norms. A direct coefficient 1-norm
bound for $\Phi$ on a complex polydisk of coordinate moduli
at most 128 is below $2^{110}$. With $v=128$ use
$$
 \begin{aligned}
 E&=2(1+v)+2,\quad H=1+v+2v+3v^2+3v,\\
 T&=(H+vE)(1+3v),\quad M=T+v(H+E),\\
 R&=H+vE,\quad N=K=v(H+E),\\
 P&=M^2+N^2+v(R^2+K^2),\quad J=MR+NK,\\
 W&=J+T+H+E+1,\qquad Y=(P+vW)^2+vW .
 \end{aligned}
$$
These are upper bounds. The final integer check is in
sixth_audit.py. Cauchy's formula along complex unit
directions gives a $2^{111}$ bound on the
Jacobian at $Z+\eta$, using radius $1/2$ so that $127+r+1/2<128$.

The affine $y$ has norm below $2^{22}$
even at $p=4$. Thus $2^{145}$ bounds each of the three
polynomial norms on the ellipse independently of the
Chebyshev coefficient bound of [SIXTH-PATHS](SIXTH-PATHS.md).

At the roots of $T_m$ each higher Chebyshev mode aliases
to zero or plus or minus a mode of degree below $m$.
The tail error including aliasing is at most
$$
       \frac{4\cdot 2^{145}\rho^{-m}}{1-\rho^{-1}}
                   <2^{-106}
$$
since $\rho\ge2^{40/106}$ and $\rho^m\ge2^{256}$.
This also justifies the looser weighted-norm error
$2\cdot2^{170-256}$. If using only a bound $2^{170}$
on the ellipse without the slack proved above, keep the
geometric-series factor. The argument works in the vector
or matrix norm by Cauchy integration, including the factor
two for nonconstant coefficients. The node amplification
is at most $2m-1<4096$ by the discrete cosine formula.

Consequently $\|B\|_\infty<2^{29}$,
$\|B(\Phi(Z)-y)\|_\infty<r/64+2^{-106}$ and
$\|I-BD\Phi(Z+\eta)\|_\infty<1/8$. A higher-coefficient
perturbation through $2^{-89}$ adds less than $2^{-60}$
to the center correction. The contraction solution lies
within $r/32$ of the predictor, and $B,D\Phi$ are invertible
there by the last norm bound. The squared spacing stays
strictly positive. The checked center endpoint discrepancy
less than $r/8$ allows adjacent solutions to be compared
inside the same uniqueness box. This includes all the
corners since the endpoint perturbation on the two
adjacent panels is the same. The proof uses continuity
on the ends, without requiring an analytic derivative at
$d=0$ of the scaled perturbation.

## 3. Uniformity of the endpoint signs

At fixed sixth sign take the two arcs in their listed order.
Write $r_i=d_i^{-1/50}$ at the last point, and
$\lambda=\delta r_i$, $\delta=\pm1$. For the unscaled low
target $(D,A,B)$ the signed last residual is
$$
       r_i^{53}c_i+T_i^\delta A
             +\delta(U_i^\delta D-B),\qquad
 T_i^\delta=r_i t_i^\delta,\quad U_i^\delta=r_i^2 u_i^\delta.
$$
The parameters can differ on the two signs after the high
perturbation. Let bars and tildes denote half sums and
half differences over the two signs. Use the four weights
$(1+x)/2,(1-x)/2,(q-x)/2,(q+x)/2$. Their $B$ coefficient
is zero. Take
$$
 x=-\frac{\widetilde U_0+q\widetilde U_1}
                {\bar U_0-\bar U_1}.
$$
This cancels the fifth entry. For the positive sign of
the sixth coordinate use $3\le q\le3.3$, for the negative
sign use $.27\le q\le.29$. The recorded slope intervals,
with $1\le r_i<1.01$, give $|x|<.01$ throughout either
interval. The weighted fourth coefficient
$$
       \bar T_0+q\bar T_1+x(\widetilde T_0-\widetilde T_1)
$$
is strictly positive at the left endpoint and strictly
negative at the right. Thus a positive choice of the four
weights cancels every linear term. The remaining constant
is strictly negative. In the positive case use
$r_0^{53}<1.01^3/.67<1.54$ and $q c_1\le-3\cdot.58$.
In the negative case use $-.36+q<0$.

At least one of the four final signed residuals is then
negative. On that signed path near its initial $d=0$ the
term $d^{-53/50}$ dominates for every fixed finite $D,A,B$.
Thus a finite point with $d>0$ solves the last equation.
No assumption of a simple crossing is needed. This proves
actual coverage, without a claim of regularity of every
final program after changing the last readout.

## 4. An uncentered version if the bound includes degree 55

For a monic output with $N_6=\pm1$ and $|N_j|\le\epsilon=2^{-90}$ for
$7\le j\le55$, center by the shift $-N_{55}/56$.
Using $\binom{i}{j}\le56^{i-j}$ gives an upper bound
$\epsilon/(1-\epsilon)+\epsilon^2$ on all centered high
entries $7,\ldots,54$, and a change at row six below
$3\epsilon^2$. The originally unrestricted lower entries
do not affect these estimates. Normalize the centered
row six by a positive dilation. At each higher row the
multiplier is at most $(1-3\epsilon^2)^{-1}$, so the
result remains below $2^{-89}$. The proof in §2 allows
that slightly larger threshold. Undoing the translation
and dilation is free.
