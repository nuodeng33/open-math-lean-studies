# O8 — zero gate slopes on the persistent double-tie ray

This settles the two zero-slope cases left in
[Section 5.3 of the single-tie and persistent-ray analysis](SINGLE-TIE-AND-PERSISTENT-RAY.md).
Throughout, \(L=4\), \(m=1\) and the update is the original
simultaneous logistic step. Use
\[
 u^\circ=(16,-1,-4),\qquad X=(1,0,4),\qquad Y=(1,4,3),
 \qquad s_0=\varepsilon/32,\qquad \alpha=(4-3\varepsilon)/\varepsilon .
\]
The two values \(\alpha=2,4\) correspond to
\(\varepsilon=4/5,4/7\), respectively.

**Proposition.** Suppose the trajectory converges to
\((0,u_*)\) with \(u_*=\rho u^\circ,\ \rho>0\), the \(X\) gate
is permanently active on a tail, and the readout strictly alternates
on a tail. Suppose also
\[
 Q=\frac{\eta}{4}\sum_i\omega_i[u_*\cdot x_i]_+^2<2.
\]
For \(\alpha=2\) or \(4\) the training mask is eventually fixed
and nonempty. At \(\alpha=4\) the \(Y\) gate is eventually active.

In particular, under the sufficiently small fixed-step assumptions
of [the alternation theorem](ALTERNATION-AND-NULL-FAST-LIMITS.md)
and any absolutely continuous initialization, the basin of infinitely
reversing trajectories with this limit direction and permanently
active \(X\) is null. The original Gaussian law is included.

## Local equations

Keep the original readout sign. Put \(U=X\cdot u\), \(V=Y\cdot u\),
and \(j=\mathbf1_{\{V>0\}}\). The strict gates of \(u_*\) have
stabilized, and \(U>0\) on the tail. The strict active signed sum
in units of \(s_0\) is \((1,-12,7)=4X-3Y\). Including \(X\) and
the current status of \(Y\), the two masked gradients at zero
logits are therefore
\[
 h_j=s_0[(4+\alpha)X-(3+j)Y],\qquad
 H(u)=\tfrac12\sum_i\omega_i y_i[u\cdot x_i]_+=h_j\cdot u .
\]
In particular
\[
 Y\cdot h_j=s_0(-26+13\alpha-26j).
\]
The actual update has the exact form
\[
 \begin{split}
 u'&=u+\eta a h_j-\eta a^2 v_k,\\
 a'&=(1-Q_k)a+\eta H(u),\\
 v_k&=\sum_i\omega_i [u\cdot x_i]_+\,d_i x_i,\qquad
 Q_k=\eta\sum_i\omega_i [u\cdot x_i]_+^2 d_i,\\
 d_i&=\int_0^1
 \frac{\exp(t y_i a [u\cdot x_i]_+)}
 {(1+\exp(t y_i a [u\cdot x_i]_+))^2}\,dt .
 \end{split}
\]
These formulas follow by integrating the scalar sigmoid derivative
from zero. In particular \(Q_k\to Q\), the vectors \(v_k\) are
bounded, and \(Y\cdot v_k>0\) on the tail by the strict active
inputs and their positive inner products with \(Y\).

## The case \(\alpha=2\)

Here \(Y\cdot h_0=0\). Once \(V\le0\), the hidden update gives
\(V'=V-\eta a^2 Y\cdot v_k\le V\), so the gate stays off.
If this never occurs the gate stays on. This part does not use
alternation or the bound on \(Q\).

## The case \(\alpha=4\)

Here
\[
 h_0=s_0(5,-12,23),\qquad h_1=s_0(4,-16,20),\qquad
 Y\cdot h_0=26s_0,\qquad Y\cdot h_1=0 .
\]
Since \(h_0-h_1=s_0Y\), the linear functional
\(F(u)=h_1\cdot u=s_0(8U-4V)\) has the same strictly positive
slope on both gradient vectors.
\[
 h_1\cdot h_0=h_1\cdot h_1=672s_0^2=:K>0.
\]
Also \(F(u_*)=0\). Whenever \(F(u)\ge0\), we have \(H(u)\ge0\).
Indeed \(H=F\) if \(V>0\), while \(H=s_0(8U-3V)>0\)
if \(V\le0\).

Group the steps in pairs with consecutive readouts \(A>0,-C<0\),
and denote the hidden state after both steps by \(u_+\).
Put \(\kappa=2-Q>0\). At any sufficiently late positive start with
\(F(u)\ge0\), the readout equation gives
\[
 A-C=(2-Q_k)A+\eta H(u)\ge\kappa A/2,
 \qquad 0<C\le(1-\kappa/2)A.
\]
The common slope identity applies regardless of the middle mask.
For a fixed bound \(M\) on \(|h_1\cdot v_k|\) on the tail,
\[
 \begin{split}
 F(u_+)-F(u)
 &=\eta K(A-C)-\eta h_1\cdot(A^2v_k+C^2v_{k+1})\\
 &\ge\eta K\kappa A/2-2\eta M A^2>0
 \end{split}
\]
for all sufficiently late such starts, since \(A\to0\).
Thus one late nonnegative value would force strictly increasing,
eventually positive values at all subsequent positive starts.
This contradicts \(F(u_k)\to0\). It follows that \(F(u)<0\)
at every sufficiently late positive start. The identity
\(F=s_0(8U-4V)\) then implies \(V>2U>0\) there.

Finally a negative middle state with \(V\le0\) would satisfy
\[
 V'=V-26\eta s_0 C-\eta C^2Y\cdot v_{k+1}<0,
\]
contradicting the positive gate at the next positive start.
Thus \(Y\) is active at both phases on a tail.

## Measure conclusion

Either argument fixes the only gate whose status was left open.
The limiting mask is nonempty because the strict active set is
nonempty. The [fixed-mask null-basin theorem, Theorem 5](ZERO-DIVERSITY-FINITE-DECISION.md)
excludes convergence with such a mask almost surely. Combining this
with the alternation theorem proves the asserted nullity. Together
with the other branches of the cited persistent-ray analysis, the
result removes the two zero-slope exceptions for that ray. It does
not classify other limiting rays at these diversities.
