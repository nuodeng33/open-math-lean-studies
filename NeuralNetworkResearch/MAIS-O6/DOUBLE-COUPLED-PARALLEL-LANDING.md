# A principal landing opposite parallel auxiliary side vectors

At order five and width nine, consider a both-sided \((4,4,1)\)
fit. The \(A\) block has scalar quotient support two, one
principal duplicate, and a nonzero offset on its nonprincipal
auxiliary. The \(B\) block has support two, with one active
auxiliary offset and proportional auxiliary side directions.
Then \(\lambda\ge103/2\). The final paragraph gives the same
bound when the \(A\) duplicate is a quotient-supported split.

## Normalization and rank 102

Take orbit \(A\) at frequency one and \(B\) at frequency two.
The alias \(A\) to \(B\) preserves complex codes and the reverse
alias conjugates them. Use the principal forms
\(P=x_1+\sigma y_1,\ Q=x_2-\sigma y_2\) in \(A\),
and principal ratio \(\tau>0\) in \(B\).
The additional \(A\) units are \(P+d,h+f\), with
readouts \(W,e_A\) and \(d,f\ne0\). Here \(h\) is
nonprincipal with angle \(x\), signed ratio \(t\), and
unit left length. The \(B\) auxiliary forms are \(p+b,q\)
with readouts \(c e_A,U\), where \(c,b\ne0\).
Write \(U=m W+n e_A\) and use unit left lengths
for \(p,q\). Their signed ratios are \(s,k\), and their
left angles are \(y,z\) in the \(B\) principal frame.
At the parallel base fit we can take \(y=z\), since
a full affine form can be negated without changing its square.
Neither axis is principal, since these shapes provide the
third symmetric mixed coordinate. The two signed ratios
differ by independence of the doubled output.

Put \(\alpha=t/\sigma\). The trace-corrected
doubled pair of the \(A\) auxiliary is
\[
 (L,R)=(e^{2\mathrm ix}-\alpha,\ t^2e^{2\mathrm ix}-t\sigma),
 \qquad R=-t\sigma e^{2\mathrm ix}\overline L .
\]
In inherited coordinates it is proportional to \(p\).
The corresponding \(B\) pairs are
\[
 \Psi_s=(e^{2\mathrm iy}-s/\tau,\ s^2e^{2\mathrm iy}-s\tau),
 \qquad
 \Psi_k=(e^{2\mathrm iz}-k/\tau,\ k^2e^{2\mathrm iz}-k\tau).
\]
The actual square coefficients have the common factor \(1/2\).
The reverse alias of \(\Psi_k\) is proportional to \(P\),
by the \(W\) coefficient of the pure equation.
The reverse alias of \(\Psi_s\) is a linear combination of
\(P,h\) with nonzero \(h\) coefficient.

In this situation \(m,n\ne0\). The first inequality
follows from readout independence. For the second,
if \(n=0\) then the reverse \(\Psi_s\) would be
proportional to \(h\). At parallel axes, the right
relative code \(\Psi_s^R/\Psi_k^R\) is \(s/k\) times
the conjugate of the left relative code.
Proportionality to \(h\) would force the left relative
code to be real or purely imaginary. It cannot be real
because \(s\ne k\) and the common doubled axis is nonreal.
If it is purely imaginary, the \(h\) angle relative to
the principal \(P\) has doubled axis \(-1\), also impossible.

Each off-diagonal mixed block has rank 14. Over the
quotient by \(I\) the two principal side vectors in each
orbit are independent. Over \(I\), the \(A\) kernel
uses \(P_{\rm side}\) on \(W\) and \(h_{\rm side}\)
on \(e_A\); the \(B\) kernel is \(I\) tensored with its
common auxiliary side vector. Their intersection has
dimension two in each block. Thus the total is \(28\).

In the cross-null kernel, the two principal scalar
quotients give 13 and 14 ranks. Each has the nine clean
pair and constant directions and three opposite mixed
directions. In \(A\), the \(h+f\) square gives an
independent restriction while \(P+d\) restricts to a
constant on the principal zero plane. In \(B\), the
inactive \(q\) square gives a nonradial restriction and
the active \(p+b\) restriction contributes an independent
linear term. The constant channel gives 15, the \(I\)
square copies give 18, and the \(I\) mixed skews give
four. The baseline is \(28+13+14+15+18+4=92\).

The scalar pure square span is
\(\operatorname{span}_{\mathbb R}(1,P,p+\gamma h)\)
for some real \(\gamma\). The square difference in
\(A\) gives \(P\) modulo the constant. The \(B\)
mixed-null square combination gives \(p\) plus the
matched \(A\) fundamentals. These account for the
three pure square dimensions, since the diagonal
symmetric mixed projection has rank six.

On \(e_A\), the \(h\) offset gives one own pure direction.
After it, test \(B\) fundamentals modulo \(p\).
In relative doubled coordinates the \(h\) ratio and angle
directions have imaginary coefficients
\[
 \ell_L=\frac{\sin(2x)}{\sigma |L|^2}\,dt+
             \frac{2(1-\alpha\cos(2x))}{|L|^2}\,dx,
 \qquad \ell_R=2\,dx-\ell_L .
\]
They give both transverse phases. The active \(B\)
radial input \(p_L-p_R\) gives the remaining same-axis
contrast modulo \(p\). This provides four pure ranks
supported on \(e_A\).

In the \(W\) coordinate the inactive \(q\) ratio and
angle project to two pure \(A\) dimensions modulo \(P\).
Use the homogeneous \(B\) principal squares and \(q^2\)
for symmetric mixed cancellation. In the opposite relative
fundamentals, the two variations are independent by real
side-ratio difference \(dk/k\) and phase sum \(2\,dz\),
with the latter sign reversed by the alias. The \(q\)
offset gives the \(B\) direction \(q\) modulo \(p\).

A corrected sum of \(A\) principal input directions supplies
the third \(A\) direction on \(W\). More explicitly let
\(J_i\) be the two \(P\)-shape readouts, let \(a_1=0,a_2=d\)
be their offsets, and let \(\nu_1=1,\nu_2=0\) be their
quotient weights. Vary \(P+a_i\) by \(Q\) and the \(Q\)
input by \(-\nu_i(P+a_i)\). The two responses, after the
common factor two is removed, sum to
\[
 \sum_i(J_i-\nu_i J_Q)(P+a_i)Q
   =-\alpha e_A P Q+dW Q .
\]
The mixed part is supported on \(e_A\) and its skew and
symmetric corrections can stay there. Relative to \(P\),
the \(Q\) code has zero side-ratio difference and phase sum,
but a nonzero transverse phase. The \(W\) projection of
this sum is therefore independent of the two \(q\) tangents.

Finally the \(P+d\) radial and angular multipliers supply
on \(W\) the \(B\) doubled plane with codes
\[
 G=(1,-\sigma^2),\qquad J=(\mathrm i,\mathrm i\sigma^2)
\]
modulo \(p\), as in the
[principal-slot calculation](DOUBLE-COUPLED-PRINCIPAL-LANDING.md#shape-and-rank-preliminaries).
They are independent even modulo \(p,q\).
Indeed \(\Delta(Z_L,Z_R)=Z_R+\sigma^2\overline{Z_L}\)
kills \(G,J\). In these inherited coordinates the codes
of \(p,q\) are proportional respectively to
\((L,R)\) and \((L,(k/s)R)\). Their defects are independent
over the reals because \(k/s\ne1\) and
\(\operatorname{Im}(RL)=-t\sigma |L|^2\sin(2x)\ne0\).
Thus the \(W\) projections provide three \(A\) and three
\(B\) dimensions modulo the squares. Together with the four
\(e_A\) directions, the rank is at least \(92+6+4=102\).

## Exact separation of the two \(B\) axes

There is an analytic family through the base with the
difference \(y-z\) freely varying. To construct it, set
\(w=s/\tau,\ v=k/\tau\) and keep \(w,v,z\) fixed.
Write
\[
 F_L=\frac{e^{2\mathrm iy}-w}{e^{2\mathrm iz}-v},
 \qquad
 F_R=\frac{w}{v}e^{2\mathrm i(y-z)}\overline{F_L}.
\]
These are the \(B\) double code ratios before conjugation.
The imaginary part of \(F_L\) is nonzero at the base.
If \(\alpha\ne1\), take
\(\alpha=\operatorname{Im}F_R/\operatorname{Im}F_L\).
Then there are unique real \(a\) and local analytic
signed real \(\kappa\) and angle \(x\) such that
\[
 (\overline{F_L},\overline{F_R})=(a,a)
          +\kappa(e^{\mathrm ix},\alpha e^{\mathrm ix}).
\]
Here \(a=(\overline{F_R}-\alpha\overline{F_L})/(1-\alpha)\)
and the sign of the nonzero \(\kappa\) is continued
from the base. If \(\alpha=1\) at the base, parallelism
gives \(w=-v\), and \(F_R=F_L\) requires \(|v|=1\).
Keeping those two normalized ratios fixed gives
\(F_R=F_L\) for all nearby angles. In that case keep \(x\)
fixed and solve the displayed equation for the two real
coefficients using \(\sin x\ne0\).

The two side-norm matches are
\(\sigma=\tau |k|\) from \(q\) to \(P\), and
\(|s|=\sigma |t|\) from \(h\) to \(p\).
They give the positive choices
\(\tau^3=|w|/(v^2|\alpha|)\), \(\sigma=\tau^2|v|\),
and \(t=\alpha\sigma\). On each side the two phase
equations are the forward match from \(h\) to \(p\)
and the reverse match from \(q\) to \(P\).
Their principal-frame linear parts are
\(2\phi_A-\phi_B\) and \(\phi_A+2\phi_B\),
with determinant five. The normalized ratio signs and
the local phase branches are fixed at the base.
The scalar decomposition of \(F_L,F_R\) ensures the
additional reverse \(p\) double lies in the prescribed
\(P,h\) span throughout the family.

Solve the native \(A\) off-principal mixed equation for
\(e_A\), and keep the active \(B\) readout \(c e_A\)
with its scalar \(c\ne0\) fixed. The \(B\) mixed equation
on its nonprincipal symmetric coordinate determines
\(U\), since \(k\sin(2z)\ne0\). The two principal
diagonal equations in each orbit give its effective
principal readouts. The reverse pure equations determine
the moment \(dW\) and the offset \(f\), and the forward
match determines \(b\). Keep \(d\ne0\) fixed and assign
the \(P+d\) readout \(W\); subtract it from the effective
principal readout \(P\). Separate frame rotations preserve
the trace-free symmetric target planes. The constant
readout handles DC. All steps continue the given fit
analytically, with \(m,n,c\ne0\) locally.

## The rank-102 normal obstruction

At the base, normalize the cross variation on the \(W\)
line by changing the \(A\) duplicate's opposite right
input by \(q_R\), the \(B\) inactive opposite left input
by \(-P_L/m\), and the \(B\) active opposite left input
by \(nkP_L/(mc s)\). The reverse block has a candidate
obtained by changing the duplicate's opposite left
input by \(q_L\), the inactive opposite right input by
\(-P_R/m\), and the active opposite right input by
\(nP_R/(mc)\). Here subscript \(L,R\) denotes the
corresponding side harmonic. At the parallel base,
\(p_L=q_L\) and \(q_R=(k/s)p_R\), so both candidates
are cross-null.

Continue the displayed variations along the exact
angle family. The \(W\) mixed coefficient continues
to cancel. On \(e_A\) the first candidate has residual,
up to the common factor two,
\[
 \frac{n}{m}P_L\otimes((k/s)p_R-q_R)
\]
in its off-diagonal block, and the second has
\(\frac{n}{m}(p_L-q_L)\otimes P_R\) in the other block.
In the base \(I\)-supported mixed image on \(e_A\),
the \(A\) side factor is \(h_{\rm side}\) or the \(B\)
side factor is the common auxiliary axis. The foregoing
derivatives in \(y-z\) are transverse to both factors:
\(P_{\rm side}\) is independent of \(h_{\rm side}\),
and the rotating axis differentiates transversely
to itself. Extend these two off-diagonal normal tests
to annihilate the projected mixed representatives.
They detect the respective mixed derivatives and give
zero on the opposite candidate's block.

If the actual rank is 102, keep the 102 regular directions
counted above. A nonzero combination of the two cross
candidates has its base image in their span. Its base
cross and output-quotient projections vanish, so that
image can be removed using only the \(I\)-supported
cross-null representatives from the count. Continue
those corrections using square, readout and own-orbit
input changes along the exact family. They remain
cross-null, so at least one off-diagonal test still
detects a nonzero derivative. After the subtraction
the base vector is right-null. The exact angular tangent
has zero normal square, and the nonzero mixed entry
makes the scalar normal Hessian have rank at least two.
The [quadratic-strip bound](SINGLE-FREQUENCY-RANK-COUNTEREXAMPLE.md#a-quadratic-normal-obstruction-at-the-rank-102-fit)
gives \(\lambda\ge(102+1)/2\).
At higher rank the direct rank bound gives the result.

For a quotient-supported \(A\) split, take \(W\) on its
offset moment and replace the \(A\) two principal readouts
by the effective sum and moment equations. The normalized
split-partner sum has the same \(W Q\) term. The
\(A\) projected count is 15, two more than above.
The four pure \(e_A\) ranks, the three inactive-slot
directions on \(W\), and the corrected \(W Q\) give
eight pure ranks, hence \(94+8=102\). The two cross
candidates use opposite-input changes at the two split
slots whose readout-weighted sum isolates \(W\).
This is possible by the invertible sum and moment
equations with distinct offsets, and holds throughout
the exact angle family reconstructed by those equations.
Their off-diagonal normal tests are unchanged, giving
the same bound.
