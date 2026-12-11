# A shared principal landing without an axial assumption

In the both-sided order-five \((4,4,1)\) occupancy, suppose
both scalar quotient supports have size two. In \(A\) take
one principal duplicate and a nonzero offset on the
nonprincipal auxiliary. Suppose the two sets of auxiliary
readout lines coincide. Then \(\lambda\ge103/2\).
The shared lines need not both be native target lines.

## Shape and the first 101 directions

Use frequency one for \(A\) and frequency two for \(B\).
The forward alias preserves codes, and the reverse alias
conjugates them. In \(A\) write the principal pair as
\(P=x_1+\sigma y_1,\ Q=x_2-\sigma y_2\), and the auxiliaries
as \(P+d,h+f\) on \(W,e_A\), respectively, with \(d,f\ne0\).
Here \(h\) has angle \(x\), signed ratio \(t\), and unit
left length. Put \(\alpha=t/\sigma\). Use principal ratio
\(\tau>0\) in \(B\), whose auxiliaries are \(p+b,q\)
on \(c e_A,uW\), respectively. Their signed ratios are
\(s,k\) and angles are \(y,z\), with unit left lengths.
The \(B\) offset \(b\ne0\), and both readout scalars
\(c,u\) are nonzero. The \(q\) offset is zero.
The \(A\) fundamental and doubled matches are precisely
\[
 \tfrac12\Psi_A(h)=-2cb p,\qquad
 \tfrac c2\overline{\Psi_B(p)}=-2f h,\qquad
 \tfrac u2\overline{\Psi_B(q)}=-2d P
\]
in physical code coordinates. The last two doubles
are independent, and \(q\) is nonprincipal: otherwise
the only off-principal mixed output would be on
\(e_A\), outside \(E_B\). Both auxiliaries are bilateral
by their matched bilateral doubles.

Set \(\beta=s/\tau,\ \kappa=k/\tau\) and use the local
trace-corrected doubled code
\[
 \Psi(r,\theta)=(L,R),\qquad
 L=e^{2\mathrm i\theta}-r/r_0,\qquad
 R=-r r_0 e^{2\mathrm i\theta}\overline L
\]
in a principal frame of ratio \(r_0\).
The magnitude equations give \(\sigma\tau=1\),
\(|k|=\sigma^2\), and \(|s/k|=|\alpha|\). Put
\(\epsilon=s/(k\alpha)\in\{1,-1\}\) and \(\delta=z-y\).
The relative left and right codes of the reverse
matches to \(h,P\) have ratio \(\alpha\), so
\[
 e^{2\mathrm i x}=\epsilon e^{2\mathrm i\delta}.
 \tag{1}
\]
Equivalently, the two complex numbers
\(L_p e^{-\mathrm iy}\) and \(L_q e^{-\mathrm iz}\)
are parallel over the reals for \(\epsilon=1\)
and perpendicular for \(\epsilon=-1\).
Indeed \(R_p/R_q=(s/k)e^{2\mathrm i(y-z)}
\overline{L_p/L_q}\) and
\(\arg(L_p/L_q)=-x\bmod\pi\) by the left match.
Since \(x\) is nonprincipal, neither a parallel pair
nor an orthogonal pair of side axes is allowed here.

The cross, scalar projected, supported square, and
supported skew counts are \(28+42+18+4=92\), as in the
[parallel-landing calculation](DOUBLE-COUPLED-PARALLEL-LANDING.md#normalization-and-rank-102).
Here the cross intersections are due to the two shared
readout lines, and each has dimension two by the independent
side bases. In the pure sector the square span is
\(\operatorname{span}(1,P,p+\gamma h)\) for a real
\(\gamma\). The \(h\) offset, two \(h\) shape changes,
and active \(B\) contrast \(p_L-p_R\) give four pure
\(e_A\) directions, by the two transverse phase tests
and the remaining same-axis contrast. On \(W\), the
inactive \(q\) ratio and angle plus the corrected
split-partner sum fill the three \(A\) fundamental
dimensions modulo \(P\). The corrected sum has \(W\) term
\(dQ\), by the same unnormalized principal-pair syzygy in the
[parallel calculation](DOUBLE-COUPLED-PARALLEL-LANDING.md#normalization-and-rank-102).
The \(q\) offset adds its \(B\) direction modulo \(p\).

The \(A\) landing-slot radial and angular directions on
\(W\) have \(B\) projection \(G,J\), where
\(G=(1,-\sigma^2)\), \(J=(\mathrm i,\mathrm i\sigma^2)\)
in the inherited double coordinates of \(A\).
Put \(\Delta(Z_L,Z_R)=Z_R+\sigma^2\overline{Z_L}\).
The \(B\) codes of \(p\) are proportional to the \(A\)
doubled pair \((L,R)\), and those of \(q\) have relative
phases \(e^{\mathrm i\delta}\) on both sides and signed
right ratio \(k/s\) relative to \(p\).
Using (1) and writing \(L=e^{2\mathrm ix}-\alpha\),
their two defects, up to nonzero real factors, are
\[
 \Delta(p)=\sigma^2\overline L(1-\epsilon\alpha e^{2\mathrm i\delta}),
 \qquad
 \Delta(q)=-2\mathrm i\sigma^2\overline L
                      e^{\mathrm i\delta}\sin(2\delta).
\]
Both are nonzero. The imaginary part of their quotient
vanishes precisely if \((1-\epsilon\alpha)\cos\delta=0\),
or \(s=k\), since \(\delta\) is nonprincipal.
Thus the \(W\) rank is six for \(s\ne k\), and five
from these representatives for \(s=k\). In the latter
case keep only one independent landing-slot direction.

## The remaining \(e_A\) angular direction

For a relative fundamental variation let \(D\) be
the right minus left real part, \(\Sigma\) the sum of the
imaginary parts and \(\ell\) the left imaginary part.
Normalize the \(A,B\) \(e_A\) responses by \(2f,2cb\)
and use \(h,p\) as the relative code lines, respectively.
Define
\[
 A_x=\frac{\alpha\sin(2x)}{|L_A|^2},\quad
 V_x=\frac{2(1-\alpha\cos(2x))}{|L_A|^2},\qquad
 A_y=\frac{\beta\sin(2y)}{|L_p|^2},\quad
 V_y=\frac{2(1-\beta\cos(2y))}{|L_p|^2}.
\]
The \(B\) angle \(dy=w\) and relative ratio change
\(ds/s=z_0\) have own \(B\) coordinates
\((z_0,2w,w)\) and opposite \(A\) coordinates
\((-z_0,2w,A_y z_0+V_y w)\). These formulas
are modulo \(P\) in \(A\). To cancel symmetric mixed
terms one can use the \(B\) principal squares and
\(q^2\), whose further trace-corrected double is on
the \(P\) line.

For the \(A\) shape change \(dt/t=\xi,dx=\eta\), its
own \(A\) coordinates are \((\xi,2\eta,\eta)\) and
its opposite \(B\) coordinates are
\((-\xi,-2\eta,-A_x\xi-V_x\eta)\).
All relative signs follow from the two scalar matches.
The active \(B\) contrast \(p_L-p_R\) has own
coordinates \((-2,0,0)\) and opposite coordinates
\((2,0,-2A_y)\). For the latter, the raw relative
doubled codes are
\((e^{2\mathrm iy}/L_p,-s^2 e^{2\mathrm iy}/R_p)
=(1+\beta/L_p,\beta/\overline{L_p})\).
These have side-ratio difference \(-1\), phase sum
zero, and left phase \(-A_y\). The reverse conjugation
and the factor \(-2\) in the derivative of the square
give the stated coordinates.

Cancel the own \(B\) response of its angle change by
subtracting the \(A\) shape with
\(\eta=-w,\ \xi=(V_x-1)w/A_x\), and the \(B\)
contrast with coefficient \(-(z_0+\xi)/2\).
The \(A\) remainder, modulo \(h\), has
\[
 (D,\Sigma,\ell)=\bigl(0,4w,(V_y+1)w-A_y\xi\bigr).
 \tag{2}
\]
Relative to \(h\), the other square line \(P\) has
\(D_P=(1/\alpha-1)\cos x\),
\(\Sigma_P=-(1+1/\alpha)\sin x\), and
\(\ell_P=-\sin x\).
If \(\alpha\ne1\), (2) is independent of \(P\) because
\(D_P\ne0\) and its phase sum is nonzero.
At \(\alpha=1\), \(V_x=1\), so it is again independent
unless \(V_y=1\), equivalently \(\beta^2=1\).
In particular \(s\ne k,\alpha\ne1\) has rank at least 103.

## Exact variations at the exceptional points

At \(\alpha=1\), the matched phase condition forces
\(\beta^2=\kappa^2=1\). Indeed \(\beta=\epsilon\alpha\kappa\).
For \(\epsilon=1\) the collinearity determinant at
\(\alpha=1\) is \((1-\kappa^2)\sin(z-y)\).
For \(\epsilon=-1\) the perpendicular dot product
is \((1-\kappa^2)\cos(y-z)\).
Both follow by writing the relevant complex vector as
\(((1-\beta)\cos y,(1+\beta)\sin y)\)
and similarly for \(\kappa,z\).
Their \(\kappa\) derivatives at these points are
nonzero. Therefore, keeping \(y,z\) fixed, solve the
appropriate equation analytically for \(\kappa\)
as \(\alpha\) varies. Keep \(x\) as in (1),
use \(\sigma=|\kappa|^{1/3}\), \(\tau=1/\sigma\),
and recover \(k=\kappa\tau,\ s=\epsilon k\alpha,\ t=\alpha\sigma\).

This is an exact shape arc. The phase equations
from \(h\) to \(p\) and from \(q\) to \(P\) again
have determinant five in each side's two frame phases.
The scalar phase condition and (1) give the remaining
reverse match to \(h\). Solve the native \(A\) mixed
component for \(e_A\). The \(B\) active readout can stay
\(c e_A\) and the \(B\) inactive readout determines
the remaining nonprincipal mixed component. Match
the principal diagonal coefficients and use the
pure amplitudes to set the three nonzero moments.
In particular the \(A\) moment readout on \(W\) is
proportional to the \(B\) inactive readout, so the
two shared lines persist. Adjust the constant readout
for DC.

Independently at each shape on that arc, split the
effective \(P\) readout into two \(P\)-shape slots
with offsets \(a,d\), varying \(a\) near zero and
keeping \(d\ne0\) fixed. Preserve their sum and moment
\(dW\). The quotient weights are
\(\nu_1=d/(d-a),\ \nu_2=-a/(d-a)\), and their
readouts satisfy \(J_2-\nu_2J_1/\nu_1=W\).
This gives a two-parameter exact family, adjusting
only DC beyond the stated moment equations.

For \(\alpha=1\), the \(e_A\) angular variation (2)
can be made right-null at the base by subtracting
the four \(e_A\) representatives and square copies.
Along the exact shape arc its \(A\) remainder is
detected by the moving test
\[
 N_E=D-(D_P/\Sigma_P)\Sigma .
\]
For \(w=1\) its value is \(-4D_P/\Sigma_P\), with
nonzero first derivative in \(\alpha\) at one.
In this test, first remove the \(W\) responses with
the independent \(W\) representatives, then remove
the \(B\) quotient on \(e_A\) using the two \(h\)
tangents and the active contrast. Thus the continued
functional kills the counted pure directions.
Extend it through the preceding mixed filtrations.
The base correction can be continued on \(e_A\).
The two principal squares and their linear and constant
differences allow the homogeneous \(P^2\) correction
also throughout the exact split. Thus the \(e_A\)
test has zero derivative in \(a\) on this corrected
variation. All these responses are supported on \(I\).

## The \(W\) overlap and the normal counts

If \(s=k\), the landing-slot plane has a nonzero
multiplier \(g\in\operatorname{span}(x_1-\sigma y_1,
x_2+\sigma y_2)\) whose \(B\) class modulo \(p\)
is on \(q\). Cancel this \(W\) response with the
inactive offset. Cancel its \(A\) \(W\) component
using the three earlier \(W\) \(A\) directions,
and the appropriate square copies. The remaining
response is supported on \(e_A\). At \(\alpha=-1\)
the \(e_A\) angular increment gives baseline 102.
If the actual rank is 102, the remaining response
can therefore be canceled with the counted \(e_A\)
directions. This makes the corrected multiplier
right-null.

At \(\alpha=1,\ s=k\), the \(W\) cancellation can be
made without any \(e_A\) correction, regardless of
whether the actual rank is 101 or 102. Here \(\sigma=\tau=1\),
\(t=1\), and \(s=k=\pm1\). In the inherited \(B\)
codes \(p,q\) span the equal-side plane, so its
intersection with \(G,J\) is exactly the \(J\) line.
The multiplier is \(g=x_2+y_2\).
Its own \(A\) linear response is on \(g\) and possibly
\(h\), which both have equal side codes in the
principal \(A\) frame. Modulo \(P\) that plane has
one dimension. The \(q\) angle tangent fills it:
its relative phase increments agree since
\(\kappa^2=1\), and its phase sum is nonzero.
Thus neither the corrected split-partner sum nor
its \(e_A\) leakage is needed. The inactive offset
and angle responses are on \(W\) since the lines
are shared throughout.

Continue the \(W\) multiplier along the exact split
by giving the second \(P\) slot input \(g\) and the
first input \(-\nu_2g/\nu_1\). The projected native
scalar response, after the common factor two, is
\(-a g\). All other corrections use \(I\) readout
directions, so contribute zero there. The multiplier
restricts to a nonzero pure linear form on \(P=Q=0\).
At the respective baseline rank (102 for \(\alpha=-1\),
101 for \(\alpha=1\)), the scalar square restriction
with no opposite mixed component has dimension exactly
one modulo radials and constants. Otherwise the
principal quotient would contribute at least fourteen
ranks, independently of the supported counts.
Its line is the restriction of \((h+f)^2\), with
nonradial quadratic part. Consequently a test on
this scalar channel annihilates the baseline and
detects the nonzero split derivative \(-g\).
Call it \(N_W\). It can be extended to annihilate
the cross and remaining mixed representatives
as in the [principal scalar restriction argument](DOUBLE-COUPLED-PRINCIPAL-LANDING.md#the-opposite-support-two-branch-with-d_hne0).
Along the angle-shape arc with \(a=0\), the continued
multiplier remains on \(I\), so \(N_W\) has zero
shape derivative. It vanishes on the \(e_A\)
angular candidate throughout both families.

For \(s\ne k,\ \alpha=1\) the baseline is 102 and
the \(e_A\) mixed derivative supplies the lower bound.
For \(s=k,\ \alpha=-1\) use the \(W\) mixed derivative.
Each is a nonzero entry against an exact tangent,
giving a scalar normal Hessian of rank two when the
actual rank is 102. For \(s=k,\ \alpha=1\), the
baseline is 101 and both right-null directions
are available. If the actual rank is 102, a nonzero
linear combination of \(N_E,N_W\) annihilates the full
image. It sees one of the nonzero mixed entries,
because \(N_W\) kills the \(e_A\) candidate and
\(N_E\) detects its shape derivative. The same
rank-two scalar estimate applies.

At actual rank 101 use the analytic implicit slice of
the 101 regular residual coordinates. The two exact
tangents vary \(\alpha,a\). The independent candidate
directions use, respectively, the \(B\) active angle
and the \(A\) duplicate input with nonzero \(g\).
The two mixed normal tests witness independence
modulo the exact tangent plane, because both normal
Hessians vanish on two exact tangent arguments.
On this slice, writing \(u_E,u_W\) for the
candidate coordinates, the mixed quadratic terms
have triangular form. The \(W\) term is a nonzero
multiple of \(a u_W\). The \(E\) term has a nonzero
\((\alpha-1)u_E\) coefficient, and any other mixed
terms are on \(u_W\). Subtract a multiple of the
first generator and shear \(u_E\) by \(u_W\) to get
the independent products \(a u_W,(\alpha-1)u_E\).
Both normal residuals vanish on the exact plane.
After ordinary quadratic degeneration, scaling
\(u\mapsto\varepsilon u\) and the exact coordinates
by \(\varepsilon^{-1}\) removes the pure \(u\)
quadratics. The two products have disjoint variables
and complex threshold two. Smooth restriction,
semicontinuity and real-resolution comparison give
\(\lambda\ge(101+2)/2\), as in the
[two-normal argument](THREE-UNIT-FOURIER-COUPLING.md#from-the-two-quadratics-to-the-learning-coefficient).
