# Two shared readout lines and exactly one zero auxiliary offset

Work at order five in occupancy \((4,4,1)\), with both
output spans of dimension three and both quotient supports
of size two. Write \(I=L_A\oplus L_B\), where
\(L_k=I\cap E_k\) is the native line of orbit \(k\).
The two auxiliary readouts in an orbit are nonzero and
independent in \(I\). Here the two sets of auxiliary
readout lines coincide with the two native lines \(L_A,L_B\),
and exactly one auxiliary offset vanishes among the two orbits.
Then \(\lambda\ge103/2\). The [shared principal-landing proof](DOUBLE-COUPLED-SHARED-LANDING.md)
covers the general line placement.

For the two-shared-line count, both orbits must have an
active auxiliary offset. Otherwise the two matched
opposite doubled coefficients would both vanish, requiring
two principal duplicates in that orbit and contradicting
mixed rank three. The offset patterns and corresponding
arguments are as follows.

| Shared auxiliary lines | Nonzero auxiliary offsets in \(A,B\), up to exchange | Proof |
| --- | --- | --- |
| Two | \((2,2)\) | [Two nonzero pairs](DOUBLE-COUPLED-RANK-THREE-BOUNDS.md#two-shared-readout-lines-with-nonzero-offsets) |
| Two | \((1,1)\) | [One zero offset in each orbit](DOUBLE-COUPLED-RANK-THREE-BOUNDS.md#two-shared-readout-lines-with-a-zero-offset-in-each-orbit) |
| Two | \((1,2)\) | This note |
| One or zero | Any admissible pattern | The matched scalar equations on two basis lines are unavailable. This table covers only two shared lines. |

In the all-nonzero row of the table, bilaterality follows
from two shared lines. A one-sided auxiliary would force
its matched auxiliary to use that same side, by pure
cancellation on its readout line. The remaining auxiliary
would then be the only source of the nonprincipal mixed
coefficient in both orbits. Its readout line would have
to be native in both, which is impossible.

## Forced shapes and deformation

Use the principal forms \(P=x_1+\sigma y_1\),
\(Q=x_2-\sigma y_2\) in \(A\), with \(\sigma>0\),
and their counterparts with ratio \(\tau>0\) in \(B\).
Use frequency one for \(A\) and frequency two for \(B\).
The alias from \(A\) doubles to \(B\) fundamentals
preserves the complex codes, and the reverse alias
conjugates them. The side rotations and doubled
coefficient formula are those of the
[shared-line reduction](DOUBLE-COUPLED-FULL-HARMONIC-RANK.md#two-shared-auxiliary-readout-lines).

Relabel the orbits so that the zero auxiliary offset
is in \(A\). Its matched \(B\) auxiliary must have
zero doubled coefficient. This forces it to be a
principal duplicate, which we take to be \(P_B\).
The other \(B\) auxiliary must be bilateral and
nonprincipal to give mixed rank three; denote it
\(q=h_B\), on the native line \(L_B\).
Since the other \(A\) auxiliary is on \(L_B\), its
nonprincipal mixed coefficient must vanish:
in \(A\) all mixed output lies in \(E_A\), and
the two auxiliary readout lines are independent.
Both \(A\) auxiliaries are bilateral. A one-sided
doubled coefficient cannot cancel either the
\(B\) duplicate or the bilateral \(q\), each
of which has nonzero offset. Thus the \(A\)
auxiliary on \(L_B\) is on a principal axis,
which we take to be the \(P_A\) axis. Write
\[
 h_A:\ \text{angle }x,\ \text{signed ratio }t,\qquad
 p=x_1+w y_1,\qquad
 q=h_B:\ \text{angle }y,\ \text{signed ratio }r .
\]
Here \(h_A\) is nonprincipal on \(L_A\), and
\(w\ne\sigma\), since the \(p\) doubled coefficient
is nonzero. Let \(A\)'s readout on \(h_A\) be \(e_A\),
and \(B\)'s on \(q\) be \(e_B\). Let the readout
and offset of \(p\) be \(v e_B\) and \(d\), with
\(v,d\ne0\), and the offset of \(q\) be \(e\ne0\).
Let \(b\ne0\) be the offset-weighted \(B\) duplicate
readout on \(e_A\). All four auxiliary left vectors
are normalized to length one.

The \(A\) doubled coefficients on the two lines
have inherited code pairs
\[
 \begin{split}
 &L=e^{2\mathrm ix}-t/\sigma,\qquad
 R=t^2e^{2\mathrm ix}-t\sigma,\\
 &1-w/\sigma,\qquad w^2-w\sigma
 \end{split}
\]
with a common factor \(1/2\) and the readout factor
\(v\) on the second line. Both entries of the
second pair are real and nonzero. The two
\(B\) matched mean code pairs use the same
relative phase between their axes on each side.
Comparing the two forward scalar equations thus
gives \(\arg R=\arg L\bmod\pi\). Since
\(R=-t\sigma e^{2\mathrm ix}\overline L\),
the quantity \(e^{-\mathrm ix}L\) is real or
purely imaginary. Its two coordinates are
\((1-t/\sigma)\cos x\) and \((1+t/\sigma)\sin x\);
neither trigonometric factor is zero. Therefore
\(\alpha=t/\sigma\in\{1,-1\}\).

The norm-ratio identities on \(A\)'s two forward
lines and the nonzero reverse line are
\(\tau=\sigma |t|,\ |r|=\sigma|w|,\ |w|=\tau|r|\).
Hence \(\tau\sigma=1\) and \(\tau=\sigma^2\).
In particular \(\sigma=\tau=1\), \(t=\alpha\),
and \(w\ne1\). The inherited left and right
first-line double codes now agree. The signed
side-ratio comparison on the two forward lines
gives \(r=-w\), because the second pair has
right-to-left ratio \(-w\). The left phase
comparison gives \(y=-\arg L\bmod\pi\), so
\[
 e^{2\mathrm iy}=-\alpha e^{-2\mathrm ix}.
 \tag{1}
\]

The ratio \(w\) is a local exact deformation
parameter with \(\alpha,x,y\) fixed. To verify
this at every fit of the shape above, keep \(w\)
near its given value, away from zero and one,
and set \(r=-w\). On each input side solve the
forward first-line and reverse second-line phase
equations for the two principal-frame phases.
Their linear parts are \(2\phi_A-\phi_B\) and
\(\phi_A+2\phi_B\), of determinant five. All
codes in those equations are nonzero, and each
argument and real multiplier sign can be
continued from the given fit. The forward
second-line phase equation then holds by (1)
and the signed forward side-ratio comparison.
The left magnitudes fix the three nonzero
offset-weighted readouts, and the side-norm
identities give the right magnitudes with the
chosen signs. The reverse first-line equation
is identically zero. Separate left and right
frame rotations preserve the trace-free
symmetric mixed target plane. In each orbit
the nonprincipal mixed target sets the native
readout; the principal diagonal equations
determine the principal readouts. The \(p\)
readout is assigned to the moving \(e_B\)
line with its scalar \(v\) fixed. The \(B\)
duplicate is assigned to the moving \(e_A\)
line with its scalar fixed as well. Their
contributions are subtracted before solving
the principal equations. This procedure
keeps the projected mixed basis invertible.
The three nonzero offsets are obtained from
the three required products, and the constant
readout compensates the DC change. Thus the
phase, magnitude, mixed and constant
equations all hold on the exact family.

## The projected and supported counts

The two off-diagonal projections have combined
rank 28. Their intersections have dimension
two apiece, by the auxiliary simple-tensor
argument for two shared readout lines. In the
cross-null kernel, project modulo \(I\).
The \(A\) principal quotient has nine pair
input directions including the constant, two
additional auxiliary square restrictions
and three opposite mixed ranks. The two
restrictions are independent modulo constants
and the radial quadratic. Indeed the \(p\)
restriction has a nonzero linear term after
squaring \(p+d\), since \(d(w-1)\ne0\).
The \(h_A\) restriction is a nonzero homogeneous
linear form squared, hence nonradial. This
works even when their homogeneous linear
forms on the principal zero plane are parallel.
The \(B\) duplicate adds no square restriction
there, and \(h_B\)'s shifted square adds one.
The \(B\) principal quotient thus gives thirteen,
and the constant channel gives fifteen.
The projected count is \(14+13+15=42\).

The \(I\)-supported squares and skew changes
give \(18+4\) further ranks. The scalar pure
square span is the constant, \(P_B\), and
\(v d\,p-e q\). The first two follow by
subtracting the \(B\) duplicate square from
the \(P_B\) square, modulo constants. The
third follows by taking the \(A\) output
coefficient along its foreign line \(e_B\),
where its doubled terms cancel \(2e q\).
The two orbit symmetric mixed projections
have combined rank six, so these are all
the pure square directions. The count
before further pure directions is
\(28+42+18+4=92\).

### The native \(A\) line

Work modulo the pure square span on \(e_A\).
The two \(h_A\) ratio and angle variations,
after symmetric mixed cancellation, give
two independent \(B\) fundamentals modulo
\(P_B\). Their log side-norm ratio and phase-sum
derivatives are \(dt/t\) and \(2\,dx\), as in
the [two-zero rank count](DOUBLE-COUPLED-RANK-THREE-BOUNDS.md#the-first-101-directions-1).
The limiting case \(t=\pm1\) of the base shapes
does not restrict these parameter directions
in the ambient differential.

The two \(B\) duplicate ratio and angle variations
give an independent \(A\) plane modulo \(p\).
In inherited \(B\) doubled coordinates the plane
is \(Z_R=-\overline Z_L\). Its image follows by
differentiating \(\Psi_B\) at the principal
duplicate and cancelling the symmetric mixed
change using the \(P_B,Q_B,q+e\) square copies.
Any multiple of the trace-corrected \(q\) double
from that cancellation contributes only the line
of \(p\) in \(A\). The plane misses that
line: if \(M=e^{2\mathrm iy}-r\) and
\(N=r^2 e^{2\mathrm iy}-r\), then \(p\)
is proportional to \((M,N)\) in these
coordinates and
\(N+\overline M=(1-r e^{2\mathrm iy})\overline M\ne0\).
The own \(B\) leakage of these duplicate
variations is allowed in the count. Projecting
to \(A\) modulo \(p\) is well-defined since the
extra pure square relation couples \(p\) to
\(q\). The kernel of that projection is the
pure \(B\) fundamental quotient by \(P_B\);
its two \(h_A\) directions were counted first.

The \(h_A\) offset is pure \(A\) on this line.
It adds another direction if the imaginary
part of its defect \(Z_R+\overline Z_L\),
divided by the defect of \(p\), is nonzero.
The inherited \(B\) coordinates conjugate
the \(A\) relative phases on the two sides.
Relative to \(p\), the left and right factors
for \(h_A\) are \(e^{-\mathrm ix}\) and
\((\alpha/w)e^{-\mathrm ix}\) there. Thus
the defect ratio is
\[
 \frac{e^{\mathrm ix}+\alpha e^{2\mathrm iy}e^{-\mathrm ix}}
      {1+w e^{2\mathrm iy}}
   =\frac{2\mathrm i e^{-\mathrm ix}\sin 2x}
           {1-\alpha w e^{-2\mathrm ix}},
\]
using (1). Its imaginary part is
\[
 G(w)=\frac{2\sin 2x\,(1-\alpha w)\cos x}
                  {|1-\alpha w e^{-2\mathrm ix}|^2}.
 \tag{2}
\]
It vanishes only if \(w=\alpha\), so only at
\(w=\alpha=-1\). At that point the \(w\)
derivative is nonzero. The supported count
on \(e_A\) is at least four at the exceptional
point and at least five elsewhere.

### The native \(B\) line

The offset directions of \(p,q\) add one rank
beyond the pure square relation on \(e_B\).
To count the ratio and angle changes, first
quotient by the two individual mean lines
\(p,q\), and account for the additional
square line \(P_B\) below. For a change in relative
fundamental codes, let \(a_A,a_B\) be the
log side-norm ratio derivatives and let
\(m_A,m_B\) be the averages of the two phase
derivatives, measured relative to \(p,q\).
The own offset factors are \(2vd,2e\).
The doubled code identities
\[
 \Psi_A=-4e q/v,\qquad \Psi_B=-4vd p
\]
refer to pairs without the factor \(1/2\) and
in the appropriate inherited coordinates.
The own square used for symmetric mixed
cancellation can add a corresponding
fundamental on \(p\) or \(q\). In the
\(A\) cancellation, use \(P_A^2,Q_A^2,h_A^2\).
The correction involving the trace-corrected
\(h_A\) double can also add \(P_B\). Consider
the representatives in the quotient by \(p,q\)
after subtracting this \(P_B\) component,
which does not change their final images.

A change of \(\log|w|\) in the first slot
has normalized norm-ratio components
\((a_A/(2vd),a_B/(2e))=(1,-1)\);
a change of \(\log|r|\) in the other
slot has \((-1,1)\).
Both ratio directions have zero phase
mean on both orbits. They are nevertheless
independent: the first has no \(A\) phase
difference and the second has normalized
\(A\) right-minus-left phase difference
\(-2r\sin(2y)/|M|^2\ne0\).
The latter follows by differentiating
\(M=e^{2\mathrm iy}-r\) and
\(N=-r e^{2\mathrm iy}\overline M\)
with \(y\) fixed. The reverse alias
conjugation and the negative cancellation
factor give the same relative phase
derivatives as the direct doubled pair.
The two angle directions have zero
relative norm-ratio derivative and
independent normalized phase-mean
components. The own phase mean changes
at unit speed, and
\(\arg(\Psi_L\Psi_R)\) changes at twice
the angle speed in local coordinates.
The forward alias preserves that phase
mean and the reverse conjugates it.
With the offset cancellation signs,
the two normalized phase-mean vectors
are \((1,-1)\) and \((1,1)\).
The two ratio and two angle directions thus
give a four-dimensional span modulo \(p,q\).
The test
\[
 T_{\mathrm{rad}}=a_A/(2vd)+a_B/(2e)
\]
annihilates that span. On the additional
square line \(P_B\), its value is
\((r^{-1}-1)\cos y/(2e)\)
because the \(P_B\) code factors relative
to \(q\) are \(e^{-\mathrm iy}\) and
\(r^{-1}e^{-\mathrm iy}\).
Thus for \(w\ne-1\) the span is independent
of \(P_B\), giving a pure increment of five
on \(e_B\) with the offset rank included.
If \(w=-1\), quotienting by \(P_B\) can
remove at most one of the four shape
ranks, leaving a pure increment of at
least four. In this case \(T_{\mathrm{rad}}\)
descends to the full quotient.

### The radial changes

In \(A\) the mixed trace relation gives
the principal readout difference
\(-\alpha e_A-wv e_B\). Vary \(P_A,Q_A\)
in their right-sign-reversed directions.
This yields the pure response
\((-\alpha e_A-wv e_B)\otimes D_A\), where
\(D_A\) has doubled codes \((1,-1)\).
In \(B\), include the duplicate in the radial
change, giving
\(-r e_B\otimes D_B+2b e_A\otimes\overline P_B\)
with \(\overline P_B\) the right-sign reversal
of \(P_B\).

On \(e_A\), use the opposite \(B\) fundamental
test of the two-zero rank count. It kills the
two \(h_A\) tangents and \(P_B\). Extend it
to kill the two duplicate directions using
their injective projection to \(A\) modulo \(p\).
When (2) is nonzero, also kill the independent
\(h_A\) offset using its remaining \(A\) quotient.
These extensions do not affect the test on
pure \(B\) directions. Writing
\(S=\sin2x,\ D=|L|^2\), the radial tests
there are \(-8b\alpha S/D\) and \(4b\alpha S/D\),
respectively. Indeed the relative radial code
gives \(-2S/D\) and the right-sign-reversed
code gives \(2\alpha S/D\) in the relative
phase and side-norm test, with conversion
factor \(-4b\) from \(P_B\) for the radial.
These nonzero values supply one new rank
when \(w\ne-1\).

At \(w=-1\), also use the descended
\(T_{\mathrm{rad}}\) test on \(e_B\). The
relative log side-norm ratio of the radial
code \((1,-1)\) against an inherited doubled
coefficient with auxiliary ratio \(s\) and
principal ratio one is \(1/s\), by taking the
real difference of the relative coordinates
\((1/L_s,s^{-1}+1/\overline{L_s})\).
By the exact amplitudes both radial
changes test to \(2\) there: the \(A\)
contribution is \((-wv)(-4e/v)/(2e w)\)
and the \(B\) one is \((-r)(-4vd)/(2vd r)\).
The two values on \(e_A\) have opposite
signs whereas the \(e_B\) values agree.
The two-row matrix is invertible, giving
two additional ranks at \(w=-1\).

## Normal term at the exceptional ratio

For \(w\ne-1\) the count is \(92+5+5+1=103\).
For \(w=-1,\ \alpha=1\) it is \(92+5+4+2=103\).
In both cases the rank gives \(\lambda\ge103/2\).
At \(w=\alpha=-1\), omit the \(h_A\) offset
and keep the other 102 independent
representatives just counted. If the
actual rank is higher, the conclusion
is immediate. At rank 102 the offset
image belongs to their span. Subtract
its base representative to obtain
a right-null direction.

Continue the 102 representatives along
the exact \(w\) family, with the \(h_A\)
offset kept zero as a parameter.
The moving test on \(e_A\) given by the
imaginary defect ratio kills the
counted directions there as well as
the two radial changes, whose \(e_A\)
terms are purely in \(B\). Extend it
to kill the counted mixed and projected
directions by the same independent
filtration. On the \(h_A\) offset
variation its value is (2), up to a
nonzero constant from differentiating
the square. Along the exact \(w\) family
it has a nonzero derivative at the
exceptional point. After the regular
subtraction the derivative of the moving
test makes no contribution there, since
the base variation is right-null.
Thus the scalar normal Hessian has a
nonzero mixed entry between the exact
tangent and the offset direction. Its
exact-tangent diagonal entry is zero,
so its rank is at least two. The regular
coordinates and a two-dimensional
normal quadratic restriction give
\(\lambda\ge103/2\), as in the
[normal threshold argument](THREE-UNIT-FOURIER-COUPLING.md#from-the-two-quadratics-to-the-learning-coefficient).
