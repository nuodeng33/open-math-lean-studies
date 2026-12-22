# Audit of horizontal switches and of the two-pole local argument

The independent agent review checked [HORIZONTAL-SWITCHES](HORIZONTAL-SWITCHES.md) and [POLE-FOLD-54](POLE-FOLD-54.md), including the
two supplied programs horizontal_switches.py and pole_fold_54.py.
The reviewer ran both from the scratch directory with the repository
on the import path. They passed and gave the recorded values.

## 1. Both horizontal bands

The two band conclusions in HORIZONTAL-SWITCHES hold with the
stated generic high block and **finite initial programs**.
Only the additional approach can be nonfinite at slope zero.
For a general block the initial real point need not be selected
on a single preferred sheet. Any finite program in either
initial history has the displayed normalized form, and all
proper parameter exceptions project to dimension at most 49
in the 50 high entries. In particular a vanishing transverse
normalizer in a chosen initial representation cannot be
dismissed just by continuity at that representation. It is
the dimension argument on the full initial 50-coordinate chart
that justifies removing it.

For the first switch, set $s=a+6t^2$ and write the unscaled
octic coefficients at 6 and 5 as $1/q,5t/q+d-2ts$.
With $\lambda=s-1/q$, the cubic entry before multiplication
by $q$ is
$$
  7t/q^2+(d-9ta-24t^3)/q+v-a(d-2ts).
$$
Thus the derivative difference of the two effective third
generators is exactly $7(X^8+bX^5)/(b-d)$, with common
other formulas. A free $uX^3$ shift of the ten is implemented
through the $X$ coefficient in the multiplying shifted
octic. The second case uses $Qw=X^6-2tX^5-3t^2X^4$ and
$Xw=X^3-3tX^2$. In particular after (6) the discarded
degree-four difference can be set arbitrarily with the
same fifth gate, since the unused $X$ shift changes it by
$Xw$, and $Xw,Q,\Pi_2$ span $\Pi_4$. The monic twelve
$H'/q$ has next coefficient $3t$, so the displayed fourteen
is centered. Its coefficient $q$ in the effective $H'$ changes
the cancellation pivot and leaves the two ordered products
real at every sufficiently small nonzero $q$ of either sign.
The switch derivative in (5) is taken in $q$, and comparison
at fixed slope divides it by $\tau$. Variations of $\tau$
create no additional term at zero because $t=q\tau$.
The integer coefficient identities and two high and augmented
determinants confirm both nonzero slope differences after
all 50 high entries are fixed.

For completeness let $\Delta=|c_1'(0)-c_2'(0)|>0$ at the
center, and bound $|c_i'(0)|\le M$ on a smaller high
neighborhood with derivative separation at least $\Delta/2$.
Then $\max_i |A+c_i'(0)|$ is at least $\Delta/4$ and at
least $|A|-M$, hence at least $b(1+|A|)$ with uniform $b>0$.
Bound variation of both derivatives by $b/2$ on one slope
interval. Integrating from zero on both sides gives a band
of radius at least a fixed multiple of $1+|A|$, independently
of how large $A$ is. The moving center $B_0(h)$ stays within
half the minimum band radius of its original value after
shrinking the high neighborhood. This proves the fixed-center
persistence. Off the actual moving center the selected slope
is nonzero, and the high solve followed by the one-dimensional
inverse gives a regular program. On the moving center use the
first finite chart, whose low derivative is nonzero except
possibly at $A=-c_1'(0)$. The nearby fixed-center inclusion
does not require that last derivative at every point.

## 2. The fold calculation

For the cubic normal determinant of POLE-FOLD-54, the
combination of the two top entries is
$Z_{51}+tZ_{52}$, with the plus sign. The $T^3H$ terms
then cancel because $H_9=-t$. After subtracting $2t$ times
the fourth row from the third in zero-based indexing, the
remaining variations with $t,H_8,H_7,H_5+2tH_6$ fixed
obey the one high relation of §1. This kills the would-be
fourth degree term. The cubic-leading and root tests are as
reported. The two different curvature expressions
$b_0''+2t a_0''+4a_0'$ and $b_0''+2t a_0''+2a_0'$
correctly distinguish moving the contact along the fixed
projected level from moving the high incidence itself.
The use of a normal as a functional on second-order
coefficients of the chart gives half the indicated Hessian
term after elimination of the remaining 48 parameters.

The signs between the two roots in §3, the compact-data
implicit solve in §4 and the odd cubic at scaled infinity
are valid. In §7 evaluation at the negative coordinate pole
indeed uses $v>0$ and the full projected Jacobian on the
face. Simplicity of the cubic in the $H$ readout is not by
itself a proof that the projected map at arbitrary $h$ has
a real root. The local proof makes no such assertion.

A global mechanism using the two ends of the projective
third-space coordinate together is in [PROJECTIVE-POLE-54](PROJECTIVE-POLE-54.md).
