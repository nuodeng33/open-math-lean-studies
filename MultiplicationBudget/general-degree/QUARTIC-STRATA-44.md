# Density one along the degree-44 quartic wall outside six equalities

Use the coordinates and notation of
[the hypersurface theorem](QUARTIC-WALL-44.md). These are centered
monic targets and $C_0=Y_{39}-10Y_{42}Y_{41}/11$.
One further pair of interval certificates suffices for the
following assertion.

**Theorem.** On $C_0=0$ the points at which density one of regular
seven-product programs remains undecided by these tests satisfy
all six independent equalities
$$
              C_0=C_1=B_9=C_2=B_8=C_3=0 .                            \tag{1}
$$
At each point of the wall outside (1), every differentiable
arc through it transverse to $C_0=0$ is covered by regular
seven-product programs on both punctured sides. In a ball of
radius $r$ at such a point the following upper bounds hold for
the fraction not certified regular by these tests.

| First nonzero entry or group, in the order shown | Fraction bound |
| --- | --- |
| $C_1$ or $B_9$ | zero |
| $C_2$ | $O(r^{5/2})$ |
| $B_8$ | $O(r^{2/3})$ |
| $C_3$ | $O(r^{1/2})$ |

In the first row the entire ball is in the closure once $r$ is
small, while the null wall itself may still lack regular programs.
The estimates in later rows allow open missed regions of small
volume. The result concerns arbitrary centers on the wall,
including centers far from any eleventh power of a quartic.
For the special centers in (1) given by eleventh powers plus
free readout, regular density one follows independently from
[the cubic remainder test](QUARTIC-POWERS-67.md).

## 1. One more isolated direction

Both limits
$$
                  l^{11}\pm U^2l^8+4U^3l^9,\qquad U^4=0              \tag{2}
$$
have strictly guarded regular seven-product programs. For
each sign the [test](quartic_wall44.py) runs the original
[39 equations](quartic_axis44.py) on an
[integer seed](quartic-b8-44.json) in units of $10^{-14}$.
Use precisely the contraction calculation of
[QUARTIC-DIRECTIONS-44 §3](QUARTIC-DIRECTIONS-44.md).
The second-layer coefficient is in slot 34. The two scores
are below $3\cdot10^{-19}$ and the minimum absolute guard is
above $0.23$. Run `python -B quartic_wall44.py` with assertions
enabled, python-flint and [quartic_physical44.py](quartic_physical44.py).
See the [replay](quartic-wall44-replay.txt).

Separately, the script checks 57 exact changes of basis with
positive rational cube scales and either sign of the $X$ factor.
It checks the identity for $C_0$ and the sample transverse
perturbation of §4 of the hypersurface theorem. The same examples
test the physical product identities on the centers from the 57
intervals used there. These latter checks are algebraic consistency
tests on proposed centers.

## 2. Local estimates

The first two rows are in the hypersurface theorem. Suppose now
that $C_0=C_1=B_9=C_2=0$ at the given center. Put
$y=|C_0|$ for a point with $y>0$ in the ball about it.
Use the scales in (5) of that theorem together with $L_1,L_2,M$.
In particular the scale for $B_8$ is
$$
       N_8=(|B_8|/|\tau|^2)^{3/5},\qquad \tau^3=C_0/4 .
$$
On a sequence of targets without regular programs this scale
cannot dominate all the others by an arbitrarily large ratio.
Otherwise normalize with $N=N_8$ in (7) of that theorem.
The nonleading output at slot 34 is then exactly one of the
two signs, every other variable entry tends to zero, and the
multiplication table tends to $U^4=0$. The simple solution of
(2) persists, a contradiction. The same argument works for the
$C_3$ scale $N_3=(4|C_3|/y)^{1/3}$ using the signed axes
$l^{11}+U^3(4l^9\pm l^6)$ already certified in the cited paper.

If $B_8$ at the center is nonzero, then $N_8\asymp y^{-2/5}$.
All other scales are bounded by a constant times
$$
                  r/y+\sqrt{r/y}+r^{3/2}/y+y^{-1/3}
$$
for small $r$. Indeed $C_1,C_2,B_9=O(r)$ and all remaining
coordinates are bounded. It follows that $y=O(r^{5/3})$ at
targets lacking a regular program. Otherwise along a sequence
with $y/r^{5/3}\to\infty$ each displayed bound divided by
$N_8$ tends to zero.

If $B_8=0$ but $C_3\ne0$ at the center, use $N_3\asymp y^{-1/3}$.
The other scales are now bounded by a constant times
$$
          r/y+\sqrt{r/y}+r^{3/2}/y+r^{3/5}y^{-2/5}+y^{-1/4}.
$$
The fourth term accounts for $B_8=O(r)$. The last term bounds
all remaining entries including $A_9,B_7,C_4$.
Thus $y=O(r^{3/2})$ is necessary, by the same comparison.

Each resulting exponent on $r$ is strictly above one, proving
the transverse-arc statement. The coordinate $C_0$ is a free
smooth coordinate, so the fraction bounds follow by restricting
one of the ball coordinates and dividing by the volume of the
ball. The six equalities in (1) are independent by the triangular
coordinate change in the hypersurface theorem.
