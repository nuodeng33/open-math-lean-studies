# One meromorphic real inverse across the third drop and two opposite lifts at the seventh

Use the monic centered families and the scaled maps
$F,G_\omega$ of [THIRD-DROP](THIRD-DROP.md). All statements
about a determinant use the coordinates and order of those maps.
At 32 use the indicated ordered charts. At 44 and 56 use the
reduced polar charts, with the four low readouts included. In
particular, the statements about orientation are not claims
about the signs of determinants after arbitrary changes of gauge.

## 1. A signed scale without square roots

For an odd drop $j=3,5,7$ assign the integer
$$
      d_j(w)=\begin{cases}
                w/2,&w\text{ even},\\
                (w-j)/2,&w\text{ odd}
             \end{cases}
$$
to each input and output weight $w$.
Let $D_j(\lambda,c)$ multiply that coordinate by
$\lambda^{-d_j(w)}c^{w\bmod2}$ for any nonzero **signed**
$\lambda,c$. Then
$$
        F(D_j(\lambda,c)z)
               =D_j(\lambda,c)G_{\lambda^j c^2}(z).                 \tag{1}
$$
Here the two diagonal matrices act in their respective spaces.
Indeed a monomial of weight $w$ with $2k+\epsilon$ odd inputs
has inverse-scale exponent $-d_j(w)+jk$ and power $2k+\epsilon$
of $c$. This proves (1) term by term even at negative $\lambda$.
All real guards transform by nonzero scalar factors at
$\lambda c\ne0$. In particular the positive polar spacing
parameter is multiplied by $\lambda^{-4}$. Its positive square
root is multiplied by $\lambda^{-2}$. Thus (1) gives genuine
real programs on both sides whenever the indicated normalized
solution stays in the verified neighborhood. No complex
evaluation is used.

### A single pole across $\beta=0$

Take $j=5,\ c=\gamma,\ \lambda=\beta/(a\gamma)$, with **one fixed**
signed dyadic center $a$ of the integer verification in THIRD-DROP.
When $\gamma\ne0$ the target $D_5(\lambda,\gamma)^{-1}Y$ has
entry $a$ at drop three and one at drop five. Every other variable
entry has a removable singularity and tends to zero at $\beta=0$.
So does $\lambda^5\gamma^2$. The complete normalized inverse
$z(\lambda)$ is real analytic there by the full-rank certificate
and analytic inversion. The other fixed data may vary locally.
Undoing (1) gives a **single meromorphic germ** of actual inverse
parameters for $\beta\ne0$ on both sides. For example, writing
$h,v$ for the normalized entries $H_6,H_5$ of the octic, the
ordinary entries are
$$
                  H_6=h/\lambda,\qquad H_5=v\lambda\gamma.        \tag{2}
$$
Both $h,v$ are nonzero in the certified boxes. In particular the
octic has a simple pole at $\beta=0$. The lifted branch changes
its real affine shape across the pole. The sign of the sixth
entry of a centered monic octic is preserved by any invertible
real affine change followed by centering and monic normalization.

There is a second reading. Keep $\beta\ne0$ fixed and send
$\gamma$ to infinity, with the other entries fixed. Now
$\lambda^5\gamma^2=(\beta/a)^5/\gamma^3$ and the same inverse
is meromorphic in $1/\gamma$ near zero. Its sixth octic entry
has a simple pole there too. In both statements the position
of the target on its line is unramified in the displayed local
parameter. No assertion is made about other poles on the same
real component.

### Two lifts at one target

Take instead $j=7,\ c=\chi$ in (1), using one center $a$ of the
sign of $\beta/\chi$ from [SEVENTH-DROP](SEVENTH-DROP.md).
On the whole region (2) of that theorem one may take **both**
$$
             \lambda=\pm\sqrt{\beta/(a\chi)} .
$$
Indeed at either sign the absolute values of the other normalized
coordinates satisfy exactly the bounds of that proof. The signed
seventh power is allowed by both certificates. The coefficient
$H_6=h/\lambda$ now has opposite signs on two regular solutions
of the **same** target. They are inequivalent even allowing separate
real affine input changes at their third spaces. This holds for
32 B, 44 and 56 history 39. In each case the bounded normalized
branch is analytic at $\lambda=0$ along $\gamma=0$.
This is a statement about multiple true choices inside a
single history, before considering competition between histories.

## 2. Orientation on the two sides

Let $b$ be the number of odd output coordinates minus the number
of odd input coordinates and put
$$
   \nu_j=\sum_{\rm out}d_j(w)-\sum_{\rm in}d_j(w)
          =\tfrac12\big(\sum_{\rm out} w-\sum_{\rm in} w-j b\big).
$$
At the indicated inverse, differentiating (1) in $z$ with
$\lambda,c$ held fixed gives
$$
       \det DF(D_j(\lambda,c)z)
          =\lambda^{-\nu_j}c^b\det DG_{\lambda^j c^2}(z).          \tag{3}
$$
The last determinant has constant sign throughout its connected
certified box by invertibility. The input/output weights in
[the six-product table](THIRD-DROP-32.md) and
[the two polar charts](THIRD-DROP.md#2-genuine-programs-for-the-limiting-calculations)
give

| History | Sum in | Sum out | $b$ | $\nu_3$ | $\nu_5$ | $\nu_7$ |
|---|---:|---:|---:|---:|---:|---:|
| 32 A | 246 | 406 | 4 | 74 | 70 | 66 |
| 32 B | 249 | 406 | 5 | 71 | 66 | 61 |
| 32 C | 265 | 406 | 5 | 63 | 58 | 53 |
| 44 | 596 | 989 | 9 | 183 | 174 | 165 |
| 56 history 39 | 974 | 1595 | 13 | 291 | 278 | 265 |

Thus the five selected germs at fixed $\gamma\ne0$ all
preserve their chart orientation across $\beta=0$.
At fixed $\beta\ne0$ the fifth-drop germ changes orientation
between the two tails of $\gamma$ except in A. For all three
histories in the seventh-drop comparison, the two solutions
there have **opposite** signs at one and the same target.
These consequences use different varying quantities in (3).

## 3. Separation on an exact quotient chain even when both ends escape

All five indicated fifth-drop lifts have the following distinct
real values of a single normalized invariant. For the ordinary
centered octic on the lift set
$$
             I=\frac{\beta^5}{\gamma^3}\frac{H_6^3}{H_5^2}
                            =\frac{a^5h^3}{v^2} .                   \tag{4}
$$
The equality is (2). The octic ratio is invariant under affine
input changes and the monic normalization of the octic. Indeed
centering eliminates translation, and the remaining dilation
weights are two and three. The centered quartic has no cubic
coefficient. The two octic entries cannot be changed by choosing
different representatives modulo the previous spaces.

| Chart | Strict interval for $I$ |
|---|---|
| 32 A | $(-205000,-204000)$ |
| 32 B | $(-1,0)$ |
| 32 C | $(50,51)$ |
| 44 | $(22,23)$ |
| 56 history 39 | $(27,28)$ |

This holds on the entire common quantitative range (1) in
THIRD-DROP. The sign and size tests use the exact integer
comparison with the positive denominator $v^2$ in
[the shared check](odd_flag.py), including
[the three 32 boxes](odd-six-replay.txt) and
[the two higher boxes](odd-flag-replay.txt). The
[seventh-drop check](seventh_drop.py) separately verifies
nonvanishing of $h$ and $v$ in all six second-region boxes
([replay](seventh-drop-replay.txt)).

For instance take any centered monic $P$ of degree 32 and
$$
                 Y=X^{12}P+R,\qquad N=X^{12}Y+S,
                      \qquad R,S\in\Pi_{11}.
$$
All three have identical $\beta,\gamma$. Whenever these are
nonzero and each target is in the common quantitative range,
the five chosen regular solutions have **pairwise affine
inequivalent** third spaces. The same comparison applies
whenever $\beta^5/\gamma^3$ agrees across the inputs.
Every fixed $\gamma\ne0$ and bounded set of the other entries
satisfy the test for all small enough nonzero $|\beta|$,
uniformly. The separation persists as the inverses escape.
This strengthens the comparison of [a bounded lower family
with an escaping upper family](ODD-PREFIX-SEPARATION.md) in
a different regime. Here a particular inverse in each history
is selected. No assertion is made that every inverse of either
polynomial occurs in these boxes.

## 4. Why the same scaling cannot automatically solve the remaining slice

There is a stronger obstruction than the singular derivative at
the pure third drop. It applies to actual inverses, even if the
inverse at the proposed limiting configuration is allowed to be
singular. For the five square charts fix a general centered monic
target $Y_*$ with $\beta_*\ne0$. Consider targets $Y\to Y_*$,
a choice of nonzero real scale $\lambda\to0$ of either sign,
and $c=\beta(Y)$. If a scaled solution satisfies
$$
               G_{\lambda^3c^2}(z)=D_3(\lambda,c)^{-1}Y,           \tag{5}
$$
every source coordinate of strictly positive $d_3$ tends to
zero, in fact $z_i=O(|\lambda|^{d_3(w_i)})$. The constants
can be uniform in a neighborhood of $Y_*$. In particular the
44 and 56 spacing parameters tend to zero. In each six-product
chart $q$ tends to zero. Changing between general inverse sheets
does not help.

Indeed, by (1) the source $D_3(\lambda,c)z$ solves the original
chart at $Y$. Its coordinates are uniformly bounded there.
For completeness the unscaled polynomial chart is dominant by
regularity at the two-term profiles with nonzero scale. It is
square, so each source coordinate satisfies a nonzero polynomial
over the rational target function field. Clearing denominators
gives identities on the whole source. Outside the zeros of the
finitely many leading coefficients the root bounds on a small
compact neighborhood are uniform. This proves the assertion,
including for targets varying along an arbitrary path. It imposes
no bound on parameters over an exceptional target. At six the
argument refers to the effective chart after the four free entries
are suppressed.

It follows that finding a nonzero compact part of a pure
third-drop fiber bounded away from these coordinate hyperplanes
could not provide a uniform small-scale continuation to all fixed
general targets. In the successful lift at the fifth drop the
scale is **determined** by the target. Its limit here approaches
the special divisor $\beta=0$, where uniform finiteness fails.

There is a related topological check at (5) with $\lambda=0$.
The weighted action with weights $d_3$ preserves the fiber over
$e_{n-3}$. All input weights $d_3$ are nonnegative. Any point
with a positive-weight entry nonzero has an unbounded connected
orbit. At 44 and 56 there is no fixed point with $\kappa>0$.
At 32, in the full polynomial extension, fixed points have
only ordinary weight-three entries free. On that locus all
other output entries vanish by the modified weights. Row
$n-3$ gives just one linear equation on at least two variables.
Every such point therefore lies on an unbounded affine space
of solutions. The full pure fiber in each stated domain has
no nonempty compact isolated part. Removing guards cannot
supply a compact isolated part by truncation. Each connected
orbit through a guarded point stays guarded for all positive
scales. The obstruction leaves open methods using the actual
noncompact ends or a different choice of base.
