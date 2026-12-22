# The tilted line of history 55 separates from all other histories

Use the monic centered target of degree 56 and the lines
$B=tA+b_*$, $A=N_4$, $B=N_3$, of
[QUARTIC-MONODROMY](QUARTIC-MONODROMY.md). A generating line
means a line obtained by varying the last quartic readout of
one program, or a limit of such lines in the dual projective
plane. It is a stronger requirement than attainability of
every point of the line by unrelated programs.

**Theorem.** No dual curve component of history **55** is a
component of any of the other dominant histories over the
geometric generic high block $h=N_{5,\ldots,54}$. The result
also holds at general numerical high blocks. There are three
consequences.

* For a general target, no geometric inverse of any of the
  other 31 histories gives the quartic slope of a 55 program,
  even on sheets without a real lift.
* Over a general fixed $h$ the possible switches between 55
  and all other generating lines occur only at finitely many
  points on the projective dual curves. This applies to the
  **whole lines** without requiring any common prefix.
  The oblique connections found in
  [OBLIQUE-JOIN](OBLIQUE-JOIN.md) are among such exceptions.
* The 55 geometric line permutations retain their entire
  product of symmetric groups even after adjoining the
  normalized inverse flag data in all 31 other histories and
  any algebraic data over the high and cubic entries. The claim
  concerns the line points, leaving open extensions labelling
  the products over each such point.

## 1. Two tests on the quartic slope

At a general target the slope of each normalized flag belongs
to a finite separable extension of the target field by
[EIGHT-FLAGS §6](EIGHT-FLAGS.md). Its derivatives make sense
on an ordinary inverse germ. Let
$$
    R=\left[(N/N_{56})^{1/4}\right]_+,\qquad
                  \mathcal B=\langle X^3,X^5,X^6,X^7\rangle .
$$
Use the monic series at infinity. One may equally work before
centering, with the raw slope $t$. The slopes before and after
centering differ by the same rational function of $N_{55},N_{56}$
on all sheets. The tests below use only variations of degree
at most 14.

On every ordinary sheet of 55,
$$
              dt(R)=0,\qquad
       \operatorname{rank}\big(d^2t|_{\mathcal B\cap\ker dt}\big)
                         \le2 .                                    \tag{1}
$$
Indeed $R$ belongs to the fifth space by
[SCALAR-55 §1](SCALAR-55.md). One may also see this by
expanding $N/N_{56}=T^4+T^3 v+O(X^{42})$ with $T$ the fourteen
and $v$ in the fourth space. Then $R=T+v/4+$ a constant.
Thus varying the final readout by the frozen polynomial $R$
leaves $t$ unchanged. For the second assertion reduce the
monic six and seven by degrees $4,2,1,0$. This gives two
independent vectors of $\mathcal B$. The whole plane is a
free readout, so $dt$ and the Hessian restricted to this
plane are zero. Since $dt(X^3)\ne0$, the Hessian on the
three-dimensional kernel has a totally isotropic plane,
which forces rank at most two. These arguments apply to the
uncentered register representatives as well.

At the **same raw-chart specializations already used** in
QUARTIC-MONODROMY the values of $dt(R)$ modulo 1009 are
$$
 \begin{array}{c|rrrrrrrrrrr}
  \text{history}&32&45&47&48&49&52&53&54&55&56&57\\\hline
  dt(R)&793&58&44&969&0&13&607&449&0&393&979 .
 \end{array}
$$
At 49 the second test in (1) gives a three-by-three determinant
556 modulo 1009. Thus every other tilted history fails at least
one of the two necessary identities on every sheet over a
general target. The horizontal histories have zero centered
slope, whereas the slope of 55 is generically nonzero.

For the quantifier, each competing normalized flag chart is
irreducible as the image closure of the corresponding ordered
raw chart. If an identity with the 55 slope held on a component
of joint data dominating the target it would hold as an identity
of analytic germs, hence of derivatives. The joint component
dominates the competing flag chart because that chart is
generically finite over the target. This contradicts a
nonvanishing test there. The argument is unaffected by adjoining
free leading scale and center. The tests with raw slopes use
directions fixing both entries. In the uncentered formulation
the two reduced readout vectors still lie in $\mathcal B$.

If two line curves shared a component, taking a general point
on it and a general last quartic readout would give two such
slopes over a general target. Indeed the line coordinate $t$
is nonconstant and varying $A$ in $B=tA+b_*$ sweeps a dense
set. This proves the first two conclusions. The purely
geometric assertion spreads to general numerical $h$ by
nonvanishing of the corresponding elimination tests, or by
fiber dimension on the intersection incidence.

## 2. Consequences for the line fields

Take the projective dual curves of all eleven tilted histories
at general geometric $h$. At an ordinary tangency of one
55 component, the only simple tangency is on that component
by the bidual argument of QUARTIC-MONODROMY §2. A general
tangent there meets the other components at ordinary
transverse points, avoiding also every exceptional finite
point over which covers of their flags ramify. This last
avoidance uses §1, since otherwise a shared component could
also carry the selected tangency. Thus the corresponding
inertia is trivial on all other tilted flag data, and it gives
one transposition in that one 55 component. It acts trivially
on the algebraic closure of the high and cubic field, since
the tangency divisor dominates that field's parameter space
by the same argument as in QUARTIC-MONODROMY. The horizontal
flags are already algebraic over the high and cubic entries:
their normalized spaces remain fixed along the free quartic
readout, and the fibers are finite there generically.

After adjoining the normal closures of all these fields the
subgroup is normal and still contains every indicated
transposition. Double transitivity on each component gives
the entire product of symmetric groups of the 55 curves.
In particular even knowing **all** competing flags cannot
algebraically supply one additional 55 line by a rational
selection on an open part of the target. This geometric result leaves the dependence of real signs open.

## 3. What cannot be obtained from a single relaxed curve

Allow the family (1) of OBLIQUE-JOIN with arbitrary fifth
coefficient $a$ of the monic six, replacing $-2t$. Keep the
seven coefficients of the centered fourteen free, with
positive middle spacing and a general suffix using genuine
products. This is a relaxation of the 55 chart with no
fifth-product constraints. Algebraically its general point
does lift to the original chart over the complexes. Indeed at
a fixed four-product space the two sevens give seven parameters
after centering and dropping constants. Their map to the seven
fourteen-coordinates is dominant by [FIFTH-55 §1](FIFTH-55.md),
or by the full rank of the complete chart at its 55 variables.
Changing a fourteen representative by the previous space only
changes the suffix parameters by a triangular substitution.

Over a general $h$ this relaxed incidence is a curve and maps
to the same line curves as the true complex chart. Except for
finitely many points the fiber of a particular line recovers
the whole preterminal space of history 55 by SCALAR-55,
using a general $A$ on that line. Here and below the output
degree is 56. The maps to dual line data are generically
finite because $t$ is nonconstant on each component. The
exceptional set of line points can thus be taken finite over
each general high block, including any coincidence with another
history's dual curves.

On any arc where $T_{12}>2c$ in the notation of OBLIQUE-JOIN,
or where $T_{12}<2c$ but the remaining discriminant of
FIFTH-55 is strictly negative, **all but finitely many of its
lines are unavailable as generating lines in every history**.
For a proof, choose a general $A$ over a nonexceptional such
line. The resulting output is on the ordinary open for finite
flag continuation, since the omitted locus is proper in the
line and readout variables and only finitely many line points
can have an entire exceptional fiber. No alternative tilted
history can give that line. A true 55 lift would have the
prescribed preterminal space, so by degree filtration it
would have the prescribed fourth and fifth spaces and violate
the strict sign obstruction. Limits of true generating lines
cannot avoid this test. Choose points on the approximating
lines at the same quartic coefficient tending to the selected
ordinary point. The high block is also allowed to move in
this argument. Near the selected point the ordinary inverse
covers have only their finitely many analytic branches, with
constant real types. Thus a limit in 55 would produce a true
55 lift there. A horizontal history supplies no oblique line.

This obstruction occurs over a nonempty open set of real
high blocks, not only in the geometric generic field.
At a regular center of OBLIQUE-JOIN with $T_{12}>2c$, vary
$a+2t$ with the high block held fixed by its analytic solve.
All sufficiently small changes preserve the strict inequality
and give ordinary arcs after removing finitely many points
for general high blocks in this open set. The moving lines
are nonconstant there by generic finiteness. On the other
hand every one of these nearby lines is **covered pointwise**
by real programs or their limits in other histories. In fact
the changes of slope and intercept give a displacement at
most $o(1)(1+|A|)$ uniformly along a whole line, which falls
inside the band of OBLIQUE-JOIN §4. Thus a proof of coverage
by joining a relaxed curve of *generating lines* through a
wrong-sign arc cannot follow that arc by merely changing the
history that supplies each one of its lines. Pointwise
competition still remains possible. For the stronger reverse
classification with the entire preterminal space fixed see
[OBLIQUE-RIGIDITY](OBLIQUE-RIGIDITY.md).

## 4. Verification

Run [root_slope_55.py](root_slope_55.py) with NumPy and
python-flint beside quartic_monodromy.py and prefix_56.py, or
pass the directory containing these as an argument. The
specializations are those of QUARTIC-MONODROMY §6. For each
raw coefficient map $Y(z)$ and raw quartic slope $\tau(z)$,
take the gradient $k$ solving $kY'=\tau'$, checking every
column and full output rank. Test $k(R)$ by triangular
fourth-root expansion. In case 49 take the three target
directions
$$
                  X^j-\frac{k_j}{k_3}X^3,\qquad j=5,6,7.
$$
For each direction and pairwise sum choose any source lift $v$
of it through the full output derivative. The quadratic Taylor
coefficient of the inverse slope is
$$
            [s^2]\big(\tau(z+sv)-k\,Y(z+sv)\big).
$$
This follows by differentiating the local identity
$\tau(z)=t(Y(z))$ twice. Interpolation uses the degree bound
52 in the same program parameters, and polarization gives the
stated determinant. The modular checks witness nonzero
polynomials on the irreducible charts, with all tested
denominators units. See [the replay](root-slope-55-replay.txt).
