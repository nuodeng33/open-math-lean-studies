# O8 — two bounded survivors with overlapping limiting activations

Take the [positive-diversity finite-decision ranges](POSITIVE-DIVERSITY-FINITE-DECISION.md)
\[
   L=4,\quad 0<\varepsilon<28/55,\qquad
   L=5,\quad 0<\varepsilon<110/239,\qquad
   L=6,\quad 0<\varepsilon<16/37 .
\]
There is no rationality assumption on $\varepsilon$.
Allow arbitrary initial finite width. Fix a radius $R>0$ and
an overlap threshold $\nu>0$. Consider paths on which exactly two
units remain train-live on a tail with joint norm at most $R$ and
\[
 \liminf_k\tfrac14\sum_i\omega_i [u_{1,k}\cdot x_i]_+
                                     [u_{2,k}\cdot x_i]_+\ge\nu .
\]

**Theorem.** For every sufficiently small fixed positive step
depending on the specified data, the following assertions hold
under any absolutely continuous initialization.

* At lengths four and six this two-survivor event is null.
* At length five on this event, outside a null set, both surviving
  readouts are eventually negative and both limiting probe gates
  strictly positive. Their total probe contribution is negative
  on a tail and tends to zero. Thus the eventual strict verdict
  is one exactly when the total frozen probe offset is positive.

In particular at width two this class gives no positive limiting
verdict. The theorem does not remove the overlap condition by
taking a union over $\nu$ at a fixed step. The dependence of the
step on $R,\nu$ is substantive.

## 1. Classification before volume estimates

Reset after the last death. The projected survivor law has a
density at each possible finite reset by [finite-time regularity](ZERO-DIVERSITY-FINITE-DECISION.md).
By [bounded convergence](MULTI-LIVE-BOUNDED-CONVERGENCE.md)
the parameters converge geometrically and both readouts tend to
zero. Limit gates are balanced. Nonstationarity follows off the
finite-time null sets, since a stationary live unit must have zero
readout by strict separation. The overlap converges to the unsigned
Gram entry $C_{12}$. By [the angular lemma](BOUNDED-ANGULAR-MODES.md)
both signs stabilize and both magnitudes are at least $\kappa r_k$
for a common $\kappa>0$, where $r_k$ is the total displacement
of the two surviving units from their limit.

The recurring-gate geometry in
[the finite decision proof, §1](POSITIVE-DIVERSITY-FINITE-DECISION.md#1-excluding-all-bounded-survivors)
applies separately to each survivor. It uses only balance,
a nonempty strict set (automatic by overlap), vanishing training
logits and a fixed readout sign. The finite potential for changing
matching-label gates uses the actual gradient's convergence to
the corresponding half-gradient, regardless of the other unit.
We do not apply a width-one volume exclusion separately to either.

At an isolated multiple tie every gate projection is positive on
every mask by the [full enumeration](verify_o8_positive_decision.py),
so there is no recurrence with fixed sign. For persistent ties
[the general classification](PERSISTENT-CLASSIFICATION.md) leaves
only $(10,-1,-3)$ at length five with one changing gate and
oriented slopes $11,0$ in the units of that calculation.

A recurrent gate with one zero slope and the other strictly
pointing toward the zero-slope side is impossible here. On the
zero-slope side its change is $O(\eta r_k^2)$ by vanishing limiting
logits and the Lipschitz residuals. On the other side the change
toward the zero-slope side is at least $c\eta r_k$ by comparability
of the readout. At a crossing out of the zero-slope side the
overshoot is $O(\eta r_k^2)$ and the next step restores a distance
at least $c'\eta r_k$ on that side since $r_{k+1}/r_k=1+O(\eta)$.
The remaining possible motion there is bounded by
$C\sum_{\ell\ge k}\eta r_\ell^2=O(r_k^2)$ by §1 of the angular
lemma and the geometric block decrease. At fixed step this is
eventually too small for another crossing.

For a single limiting tie, recurrence requires a negative readout
and one of the following rows, in the oriented convention of the
[coupled rational proof](COUPLED-RATIONAL-RETURNS.md). The inputs
are extracted before any probe test.

| Length | Input $(p,c)$ | Fraction | Oriented off-gradient in units $\varepsilon/(2L^2)$ |
|---|---|---|---|
| 4 | $(0,3)$ | $1/10$ | $(1,11,0)$ |
| 5 | $(0,3)$ | $1/2$ | $(2,16,1)$ |
| 5 | $(2,4)$ | $2/3$ | $(0,25,-9)$ |
| 6 | $(0,3)$ | $9/10$ | $(3,22,2)$ |
| 6 | $(1,4)$ | $1/18$ | $(1,28,-7)$ |

All these rays have strictly positive limiting probe. For each
row write $X$ for the input, $k_0$ for the displayed vector and
$\alpha$ for the fraction. The jump length is $\|X\|$ in those
units, and $w=k_0-\alpha X$ has
$\|w\|^2=\|k_0\|^2-\alpha^2\|X\|^2>4\|X\|^2$.
In particular the gap required in the hidden-slice lemma holds.
Every fixed mask also has nonzero half-gradient by strict
separation and liveness.

## 2. Elimination and verdict

There must be a recurring gate outside a null set since the whole
network cannot have a fixed live mask on a bounded converging tail
by [the smooth null-basin theorem](ZERO-DIVERSITY-FINITE-DECISION.md).
Equivalently apply the zero-recurring case of the hidden-slice
estimate with the angular decay. Simplicity and a uniform gap for
the reduced matrix in the coupled arguments follow from
$|C_{12}|\ge\nu$ and compactness at each of the finitely many
choices of masks, normals and signs.

For lengths four and six every fraction is noncentral, so the
[coupled rational result](COUPLED-RATIONAL-RETURNS.md) eliminates
all remaining cases, including two simultaneous switching units.
At length five suppose just one unit switches. For $2/3$ use
the small odd case there with one fixed companion. For $1/2$ use
[the coupled dyadic argument](COUPLED-SYMMETRIC-RETURN.md).
Thus only two switching units can remain, and both are negative
with strictly positive limiting probe gates. Their summed logit
is strictly negative on a tail and tends to zero. The offset from
dead units is constant, so the zero-offset case gives verdict zero
as well.

Each exclusion is on a finite set of actual masks and projected
gradients at fixed length and diversity. The compact overlap and
radius bounds give common small steps within each class.
Countable tail resets finish the assertions.

## Checks

Run `python -B verify_o8_positive_decision.py`,
`python -B verify_o8_hidden_slice.py` and
`python -B verify_o8_coupled_returns.py` with assertions enabled.
The last replay checks the five projected gradients,
the second-order change of variables, 24 exact coupled dyadic
products and the strict volume margins. The bounded angular
and return arguments were checked in separate AI contexts.
The scripts check finite algebra and do not prove the
uniform tail or null-set arguments.
