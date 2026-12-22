# Independent check of the degree-44 odd-direction theorem

The [original argument](ODD-EVEN-44.md) uses 36 output equations and a
fixed-grid integer tube. I checked the same [93 seed records](odd-even44.json)
with a different, 34-row system. I found no sign or scaling error in the
stated degree-44 theorem.

## 1. Calculation

The [original integer replay](odd-source44-replay.txt), using one worker,
gives the stated largest certified upper bound $0.120707027$.
The [independent Arb replay](odd-ball44-replay.txt) gives $0.001727462$
for its separate contraction test.
The two tests use different projections, predictor orders, error radii
and matrix enclosures. The bounds are not intrinsic margins of the chart.

For the second test I omitted the last two entries of each seed.
Using $W=FG$, the two readouts are determined by
$x_{35}=y_{12}-W_{12},\ x_{36}=y_8-W_8$.
The two pivots are one with zero cross terms.
The remaining rows use the alternative polarized factors and forward
derivatives in [ODD-BALL](ODD-BALL.md).
The verifier independently checks all 18 values of d, the five signed
modes, the interval partitions, and the strict guards on each interval.
The data have one extra subdivision on each of $(8,-1),(8,1),(18,-1)$.
In particular every mode-zero z is positive.
The global criterion in [ODD-BALL §5](ODD-BALL.md) also holds in degree 44,
with all lower entries allowed the specified uniform perturbation.

## 2. Signs and ordinary products

The [symbolic and rational check](odd_physical.py) keeps
$U^2=\tau Z+\rho$ throughout the first four products.
Write $p=-4h/3,\ e=(a-4v)/3$.
Then
$$
 H_3=h(v-e)+\xi/4,\qquad
 (T_0)_7=H_3+he+vp=-hv/3+\xi/4,\qquad
 36g=4h(77v-14a)+9\xi .
$$
The terms omitted when recovering the fourth product really are free
readouts. In particular $b_0$ contains $-\tau ve$, whereas the $\rho$
terms only alter free rows.
The fifth and sixth products equal $A\pm2\sqrt{\kappa} B$.
Their difference in positive-minus-negative order is $4\sqrt{\kappa}B$.
The drops $2,3,5$ of $H^4L^3$ are $0,a,\xi$.
Corrections of drop four are harmless because the relevant factors
have no drop one and those corrections have no drop five.
The [ordinary-variable replay](odd-physical-replay.txt) additionally checks
four explicit instances in real polynomial coordinates, including
$a=0$, $\xi=0$ separately, both signs of scale, and nonzero $\rho$.
It checks all 34 projected derivative columns at a rational point by
interpolating ordinary polynomials of degree at most 15.

For the two-generator rescaling $(\lambda Z,\mu U)$ the new guard g is
$\mu g/\lambda^3$ and the new $\kappa$ is $\kappa/\lambda^4$.
Both signs of $\lambda$ are therefore allowed.
The coefficients of $M,N$ have degree weight 6,
those of $R_0,K$ weight 4 and the two final factors weights 12 and 10.
The omitted readouts have weights 16 and 18.
This supplies invertible changes in the projected and unprojected systems.

## 3. The two scales

With $c_*=Y_{42}/22$ and $Z=s(X^2+c_*),\ U=s^{d+2}X$,
the relation is $U^2=s^{2d+3}Z-c_*s^{2d+4}$.
The odd slots of $s^{22}Y$ are exactly $r_j s^{j-d}$.
Along a proposed violation of (1) of the original argument,
the limiting lower entry $q=r_d(Y^0)$ is nonzero and
$\max(|a|,|\xi|)=1$. Hence at least two entries of the limiting triple
are nonzero, including the case when either of the two upper ones vanishes.
The limiting lemma applies without dividing by the varying $\gamma$.
The value of s may be fixed separately for the local right inverse
at each late target, so no derivative of a maximum is needed.

For $d>2$, in a radius-r ball the two independent widths of possible
misses are $O(r^{d/(d-2)})$ and $O(r^{(d-1)/(d-2)})$.
Their relative volume factor is $O(r^{3/(d-2)})$.
For $d=2$, there are no intervening entries and the whole neighborhood
off the double zero set is regular.
With $b=\Delta=0$ in the quartic coordinates, the term
$X t^{11-p}$ has degree $45-4p=41-2(2p-2)$, in agreement with
$d=2p-2$ when it is the highest odd term.
Centers with no active odd entry and density at arbitrary targets
are not addressed.

Run `python -B odd_ball.py 44` and `python -B odd_physical.py`
in the directory with the data and scripts. The independent verification
uses python-flint and SymPy with assertions enabled. It does not depend
on any lower multiplication budget. No Lean proof is included.
