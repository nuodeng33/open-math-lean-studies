# A second bound on the ordinary cubic-pair slices

Take $Q=X^4$ in [the cubic-pair audit](CUBIC-PAIRS-AUDIT-67.md).
The [simultaneous ordinary coefficients](ORDINARY-356.md)
give another improvement on every slice. With the same
quantifiers as in that audit, put
$$
                     \beta=\frac5{n-8},\qquad L=3k-7,\quad d=k-2 .
$$
The fraction of exceptional bases is $O(r^\nu)$ with these powers.

| free cubic entries | unbounded addition | $\nu$ |
|---|---|---|
| $p_0,p_h,p_l$ | none | $\beta+(h+l)/L$ except for two pairs below |
| $p_0,p_h,p_d$ | $\lambda X^3$ | $\beta+h/L$ |
| $p_0,p_h,p_l,p_d$, $h<l<d$ | $\lambda X^3$ | $\beta(1+(h+l)/d)$ |

In the first row for $n=44$ take $295/444$ for $(h,l)=(7,8)$
and $197/259$ for $(h,l)=(8,9)$. The real-line statements still
use one exceptional set of bases for **all** $\lambda$.

**Proof.** The ordinary coefficient $P_7$ in the direction is
$p_{d-1}$, so it is either identically zero or among the selected
entries. If
$$
                       |P_7|\lesssim r^{1/(n-8)},                 \tag{1}
$$
the high maximum in (1) of ORDINARY-356 is $O(r^{1/(n-8)})$.
Thus any failure must satisfy the following widths, with $q=rp_d$
in the fixed case and $q=rp_d+\lambda$ in the whole-line cases:
$$
 |P_5|\lesssim r^{3/(n-8)},\qquad |P_6|\lesssim r^{2/(n-8)},
 \qquad |q|\lesssim r^{1+\beta}.                                 \tag{2}
$$
The widths of the first two independent entries give a factor
$r^\beta$. We show that (1) follows automatically except in the
large-$N$ estimate, where the original estimates suffice.

Keep $a=|p_0|$, $N$, $\omega=3/(n-7)$ and $\alpha=4/(n-7)$
from the audit. The part $a<C_0r$ costs $O(r^{1+\omega})$.
When the two retained entries suffice, (2) of that audit for
$N\le1$ gives $|p_i|\lesssim r^{i/L}$ for each relevant
nonconstant entry. In particular $(d-1)/L>1/(n-8)$ gives (1).
For the first row the last slot if selected also retains its
$r^{d/L}$ width. This proves the stated powers on the small-$N$
part where the pair test applies.

For the third row we must allow a third lower entry, the arbitrary
$q$. It satisfies $|q|\lesssim r^{1+\alpha}$ on every failure by
ORDINARY-356. If $a N^d\ge C r^\alpha$, the last entry is
negligible for large C. Otherwise
$$
                |p_i|\lesssim r+r^{\alpha i/d}a^{1-i/d},
                         \qquad i=h,l .
$$
This again implies (1), since $\alpha(d-1)/d>1/(n-8)$. We can
therefore use (2) and split a second time at
$aN^d=C' r^\beta$. Above this threshold we can again discard
$q$ and use the two-entry estimates. Below it the two widths
become $|p_i|\lesssim r^{\beta i/d}$. Integrating gives the
third exponent. The small-$N$ two-entry power is sufficient
since $\beta/d<1/L$.

Finally, for $N\ge1$ when only two entries need be kept, the
estimate (3) of the audit costs $O(r^{\omega+\gamma_h})$
apart from the harmless logarithm at $h=2$, with
$\gamma_1=\gamma_2=1$ and $\gamma_h=h/(2h-2)$ for $h>2$.
In the first row at $l=d$ the original independent width of
$p_d$ contributes another $r^\alpha$. For both whole-line
claims this is already sufficient. For the first row when
$P_7$ is identically zero, (2) permits using $\beta$ in place
of both $\omega,\alpha$. In all remaining cases compare
$\omega+\gamma_h+\alpha\mathbf1_{l=d}$ with $\beta+(h+l)/L$
only for pairs containing $d-1$. The first exponent is smaller
only for the two exceptions listed above. For example, at
degree 44 these are $3/37+7/12$ and $7/37+4/7$. The comparison
at $h=2$ always has strict room for the logarithm.
Every restriction on base widths after these case splits is
independent of the selected $\lambda$. This proves the claims.

## Physical cross-check

The supplementary [script](ordinary356_physical.py) checks the
prefix of ORDINARY-356 symbolically in the ordinary variable,
including arbitrary upper slots, the coefficient of the pivot
for the fourth product, and the sixth and seventh budget guard
values at zero upper slots. At twelve rational seed centers
per budget it independently expands the two end products.
It checks every active coefficient and every entry of the
derivative against the integer enclosures of the chart.
The four-point derivative is exact since the degree in each
gate coordinate is at most four. At seven the two real
factors with $\pm\sqrt\kappa$ are combined by their algebraic
half-sum and divided difference, keeping the arithmetic rational.
See [the transcript](ordinary356-physical-replay.txt) from
`python -B ordinary356_physical.py` beside the cube data and
[quartic_power_check.py](quartic_power_check.py).
The coefficient samples audit the formulas. The two-dimensional
closed-cover checks in ORDINARY-356 give the uniform conclusion.
