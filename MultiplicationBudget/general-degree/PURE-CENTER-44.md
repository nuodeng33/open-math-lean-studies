# Regular real neighborhoods of eleventh powers at seven products

We work with degree exactly 44 in ordinary real coefficient space.
All intermediate products below have degree at most 44. The
two degree-24 products used at gates five and six may depend on
the target.

## 1. Statement

Put
$$
       Q=X^4+aX^2+bX+c,\qquad E=\langle1,X,X^2,X^4\rangle,
       \qquad \rho=\max\{|a|^{1/2},|b|^{1/3},|c|^{1/4}\}.
$$
For **every** $\rho>0$ and $e\in E$, seven real nonscalar products
suffice on an open neighborhood of $Q^{11}+e$.
The program weights admit a real analytic local choice in all 45
coefficients there. More explicitly, a monic $Y$ with $Y_{43}=0$
admits such a local choice if
$$
      |[X^j]\big(Y-Q^{11}\big)|\le 2^{-288}\rho^{44-j}
                  \qquad (j=3,5,6,\ldots,42).                       \tag{1}
$$
The four missing entries are unrestricted. In particular no root
multiplicity or real factorization condition on $Q$ is needed.

At $Q=X^4$ each $X^{44}+e$ is exactly attainable. On a whole
neighborhood even a locally bounded choice is impossible. For a
direct argument, on the centered monic slice add $e$ to a generic
dilated target. At a fixed positive dilation use generic nearby
targets and compactness of any proposed common weight box. The
first two registers in the resulting limit must span $E$ together
with $1,X$, by [the fixed-scale argument](HEIGHT-SLICES-44.md)
and [the second-gate identity](LOW-SELECTION-67.md). As the target
tends to $X^{44}+e$, these first two degrees persist by the same
limit argument, so triangular removal of $e$ has bounded cost in
the weights on a subsequence. This would contradict the
[generic seven-product divergence](WEIGHTED-LIFTS.md) at the
monomial. Section 4 gives the details.

For general non-centered or nonmonic quartics, a fixed translation
and a leading coefficient normalization are free and invertible.
The readout convention here is in the centered coordinates.
A quartic is exceptional precisely when it is a scalar multiple
of the fourth power of a real linear polynomial. Unbounded
parameters are allowed in the real density problem, so the
statement at the exceptional centers does not decide $d(7)$.

## 2. A physical cover of five faces

Scale and reflect the input so that
$(A,B,C)=(-a\sigma^2,-b\sigma^3,-c\sigma^4)$ has maximum
absolute coordinate one and $B\ge0$, with $|\sigma|=1/\rho$.
On each square take the additional fixed scale $s$ specified by
[the records](pure-center44.txt). In the ordinary variables
$$
 U=s\sigma X,\qquad Z=(s\sigma)^4 Q(X),\qquad
 U^4=Z+s^2 A U^2+s^3 B U+s^4 C .                                 \tag{2}
$$
The coefficient of $Z$ in (2) is exactly one. Each record gives
a square in the remaining coordinates of $(A,B,C)$, a positive
dyadic scale $s$, and a proposed starting vector. All squares are
closed, including edges where the input quartic has multiple roots.

| Face | Squares |
|---|---:|
| $C=1$ | 161 |
| $C=-1$ | 1,034 |
| $B=1$ | 6,499 |
| $A=1$ | 3,149 |
| $A=-1$ | 4,196 |
| **Total** | **15,039** |

The [dyadic verifier](SOLID-44.md) checks both the partition
and the implicit equations on every point of every square.
Its two-parameter polynomial predictor has total degree 14.
A matrix polynomial of degree four preconditions the 36 active
equations, keeping the signs of all coefficients through degree
18 in the linear defect. The remaining nonlinear terms have
a positive majorant in the 36 independent error radii.
Strict inclusion gives a real zero with invertible derivative,
using the complex polydisk argument in that note. The fourth
product denominator and the real split are guarded separately.

Here are the bounds used below in real units, with $W=2^{96}$.
Writing $R_*$ for the entrywise absolute majorant on the
preconditioner, $L_*$ for the linear defect bound, $N(r)$ for
the nonlinear part and $b_*$ for the absolute residual bound,
the accepted radii satisfy
$$
 \begin{gathered}
   R_*(b_*+N(r))+L_*r\le q\,r,\qquad q\le0.999945007,\\
   |h|,\ |v|,\ \kappa\ge10^{-6},\qquad
   r_j\ge 7500000000/W>2^{-64},\qquad
   (R_*)_{ij}\le 2^{30},\qquad 0<s\le3.                            \tag{3}
 \end{gathered}
$$
See [the full transcript](solid44-replay.txt) for the ratio and
guard margins. The radius lower bound follows because at least
one enlargement is required for acceptance. The inverse majorant
has cap $2^{126}$ on the $1/W$ grid. The largest scale numerator
is 48 in units of $1/16$.

[The arithmetic check](solid44_radius.py) reads that transcript
and the dyadic input file, then verifies the inequalities used
in §3 over the rationals. See [its short output](solid44-radius-replay.txt).
This last step does not replace the full partition and inclusion run.
The [independent algebra checks](solid44-test-replay.txt)
include [differentiation in the symbolic quotient](pure_symbolic.py),
a [direct ordinary-variable test](pure_physical.py), and all
1,296 signed matrix convolutions on three selected rows.

## 3. From strict inclusion to (1)

Keep the frame fixed and set drops two and three to zero. Write
$\varepsilon=2^{-184}$. Allow a change of magnitude at most
$\varepsilon$ in **every** one of the 36 active slots and in
the slot at drop five. In the box map the 36 direct changes cost
at most $36\cdot2^{30}\varepsilon$ in any one coordinate,
which is less than $2^{-84}r_i$ by (3).

For $D_5$ at drop five the sole changes in the two intermediate
registers are additions of $D_5/4$ in $H_3$ and $T_7$. The guard
becomes $77hv/9+D_5/4$ and remains nonzero. Each of those two
slots already contains a quadratic term in $h,v$ with absolute
coefficient at least $1/3$. Its positive majorant for the degree
at least two in the error variables contains $r_hr_v/3$.
Thus the new constant term has magnitude at most
$\ell=2^{-56}$ times that quadratic contribution.

To see the joint bound, expand the product formulas before
combining signs. Each nominal product contains at most four
occurrences of $H,T$ combined, since each of the two final
factors contains at most two. For a nonempty subset of occurrences
take a new constant term instead of the old slot. Replacing each
such constant by $\ell$ times the old quadratic contribution
bounds the resulting absolute sum by
$((1+\ell)^4-1)N(r)$. Indeed every replaced term has degree
at least two in the positive calculation, and slot reductions
have already been included with absolute coefficients. Rounding
up preserves this bound. No change of predictor or preconditioner
is necessary. By (3) the perturbed ratio is at most
$$
           q\,(1+\ell)^4+2^{-84}<1 .
$$
The bound holds on the complex box, so the fixed point still
gives a regular inverse. It is enough to bound the perturbed
map itself, without estimating the perturbed derivative separately.

To apply this to ordinary coefficients first take $\rho=1$
by dilation. Subtract a free readout and write $Y=Q^{11}+P$
with all coefficients of $P$ at most $\eta=2^{-288}$ and
$\deg P\le42$. Match the top two slots using
$$
                \widehat Q=Q+(P_{42} X^2+P_{41} X)/11 .
$$
Then $Y-\widehat Q^{11}$ has degree at most 40 and
$\rho(\widehat Q)\ge8/9$. For the square of $\widehat Q$
the scale $\tau=s\sigma$ has $|\tau|\le27/8$.
Use (2) for $\widehat Q$. The absolute coefficient sum of
$U^j$ in the slot basis is at most $5^j$, by induction from
$$
            1+9\cdot5^2+27\cdot5+81<5^4 .
$$
A power of $Z$ costs one. The contribution of $\tau^{44}P(U/\tau)$
is bounded by
$$
  \eta\sum_{j=0}^{42} |\tau|^{44-j}5^j
  \le \eta\,5^{44}\frac{(27/40)^2}{1-27/40}<2\eta\,5^{44}.
$$
Write $\tau^4 Q(U/\tau)=Z+V$. Before slot reduction the
absolute coefficient sum of $V$ at $U$-weight five is at most
$(25|\tau|^2+5|\tau|^3)\eta/11<48\eta$.
Consequently the total change from $Z^{11}$ is bounded by
$$
                  2\eta\,5^{44}+(1+48\eta)^{11}-1<2^{-184}.
$$
This proves (1), since the high slots are matched and the
implicit inversion uses no division by a zero pivot. With
the two matched slots allowed to vary again, the top block
in the derivative is an identity. Four readouts, translation
and the leading multiplier restore the full coefficient space.
At a fixed target all changes of frame can be kept fixed in
this local inversion.

## 4. Bounds on weights and the remaining density question

Here are details of the exceptional case. Fix $e\in E$ and
choose a centered monic $P$ in the open region in (1) for
which the generic weight lower bound of WEIGHTED-LIFTS holds.
Such choices exist by taking an open neighborhood including
the leading coefficient and translation and selecting a generic
point there. Removing a fixed shift and leading multiplier
changes the weight estimate on $s^{44}P(X/s)$ by at most a
fixed factor since the shift after dilation is $O(s)$.

Suppose a fixed compact box of raw weights sufficed for every
target near $X^{44}+e$. Choose $s_j\downarrow0$ and center and
normalize generic approximants to $s_j^{44}P(X/s_j)+e$ for each
fixed $s_j$. Compactness gives limiting programs in the same
weight box at these exact targets. Each is a limit of the
generic history. Select a subsequence of these programs
converging to a program at $X^{44}+e$. By taking a diagonal
sequence it too is a limit of the generic history. At these
limits gates one and two retain degrees two and four and the
quartic has no cubic term, as in
[LOW-SELECTION-67 §1](LOW-SELECTION-67.md). Their span with
$1,X$ is $E$. The leading coefficients at both gates stay
separated from zero on the convergent subsequence. Subtracting
$e$ by triangular readout therefore has bounded weight cost.
The result would give bounded programs for the dilates of
$P$, contradicting the lower bound. This also rules out one
common weight box for arbitrarily accurate same-degree
approximation on an entire neighborhood, by compactness.

At every positive $\rho$ the open chart neighborhoods of (1)
contain the signed directions of [the three height estimates](HEIGHT-SLICES-44.md)
after normalization. For the whole set in (1) with $\rho>0$,
the normalized shapes of that paper form a compact set. To see
this use $\rho=1$ and remove the free readout. The first three
entries $11a,11b,11c+55a^2$ cannot simultaneously be small on
the shape surface, even after a perturbation in (1). If either
$|a|$ or $|b|$ is at least $1/11$, the corresponding coefficient
has magnitude at least one before perturbation. Otherwise
$|c|=1$ and $|11c+55a^2|>10$. The normalization by $M$ is
therefore continuous on a compact set bounded away from zero.
The upper and worst-case lower estimates in that paper apply
for bounded unscaled readouts. At every sufficiently small
prescribed distance $\delta$ the worst minimum weight cap
over (1), with a fixed positive bound on the readouts, is
of order $\delta^{-2/95}$. Indeed the positive scale $M$
is at least a constant times $\sqrt\delta$ on this set, and
the matching lower bound uses its drop-two directions.

Finally $X^{44}+E$ consists of attainable targets with
[ordinary volume density one](ORDINARY-356.md) of regular
programs. Density at every degree-44 target is equivalent
to the monomial being interior to the same-degree closure,
by invertible weighted dilation. The estimates above do not
give that last inclusion.
