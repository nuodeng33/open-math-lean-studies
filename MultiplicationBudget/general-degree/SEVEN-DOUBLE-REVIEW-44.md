# Independent checks for the real two-position chart at degree 44

Consider the ordinary normalization
$U^4=\epsilon\nu Z+AU^2+BU+C$ with fixed real coefficients and
$\nu\ne0$, and errors $O(|\epsilon|^i)$ as in
[DOUBLE-FOUR-44](DOUBLE-FOUR-44.md). Keep the bounded prefix,
scalar, form and readout coordinates of that note, and allow every
real split in the chart. The checks support the following combined
conclusion.

* If $B\ne0$, or $B=0$ and either $A>0$ or $C\ne0$, the two
  unreduced interpolants stay bounded by
  [BOUNDED-INTERPOLANTS-44](BOUNDED-INTERPOLANTS-44.md).
* If $B=C=0,\ A<0$, divergence of the interpolants imposes the
  plane $e_3=-z$ by [EVEN-DOUBLE-44](EVEN-DOUBLE-44.md).
* If $A=B=C=0$, [the original coordinates at the fourth power](ORDINARY-X4-44.md)
  allow divergence only on the raw $(U^2)^2$ coefficient. Reduction
  puts it in the bounded old readout.

Thus the necessary label conditions of
[SPLIT-CONTACT-44](SPLIT-CONTACT-44.md) apply to **all** such fixed
tables, with no separate bound on the interpolants. In particular
the conclusions of [SPLIT-LABEL-44](SPLIT-LABEL-44.md) on the cubic
line apply in this entire chart. This does not control solutions
whose other listed coordinates are unbounded. The normalization
$U^4=Z$ for $Q=X^4$ has its own hypotheses and is unnecessary for
this implication.

## 1. Retaining the old $T$ readouts

The calculation in [the independent script](seven_double_review44.py)
uses a rank-four free module over the polynomial ring in $Z$.
It multiplies each pair by Horner evaluation modulo the quartic and
forms the final product directly. It imports no other project code.
The first calculation retains an arbitrary table, both old terms
$\alpha_i T,\beta_i H$ and independent reduced lower entries.

In the flat limit of SPLIT-CONTACT-44 §5 write
$\phi=d+xU+yU^2$, and write the raw $Z$ mixed entries of the two
interpolants as $m_i U+n_i U^2$. At the linear order of that
section put
$$
     \widetilde m_i=m_i+\alpha_i j,\qquad
     \widetilde n_i=n_i+\alpha_i b ,
$$
where $j,b$ are the $ZU,ZU^2$ entries of $T$.
Before dividing by the shared small scale, the four linear terms are

| Slot | Contribution |
|---:|---|
| 21 | $\widetilde m_0+\widetilde m_1-2\epsilon x$ |
| 22 | $\widetilde n_0+\widetilde n_1-2\epsilon y$ |
| 11 | $-2(x[U^2]C_0+y[U]C_0)$ |
| 7 | $x(\widetilde n_1-\widetilde n_0)+y(\widetilde m_1-\widetilde m_0)$ |

The pure changes of the positive blocks do not enter these four
projections at this order. The two corrections must be retained
until $E_0^*=0$ is proved. If $E_0^*$ has a nonzero active coordinate,
the correction is confined to that coordinate, so the argument on
the other coordinate is unchanged. In particular (9) first gives
$\zeta=0$, and (10) then gives zero for both **corrected** vectors.
The next argument only uses the transverse estimate on the raw
ones and $n\to0$. Once $E_0^*=0$ has been obtained the raw and
corrected limits agree. The position identities throughout apply
to the raw entries.

For the nonflat case the calculation checks both active choices,
including the zero first-order transverse $Z^2$ entry and cubic
entries. With $v_0=(3c-2d)/4$ and $J=-d/3$, the $WZ^3$ entry
at endpoint $i$ has linear coefficient
$2v_0+(-1)^iJ+d-ic$. The corresponding transverse $Z$ entry
apart from its interpolant is
$b_*((-1)^icv_0+J(d-ic))$. These give the sign of the slope
in (7) there. The resulting label test reduces in the original
quartic algebra as well, including the moving-table term in the
shifted $U^2$ basis.

## 2. Two small quantities at the even double zero

In the even calculation the upper errors in the prefix have
independent entries $D_2,D_3,D_5$ of orders $7,7,6$. The two
constant-block $U^2$ entries are represented by $M\pm P/\epsilon$
in the code. Thus $M=\bar l$, $P=\epsilon L$ in EVEN-DOUBLE-44.
This retains terms where a small table coefficient meets a large
entry. The full product after division by $\kappa$ is multiplied
by $\epsilon^2$ to remove all negative powers. The code includes
arbitrary final $H,T$ readouts.

The intermediate tests assign a pair of orders in $\rho$ and
$X+\tau/\rho$, with $\tau=|\epsilon|$ and $\rho=|L|^{-1}$.
They check all monomials after the indicated subtractions, using
$s_1=-s_0+(s_0+s_1)$ in the notation of that note. In particular
the residuals in rows 9, 18 and 10 are respectively
$$
 O\big(\rho^2(X+\tau/\rho)\big),\qquad
 O(X+\tau/\rho),\qquad O(X+\tau/\rho)
$$
after subtracting $f_0s_1+f_1s_0$, $2\bar l$ and
$L(f_1-f_0+A(x_1-x_0))$. The improvement on $\bar l$ from row
18 is used only for the last row. The estimate from row 9 requires
$z\ne0$, since it uses $|s_0|\asymp\rho$.

In the final tests the two orders are in $\rho$ and $\tau/\rho$.
The script gives the remainders
$$
 \begin{array}{c|l|c}
  \text{slot}&\text{terms retained}&\text{remainder}\\ \hline
 21&m_0+m_1-2\epsilon s_0&O(\tau\rho^2)\\
 22&n_0+n_1-2\epsilon L&O(\tau)\\
 7&L(m_1-m_0)+s_0(n_1-n_0)&O(\tau\rho)
 \end{array}
$$
with the notation for full factor coefficients in EVEN-DOUBLE-44.
The estimates only use $\tau/\rho=O(1)$ and allow this ratio
to tend to zero. At the two limiting poles the numbers
$q=(1/2-\theta)^{-1}$ satisfy $q^2-2q-2=0$, so their sum is
two. Together with $2Ls_0\to-z$ this gives $e_3=-z$.

Run `python -B seven_double_review44.py` with python-flint
and assertions enabled. See the [exact transcript](seven-double-review44.txt).
The coefficient checks supplement the limiting and real interpolation
arguments in the accompanying notes.
