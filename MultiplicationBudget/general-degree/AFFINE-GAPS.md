# Fixed polynomial division separates the three open-gap tests

In the notation of [typical minimum costs](TYPICAL-COST.md), call a target
**regular** when it has a real local analytic program section at its
specified budget, with leading coefficient and translation allowed.
Our witnesses have invertible centered coefficient differential.
Regularity gives interior of $E_m$. It need not give the minimum cost
at a special point. See [real quotient lists](REAL-QUOTIENTS.md)
for simultaneous comparisons including competing divisors of the same degree.

## 1. A theorem for all fixed divisors

Take any of $(r,n)=(32,44),(44,56),(32,56)$ and put $k=n-r$.
Let $D$ be an arbitrary real polynomial of exact degree $k$ and let
$R\in\Pi_{k-1}$. Denote ordinary polynomial quotient by $\pi_D$.
The case $D=X^{12}$ is included.

**Theorem.** For **every** real $P\in\mathcal X_r$, $Q\in\mathcal X_n$,

1. $D(P+aX)+R$ is regular at the upper budget for all sufficiently
   large $|a|$. The lower cost $c(P+aX)=c(P)$ is unchanged.
2. $\pi_D(Q(X+b))$ is regular at the lower budget for all sufficiently
   large $|b|$. The upper cost $c(Q(X+b))=c(Q)$ is unchanged.

The cutoffs can be taken uniform on compact sets of input data with
the prescribed exact degrees. In each part the source remains in
its own connected component of its cost stratum. If it belongs to
an open gap, it remains in the same connected component of that gap.

**Proof.** The regular centers needed for the two statements are
$$
 C_{r,n}=X^n+X^{k+1},\qquad
 B_{r,n}=\pi_{X^k}((X+1)^n)=\sum_{i=0}^r\binom n{r-i}X^i.           \tag{1}
$$
They are certified below. Replacing $X$ by $-X$ changes the sign of
the second term of $C_{r,n}$ since $n$ is even and $k$ is even.

Put $p=\operatorname{lc}P$, $d=\operatorname{lc}D$ and
$s=|a/p|^{1/(r-1)}$. For each of the two signs,
$$
 \frac{D(sX)(P(sX)+asX)+R(sX)}{dp\,s^n}
       =X^n+\operatorname{sgn}(a/p)X^{k+1}+O(s^{-1})               \tag{2}
$$
coefficientwise. More generally one can allow a moving remainder
with $[X^i]R=o(s^{n-i})$ for each $i<k$. In particular the conclusion
holds for an affine-linear remainder rule in the coefficients of
$P+aX$.

For the other direction put $q=\operatorname{lc}Q$ and
$P_b=\pi_D(Q(X+b))$. Polynomial division commutes with nonzero
input dilation and is continuous in the dividend and the monic
divisor. Consequently
$$
 \frac{dP_b(bX)}{q b^r}
   =\pi_{D(bX)/(d b^k)}
       \left(\frac{Q(b(X+1))}{q b^n}\right)
    \longrightarrow B_{r,n}.                                      \tag{3}
$$
The convergence in (2) and (3) for fixed remainders is uniform on
the stated compact sets. Undoing the invertible input and output
changes preserves regularity. Adding a linear term and translating
the input are invertible free operations at **every** cost. They
act by homeomorphisms on the full spaces of exact degree preserving
$E_m$, hence also their closures and complements. The paths from
zero to $a$ or $b$ give the component claims. $\square$

A related consequence of (3) is that a single upper target has a
regular quotient for all sufficiently distant translates of $D$,
by translating the variable back. Both assertions permit arbitrarily
large real parameters in programs for the source or its approximants.

## 2. A simultaneous separation in the actual three target spaces

Fix **any** two real degree-12 divisors $D_1,D_2$. Write
$$
 Q_6=P,\qquad Q_7=D_1P+R_1,\qquad Q_8=D_2Q_7+R_2,
             \qquad R_1,R_2\in\Pi_{11}.                            \tag{4}
$$
The 57 coefficients of $P,R_1,R_2$ are coordinates on $\mathcal X_{56}$
with the nonzero leading condition on $P$. They are unrelated to
choices of circuit parameters. Projection to each $Q_i$ is a
surjective open linear map restricted to these degree spaces.
Moreover $\pi_{D_1}\pi_{D_2}=\pi_{D_1D_2}$, since
$\deg(D_2 R_1+R_2)<24$ with the zero polynomial allowed.

**Corollary.** Select one of the three budgets and any target there.
Within its exact cost stratum one can move it by free affine operations
in the same component and realize (4) with the other two targets
regular. The same holds inside each connected component of $H_m$.
In particular every nonempty component of a gap contributes a
nonempty **open** set in (4) with just its own gap present.

* At six, even fix both remainders. Add $aX$ to $P$ and apply (2)
  to $D_1$ and $D_1D_2$ simultaneously, with remainders $R_1$ and
  $D_2 R_1+R_2$.
* At eight, translate $Q_8$. Apply (3) to $D_2$ and $D_1D_2$
  simultaneously.
* At seven, translate $Q_7$ first to make $\pi_{D_1}Q_7$ regular.
  Next add $aX$ to this translated $Q_7$. Its lower quotient is
  unchanged. For any fixed $R_2$, (2) makes the upper target regular.

For the open-set statement take neighborhoods after the construction.
An open gap component is open in its ambient space. Remove the inverse
images of the three nowhere dense lower-cost closures
$\overline{E_{i-1,r_i}}$ for $i=6,7,8$. They are nowhere dense by
openness of the projections. Thus the following table concerns actual
**minimum** costs on open sets in all 57 coordinates.

| Joint minimum costs in (4) | Necessary and sufficient condition for a nonempty open set |
|---|---|
| $(6,7,8)$ | always |
| $(7,7,8)$ | $H_6\ne\varnothing$ |
| $(6,8,8)$ | $H_7\ne\varnothing$ |
| $(6,7,9)$ | $H_8\ne\varnothing$ |

For the first row start at a regular six-product target. Adding $aX$
preserves its regularity. Necessity in every other row follows from
(2) of [the cost note](TYPICAL-COST.md) and openness of the projections.

In particular for any fixed divisor and remainder here, a pointwise
assertion that **all** targets in a lower gap lift into an upper gap
can hold only if the lower gap is empty. The pointwise reverse
assertion for taking the quotient can hold only if the upper gap is
empty. This remains true after ignoring any nowhere dense exceptional
set in the **source** space of the indicated map. A fixed-remainder
image itself has empty interior in the upper space. In that case
use the open neighborhoods of (2) in the lower source space. The uniformity even defeats selecting a divisor and remainder
from a fixed compact family, provided the divisor keeps its degree.
This concerns the actual images, without requiring common registers.
It leaves open propagation of **nonemptiness** to other targets.

For the first pair a [moving hyperplane argument](QUOTIENT-PLANES.md)
also excludes all remainders at once at selected lower targets,
including arbitrarily large remainders depending on the quotient.

## 3. Localization of a possible upper gap

Consider monic targets, which suffice by free scaling. Define
$Z_B=(X+B)^n$. Given finitely many fixed divisors of the indicated
degrees, take $|B|$ large enough that **all** lower quotients of $Z_B$
are regular by (3). For $D=X^k$ one may take $B=1$ by (1).
If an upper gap exists, every neighborhood of $Z_B$ meets the gap in
an open set with all these lower quotients regular. Indeed for any
monic upper gap point $Y$ the path
$$
                       s^{-n}Y(s(X+B)),\qquad s>0
$$
lies in the same monic gap component and tends to $Z_B$ as
$s\longrightarrow\infty$. The component assertion follows from a
path of positive dilations and translations. Regularity of the
quotients persists near $Z_B$.

Thus proving upper coverage near this **one** power, with easy lower
quotients, would settle the upper problem. The power itself is not
asserted to have a regular inverse. A section for its quotient does
not supply twelve independent real lifts at the required upper target.

## 4. Arithmetic evidence for (1)

Use equations (1), (3) and (4) of [the cubic charts](CUBIC-LINE.md)
at the respective degrees. Replace the target by $C_{r,n}$ at the
upper degree and by
$$
                 \sigma^{-r} B_{r,n}(\sigma X-n/r)
$$
at the lower degree. This centers the quotient because its coefficient
of $X^{r-1}$ is $n$. The three choices of $\sigma$ in the order of
the pairs in §1 are $2,15/8,11/4$. The leading and next coefficient
are fixed identically, giving $31,43,55$ variable rows. Restoring
the leading and next coefficients is a smooth invertible change of
target coordinates with two additional free operations.

[Forward verification](typical_centers.py) uses the standard library
and [outward integer arithmetic](dyadic_chart.py) on the $2^{-224}$
grid. The integer lists in units of $2^{-54}$ are initial proposals.
For all six centers $z_*$, with residual $F$, a fixed preconditioner
$A$ and a closed maximum-norm box of radius $\rho=2^{-72}$, the
certificates give
$$
 \|A\|_\infty<2^{30},\quad
 \|AF(z_*)\|_\infty<2^{-132},\quad
 \sup_{\rm box}\|I-AF'\|_\infty<1/8.
$$
The squared spacing in both polar charts exceeds $1/32$ throughout.
For every change of the independent target rows by at most $2^{-104}$
the fixed Newton map has displacement from $z_*$ at most
$2^{-132}+2^{-74}+\rho/8<\rho$ on the box. It is a strict contraction.
The derivative bound gives invertibility at the zero, hence the real
analytic local inverse.

[Independent reverse verification](typical_reverse.py) uses
python-flint at 384 bits. It takes the polynomial part by coefficient
slicing, checks the centering and its inverse by rational composition,
recomputes the lower chart by reverse differentiation at six, and
uses the two actual product directions with the positive square root
at seven and eight. The printed floating summaries follow the ball
comparisons. The proof uses the comparisons. Run both scripts with
assertions enabled via `python -B typical_centers.py` and
`python -B typical_reverse.py`. [Replay](typical-replay.txt).
Neither certificate asserts that any gap exists.
