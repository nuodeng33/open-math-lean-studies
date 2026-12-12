# O8 — disjoint limiting supports at unequal scales

Use the original simultaneous logistic update, at fixed finite
width and in one of the ranges
\[
 L=4,\quad 0<\varepsilon<28/55,\qquad
 L=5,\quad 0<\varepsilon<110/239,\qquad
 L=6,\quad 0<\varepsilon<16/37
\]
After the last training death let there
be exactly two surviving units. For a convergent pair put
$z_{ji}=[u_j\cdot x_i]_+$ and
\[
 Q=\frac{\eta}{4}\sum_i\omega_i z_{\cdot i,*}z_{\cdot i,*}^{\top},
             \qquad \sigma=q_-\le\theta=q_+
\]
at the endpoint, using the data and notation of
[the spectral proof](CONVERGENT-PAIR-CURVATURE.md).

**Theorem.** Fix $0<\delta<1/4$. For all sufficiently small
fixed positive steps, under any absolutely continuous initialization,
the event of convergence to finite parameters with exactly two
survivors and
\[
                      Q_{12}=0,\qquad \theta\le1-\delta         \tag{1}
\]
is null. This includes $\sigma=0$. There is no bound on the ratio
of the positive eigenvalues, initial radius, or negative gate depths.
The step bound can depend on the fixed data, width and $\delta$.

The comparable case is [§5 of the comparable-scales proof](COMPARABLE-PAIR-SCALES.md#5-disjoint-supports-below-curvature-one).
The new case has two separated rates. A readout may decay at a rate
determined by the other row through a training gate which vanishes
at the endpoint. We separate the row supplying that term from the
one receiving it. In particular a row with much larger diagonal
curvature may have a very slowly decaying readout. Sections 6–7
control the mask counts in this case.

We use classical arguments at the actual fixed step throughout.
Constants $C,k>0$ in estimates can change with each use and depend
on the data and $\delta$. They can also depend on a fixed auxiliary
cutoff once chosen. They are uniform in the ratio of the scales
subject to the bounds specified below. Write $o_n(1)$ for errors
tending to zero in time at a fixed step and endpoint. Finite
multipliers depending on the endpoint are harmless in such errors.
Tail starts need not be uniform.

## 1. A dominant readout with fixed sign

Discard finite-time gate and readout zeros by
[finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md).
Survivors have nonempty masks at every step. As in §1 of the
spectral proof, convergence implies zero limiting readouts,
vanishing logits and balance of both hidden rows. Since all
weights are positive, the strict active sets at the limit are
disjoint. Call the row with $Q_{jj}=\sigma$ slow and the row
with $Q_{jj}=\theta$ fast. These names refer to diagonal
curvatures. Put
\[
      p=\sigma+\eta,\qquad p_{\rm slow}=p,\quad p_{\rm fast}=\theta.
\]
We can require
\[
                          p/\theta\le\epsilon_0               \tag{2}
\]
for an arbitrarily small fixed $\epsilon_0>0$. Otherwise either
$\sigma\ge\epsilon_0\theta/2$ and the comparable result applies,
or $\theta\le2\eta/\epsilon_0$ and the limiting activations are
bounded by $2\sqrt{2/(\epsilon_0\omega_*)}$, with
$\omega_*=\min_i\omega_i$. Use [the bounded zero-overlap result](ZERO-OVERLAP-BOUNDED-PAIR.md)
with a unit of slack in that bound. This also covers $\theta=0$.
We choose the final step bound after fixing $\epsilon_0$.

Write $A_j=|a_j|$, $a=(a_1,a_2)$, $A=\|a\|$,
$w_j=u_j-u_{j,*}$, and $H_j(u)=\sum_i\omega_i y_i[u\cdot x_i]_+/2$.
We claim that on a tail there is a row $d$, called the dominant
row, with fixed strict sign and
\[
 \begin{split}
 A_d&\asymp A,\qquad
 A_{n+l}\le C e^{-k p_d l} A_n,\qquad
  A_{d,n+1}/A_{d,n}=1+O(p_d),\\
 \|w_{j,n}\|&\le C\eta\sum_{i\ge n}A_{j,i}
                       \le C(\eta/p_d) A_n .                  \tag{3}
 \end{split}
\]
In addition $A_{d,n+1}/A_{d,n}\ge k>0$.

For clarity, the Taylor identities used below are
$a'=(I-Q)a+\eta H+e$ with $\|e\|=o_n(A)$, and the hidden
increment of row $j$ equals $\eta a_j$ times its masked
half-gradient plus $o_n(\eta A_j)$. These follow from
the sigmoid at zero as in §1 of the spectral proof. The
Lipschitz bound on each $H_j$ and the equilibrium $H_j(u_{j,*})=0$
give $|H_j|\le C\|w_j\|$ uniformly in the endpoint.

Here are details at both ends of the slow curvature range.
Take a sufficiently large fixed $K$ from the inverse curvature
drift estimate of [the separated proof, §1](SEPARATED-PAIR-SCALES.md#1-uniform-drift-in-inverse-curvature-coordinates).
For $\sigma\ge K\eta$ this estimate applies unchanged with
$Q$ diagonal. Indeed $\|I-Q\|=1-\sigma$, and it gives
$A_{n+l}\le C(1-\sigma/2)^l A_n$ and
\[
        a'=(I-Q)a+O(\eta^2 A/\sigma).
\]
Both multipliers are positive with gap $\theta-\sigma\ge\theta/2$.
For the ratio of the slow to fast magnitudes the lower comparison
is
\[
      z'\ge\frac{(1-\sigma)z-C\eta^2(1+z)/\sigma}
                     {1-\theta+C\eta^2(1+z)/\sigma}.
\]
On $[h,1/h]$, $h=C'\eta^2/(\sigma\theta)$ with $C'$ large,
it grows by a factor at least $1+k\theta$ since
$(1+z)^2/z\le4/h$. The upper exit persists by monotonicity.
Consequently one coordinate dominates throughout a tail.
Its signed multiplier is $1-Q_{dd}+O(\eta^2/\sigma)$,
positive and at most $1-Q_{dd}/2$ by the choices of $K$,
$\epsilon_0$ and the step. This gives (3).

For $\sigma<K\eta$ use [the drift without an inverse and the two cones](NEARLY-SINGULAR-PAIR.md#1-a-tail-inequality-valid-at-zero-minimum-eigenvalue).
For clarity, with $h=\eta H$, $F=a\cdot h-a^\top Q a/2$,
$d_a=a'-a=-Qa+h+e$, $\|e\|=o_n(A)$, the block estimate there
uses $1-\theta/2$ as a lower bound on the coefficient of
$\|d_a\|^2$. This is at least $1/2$ throughout (1).
The same proof gives on a tail
\[
     A^2+\|w\|^2\le C(-F)/\eta,\qquad
                   -F_{n+l}\le C e^{-k\eta l}(-F_n).
\]
Writing $x=a_{\rm slow}$, $y=a_{\rm fast}$,
$R^2=x^2+\|w\|^2$, $\nu=\eta/\theta$, the comparison of
$|y|/R$ uses
\[
 |R'-R|\le C\eta(R+|y|),\qquad
 |y'-(1-\theta)y|\le C\eta(R+|y|).
\]
Its increasing upper comparison is below $(1-\theta/2)|y|/R$
on $[C'\nu,1/(C'\nu)]$, for large $C'$ and sufficiently small
$\epsilon_0$. Either $R\le C'\nu|y|$ on a tail or
$|y|\le C'\nu R$ there. In the first case the ratio of $y$ is
$1-\theta+O(\eta^2/\theta)$, so positive by (1) and small step.
In the second case
$kR^2\le-F/\eta\le C(|x|R+\nu R^2)$, so $|x|\asymp R$,
$x'/x=1+O(\eta)$, and the drift gives exponential decay at
rate at least $k\eta$. These are (3), since here $p\asymp\eta$.
The hidden bounds in (3) follow by summation of the actual
increments. Neither argument used positive overlap.

## 2. The possible forcing from the dominant row

Call the other row $o$. A contact is an input tied at the
limit for $d$ and strictly active at the limit for $o$.
Set $s_d=\operatorname{sgn} a_d$ on the tail and put
\[
   \mathcal B_n=\frac12\sum_i\omega_i z_{oi,*}
                         \tanh(A_{d,n}z_{di,n}/2)\ge0 .
\]
Before requiring a sign for $o$, its scalar update has the form
\[
 a_o'=(1-Q_{oo})a_o+\eta H_o(u_o)-s_d\eta\mathcal B_n
              +o_n(|a_o|)+\eta o_n(\|w_o\|).                  \tag{4}
\]
This is [the separate forcing identity](ZERO-OVERLAP-BOUNDED-PAIR.md#a-row-at-a-reversal).
Integrate the scalar sigmoid derivative with the other row
held fixed. The coefficient of $a_o$ tends to $1-Q_{oo}$.
At zero readout replace the gates multiplying the other
row's hyperbolic tangent by their limiting heights. The
resulting error is at most $o_n(1)\eta\|w_o\|$ because that
row's logits tend to zero. In particular $|H_o|\le C\|w_o\|$.

### Geometry and eventual masks of row $d$

Only the fixed sign of $d$ is needed for its own mask
classification. If its strict set is empty, all its training
activations tend to zero. Its mask stabilizes by
[the origin argument](ALL-DIVERSITY-ORIGIN-MASKS.md) and
[the face argument](BOUNDED-OFFSETS-AND-DIAGONAL.md#51-all-nonzero-supporting-boundary-endpoints-have-eventually-constant-masks).
These use the fixed sign, convergence and the vanishing
joint logits. Otherwise use the classification in
[the zero-overlap proof, §§2 and 4](ZERO-OVERLAP-BOUNDED-PAIR.md).
A changing mask at fixed sign requires one of its five
single-tie rows or initially the exceptional slope at
$(10,-1,-3)$, with one recurring gate. The exceptional case is
impossible for $d$. An exit from the neutral side has overshoot
$o_n(\eta A_d)$, the next step restores at least $k\eta A_d$
by (3), and future adverse motion is $o_n(\eta A_d)$ by
summation at fixed $p_d>0$.

Every candidate for a changing row has strict positive
activations at $(0,1)$ and $(L,1)$ in grid coordinates.
**None of its ties can be strict positive in a disjoint
balanced row.** Indeed a balanced nonempty strict set requires
position coefficient greater than coin coefficient by the
mirror argument there. Disjointness forces the whole bottom
edge nonpositive, hence the coin coefficient strictly positive.
All the ties in question have $p_i<L,\ c_i-1\le L-p_i$,
so have preactivation strictly below that at $(L,1)$ in the
disjoint row. This includes both ties of the exceptional ray.
The statement is immediate for an empty strict set. Consequently
a changing dominant row gives $\mathcal B=0$ on a tail.
An eventually fixed mask of $d$ has fixed contact bits.

### Rates of a fixed dominant row

Let $w$ denote here the oriented half-gradient on this
fixed mask, $b=\|w\|>0$, and $D=-w\cdot w_d/b$, where $w_d$
is the displacement of row $d$. The oriented gradient is the
masked half-gradient multiplied by $s_d$. By the separator and
liveness its norm is bounded away from zero. The equations are
\[
 \binom{A_d'}{D'}=
 \begin{pmatrix}1-Q_{dd}&-\eta b\\-\eta b&1\end{pmatrix}
 \binom{A_d}{D}+o_n(A_d).
\]
Indeed (3) controls $D$, and disjointness gives a readout error
$o_n(A)=o_n(A_d)$ at the full diagonal linearization.
At fixed parameters the contracting eigenvalue is
\[
 r_d=1-\tfrac12\big(Q_{dd}+\sqrt{Q_{dd}^2+4\eta^2 b^2}\big),
 \qquad k\le r_d<1,\qquad 1-r_d\asymp p_d .
\]
The other eigenvalue exceeds one. Its projection is $o_n(A_d)$
by backward summation with (3), so the direction tends to
the contracting line. It follows that
\[
 A_d'/A_d\longrightarrow r_d,\qquad
                w_d/A_d\longrightarrow-\eta w/(1-r_d).       \tag{5}
\]
The second assertion follows by summing the hidden increments,
using the fixed-step exponential bound (3) for domination.

### Scalar reduction, including a zero strict row

Fix $r_0=1-k_0p_d$ with small $k_0>0$ depending only on
the decay constants in (3). It can be chosen so that
$A_{n+l}\le C r_0^l A_n$ and, in the fixed case, $r_d<r_0$.
Let
\[
        V_n=\sup_{l\ge0}r_0^{-l} A_{o,n+l}<\infty .
\]
Then $\|w_{o,n+l}\|\le C(\eta/p_d)r_0^l V_n$.
We have either $\mathcal B=0$ eventually or a fixed dominant
mask and a positive path constant $\beta$ with
\[
  B_n^*=\beta A_{d,n}^{m},\quad m\in\{2,4\},\qquad
  \mathcal B_n=(1+o_n(1)) B_n^*+o_n(V_n),\qquad
  B_{n+1}^*/B_n^*\to r_d^m .                                \tag{6}
\]
When $\mathcal B=0$ take $B^*=0$. The little-oh terms here may
depend on the fixed step and endpoint, including the normalization
of the forcing.

Indeed the only nonzero terms of $\mathcal B$ on a tail are
the active contacts of the fixed mask. If some has
$w\cdot x_i\ne0$, its projection must be negative by (5).
Taylor expansion and (5) give (6) with $m=2$ and a positive
coefficient. At a contact of a row with nonempty strict set
the fixed projected gradient is nonzero by the sign checks in
[§2 of the zero-overlap argument](ZERO-OVERLAP-BOUNDED-PAIR.md#2-which-limiting-ties-can-see-the-other-strict-set).
In particular the length-four persistent ray has nonzero
projections on either fixed top bit. Thus a nonempty list of
active contacts all perpendicular to $w$ requires that the
strict set of $d$ be empty.

In this last case, on such an input $i$, the hidden projection
increment is
\[
 \Delta(u_d\cdot x_i)=-\eta(\gamma_i+o_n(1)) A_d^3
                                +O_{\rm path}(\eta A_d A_o),
\quad
 \gamma_i=\tfrac14\sum_{l\ {\rm active\ on}\ d}
      \omega_l(x_i\cdot x_l)\frac{-\eta\,w\cdot x_l}{1-r_d}>0 .
\]
This uses (5), the derivative of the sigmoid at zero and the
Lipschitz bound on the other logit contribution at this fixed
endpoint. Each active $w\cdot x_l\le0$ by (5), at least one
strictly since $w\ne0$ belongs to the span of the active inputs.
All input products are positive. Sum into the future. The cubic
part gives $(\eta\gamma_i/(1-r_d^3)+o_n(1))A_d^3$ for the gate
height, and the summed remainder is $O_{\rm path}(A_d V_n)$
by (3) and the definition of $V_n$. Substitution in
$\mathcal B$ yields (6) with $m=4$ and an additional
$O_{\rm path}(A_d^2 V_n)=o_n(V_n)$. There is no assumption
that this latter error is already small compared with $B_n^*$.

## 3. Direction of the forcing and sign of the other readout

Put $\nu=\eta/\theta$. From (4),(6) and the bound on $w_o$,
after a late reset,
\[
 a_{o,i+1}=(1-Q_{oo})a_{o,i}
       -s_d\eta(1+o_i(1))B_i^*+E_i,\qquad
 |E_{n+l}|\le C(\eta^2/p_d)r_0^l V_n .                       \tag{7}
\]
Here $V_{n+l}\le r_0^l V_n$, and we can bound any vanishing
time coefficient by the appropriate positive constant at
fixed step. We consider two directions.

**Dominant slow row.** The homogeneous multiplier $1-\theta$
is smaller than $r_0$ by at least $\theta/2$ for sufficiently
small (2). Forward convolution, using $B_{n+l}^*\le C r_0^l B_n^*$
in the nonzero case by (3), gives
\[
       V_n\le C\big(A_{o,n}+\nu B_n^*\big)
                      +C\frac{\eta^2}{p\theta}V_n .
\]
The last coefficient is small by (2) since $\eta\le p$.
Thus
\[
 a_o'=(1-\theta+O(\eta^2/p))a_o
                 -s_d\eta(1+O(\eta^2/(p\theta)))B^* .         \tag{8}
\]
The error split is valid on each step by the bound on $V_n$.
The first coefficient belongs to $[\delta/2,1-\theta/2]$
by (1),(2) and small step. If $B^*=0$, the sign is fixed
and $A_{o,n+l}\le e^{-\theta l/2} A_{o,n}$.
If $B^*>0$, define $J=\nu B^*$ and divide (8) by $J'$.
The scalar $s_d a_o/J$ has an update with positive multiplier
at most $1-k\theta$ and additive term between $-C\theta$
and $-k\theta$. Indeed $J'/J\to r_d^m=1-O(p)$.
Iteration from any late state gives
\[
              \operatorname{sgn}a_o=-s_d,\qquad A_o\asymp J .
                                                               \tag{9}
\]
For the lower bound on $A_o/J$, the multiplier is also at
least $1-C\theta$ and uniformly positive. Products over
$\lceil1/\theta\rceil$ steps are bounded below, so after
entry into negative values the last such number of forcing
terms contribute at least a positive constant.

**Dominant fast row.** Now $r_0<1-\sigma$ with gap at least
$k\theta$ by (2). Sum (7) backwards after dividing by powers
of $1-\sigma$, allowing $\sigma=0$. The terminal term tends
to zero since $A_{o,n+l}\le V_n r_0^l$. This gives
\[
              V_n\le C\nu B_n^*+C(\eta/\theta)^2 V_n .
\]
In detail the solution for $a_{o,n}$ is
\[
 \sum_{l\ge0}(1-\sigma)^{-l-1}
            \big(s_d\eta(1+o_{n+l}(1))B_{n+l}^*-E_{n+l}\big).
\]
For a start shifted by $j$, the bounds on $B_{n+j}^*$ and
$V_{n+j}$ supply the factor $r_0^j$ needed to take the
supremum. If $B^*=0$, absorption contradicts a nonzero readout.
Otherwise $d$ is fixed in mask and has nonempty strict set.
Here $m=2$ and $B_{n+l}^*/B_n^*$ tends to $r_d^{2l}$ at
fixed parameters. The positive terms of the backward series
after multiplication by $s_d$ contribute at least $k\nu B_n^*$
by just the first $\lceil1/\theta\rceil$ steps. Indeed
$r_d\ge\delta/2$, $1-r_d=O(\theta)$ and the same lower
product bound as in (9) applies. The error contributes at
most $C\nu^2 V_n\le C'\nu^3 B_n^*$. Hence
\[
             \operatorname{sgn}a_o=s_d,\qquad A_o\asymp J,
                                    \qquad J=\nu B^*.        \tag{10}
\]

In the forced cases (9)–(10) we consequently have
\[
  \mathcal B=(1+o_n(1))B^*,\quad V_n\le C A_{o,n},\quad
  \|w_o\|\le C(\eta/p_d) A_o,\qquad
  J'/J\to r=r_d^m,\quad \Delta=1-r\asymp p_d,\quad r\ge k .
                                                               \tag{11}
\]
Also $A_o'/A_o\ge k$ eventually, using $A_o\asymp J$ at
both states and $J'/J\ge k$ in (9) and (10). This handles
the subtraction by the forcing in the forward step of (10).
In the unforced case the lower bound follows from (8).

The classification of Section 2 now applies to row $o$ too.
Its sign is fixed. If its strict set is empty use the origin
and face arguments. Otherwise the exceptional zero slope
is excluded by the positive lower ratio and the individual
future bounds just proved. In all cases at most one row can
have a changing mask since any changing row is strictly
active at $(0,1)$. If both masks stabilize use
[fixed-mask nullity, Theorem 5](ZERO-DIVERSITY-FINITE-DECISION.md#52-any-finite-limit-with-an-eventual-nonempty-fixed-mask-has-a-null-basin).

Thus it suffices to consider a single switching row with one
of the fractions
\[
       1/10,\quad 1/2,\quad 2/3,\quad 9/10,\quad 1/18 .
\]
It is either **unforced** or **forced** in the following precise
sense. A changing dominant row is unforced at its own scale
because the error in its readout equation from the other row
is $o_n(A_d)$ by (3) and disjointness. It gives zero forcing
into the other row, so it must be dominant slow by Section 3.
A changing other row with $B^*=0$ is unforced by (4),(8).
All remaining switching rows satisfy (11). For each unforced
switching row with diagonal curvature $q$, put $s=q+\eta$.
It has a future bound $A_{j,n+l}\le C e^{-ksl} A_{j,n}$,
displacement $\|w_j\|\le C\eta A_j/s$ and a positive readout
ratio bounded away from zero, by (3) or (8) and summation.

## 4. The rate on the switching row

Use $A,D,Z$ in Sections 4–7 for quantities of the switching
row only. Denote its diagonal curvature by $q$ and use
$e=X/\|X\|$, $\tau=\omega_X\|X\|/2$ on its changing input.
Its oriented half-gradients have the form
$w+\tau c_Z e$, $w\perp e$, $c_Z=\alpha-\mathbf1_{\{Z>0\}}$,
$b=\|w\|>2\tau$ by the
[five-row geometry](TWO-BOUNDED-OVERLAP.md#1-classification-before-volume-estimates).
Write $v$ for the hidden displacement, $D=-w\cdot v/b$,
$Z=e\cdot v$, $Y=(A,D)^\top$ and $e_1=(1,0)^\top$.
Set
\[
           P=\begin{pmatrix}1-q&-\eta b\\-\eta b&1\end{pmatrix}.
\]
For an unforced row put $J=0$ and $f=0$. In the forced cases
use $J,r,\Delta$ of (11), $\chi=\operatorname{sgn}(a_d a_o)$,
and $f=-\chi\theta e_1$. The tail equations are
\[
  Y'=P Y+fJ+\eta\tau c_Z Z e_1+o_n(A),\qquad
             Z'=Z+\eta A(\tau c_Z+o_n(1)).                   \tag{12}
\]
For the first coordinate use (4) with (11) in the forced case,
keeping the **actual** half-gradient term, and use the relative
errors at the end of Section 3 otherwise. Thus no fixed
$O(\eta^2/p_d)$ coefficient error remains from (7) beyond the
displayed terms. The hidden equations use vanishing joint logits.
In particular $D>0$ by summation. Throughout the proof $b,\tau$
belong to finite sets bounded away from zero.

### Unforced estimate

For an unforced row set
\[
      \Delta=\tfrac12(q+\sqrt{q^2+4\eta^2 b^2})\asymp s,
                        \qquad r=1-\Delta\ge k .
\]
For a recurrence $Y'=P Y+E$ with
$\limsup\|E\|/A\le\Lambda$ the expanding projection of $Y$
has upper limit in units of $A$ at most $C\Lambda/\Delta$,
by summing backwards with the individual decay from Section 3.
Since the gap between the two eigenvalues of $P$ is $O(\Delta)$,
\[
                  \limsup |A'/A-r|\le C\Lambda .              \tag{13}
\]
This also applies to a small diagonal correction to $q$ and
a positive first coordinate differing by a factor $1+O(\eta^2)$,
using the new $\Delta,r$, as long as the decay and comparability
estimates persist. Corrections below increase $q$ by $O(\eta^2)$.

### Forced estimate

In the forced case $A\asymp J$, $D\le C(\eta/\Delta)A$,
and $\Delta=1-r$ is prescribed by (11). Consider
$Y'=P Y+fJ+E$ with $\limsup\|E\|/A\le\Lambda$.
The two eigenvalues of $P$ have a uniform separation **from $r$
at the relevant scales**, as follows.

* If $d$ is fast, $q=\sigma$, $\Delta\asymp\theta$,
  and both eigenvalues of $P$ are $1+O(p)$, above $r$
  by at least $k\theta$.
* If $d$ is slow, $q=\theta$, $\Delta\asymp p$.
  The smaller eigenvalue of $P$ is below $r$ by at least
  $k\theta$, and the larger is above $r$ by at least $\Delta$.
  The unit eigenvector of the larger one has first coordinate
  $O(\eta/\theta)$ by the first row equation.

These inequalities use (2) with sufficiently small $\epsilon_0$.
They persist with a positive diagonal correction of size $O(\eta^2)$
to $q$. Put $v_*=(r I-P)^{-1} f$. Then
\[
   (v_*)_1=\frac{-\chi\theta}{q-\Delta+\eta^2 b^2/\Delta}
          \asymp 1,\qquad (v_*)_2=\frac{\eta b}{\Delta}(v_*)_1 .
                                                               \tag{14}
\]
The denominator is negative of order $\theta$ for a fast
dominant row and positive of order $\theta$ for a slow dominant
row. The signs are exactly (9)–(10).

For $E_*=Y/J-v_*$, projection onto a unit eigenvector $w'$ of
$P$ with eigenvalue $\mu$ gives
\[
          \limsup |(w')^\top E_*|\le C\Lambda/|\mu-r| .
\]
Indeed $Y/J$ is bounded, and
$E_*'=(P/r)E_*+E/(rJ)+o_n(1)$. If $\mu<r$ take upper limits
in the forward inequality. If $\mu>r$ first rearrange to
bound the old component by the next one and the error.
Both eigenvalues are positive by (1) and sufficiently small step.
Thus
\[
 \limsup |(E_*)_1|\le C\Lambda/\theta,\qquad
 \limsup |(E_*)_2|\le C\Lambda/\Delta,\qquad
                 \limsup |A'/A-r|\le C\Lambda .              \tag{15}
\]
For the first bound the possible denominator $\Delta\ll\theta$
is paired with $O(\eta/\theta)$ and $\eta/\Delta\le C$.
For the last bound use $(P-rI)E_*$, whose norm has upper
limit at most $C\Lambda$. This proof also permits the same
coordinate and diagonal corrections as (13), keeping the
prescribed $r$ and using the new $P,v_*$.

### Actual scalar ratios

Initially $|Z|\le C\eta A/\Delta$ by (3), (8) or (11) and
summation. Taking $\Lambda=C\eta^2/\Delta$ in (13) or (15)
first gives $A'/A=1+O(\Delta)$ on a tail since $\eta\le C\Delta$.
For small $\Delta$ the usual crossing argument then puts
$x=Z/(\eta\tau A)$ in
\[
              \alpha-1-O(\Delta)\le x\le\alpha+O(\Delta).
\]
Indeed at a crossing $|x'|\le1+O(\Delta)$, taking the time error
of size at most $\Delta$, and a noncrossing step in $[-2,2]$
decreases the absolute value by at least half the smaller
translation magnitude. Recurrence supplies entry. Thus
$|Z|\le C\eta A$ and one more use of (13) or (15) gives
\[
                      A'/A=r+O(\eta^2).                     \tag{16}
\]
For $\Delta$ bounded below the initial bound already gives (16),
with constants allowed to depend on this lower bound.

If $\Delta\ge\Delta_0>0$ for a fixed cutoff, use
$x=Z/(\eta\tau A)$, bounded by $C/\Delta_0$. Its update is
$x'=(x+c_Z)/r+O_{\Delta_0}(\eta^2)+o_n(1)$ with
$r\in[k,1-\Delta_0]$. The
[weak scalar word count](CONVERGENT-PAIR-CURVATURE.md#the-scalar-count)
gives rate at most $1.5\log(1/r)$ per physical step on the
countable localizations there. Two hidden constraints suffice
against this rate by Section 8. In Sections 5–7 we can take
$\Delta<\Delta_0$ with $\Delta_0$ as small as needed.

## 5. Rational fractions with a small diagonal curvature on the switching row

Here $\alpha\ne1/2$. Reverse the chosen normal and interchange the
two side names if necessary to have $\alpha>1/2$, as in
[the rational proof](RATIONAL-SWITCH-RETURN.md).
We first treat $q\le q_0$ for a sufficiently small fixed $q_0$.
Set
\[
    F(x)=\tfrac12(x^2-(2\alpha-1)x),\qquad b_0=\alpha(1-\alpha)/2 .
\]
Use the change $\widehat A=(1-\eta^2\tau^2 F(x))A$.
Since $x'=x+c_Z+O(\Delta)$ we have
$c_Z x=F(x')-F(x)-b_0+O(\Delta)$. The diagonal increment
$\eta^2\tau^2 c_Z x A$ in (12) is thus replaced in the
equation of $\widehat Y=(\widehat A,D)$ by adding
$\eta^2\tau^2 b_0$ to $q$ and an error
\[
                         O((q+\Delta)\eta^2 A).
\]
Indeed after subtracting the change of $F$, the remaining
products with $A'-A$ cost $O(\Delta\eta^2 A)$ by (16).
The diagonal factor $1-q$ costs $O(q\eta^2 A)$ and the
hidden equation costs $O(\eta^3 A)$. The forcing term remains
$fJ$. As always time errors may be taken smaller than the
displayed scales at fixed parameters.

Use (13) or (15) on this corrected equation. Denote by
$\widehat\Delta$ the new exponent in the unforced case,
and retain $\widehat\Delta=\Delta$ in the forced case.
Then $\widehat\Delta=\Delta+O(\eta^2)$ and undoing the change gives
\[
  \frac{A'}A=1-\widehat\Delta+\eta^2\tau^2(b_0+c_Z x)
                          +O((q+\Delta)\eta^2).
\]
Thus for $d'=\widehat\Delta-\eta^2\tau^2 b_0$,
\[
 x'=\frac{x+c_Z}{1-d'+\eta^2\tau^2 c_Z x}
                                  +O((q+\Delta)\eta^2).       \tag{17}
\]
Here $d'$ denotes a scalar drop, not a time update.
We have $d'/\Delta=1+O(\Delta)$ and $\eta\tau/d'$ bounded.
The error divided by $(d')^2$ is at most $C(q_0+\Delta_0)$,
arbitrarily small by the cutoffs. In the unforced case
$q\le\Delta$ and the error is $O((d')^3)$.

We detail the consequences of this precision. For a noncentral
fraction, the [rational return calculation, §§3–4](RATIONAL-SWITCH-RETURN.md#3-a-return-section-near-a-rational-rotation)
uses the representative interval above with $O(d')$ slack.
A full rotation block and its fixed departure prefix have
$O((q+\Delta)\eta^2)$ local tracking error by (17).
The first-order block formulas have $O((d')^2)$ error.
Over $O(1/d')$ blocks the rational derivative products are
bounded, so the error after division by the entry width of order
$d'$ is $O(q_0+\Delta_0)$. The weak-word lists on the finite
phase cover have strict slack. Therefore, choosing both cutoffs
small enough, the [physical count](COUPLED-RATIONAL-RETURNS.md#3-from-returns-to-physical-word-counts)
has logarithmic rate at most $(1+\xi)\Delta$ for any prescribed
$\xi>0$. The first-order strict departures hold uniformly by
the same estimates.

For the central odd fraction $2/3$, (2) of
[the odd calculation](ODD-SWITCH-RETURN.md#2-the-two-words-at-zero)
has parameter
\[
           \Theta=\tfrac19(1-2(\eta\tau/d')^2/9)\le1/9
\]
bounded below by a fixed finite number. Its second-order
block formula has additional error at most $C(q_0+\Delta_0)(d')^2$.
By making the cutoffs small the backward reset $d'+O((d')^2)$
still gives an increasing next segment, with drift at least
a positive constant times $(d')^2$ until forward departure.
The upper recursion
$z_+\le (1+3d'+C(d')^2)z+C(d')^2$ on positive blocks
gives the same lower length bound as in the
[coupled odd case](COUPLED-RATIONAL-RETURNS.md#central-odd-fractions-with-small-denominator).
Thus the rate is at most $(2+\xi)\Delta$ for the forced case.
We retain the sharper grouped weight calculation for the
unforced case in Section 8.

## 6. Rational fractions when the switching diagonal is not small

Take $q>q_0$ and $\Delta<\Delta_0$ after decreasing $\Delta_0$
relative to $q_0$. The only remaining case is (9), with the
slow fixed row forcing the fast switching row. Indeed in the
unforced case $\Delta\ge q$, and in (10) we have
$\Delta\asymp\theta\ge q$. Keep the orientation $\alpha>1/2$
from Section 5 for these nonsymmetric fractions. Write $P_0=1-q$,
so $\delta\le P_0\le1-q_0$. An $O(q\eta^2)$ scalar error
need not be small enough compared with $\Delta^2$ here.
We keep the decaying correction to the first coordinate from
previous steps.

With the **uncorrected** $v_*$ of (14) define
\[
 u=\frac{A}{(v_*)_1J}-1,\qquad
 v_0=\frac{D}{(v_*)_1J}-\frac{\eta b}{\Delta},\qquad
 z=\frac{Z}{\eta\tau (v_*)_1J},\qquad k'=\eta\tau .
\]
Use this $u$ only for the scalar error. By (15) with
$\Lambda=C\eta^2$ we have
$u=O_{q_0}(\Delta^2)$ on a tail. In fact $v_0=O_{q_0}(\Delta^2)$
too, by solving $r v_0'=v_0-\eta b u+o_n(1)$ backwards with
$\eta/\Delta\le C$. The normal coordinate $z=x(1+u)$ has
the same representative interval up to $O_{q_0}(\Delta)$
and the same sign. From (12) and $P v_*+f=r v_*$,
writing $c=\alpha-\mathbf1_{\{z>0\}}$ at each step,
\[
 \begin{split}
  u'&=P_0u+(k')^2 c z+O_{q_0}(\Delta^3),\\
  z'&=\frac{z+c+cu}{1-\Delta}+O_{q_0}(\Delta^3).
 \end{split}                                                 \tag{18}
\]
Indeed the first equation before division by $r$ has also
$-\eta b v_0=O_{q_0}(\Delta^3)$, and replacing $r$ by one
in that equation costs the same order. Take sufficiently late
time errors at the fixed endpoint.

Let $s$ be the denominator of the rational fraction in lowest
terms, oriented as in Section 5. On a prescribed positive rotation
word of length $s$ write its successive translations
$c_0,\ldots,c_{s-1}$ and partial sums $v_i^0=\sum_{l<i} c_l$,
so $v_0^0=v_s^0=0$. At an initial value $z$ the unperturbed
positions are $z+v_i^0$. Use the unique cyclic solution
\[
      U_{i+1}(z)=P_0 U_i(z)+(k')^2 c_i(z+v_i^0),
                         \qquad U_s(z)=U_0(z).
\]
It exists by $1-P_0^s\ge q_0$, is affine in $z$, and has size
and derivative $O_{q_0}(\Delta^2)$ on the fixed intervals used
for the rotation calculation. Write $T_{\rm aff}$ for the word
map using just $(z+c)/(1-\Delta)$.

On any succession of complete positive words beginning at an
entry or reset, write $z_j,u_j$ for the variables at word
starts. Inside a word the positions are $z_j+v_i^0+O_{q_0}(\Delta)$.
Iterating the first equation of (18) and using
$|z_{j+1}-z_j|=O_{q_0}(\Delta)$ gives
\[
 u_{j+1}-U_0(z_{j+1})
       =P_0^s (u_j-U_0(z_j))+O_{q_0}(\Delta^3).
\]
The same affine comparison map $T$ therefore works on every
such segment of this trajectory. More precisely,
\[
 \begin{split}
 T(z)&=T_{\rm aff}(z)+\sum_{i<s} c_i U_i(z),\\
 z_{j+1}&=T(z_j)+O_{q_0}(\Delta^3+\Delta^2 P_0^{sj}).
 \end{split}                                                 \tag{19}
\]
Indeed within the word the scalar corrections differ from
$U_i(z_j)$ by $O_{q_0}(\Delta^3+\Delta^2 P_0^{sj})$, including
the arbitrary initial discrepancy $O_{q_0}(\Delta^2)$.
The finite factors $(1-\Delta)^{-l}$ multiplying the corrections
in the second equation of (18) can be replaced by one to this
precision. This estimate is uniform in the number of complete
words since $P_0\le1-q_0$. A fixed departure prefix can just use
the affine steps alone to error $O_{q_0}(\Delta^2)$.

For noncentral fractions the first-order rotation argument
still applies since every individual step differs from its
affine comparison by $O_{q_0}(\Delta^2)$. The map $T$ has
derivative $1+s\Delta+O_{q_0}(\Delta^2)$ and the same
first-order translation as $T_{\rm aff}$. Its products of
derivatives over $O(1/\Delta)$ complete words are bounded.
The errors in (19) therefore sum, including their amplifications,
to $O_{q_0}(\Delta^2)$ by geometric summation of $P_0^{sj}$.
Thus the return position differs from the chosen prefix map
applied to $T^N$ by $O_{q_0}(\Delta^2)$, for the actual count
$N$ of complete words. As in the rational return proof, with
$g=s\alpha-(s+1)/2>0$ and $M=(g+1)/g$, this count is
$\lfloor(\log M)/(s\Delta)\rfloor+O_{q_0}(1)$. Derivative of
the return comparison is $M+O_{q_0}(\Delta)$, and incrementing
the count by one changes the return comparison at zero by
$(g+1)\Delta+O_{q_0}(\Delta^2)$. These follow by iteration
of the first-order affine expansion up to block starts at
$1/s+O_{q_0}(\Delta)$, exactly as in the cited §3. The comparison
maps are fixed for that path. Hence the return law in units of
$(g+1)\Delta$ has a fixed bounded phase, the same integer labels
and error $O_{q_0}(\Delta)$, including after **every** reset.
The physical word bound is again $(1+\xi)\Delta$.

At $2/3$ the cyclic values at $z=0$ have
\[
 (c_0,c_1,c_2)=(-1,2,-1)/3,\qquad
 (c_i v_i^0)_{i=0}^2=(0,-2,-1)/9 .
\]
The three cyclic correlations of $c_i$ with the second vector
at lags one, two and three are respectively $1/9,0,-1/9$.
Therefore
\[
 \sum_{i<3}c_i U_i(0)=(k')^2\frac{1-P_0^2}{9(1-P_0^3)}\ge0 .
\]
Since $T_{\rm aff}(z)=(z-\Delta^2/3)/(1-\Delta)^3$, (19)
gives
\[
 z_{j+1}=z_j+3\Delta z_j-\Delta^2/3+
        (k')^2\frac{1-P_0^2}{9(1-P_0^3)}
        +O_{q_0}(\Delta^2|z_j|+\Delta^3+\Delta^2 P_0^{3j}).
\]
The two departures and backward reset of the odd proof use
only the first-order estimates with $O_{q_0}(\Delta^2)$ errors.
In particular a backward exit starts the next positive segment
at $\Delta+O_{q_0}(\Delta^2)$. On its first fixed number of
blocks this stays $\Delta+O_{q_0}(\Delta^2)$ and cannot exit.
Choose this number large enough to make the transient error
less than $\Delta^2/4$ thereafter. For $z_j\ge 3\Delta/4$
the drift now exceeds a fixed positive multiple of $\Delta^2$
until forward exit. Thus no two backward segments are consecutive.
The upper recursion and forward length bound of Section 5
still hold. The forced odd rate is at most $(2+\xi)\Delta$.
All remaining smallness choices in this section can be made
after fixing $q_0$.

## 7. A symmetric gate

Here $\alpha=1/2$, so (12) is linear to first order on each
side of $Z=0$. We use dyadic words $W_1(s)=s$,
$W_{2N}(s)=W_N(s)W_N(-s)$ with $s=\operatorname{sgn}Z$
at the start. Consider levels up to the largest dyadic $N$
with $h_N=N\Delta\le t_0$ for a small fixed $t_0>0$.
Take $\Delta_0<t_0/2$. All word errors divided by the current
readout can be taken arbitrarily small at each fixed step
and endpoint, by a late reset, since there are finitely many
levels and the tail estimates hold.

### Unforced symmetric gate

This is also the one-row instance of
[the separated-scale dyadic estimate](SEPARATED-PAIR-SCALES.md#5-one-symmetric-row-without-a-common-time-scale),
with its small first-level adjustment in
[the nearly singular proof, §4](NEARLY-SINGULAR-PAIR.md#4-switch-estimates).
We give the bounds to clarify the reduction. The level-one
matrix on $(Y,Z)$ has blocks $P,1$ and off-diagonal column
and transposed row $s f_1,s g_1^\top$ with
$f_1=g_1=-\eta\tau e_1/2$. Use the product on the word at
level $N$, with blocks $P_N,d_N$ and columns $f_N,g_N$
in the same convention. Then $P_N$ is symmetric, $f_N=\pm g_N$,
and
\[
 P_{2N}=P_N^2-f_Ng_N^\top,\quad
 d_{2N}=d_N^2-g_N^\top f_N,\qquad
 g_{2N}^\top=g_N^\top(d_N I-P_N).
\]
Since $N\eta\le C t_0$, the one-step norm bound $1+C\eta$ gives
$\|P_N-P^N\|+|d_N-1|\le C N\eta^2$ and
$F_N=\|g_N\|\le C\eta$ as in the cited proof. Indeed first
compare to $\operatorname{diag}(P,1)^N$ to error $O(N\eta)$
by telescoping. Since $P$ is positive definite and $\|P\|\le1+C\eta$,
$\|d_N I-P_N\|\le1+CN\eta$ and these factors have bounded
product over dyadic levels. Sum the squared-column terms in
the recursion after dividing by $2N$ to get the sharper error.
Also $F_2\le C\eta\Delta$ by $\|I-P\|\le C\Delta$, so
$F_N\le C\eta\Delta$ at every higher level.

The selected eigenvalue $l_N$ of $P_N$ differs from $r^N$
by $O(N\eta^2)$ and has gap at least $k h_N$ to one and
to the other eigenvalue, by the symmetric perturbation bound.
The first translation $T_1=\eta\tau A/2$ is positive,
$T_1'/T_1=r+O(\eta^2)$ by (16), and
$T_2/(\eta\tau/2)=A-(P Y)_1=(\Delta+O(\eta^2))A$ by (12)
and (16). Here $T_N=-g_N^\top Y$.

For $N\ge2$ let $v_N$ be the selected unit eigenvector and
$t_N=|g_N^\top v_N|$. To recall why an arbitrarily small
translation is allowed, let $z_*=\limsup |Z|/A$ at aligned
block starts. The other projection of $Y/A$ has upper limit
at most $C F_N z_*/h_N$ by projecting the block update
and solving backwards, since its multiplier exceeds the actual
$A_+/A=r^N+O(N\eta^2)$ by at least $k h_N$. From the normal
equation $k h_N z_*\le C(t_N+F_N^2 z_*/h_N)$.
As $F_N/h_N\le C\eta$, this gives $z_*\le C t_N/h_N$.
Thus if $t_N=0$ the actual translation divided by $A$
tends to zero. Otherwise $|T_N|\asymp t_N A$ on late starts
by the projection bound and $\|Y\|\asymp A$. The doubling
identity gives $T_{2N}=(d_N-l_N)T_N+O(F_N^2 t_N A/h_N)$,
using that the other eigenvalue differs from $l_N$ by
$O(h_N)$ since $\|I-P\|\le C\Delta$.
Hence positivity and a positive lower ratio to $A$ persist
inductively whenever that doubled alignment is attained.
Also $T_N(i+N)/T_N(i)=r^N+O(N\eta^2+F_N^2/h_N)+o_i(1)$
by the block update. The normal jump divided by $T_N$ is
exactly $-s$, with the remaining time error made arbitrarily
small. This gives the scalar pairing estimates below with
$x=Z/T_N$.

### Forced symmetric gate

Here the mode is selected by $J$, and we can use its known
multiplier $r^N$. Denote the product matrix in the order
$(Y,J,Z)$ by
\[
 \begin{pmatrix}
       P_N&h_N^{\rm col}&s f_N\\
       0&r^N&0\\
       s g_N^\top&s c_N&d_N
 \end{pmatrix}.                                              \tag{20}
\]
At level one $P_1=P$, $h_1^{\rm col}=f$, $c_1=0$, $d_1=1$,
$f_1=g_1=-\eta\tau e_1/2$. The homogeneous blocks
$P_N,f_N,g_N,d_N$ are unaffected by the forcing column.
Since $P$ is positive definite with $\|P\|\le1+C\eta$ and
$N\eta\le C t_0$, the product argument just given yields
\[
  \|P_N-P^N\|+|d_N-1|\le C N\eta^2,\qquad
              F_N\le C\eta,\qquad f_N=\pm g_N .               \tag{21}
\]
We do not bound the full augmented product by $(1+C\eta)^N$.

Let $w$ range over an orthonormal eigenbasis of the symmetric
$P_N$, of eigenvalues $\mu_w$. Define
\[
 L_N=\sum_w\frac{|w^\top g_N|^2}{|\mu_w-r^N|}.
\]
At a doubled level also use
\[
 M_N=\left|g_{2N}^\top(r^{2N}I-P_{2N})^{-1} f_N\right|.
\]
For a constant $\xi_0>0$ as small as desired we have
\[
     \min_w|\mu_w-r^N|\ge k h_N,\qquad
         L_N\le\xi_0 h_N,\qquad M_N\le\xi_0 h_N .             \tag{22}
\]
Use the last estimate only for levels with $2h_N\le t_0$.
Here $k>0$ is uniform. We verify the bounds in the two cases.

* If $d$ is fast then $\Delta\asymp\theta$ and both
  eigenvalues of $P$ are above $r$ by at least $k\theta$.
  Their $N$-th powers exceed $r^N$ by at least $k' N\theta$
  by the mean value theorem and $N\Delta\le t_0$. This
  persists by (21). Both sums of products divided by gaps
  are $O(\eta^2/h_N)$, enough by (2).
* If $d$ is slow then $\Delta\asymp p$ and $q=\theta$.
  Write $a_N^0=\min(N\theta,1)$. The smaller eigenvalue
  of $P$ is at most $r(1-k\theta)$ by Section 4, so the gap
  from its $N$-th power to $r^N$ is at least $k' a_N^0$,
  since $r^N$ is bounded below. The larger eigenvalue
  $\mu$ of $P$ is above one and its power has gap at least
  $k h_N$ to $r^N$. Again (21) preserves the bounds since
  $N\eta^2/h_N=\eta^2/\Delta$ is small.
  Let $w_0$ be the unit $\mu$-eigenvector. Then
  \[
       |w_0^\top g_N|\le C\eta^2/\theta .
  \]
  At level one this uses $|(w_0)_1|\le C\eta/\theta$.
  For a doubling use
  $g_{2N}=(d_N I-P_N)g_N$ and (21) to get a bound
  $C\eta(|d_N-\mu^N|+N\eta^2)\le C N\eta^3/\theta$
  on the new projection, since $\mu-1=O(\eta^2/\theta)$.
  This suffices by $N\eta\le C$. The upper eigendirection
  of $P_N$ differs from $w_0$ up to sign by at most
  $C N\eta^2/a_N^0\le C\eta/\theta$, projecting onto the
  other eigenline of $P^N$ in the eigenvector equation.
  Thus the projection estimate holds onto the upper line
  at level $N$ or $2N$ for the columns used in either sum.
  Consequently
  \[
      L_N+M_N\le C\left(\frac{\eta^2}{a_N^0}
                    +\frac{\eta^4}{\theta^2 h_N}\right)
  \]
  when both are used, and the same for $L_N$ alone. After
  division by $h_N$ this is at most
  $C(\eta^2/(\theta p)+\eta^4/(\theta^2 p^2))$,
  small by (2). This proves (22) even with $N\theta$
  arbitrarily large.

The actual normalization in this case will be $t_N J$,
where
\[
      v_N=(r^N I-P_N)^{-1}h_N^{\rm col},\qquad
                     t_N=-g_N^\top v_N-c_N .
\]
It is positive at every level. Indeed $t_1>0$ by (14). For
the exact doubling argument let
$\mathcal P_N$ be the upper three-by-three block of (20),
$\mathcal G_N^\top=(g_N^\top,c_N)$ and
$\mathcal A_N=(f_N,0)^\top$ in block notation. Then
\[
  \mathcal P_{2N}=\mathcal P_N^2-\mathcal A_N\mathcal G_N^\top,
            \qquad
  \mathcal G_{2N}^\top=\mathcal G_N^\top(d_N I-\mathcal P_N).
\]
Applying the first to $(v_N,1)$ gives
$v_{2N}-v_N=(r^{2N} I-P_{2N})^{-1} f_N t_N$.
The second now implies
\[
           t_{2N}=t_N(d_N-r^N+\epsilon_N),\qquad
                           |\epsilon_N|\le M_N .
\]
Here $d_N-r^N\ge k h_N$ by (21), so positivity follows
from (22). This computation includes the normal entry $c_N$
generated by the triangular forcing.

Fix an attained level with aligned blocks on a tail. Put
$E_N=Y/J-v_N$ at actual block starts and
$z_*=\limsup |Z|/J$ there, finite by (11). Projection of
the first row of (20) after division by the next $J$ gives
\[
          \limsup |w^\top E_N|
                  \le\frac{2|w^\top f_N| z_*}{|\mu_w-r^N|}.
\]
Indeed $J_+/J\to r^N$, $E_N$ is bounded on this trajectory,
and one uses the forward or backward inequality according to
the two sides of $r^N$ as in (15). The eigenvalues $\mu_w$
are positive in the fast dominant case. In the slow dominant
case the smaller one can be slightly negative when $N\theta$
is large. This explains the factor two. For $\mu_w<0$ we
have $\mu_w\ge-C N\eta^2$ by (21), while $r^N$ is close
to one, so $r^N-|\mu_w|\ge|\mu_w-r^N|/2$. Accordingly
in all cases
\[
           \limsup |g_N^\top E_N|\le 2 L_N z_* .
\]
The normal equation rearranged backwards yields
$(d_N-r^N)z_*\le t_N+2L_N z_*$. Thus $z_*\le C t_N/h_N$.
At $x=Z/(t_N J)$ the actual update on a block is
\[
     x_+=\frac{d_N x-\operatorname{sgn}(x)+s g_N^\top E_N/t_N+o_n(1)}
                       {r^N+o_n(1)} .                        \tag{23}
\]
Initially the upper limit of the absolute jump error from
$E_N$ is bounded by $C\xi_0$. We improve this before pairing.

If the signs at block starts change only finitely often the
word is eventually periodic. Otherwise, by (23), at the
first sufficiently late sign change the next $|x|$ is at most
$2$, even with no earlier bound on $x$, since $d_N>0$.
The interval $|x|\le2$ is then invariant. Indeed
$|d_N x-\operatorname{sgn}x|\le1+2|d_N-1|$ there,
$r^N\ge1-t_0$ and we may take $t_0,\xi_0$ and all late errors
sufficiently small. Hence $z_*\le2t_N$. The upper limit of
the jump error in (23) is now at most **$4L_N$**, which is
at most $4\xi_0 h_N$. This last improvement is needed when
$\eta/\Delta$ is of constant order.

### Physical word count

In both symmetric cases with continued sign changes, after
resetting sufficiently late on the aligned starts the scalar
normalization is positive, and with $\beta_N=r^{-N}$ we have
\[
       x_+=\beta_N(x-\operatorname{sgn}x)+O(\xi_1 h_N)
                    \qquad (|x|\le2).
\]
Here $\xi_1$ can be made as small as desired by the cutoffs
and step choices. For the forced case use (21)–(23) and
$N\eta^2=O(\eta h_N)$. For the unforced case the ratio error
above and the exact jump give this comparison, initially with
the unrestricted fraction having numerator
$d_N x-\operatorname{sgn}x+o_n(1)$ and denominator
$r^N+O(N\eta^2+F_N^2/h_N)+o_n(1)$ at $N\ge2$. At level one
use the base readout ratio. The same crossing estimate gives
entry to $|x|\le2$. All time errors divided by tiny positive
translation constants can be made arbitrarily small by a
late reset at the fixed step and path.

Take $t_0$ small so that $\beta_N-1\le0.02$.
Since $\beta_N-1\asymp h_N$, at the next sign change one
obtains $|x_+|\le1+2(\beta_N-1)$ and this interval persists.
Now the [opposite-pair induction](COUPLED-SYMMETRIC-RETURN.md#5-producing-opposite-pairs-of-blocks)
applies. After a repeat, one obtains opposite signs in every
subsequent pair from the new alignment. An alternating tail
is already paired. Thus there is either an eventually periodic
word or an alignment at the largest allowed dyadic level,
where $h_N>t_0/2$. The multipliers there range over a compact
subinterval of $(1,\infty)$ and the normalized errors are small
enough for the finite-cover transfer of the
[weak scalar word bound](WEAK-RETURNS-AND-CURVATURE.md#1-a-scalar-bound-without-an-arithmetic-test).
Each start sign specifies all $N$ physical bits of its word.
Thus as in [the coupled symmetric proof](COUPLED-SYMMETRIC-RETURN.md#6-hidden-volume-on-opposite-pairs-and-the-final-word-count)
the logarithmic rate per physical step is at most
$(1+\xi)\Delta$, since $\log(\beta_N)/N=\Delta+O(\Delta^2)$.
No common scale for the two rows was assumed.

## 8. Volume, uniformity and scope

### A hidden slice at all diagonal entries in (1)

We need logarithmic inverse volume cost $O(\eta^2)$ on the
hidden coordinates with both initial readouts fixed. At zero
overlap the endpoint derivative is block diagonal between
rows, since the readout Gram is diagonal. In either row, in
oriented difference coordinates $(a,v)$, each permitted mask
has derivative
\[
       a'=(1-q)a+\eta k^\top v,\qquad v'=v+\eta ak
\]
with $0\le q\le1-\delta$ and a fixed oriented half-gradient
$k$ for that mask. Write $k=w+e$ with $w\ne0$, $e\perp w$,
$\|e\|\le\rho\|w\|$ for a common $\rho<2$, using $e=0$ on
a fixed row. This follows from the five-row geometry after
the zero-slope exclusion. All allowed $w$ belong to a
fixed finite set. Put $B=2L+1$, so $\|k\|\le B$.

Choose constants $C_1,D$ with
\[
           \max(4B^2,2B^2+C_1\rho^2/4)<D<C_1 .
\]
At $q=0$ use the form
$I_*=\|v\|^2-a^2+C_1\eta a\,w\cdot v/\|w\|^2$.
The calculation of [the hidden-slice proof](HIDDEN-SLICE-VOLUME.md)
gives $\Delta I_*+D\eta^2 I_*\ge k_1\eta^2(a^2+\|v\|^2)$
for fixed $k_1>0$. For $0\le q\le q_c$ use the same form.
The terms added to the defect are
\[
 q(2-q-C_1\eta^2)a^2+
          \eta q a(2k-C_1 w/\|w\|^2)\cdot v .
\]
Their loss is at most $C q_c\eta^2\|v\|^2$ by Young's inequality.
Choose $q_c>0$ sufficiently small **after** $C_1,D$.
For $q\ge q_c$ use $I_*=\|v\|^2-a^2$. Now
\[
 \Delta I_*\ge q a^2/2-(1+2q)B^2\eta^2\|v\|^2
\]
by the same inequality. This has the required strict defect
after adding $D\eta^2 I_*$ for sufficiently small step.

Sum the two forms and take local bounded convex balls such
that the derivative of every permitted analytic mask extension
is within $\eta^3$ of its endpoint derivative throughout.
A perturbation of this size preserves the nonnegative defect,
since all derivative norms and form norms are uniformly bounded.
For two points following a common prescribed word, integrate the
given extension along the segment at each step. Its mean difference
operator has the same bound. The initial form on each slice of
fixed readouts is the squared hidden distance. At the end it is
at most twice the squared hidden distance by completing squares.
Thus the map to final hidden coordinates is injective with
inverse Lipschitz constant at most
$2(1-D\eta^2)^{-n/2}$ on the slice. In six dimensions the
inverse volume cost is at most $2^6(1-D\eta^2)^{-3n}$.

### Word rates and tube widths

With a switching row, its hidden endpoint lies on the fixed
line perpendicular to both $w$ and the gate normal by balance
and the tie, giving two independent linear constraints.
A fixed companion lies on its balance hyperplane perpendicular
to its nonzero half-gradient. For the switching row (16) and
future summation give a tube of width $O(d_*^n)$ after a
tail reset, for a rational upper ratio
$d_*=r+O(\eta^2)<1$ strictly above all its late ratios.
In a bounded localization the cost in terminal hidden volume
is $O(d_*^{2n})$ if we ignore the companion constraint.
For $\Delta\ge\Delta_0$ this beats the compact scalar rate of
Section 4 since $-\log r$ is bounded away from zero.
For small $\Delta$, $2\log d_*=-2\Delta+O(\Delta^2)$.
The weak-word bounds of Sections 5–7 therefore give strict
negative total rate including the inverse cost in every
noncentral or symmetric case. Periodic words have zero rate.

For a **forced** central odd row the fixed companion is dominant.
Its multiplier tends to $r_d$ and $1-r_d\ge\Delta/m\ge\Delta/4$
by (11). Choose a rational upper ratio $d_{\rm fix}=r_d+O(\eta^2)$
strictly above its late ratios. Use its additional hyperplane
and a width $O(d_{\rm fix}^n)$ by (5). With $\xi<1/8$, the
word rate $(2+\xi)\Delta$ from Sections 5–6 is strictly smaller
than the sum of the three decay rates less the inverse cost.

For an **unforced** central odd row the companion may decay
much more slowly. We give the precise grouped estimate using
just the two switching constraints. In (17), $q\le\Delta$,
the local error is $O((d')^3)$ and
$\eta\tau/d'\le1/2+O(d')$ by $b>2\tau$ and
$\Delta\ge\eta b$. Thus the positive-block drift coefficient
$\Theta$ of Section 5 is bounded strictly above zero. A positive
block with start $z>0$ has next start at most
$(1+3d'+C(d')^2)z$, since its constant term of order $(d')^2$
is negative. From a reset $z\le d'+O((d')^2)$ to a forward
departure start $1/3+O(d')$ therefore requires at least
\[
     n_{\min}=\frac{\log(1/(3d'))-O(d')}{3d'+O((d')^2)}
\]
complete positive blocks, with rounding down allowed.
Use weight $w_*=d_*^2(1-D\eta^2)^{-3}$ per original step,
so $\log w_*=-2d'+O((d')^2)$. Summing over all possible
counts of complete blocks, the forward and backward segment
weights are bounded by
\[
 S_F\le\frac{w_*^{3n_{\min}}}{1-w_*^3}
                     \le (1+o(1))\,3d'/2,\qquad
 S_B\le\frac1{1-w_*^3}=(1+o(1))/(6d') .
\]
Here $o(1)$ refers to $d'\to0$. Only one backward segment
can precede each forward exit. The summed weight through each
next forward exit is at most $(1+S_B)S_F\le1/4+o(1)<1$.
This is the [grouped argument of the odd proof](ODD-SWITCH-RETURN.md#4-the-range-rle23).
The bound over any prescribed number of full groups is a
geometric power tending to zero. If departures cease the tail
is periodic and was already covered.

### Quantifiers

Use countably many localizations by rational balls inside the
derivative neighborhoods with one reference derivative family
per ball, integer tube constants and tail times, rational
decay bounds, orientations, mask lists and the finite or
countable lists of physical words in the cited arguments.
For the last grouped estimate use also the integer lower
bound on the forward count. The strict rate or weight inequality
is imposed on the entire list for each nonempty choice, using
any one trajectory supplying that choice. Balls and finite-word
and tube restrictions give Borel supersets when needed.
Fubini and finite-time absolute continuity after discarding
dead rows give nullity. There is no union over fixed real
endpoints or rates.

Fix $\delta$ and the data first. Take the inverse-drift cutoff
$K$, then a preliminary small upper bound on $\epsilon_0$ in (2)
for the cone, sign and forced estimates with uniform constants.
Choose the volume and word slack and dyadic duration cutoff.
Decrease $\epsilon_0$ further for (22) and the final weak
word lists. Choose $q_0$ small in Section 5, then
$\Delta_0$ small for Sections 5–8, including the constants
depending on $q_0$ in Section 6. Finally take the step small
enough for all estimates and for the comparable and bounded
outer cases with those fixed constants. These choices are
independent of the particular endpoint and the contact
coefficient $\beta$. This proves (1)'s assertion. The proof
does not establish convergence itself or remove the restriction
$\theta\le1-\delta$.

Run `python -B verify_o8_disjoint_scales.py` with mpmath and
assertions enabled. The replay checks 81 rational forced modes,
three quartic identities, 72 cyclic corrections and 30 exact
row defects. The high-precision dyadic comparisons include
170 levels, 76 with $N\theta>1$. These finite checks do not
establish compactness, asymptotic word counts or nullity.
