# The original quartic coordinates at $Q=X^4$

Work with the chart of [DOUBLE-FOUR-44](DOUBLE-FOUR-44.md), allowing
arbitrary real splits, and use its ordinary errors $O(|\epsilon|^i)$
in slots $4i+j$, $i\ge1$. Keep all its bounded coordinates except
the lower bound on the normalized discriminants. The table here is
$$
                    U^4=\epsilon\nu Z,\qquad \nu\ne0
$$
with $\nu$ fixed. In particular $U=X$ and $Z=X^4/\lambda$ give
this table with $\epsilon=\lambda/\sqrt[3]D$ and $\nu=\sqrt[3]D$.
We keep these coordinates throughout.

**Result.** Before reduction every coefficient of each interpolated
quadratic is bounded except possibly its coefficient on $(U^2)^2$.
After reduction they are all bounded. The planes and the $W=U$
surface in [SPLIT-CONTACT-44](SPLIT-CONTACT-44.md) therefore remain
necessary here, without its extra boundedness assumption. The
surface test in [SPLIT-LABEL-44](SPLIT-LABEL-44.md) applies with
$A=B=C=0$. For instance both signs of the pure cubic line are
excluded in these bounded coordinates.

## 1. The size of the two mixed coefficients

Put $W=U^2$ temporarily, keeping $Z,W,U$ formally independent
in the interpolants. Write
$$
 N_i=X_i Z^2+n_i ZW+m_i ZU+k_iW^2+D_iWU+\ell_i U^2.
$$
Let $\tau=|\epsilon|$, $M=\max_i\|N_i\|$. Pass to a subsequence
with $M\to\infty$ if necessary. By
[BOUNDED-INTERPOLANTS-44 §§1–3](BOUNDED-INTERPOLANTS-44.md)
$$
 X_i=O(1),\qquad M=O(1/\tau),\qquad
 \frac{N_0+N_1}{M}\longrightarrow K W^2,\quad K\ne0.             \tag{1}
$$
The limiting discriminant has poles $\theta_\pm=1\pm\sqrt3/2$,
and the limiting positions cannot equal $1/2$.

We first claim $n_i,m_i=O(\sqrt M)$. For distinct limiting
positions it suffices to check the values at both positions,
dividing by $\sqrt{1+\theta^2}$ in affine interpolation. Near
infinity the normalized values are bounded by the rational
formula. At each bounded actual position write
$$
        \widehat N_\theta=\tfrac14(C_\theta^2-J_\theta^2),
        \qquad J_\theta=P_\theta-Q'_\theta .
$$
This includes a repeated factor. The $Z$ coordinate of $J_\theta$
is bounded by the $Z^2$ equation and the other two are $O(\sqrt M)$
by the two corresponding square coefficients. This proves the
claim for distinct limiting positions.

For a merged strict position interpolation stays bounded. At a
merged pole the proof of BOUNDED-INTERPOLANTS-44 §1 gives a
bounded affine remainder plus
$$
                       a(\theta)J^2,
$$
where $a$ is affine, its zero tends to that pole, and $J$ is
a single linear form. This follows by interpolating the simple
pole term, or the one negative square discrepancy if one position
is exactly a pole. Thus at both endpoints the claimed bounds
follow by squaring each cross coefficient of this rank-one part.

The sums $n_0+n_1,m_0+m_1$ are bounded by slots 22 and 21.
Indeed the product of the two interpolants has slot degree at
most 16. At $\epsilon=0$ the other factors have slot 16 equal to
one and slot 15 zero, so these two rows give the indicated sums
up to bounded $X_i$ terms. All changes in these coefficients
are $O(\tau M)$, uniformly for bounded original prefix data.
Consequently, if either mixed coefficient is unbounded, it
diverges at **both distinct poles** after passing to a subsequence.
For a merged pole the rank-one summand has its two endpoint
values controlled by its midpoint value, since its zero stays
away from $1/2$. For a distinct strict limiting position a
nonzero affine limit after division by the larger absolute
endpoint value would vanish there and at $1/2$, which is
impossible. This argument also handles a strict position at
infinity.

## 2. The upper equations still apply

Use the notation of [EVEN-DOUBLE-44](EVEN-DOUBLE-44.md) for the
prefix and the coefficient blocks of the **actual** factors $F_i$.
We distinguish the full entries by
$$
 s_i=[1]F_i,\quad L_i=[2]F_i,\quad d_i=[3]F_i,\quad
 \bar m_i=[5]F_i,\quad \bar n_i=[6]F_i .
$$
Here $s_i$ are bounded, $L_i=\ell_i+O(1)$, $d_i=D_i+O(1)$,
and the two barred entries differ from their unbarred versions
by bounded terms.

The scalar equations give $s=1+O(\tau),\ t=-1+O(\tau)$,
$a=1+O(\tau),\ \kappa=1+O(\tau)$. In fact only the bounded
$X_i$ can occur from the interpolants at slot 32. Slots 30, 29
then bound the scaled $h,v$. In those rows the $ZW,ZU$ entries
can contribute only with the factor $\epsilon^2 a$ at 24, hence
$O(\tau^2\sqrt M)=o(\tau)$. The slot 22 of the other factor is
$O(\tau^2)$ even before bounding the scaled $h,v$, and there is
no slot 23. Row 35 bounds $k$ as in DOUBLE-FOUR-44. In particular
$d_i=D_i+O(\tau)$ now holds.

Now the divided equations at 27 and 23, divided respectively
by $\epsilon^2,\epsilon$, are linear in $d_0,d_1$ with matrix
tending to
$$
                       \begin{pmatrix}1&0\\-1&1\end{pmatrix}.
$$
The remaining terms stay bounded, so $d_i,D_i=O(1)$. Here are
more details on the error estimates. The $L_i$ in slot 2
would need a slot 25 or 21 to reach 27 or 23.
Slot 25 is absent and 21 is $O(\tau^3)$. In the same rows
$\bar n_i,\bar m_i$ use slots 21, 22 or 17, 18, respectively
$O(\tau^3)$ and $O(\tau^2)$. Thus the errors in the divided
equations from those four mixed entries are $O(\tau\sqrt M)$.
The contribution from $L_i$ is $O(\tau)$. Equivalently, write
$L_{0,1}=H_0\pm P/\epsilon$ with $H_0=O(1/\tau), P=O(1)$
and count powers, as in the independent script.

The odd leading equations at $37,33,29,25$ are still
$$
 \begin{aligned}
  3j+q_0&=o(1),& y_0+q_1-q_0&=o(1),\\
 4v+q_0+q_1+y_1-y_0&=o(1),& y_0+y_1&=o(1),
 \end{aligned}                                                   \tag{2}
$$
where $y_i=[U]C_i,\ q_i=[U]E_i$. For row 25 the $L_i$
would require a missing slot 23, and the two mixed entries
use slots 19 and 20, giving $O(\tau\sqrt M)$. In particular
if $y_i,q_i\to0$, then $j,v,k\to0$ by (2) and row 35, and
$d_i\to0$ by the triangular pair. Indeed its leading remaining
terms vanish when the odd prefix and arm entries are zero.

## 3. Excluding divergence at two poles

If $m_i$ diverge, the $U$ coordinates of $J_\theta$ at both
positions must diverge by boundedness of their $Z$ coordinates.
The $WU$ equation and bounded $D_i$ force their $W$ coordinates
to tend to zero. This bounds the raw $W^2$ entries at both
positions and hence at both endpoints, contradicting (1).

Suppose now that $n_i$ diverge. At both positions the $W$
coordinates of $J_\theta$ diverge, so the $U$ coordinates tend
to zero. Thus $\ell_i,L_i$ are bounded by the two $U^2$
equations. Also, at each position
$$
  [U]\big(E_\theta-\sigma C_\theta/2\big)=\pm \sqrt{\Delta(\theta)}
                                       [U]J_\theta/2\to0 .
$$
By (2) these two equations in the limit become
$q_0-3\theta_\pm y_0\to0$, since
$(1-2\theta_\pm)^2=4\theta_\pm$. They imply
$y_i,q_i\to0$, then $j,v,k,d_i\to0$ by §2.
The vanishing $U$ coordinates of $J_\theta$ now also give
$m_i\to0$ at both endpoints. In the full factors
$\bar m_i=m_i+\alpha_i j+O(\tau)\to0$.

Slot 17 gives $s_0+s_1=o(1)$. In the $U$ projection the
only products involving $\bar n_i$ use $U^2 U^3=\epsilon\nu ZU$,
so their total is $O(\tau\sqrt M)$. The remaining mixed linear
entries in positive $Z$ blocks tend to zero, and the two slot-16
coefficients tend to one. On the other hand slot 7 gives
$$
                s_0\bar n_1+s_1\bar n_0=O(1).
$$
All its other terms are bounded, and
$\bar n_1=-\bar n_0+O(1)$ by §1. Thus $s_1-s_0\to0$,
so both $s_i\to0$. In slot 3 the only terms in $F_0F_1$ are
$s_0L_1+s_1L_0$ and the products of the $d_i$ with the opposite
constant coefficients. The old readout there is $O(\tau)$.
This implies $z=0$, the required contradiction.

## 4. What remains of the interpolant

Now both mixed entries are bounded. Slot 18 gives
$L_0+L_1=O(1)$ since the two multiplying slot-16 coefficients
are $1+O(\tau)$ and $\tau L_i=O(1)$. The scalar interpolation
bound of BOUNDED-INTERPOLANTS-44 §1, applied to $U^2$ in
the raw $(Z,W,U)$ coordinates, gives each $\ell_i=O(1)$.
This proves the coefficient claim.

Only $k_iW^2$ is left. In the two output factors it is
$\epsilon\nu k_i Z$, a bounded change of the old $Z$ readout.
Apply the estimates of SPLIT-CONTACT-44 with this term kept
in the readout and the five bounded coefficients as independent
parameters. For the position identities keep the actual raw
quadratics. The identities (4) there and their variants exchanging
the two axes involve only $Z^2,ZW,ZU,WU$ entries of those
quadratics. The cubic position test uses $WU$ alone. Thus
none of the position limits or divided differences needs a
bound on $k_i$. The five bounded entries suffice throughout,
including at the merged poles. This proves the stated necessary
conditions. In particular this argument has no change of
boundedness assumptions between the two quartic normalizations.

The [independent check](seven_double_review44.py) uses the
actual upper errors and verifies the indicated rows in the
function `purezero`. See also [the review](SEVEN-DOUBLE-REVIEW-44.md).
