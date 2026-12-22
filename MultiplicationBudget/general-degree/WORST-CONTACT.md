# The nearest real program directions at a worst target

Use [the Euclidean worst-error game](WORST-ERROR.md) at
$r=32,44,56$ for the full list, the dominant list, or any list
as in its §3. The conclusions about a positive maximum are
conditional. They impose no genericity, separation of real
sheets, differentiability of the boundary, or bounds on program
parameters.

All output sets and competing histories below refer to the chosen
list $J$. Let $K=K_J$, $B=K\cap S^r$ and let $p$ attain $E=E_J>0$.
Set $\rho=\sqrt{1-E^2}$. We know $0<E<1/\sqrt2<\rho$.
Put
$$
 \mathcal A(p)=\{q\in B:\langle p,q\rangle=\rho\},\qquad
                   q=\rho p+E u_q .
$$
Thus $q$ is a **unit direction**. The closest output on that
direction is $z_q=\rho q$. All nearest points arise this way
and all have exact degree $r$. Each $u_q$ is a unit vector
perpendicular to $p$. The residual is
$p-z_q=E(Ep-\rho u_q)$. All these vectors vanish at entries
$0,1,2$. Let $D=(\Pi_2)^\perp$ in $\Pi_r$, of dimension $r-2$.

## 1. Equilibrium, including isolated and limiting contacts

There exist $2\le k\le r-2$ distinct $q_i\in\mathcal A(p)$ and
$\lambda_i>0$, with $\sum_i\lambda_i=1$, for which
$$
    \sum_i\lambda_i u_i=0,\qquad
    \sum_i\lambda_i q_i=\rho p,\qquad
    \sum_i\lambda_i z_{q_i}=\rho^2p .                               \tag{1}
$$
One may take the $u_i$ affinely independent. In particular there
must be **at least two different nearest output polynomials**,
supplied by different real readout subspaces or limits of such
subspaces. They may belong to the same history. There is a pair
with $\langle u_i,u_j\rangle\le-1/(k-1)$, so its nearest points
are at least $\rho E\sqrt{2k/(k-1)}$ apart.

To prove this, minimize $h(p)=\max_{q\in B}\langle p,q\rangle$
on the sphere of $D$. The one-sided derivative along
$v\in D\cap p^\perp$ is
$$
                 \max_{q\in\mathcal A(p)}\langle v,q\rangle.
$$
Indeed each old maximizer gives the lower bound and a sequence
of new maximizers has a convergent subsequence with limit in the
old contact set, giving the upper bound. Normalizing $p+tv$
does not affect the derivative. Its nonnegativity for all $v$
places zero in the convex hull of the $u_q$, by strict separation
from a compact convex set. Eliminate affine dependences. The
ambient tangent dimension is $r-3$, giving the stated bound.
At a largest weight $\lambda_i\ge1/k$, taking the inner product
with $u_i$ gives the pair estimate. In a fixed limiting readout
space $V$, the closest point is uniquely $P_Vp$. Distinct
points therefore need distinct spaces.

Each contact $z_q$ is on the **boundary** of $K$. Indeed moving
towards $p$ would reduce the positive error. If represented by a
finite program, no differentiable family of genuine outputs
through it can be submersive there. Any tangent $v$ of a
two-sided differentiable curve of outputs at the contact satisfies
$\langle p-z_q,v\rangle=0$. The same rule applies to curves of
limiting outputs. The target $p$ itself lies strictly inside
the missing open set. Contact with several walls need not put
the target at their intersection.

## 2. A local strict game with an exact error and no arbitrary assignment of branches

For $s>0$ and each contact put
$$
       p_q(s)=\frac{p+s q}{b_s},\qquad
                     b_s=\sqrt{1+2s\rho+s^2}.
$$
Every one of these perturbed targets has exact degree $r$,
since the leading signs agree. All lie in the same open gap
component as $p$, and
$$
  e_J(p_q(s))=E/b_s,\qquad
  \text{the unique nearest point is }(\rho+s)q/b_s.                \tag{2}
$$
For each $v\in B$ we have the quantitative bound
$$
 \langle p_q(s),q-v\rangle\ \ge\
                    \frac{s}{2b_s}\|q-v\|^2 .                     \tag{3}
$$
Indeed $\langle p,q-v\rangle\ge0$ and both directions have unit
length. This proves uniqueness and the support value
$(\rho+s)/b_s$, giving (2). The path from $s=0$ stays at positive
distance for all finite $s$. On returning to the sphere the
targets approach $p$ as $s$ decreases to zero.

Here is a test independent of how one labels the coefficients of
a program. For any **nonempty finite** sublist $A\subset\mathcal A(p)$
define $\mathcal H(q)=\{h\in J:q\in K_h\}$. On the finite test set
$\{p_q(s):q\in A\}$, choosing a history after seeing the target
has a strict advantage over fixing one in advance **if and only if**
$$
                         \bigcap_{q\in A}\mathcal H(q)=\varnothing . \tag{4}
$$
A common history matches (2) on the entire set. Without one,
each history misses the unique nearest direction for some target,
giving a strict increase by compactness or (3). The test uses
the full closed direction sets, including limits of unbounded
inverse parameters. It also works for any finite cover of $K$ by
closed cones contained in $K$, in particular closures of specified
families inside a history.

The same comparison against **one fixed readout space**, even
allowing all its linear readouts and all limiting spaces, is
always strict on a pair from §1. In fact no single space can
contain both contacts. More quantitatively, let
$\alpha=\|q_i-q_j\|$. For a unit sphere of any one allowed
space take best unit directions $v_i,v_j$ nearest respectively
to $q_i,q_j$ in that sphere. Let $z=P_Vp$.
For either index $l=i,j$,
$$
  \|z-\rho v_l\|^2
   \le 2\rho(\rho-\langle p,v_l\rangle)
   \le 2\rho\|q_l-v_l\|.
$$
The first inequality uses $\|z\|\le\rho$.
Consequently if both distances are at most $\delta$ then
$\alpha\le2\delta+2\sqrt{2\delta/\rho}$.
With $\delta=\rho\alpha^2/128$ the right side is strictly below
$\alpha$ for $0<\alpha\le2$. Thus for every proposed space, on at least one target depending
on that space the support loss in (3) is at least $s\delta^2/(2b_s)$, uniformly
over the chosen space. The angular changes are indispensable
even on arbitrarily small tests near $p$.

In particular a continuous choice of nearest **output** in a
neighborhood of $p$ is impossible, already by the two different
limits in (2). This is independent of whether a particular
output has a continuous choice of program coefficients.

For the **whole sphere**, (4) alone is insufficient. However if
there is any joint maximizer $p$ for which **no** one history's
contacts satisfy (1), then $E_J<\min_{h\in J}E_h$. Otherwise at
equality every best single history would be maximal at $p$ by
[the order-of-play test](WORST-ERROR.md#1-the-maximum-and-the-order-of-play).
Its own contacts there are a subset of the joint contacts and
satisfy (1) by the same proof. Thus a sufficient test for global
strictness is that for each history the tangential deviations
of all its contacts at the chosen worst point lie in some open
hemisphere, with the hemisphere allowed to vary.

## 3. A covariance constraint with no smoothness assumption

Define $L_1=\partial_X$ and $L_2=X\partial_X$. Whenever $L$ is
linear and $Lq$ is a two-sided tangent to $K$ at each of the
selected $q_i$,
$$
   0=\langle p-\rho q_i,Lq_i\rangle,\qquad
   \langle p,Lp\rangle=\operatorname{tr}(L M),\quad
                 M=\sum_i\lambda_i u_i u_i^{\mathsf T}.            \tag{5}
$$
The matrix $M$ is positive semidefinite of trace one, kills $p$
and is supported on $D$. To prove (5) use the tangent test of §1
and sum the expanded identities, canceling linear terms in $u_i$
by (1). The transformations $q(X+t),q(e^tX)$ preserve all
ordinary degree histories and their closures. Hence both
$L_1,L_2$ qualify. In particular the degree moment and the
weighted correlations of consecutive coefficients of $p$ are
forced:
$$
 \begin{aligned}
 \sum_j j p_j^2&=\sum_j j M_{jj},\\
 \sum_{j=1}^r j p_jp_{j-1}&=\sum_{j=1}^r j M_{j,j-1}.
 \end{aligned}
$$
At 32 on the list A, B, C, at 44 on the dominant history and
at 56 on history 39 one can also take
$$
          L q=q_r X^4+\frac4r q_{r-1}X^3 .
$$
This is the free second readout in the original coordinates by
[the quartic calculation](PLANE-GAPS.md#2-dimension-and-the-distinction-at-six-and-seven-gates).
For history 39 a cubic entry $t$ of the monic quartic gives
next entries $2t,3t,6t,5t,11t,14t$ at $8,12,24,20,44,56$.
In the difference of the two twenty-fours, the degree-twenty
head comes from twelve times eight, with fixed ratio $5t$.
The rule persists at every limit since $L$ is continuous. The same
argument applies selectively at a contact in one of these
families. The averaged identity only uses it when all the
contacts of the chosen balance admit this variation.

If a two-point balance suffices then the weights are exactly
one half and the unit directions are $q_\pm=\rho p\pm E u$.
For each $L$ as above,
$$
 p^{\mathsf T}Lp=u^{\mathsf T}Lu,\qquad
 E^2 p^{\mathsf T}Lu=\rho^2 u^{\mathsf T}Lp .
$$
For $L_2$, symmetry and $E^2<1/2$ imply $p^{\mathsf T}L_2u=0$.
Its compression to this two-plane is therefore scalar.
In particular with $\mu=\sum j p_j^2$, one has $4\le\mu\le r-1$
by taking a nonzero vector in the plane with coordinate 3
zero and another with coordinate $r$ zero. For a general
balance one still has $7/2\le\mu\le r-1/2$ since
$pp^{\mathsf T}+M$ has trace two, is bounded by the identity
on $D$, and its degree moment equals $2\mu$.

Reflection preserves the game, so a maximizing target has a
reflected partner of the same error. It does not follow that
one can take an even target. In fact at 32 with B in the list every even target
lies in the B closure by the family used in
[the quantitative bounds](WORST-ERROR.md#4-unconditional-quantitative-bounds).
Thus if the joint error is positive there, no maximizing
target can be even. Since the leading degree is even it
cannot be odd either. Reflection and output negation then
give at least four distinct unit maximizers.

## 4. A single quadratic inequality for the competing spaces

Suppose the error is positive as above. With $C=\sum\lambda_i q_i
q_i^{\mathsf T}=\rho^2pp^{\mathsf T}+E^2 M$,
each linear transformation $T$ with $Tq_i\in K$ satisfies
$$
            \operatorname{tr}\big(T^{\mathsf T}
              (\rho^2 I-pp^{\mathsf T})T C\big)\ge0.                \tag{6}
$$
This follows by testing the support bound on each $Tq_i$ and
summing. In particular (6) holds for every affine input change
with projection off $\Pi_2$ afterwards, also with any available
common linear readout shear before the change. At the identity
there is equality. Differentiation along allowed two-sided paths
recovers the second equality of (5).

In monic coordinates in $D$ the directions strictly violating this
quadratic inequality term by term constitute one bounded open
ellipsoid. To be precise write $p=aX^r+b$, with $a>0$ after
negation and $b\in D\cap\Pi_{r-1}$. No point $X^r+y$ in $K$
can have
$$
 \begin{gathered}
 (y-y_0)^{\mathsf T}(\rho^2 I-bb^{\mathsf T})(y-y_0)
                  <\frac{\rho^2 E^2}{a^2-E^2},\qquad
                y_0=\frac{a b}{a^2-E^2}.                         \tag{7}
 \end{gathered}
$$
Indeed this is $(a+\langle b,y\rangle)^2>\rho^2(1+\|y\|^2)$
after completing the square. The least eigenvalue of its
matrix is $a^2-E^2>0$ by (5) of WORST-ERROR. All contacts on
its boundary arise by monic normalization of the $q_i$ when
using the entire contact set. The normalized target $p/a$
is in the convex hull of the monic contacts, with weights
$\lambda_i(q_i)_r/(\rho a)$ by (1). It need not be the center
of the ellipsoid. Conversely a strict quadratic violation at
any actual or limiting output excludes this proposed worst
target and error, even if the competing inverse is singular.
