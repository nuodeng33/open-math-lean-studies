# O8 — near collisions of the two readout curvatures

At width two let $Z_{ij}=[u_j\cdot x_i]_+$,
$P=\max_{ij} Z_{ij}$, $A=\|a\|$, $f=Za$ and
$H_i=\omega_i e^{y_i f_i}/(1+e^{y_i f_i})^2$.
Write
\[
 M=Z^\top\operatorname{diag}(H_i)Z,\quad
 d=\lambda_1(M)-\lambda_2(M)
      =\sqrt{(M_{11}-M_{22})^2+4M_{12}^2}
\]
with eigenvalues in decreasing order. This is the actual
positive semidefinite readout Hessian of the training loss.

**Theorem.** Fix positive diversity, $L\ge4$, any fixed
$\eta>0$, and any finite bound $C$ on $\|f\|$. There is a
finite $D$ depending only on these parameters such that
almost surely on
\[
            P\to\infty,\qquad A=o(P),\qquad
                          \|f\|\le C\text{ eventually},       \tag{1}
\]
infinitely many vertices have $d\le DP$. For
$0<\eta<(2L+1)^{-2}$ the middle assumption follows from
[the bounded-readout theorem](RESIDUAL-WINDOWS-AT-LARGE-READOUTS.md).

At these vertices both diagonals are of order $P^2$,
their relative difference is $O(1/P)$, and
$\sum_i Z_{i1} Z_{i2}=O(P)$. Thus the normalized columns
have disjoint support in every subsequential limit there.
Any entry of one column of size at least $\epsilon P$
forces the corresponding other entry to be $O_\epsilon(1)$.
The comparison $d=O(P)$ is unnormalized. The argument
allows both the direction and the size of the dominant
curvature to vary at every step.

## 1. Change of curvature at a well-conditioned step

Write $s=s_2(Z)$ and use the [simultaneous update](SECANT-EXPANSION.md)
with $g=Z^\top\nabla G(f)$, $G=\log2-\text{loss}$.
For any fixed $\alpha>0$ suppose $s\ge\alpha P$ with $P$
large on the bounded-logit tail. All constants below can
depend on $\alpha$ in this region. Here
\[
  A=O(P^{-1}),\quad \|\Delta a\|=O(P^{-3}),\quad
      \|\Delta f\|=O(P^{-2}),\quad \|\Delta M\|=O(1).        \tag{2}
\]
Deltas in this section are time increments. Indeed
$sA\le C$ and $\|\Delta Z\|\le C_1 A$, so the rank and
readout bounds persist for the next vertex with a factor
of two in the constants. In particular $g,g'=O(1/P)$
using $g=\Delta a/\eta$ and one more step. At fixed $Z$,
changing $a$ to $a'$ changes $g$ in norm by at least
$cP^2\|\Delta a\|$ by strong concavity in the bounded
logit range along the segment. At fixed $a'$ the
remaining gradient change costs
$O((1+P A')\|\Delta Z\|)=O(P^{-1})$.
This gives the second estimate, hence the last two by
the product rule and Lipschitz continuity of the
scalar curvature. These estimates do not require a
constant mask. In particular $\|g\|=O(P^{-3})$ as well.

## 2. The two-state comparison

Localize to pre-step states satisfying the logit bound
and $A\le\epsilon P$, $P\ge P_0$, $d>DP$. Require the
logit bound for the next two vertices as well. We will
choose $\alpha$ small, then $\epsilon$ small, then $D$
and $P_0$ large. Use the unit leading eigenvector $e$
of $M$ padded by zeros on the hidden coordinates.
For parameters ordered as readouts followed by hidden
vectors, write $v$ for the difference of two such states
with the same mask. Work with the cone at the **first**
state only:
\[
         v=p e+q,\qquad q\perp e,\qquad \|q\|\le |p|.         \tag{3}
\]
Use first-state quantities unless otherwise indicated.
Write $v^+$ for the updated difference. By the [exact
secant formula](SECANT-EXPANSION.md#the-full-update-difference),
\[
 v^+=(I+\eta J-\eta N)v,\qquad
          N=\sum_i\kappa_i h_i h_i^\top,\quad\|J\|\le B ,
\]
where $h_i$ is the gradient of the signed margin at
the midpoint in the common mask. The $\kappa_i$ are
positive sigmoid divided differences between the two
endpoint margins. They are bounded above and bounded
away from zero under the fixed logit bound. The
readout part of $h_i$ is the signed mean activation
at $i$. Its hidden part has norm bounded by $B$ times
the mean readout norm.

First consider $s\ge\alpha P$. The cone implies
$\|v\|\le\sqrt2\|v_a\|$, where $v_a$ denotes the
readout part. As the maximum height is Lipschitz,
$\|v\|=O(\epsilon P)$ using $A\le\epsilon P$ at both
states. Thus the second matrix has least singular value
at least $\alpha P/2$ for sufficiently small $\epsilon$.
Both readout norms are $O(1/P)$ and both gradients are
$O(P^{-3})$ by (2). The same fixed-matrix comparison
as in §1 gives
\[
       c P^2\|v_a\|\le O(P^{-3})+C_2\|v\|,\qquad
                              \|v\|=O(P^{-5}).               \tag{4}
\]
Indeed the fixed-readout error is bounded by a constant
times the change in $Z$ since $P A$ is bounded at this
scale. The endpoint logit difference is $O(P^{-4})$.
As $\kappa_i$ is an average of scalar curvatures, it
differs from $H_i$ by $O(P^{-4})$. The readout block
of $N$ therefore differs from $M$ by $O(P^{-2})$.
The mixed blocks are $O(1)$ and the hidden block is
$O(P^{-2})$. We have
\[
              v^+=-\eta (M\oplus 0)v+E v,\qquad
                                      \|E\|\le C_3.           \tag{5}
\]

The leading scale satisfies $c_*P^2\le\lambda_1(M)\le C_*P^2$
everywhere, by the logit bound and the entry attaining $P$.
In the old line splitting, (5) yields
\[
 |e^\top v^+|\ge(\eta\lambda_1-C_4)|p|,\qquad
 \|(I-ee^\top)v^+\|\le(\eta\lambda_2+C_4)|p|.
\]
At the next first-state vertex the leading line
projection changes in norm by at most $C_5/d$. Indeed,
project its new eigenvector equation onto the old
orthogonal complement and use (2) and the lower bound
$\lambda_1(M^+)\ge\lambda_1(M)-\|M^+-M\|$. The error
in either projected norm is therefore at most
$C_6P^2|p|/d$. Choose $D$ so large that
$\eta d>2C_4+2C_6 P^2/d$ whenever $d>DP$ and $P$
is large. This proves (3) in the next line and expansion
$\|v^+\|\ge c_7 P^2\|v\|$.

## 3. The other steps

If $s<\alpha P$, let $r$ be the unit leading right
singular vector of the first $Z$, extended by zeros
when used on the parameter space. The rank-one
approximation to $Z$ has error at most $\alpha P$.
The second $Z$ and the next first-state $Z$ differ
from the first by $O(\epsilon P)$, using (3) and the
update respectively. Exactly as in the
[moving direction comparison](MOVING-READOUT-DIRECTION.md#1-a-cone-at-the-first-of-two-states),
each of $M\oplus0,M^+\oplus0,N$ is of the form
\[
                 \ell rr^\top+E_1,\qquad
 \ell\ge c_8P^2,\qquad \|E_1\|\le C_8(\alpha+\epsilon)P^2 .
\]
For $M^+$ the weights at the next vertex are only
required to be bounded above and below. They need not
be close to the original ones. The constants here
are independent of $\alpha,\epsilon$ for small choices.
Projection of the two eigenvector equations perpendicular
to $r$ puts both the old and the new leading lines
within $O(\alpha+\epsilon)$ of $r$ in projection norm.
Consequently $|r^\top v|\ge\|v\|/2$ in (3) when
$\alpha,\epsilon$ are small enough, and the secant
formula puts $v^+$ within relative error
$O(\alpha+\epsilon+P^{-2})$ of
$-\eta\ell r(r^\top v)$. This implies (3) in the next
line and the same expansion with a smaller constant.

Increase $P_0$ until the factor $c_7P_0^2$ exceeds
$2^{2L^2}(1+\eta B)$. Use the
[finite direction partition and mask words](MOVING-READOUT-DIRECTION.md#3-a-null-tail)
with initial absolute projection at least $1/\sqrt2$.
The tests are Borel, including the two-step logit condition.
The length on each selected line for remaining in these
tests forever vanishes. Absolute continuity after every
finite reset and a countable union of reset times prove
the theorem. The consequences follow from the displayed
gap identity and the lower curvature bound.

A vanishing normalized gap is a necessary condition
for these escape paths. The estimate does not assert
that the eigenvalues ever coincide exactly.

## 4. Finite checks

Run `python -B verify_o8_curvature_gap.py` with mpmath.
The replay first chooses two disjoint mixed-label columns
and tunes their scales for equal leading-order curvature.
It then uses a bounded perturbation of the second column,
with or without a small overlap, and solves the two readout
gradient equations numerically. On 36 pairs of genuine
one-step updates at 100-digit precision it checks the gap
identity, curvature change, projection transport and cone
bounds. This checks finite examples only. It does not
assert the occurrence of those states at late times.
