# Comparing joint approximation errors by second moments

The objects being compared are **whole unions**, including all limit
outputs. There is no assignment of a history at one budget to a history
at another. The spaces of test polynomials in the
[application](../MultiplicationBudget/general-degree/TRANSLATION-ORDER.md)
have different dimensions. All results below are classical arguments in
finite dimensions and are independent of the status of that application.

## 1. An exact dual norm

Let $K$ in a real Euclidean space $X$ be closed and invariant under
all real scalars, with $\operatorname{span}K=X$. Write
$$
 M_K=\operatorname{cone}\{uu^t:u\in K\},\qquad
 P_K=\{Q=Q^t:u^tQu\ge0\text{ on }K\}.
$$
Here a conic hull means sums with nonnegative weights.
$M_K$ is closed, since its trace-one base is the convex hull of
a compact set of trace-one matrices. Its elements are precisely
second moments of distributions supported on $K$ with finite second
moment. A sum of at most $\dim\operatorname{Sym}(X)$ terms suffices
by ordinary linear dependence and removal of coefficients.

For the joint Euclidean unit-sphere error $E_K$ put
$$
          R_K=\frac{E_K^2}{1-E_K^2}.
$$
We have $E_K<1$ by compactness and spanning. Then
$$
 R_K=\max_{\substack{Q\in P_K\\Q\preceq I}}
                 \big(-\lambda_{\min}Q\big).                       \tag{1}
$$
In particular if $E_K^2\le 1/2$ the additional constraint
$\|Q\|_{\mathrm{op}}\le1$ gives the same value.

Indeed for a unit eigenvector $x$ of the least eigenvalue
$-\gamma<0$, choose a unit $u\in K$ maximizing the scalar product
with $x$. Write $u=a x+v$ with $v\perp x$. Since every line through
a member is available, $a^2=1-\operatorname{dist}(x,K)^2$.
Then $0\le u^tQu\le-\gamma a^2+1-a^2$. This proves the bound for
every $Q$ and shows compactness of the feasible set. At a worst
unit vector $p$, the matrix
$$
              Q_p=I-\frac{pp^t}{1-E_K^2}                           \tag{2}
$$
is feasible and realizes equality. For zero error the zero matrix
works as well. This argument also gives the pointwise estimate
$\lambda_{\min}Q\ge-R_K\,\max(0,\lambda_{\max}Q)$ on $P_K$.

At $E_K>0$, equality in (1) forces **every** unit vector in the
least eigenspace to be worst. For each such vector, every unit
nearest direction has its orthogonal component in the eigenvalue-one
space and is a zero of $Q$. This follows by equality throughout
the same estimate. Thus the result can be applied even when the
worst targets or their nearest outputs form continua.

## 2. A sufficient comparison that does not transport inverse branches

Use two cones $K\subset X$, $L\subset Y$ as above. Take a family of
linear maps on symmetric matrices
$$
        \Phi:\operatorname{Sym}(X)\longrightarrow\operatorname{Sym}(Y)
                   \quad\text{such that}\quad \Phi(M_K)\subset M_L. \tag{3}
$$
The maps need not be positive on all positive semidefinite matrices.
For example, it suffices to check on each available readout space $W$
that for all $x\in W$, $\Phi(xx^t)$ is a sum of outer products of
admissible outputs. The summands, their number and the spaces
supplying them may change with $x$.

Suppose every unit $p$ of $Y$ has $pp^t$ in the closure of sums
$$
         \sum_i\Phi_i(Z_i),\qquad Z_i\succeq0,\qquad
         \sum_i \|\Phi_i\|_{1\to1}\operatorname{tr}Z_i\le C .        \tag{4}
$$
Here the norm is induced by the nuclear norm on both symmetric
matrix spaces. The test (4) is on the full positive semidefinite
cone of $X$, independent of reachability there. It allows a different
sum at every direction of $Y$.

**Comparison theorem.** If $E_L^2\le 1/2$, then
$$
                    R_L\le C R_K .                                 \tag{5}
$$
Without a bound on $E_L$ one still has $E_L^2\le C R_K$.
In particular if $C\ge1$ and $E_L^2\le 1/2$, then
$E_L\le \sqrt{C}\,E_K$. With no uniform bound in (4), containment
of all $pp^t$ in the indicated closed conic hull still gives
$E_K=0\Rightarrow E_L=0$.

To prove (5), fix $Q\in P_L$ with $\|Q\|_{\rm op}\le1$.
Then $\Phi_i^*Q\in P_K$ by (3), and
$\|\Phi_i^*Q\|_{\rm op}\le\|\Phi_i\|_{1\to1}$. Thus by (1)
$$
 \left\langle Q,\sum_i\Phi_i(Z_i)\right\rangle
      \ge -R_K\sum_i\|\Phi_i\|_{1\to1}\operatorname{tr}Z_i .
$$
Use (4) at a worst $p$ and (2). For the general bound use instead
$(1-E_L^2)I-pp^t$, whose norm is at most one. For the final qualitative
statement every $Z_i$ is in $M_K$ when $E_K=0$. A rank-one positive
matrix in $M_L$ must come from a direction in $L$, since any vector in
its kernel is orthogonal to every summand.

**Approximation and conditioning.** It is enough to obtain a sum
within nuclear distance $\epsilon$ of $pp^t$ for every $p$ and
every $0<\epsilon\le1$, with cost at most $C\epsilon^{-a}$,
$a\ge0$. Then
$$
           E_L^2\le\epsilon + C\epsilon^{-a}R_K .                 \tag{6}
$$
If $R_K\le1$, setting $\epsilon=R_K^{1/(1+a)}$ gives
$E_L\le\sqrt{1+C}\,R_K^{1/(2+2a)}$ with the zero case by a limit.
Thus polynomial deterioration in an independently constructed
comparison still gives a positive power law. All the statements also
hold if (4) is checked on any set known to contain a worst direction.

## 3. What an equality case would transport

For a finite sum (4) representing a worst $pp^t$ exactly, attaining (5) with positive errors and its cost
equal to $C$, each term with nonzero cost saturates the estimate. In particular,
for $Q=Q_p$ each $Z_i$ has range in the bottom eigenspace of
$\Phi_i^*Q$, with eigenvalue $-R_K\|\Phi_i\|_{1\to1}$.
Every unit vector there is worst for $K$. For each such vector
$x$, every one of its nearest directions $u$ satisfies
$$
                      \langle Q,\Phi_i(uu^t)\rangle=0 .
$$
Consequently **all** nonzero readouts in any positive decomposition
of this moment are nearest directions to $p$ after normalization
and a possible sign. This follows from (1) and (3), since each
summand of the last pairing is nonnegative. A nearest direction
to $x$ may come from a limiting space and its image may split
among unrelated strategies.

Even away from equality an exact comparison gives a certificate
in the opposite direction. If $E_L>0$ and (4) holds without
taking closure, some nonzero map in the sum obeys
$$
  -\lambda_{\min}(\Phi_i^* Q_p)/\|\Phi_i\|_{1\to1}\ge R_L/C
$$
when $E_L^2\le1/2$. The least eigenvector then has squared distance
to $K$ at least $R_L/(C+R_L)$ by the proof of (1).
With closure one may replace the right side of the eigenvalue
inequality by any strictly smaller positive number.
This need not recover the same worst vector at the two budgets.

## 4. Limits of this principle

The maps in (3) must be justified from independent information.
Defining them from a ratio of unknown errors proves no instance
of the theorem. One may test the dual inclusion
$\Phi^*P_L\subset P_K$ instead. Extremal contact balance alone
does not prove (3), since it only tests a subset of the admissible
directions. In (4), when all maps are positive on every positive
semidefinite matrix, an exact sum producing $pp^t$ requires each
nonzero summand to have range in that line. The advantage of allowing
(3) alone is that one may use indefinite matrices away from the
attainable directions. The application to polynomial evaluation
proves a restriction even on this larger class.

## 5. Optimal noise, exact mixed contacts and stability

The basic relation to the squared atomic norm and the equality
of the extremal gauges have precedents in the complex setting.
See [Regula, Theorem 6 and the discussion of (58)](https://bartoszregula.me/pdf/JPhysA.51.045303.pdf#page=13)
and [Regula, Bu, Takagi and Liu, Theorem 4](https://bartoszregula.me/pdf/PhysRevA.101.062315.pdf#page=4).
The latter uses a robustness convention larger by one here.
[ATOMO, §3](https://arxiv.org/pdf/1806.04090#page=4)
also minimizes variance with a sampling constraint on a supplied
decomposition. Here outputs are entire real directions and the
optimization includes the choice of decomposition. We give the
argument to specify which **matrices** are optimal in our comparison.

Let $g$ be the gauge of the convex hull of the unit members of
$K$. For each unit $p$ we have
$$
 \min_{\substack{Z\in M_K\\Z\succeq pp^t}}\operatorname{tr}Z
     = g(p)^2
     = \min_{\substack{\mathbb E U=p\\U\in K\ \mathrm{a.s.}}}
                    \mathbb E\|U\|^2 .                               \tag{7}
$$
Indeed, for $Z=\sum w_i u_i u_i^t$ with unit $u_i\in K$,
domination of $pp^t$ implies
$|\langle p,v\rangle|\le\sqrt{\sum w_i}$ whenever
$\sup_{u\in K,\|u\|=1}|\langle u,v\rangle|\le1$. Separation
gives the lower bound for $g(p)^2$. A random output with the
given mean supplies such a matrix by its second moment. Finally
decompose $p/g(p)$ as a convex combination of unit members and
sample them with that distribution, scaled by $g(p)$.
This proves all equalities. The largest $g(p)^2$ is
$1/(1-E_K^2)$ since the reciprocal of the largest gauge
is the centered inradius, the least support function.
When a physical output set is dense in $K$ and invariant under
scaling, the infimum in (7) is unchanged for exact outputs.
Approximate the finite atomic decomposition of $p$, and write
its vanishing residual in any fixed basis of actual unit outputs.
The extra sum of absolute coefficients tends to zero, and sampling
by the normalized absolute coefficients gives the exact mean.

For $E_K^2\le1/2$ this also proves the unrestricted distance identity
$$
     \max_{\|p\|=1} \operatorname{dist}_1(pp^t,M_K)=R_K .            \tag{8}
$$
The excess $Z-pp^t$ in (7) has nuclear norm at most $R_K$ for
an optimal $Z$. At any worst direction (2) supplies the opposite
inequality. Thus the maximum over all positive semidefinite matrices
of trace one has the same value by convexity.

Suppose $0<E_K^2<1/2$, $p$ is worst and $\eta=\sqrt{1-E_K^2}$.
Every optimal matrix for the ordinary distance in (8) at $p$ is
exactly of the form
$$
 Z=\eta^{-2}\sum_i\lambda_i u_i u_i^t,\qquad
 \|u_i\|=1,\quad u_i\in K,\quad \langle p,u_i\rangle=\eta,\quad
 \sum_i\lambda_i u_i=\eta p ,                                      \tag{9}
$$
with nonnegative weights of sum one. To see this let $A=Z-pp^t$
and $A=A_+-A_-$ be its positive and negative parts. For **every**
$Z\in M_K$,
$$
 \|A\|_1-R_K
 =\langle Q_p,Z\rangle
   +(1+R_K)p^tA_+p+\langle I+Q_p,A_-\rangle
 \ \ge\ \langle Q_p,Z\rangle+(1-R_K)\operatorname{tr} A_- .        \tag{10}
$$
This is an identity by (2). At equality with zero excess, $A$
is positive semidefinite and kills $p$. Each atom of $Z$ is
a zero of $Q_p$ and may be oriented towards $p$. Now $Zp=p$
and $\operatorname{tr}Z=1+R_K$ give (9). Conversely (9) gives
a matrix realizing (7) and (8). In particular, putting
$u_i=\eta p+E_K v_i$, the optimal excess matrices are exactly
$$
               R_K\sum_i\lambda_i v_i v_i^t .
$$
This identifies the entire set of balancing covariances, including
all histories and all nearest outputs from each individual history.
For an $\epsilon$-optimal matrix in (8), (10) bounds both the
negative part and the total mass off the contact set. More precisely
the trace of summands with
$|\langle p,u_i\rangle|^2\le(1-\delta)\eta^2$ is at most
$\epsilon/\delta$ for $0<\delta\le1$. This last bound sees
nonactive alternatives as well as exact contacts.

## 6. Automatic power bounds, even for comparisons using singular limits

A semialgebraic generation argument need not estimate its own
conditioning in order to prove a power comparison. Here is a
version allowing small defects **on the receiving side too**.
All the data measuring those defects must be supplied independently
of the two unknown worst errors.

For a specified semialgebraic family of pairs $(\Phi,b)$ require
$b\ge0$ and
$$
  \operatorname{dist}_1(\Phi(xx^t),M_L)\le b\|x\|^2
                            \quad(x\in K).                         \tag{11}
$$
The number $b$ can come from a construction with a discarded
remainder. In the exact case take $b=0$. Let $T$ be a fixed set
of unit directions containing a worst receiving direction.
For each $p\in\overline T$ and every $\epsilon>0$, suppose one can use
nonnegative weights $w_j$, unit inputs $x_j$ in the **ambient**
space and members of the family to get
$$
 \left\|pp^t-\sum_j w_j\Phi_j(x_jx_j^t)\right\|_1+
            \sum_j w_j b_j <\epsilon .                            \tag{12}
$$
There is no a priori bound on the number of summands or on the cost
$C=\sum_j w_j\|\Phi_j\|_{1\to1}$. Unbounded coefficients before taking
limits are permitted. It suffices to check the test on $T$ by
approximating any limit direction first. If $T$ is semialgebraic,
then for some $A\ge1$ and nonnegative integer $a$ determined by
the proposed family and test set,
$$
   E_L^2\le\epsilon+A\epsilon^{-a}R_K,\qquad 0<\epsilon\le1 .        \tag{13}
$$
In particular for $E_K^2\le1/2$,
$$
   E_L\le\sqrt{1+A}\,2^{1/(2a+2)} E_K^{1/(a+1)}.
$$
The most useful test set for avoiding circular constants is the
entire unit sphere. It can also be an explicitly prescribed larger
set of candidates certified independently of the error values.

**Proof.** Put $d=\dim\operatorname{Sym}(Y)$. Apply elementary
conic reduction to the triples
$(\Phi_j(x_jx_j^t),b_j,\|\Phi_j\|_{1\to1})$ in dimension $d+2$.
A real dependence permits a weight to be removed while all three
sums stay fixed. Thus $d+2$ terms suffice. Allow zero terms.

For each accuracy there is a uniform finite bound on the cost.
An approximation with strict inequality works on a neighborhood
of the test direction. Use compactness of $\overline T$.
The supremum over this compact set of the infimal costs is a
finite, nonincreasing semialgebraic function $g(\epsilon)$.
Indeed infima and suprema are expressed by inequalities with
quantifiers over the reals. The matrix norms are semialgebraic
by the real spectral theorem and compact maximization, and
the length of a representation is bounded as just shown.
This uses only real projection for semialgebraic sets.

For clarity, a power bound follows without a regularity
hypothesis on the optimal decompositions. The graph of $g$ has
empty interior. In a finite polynomial sign description some
nonzero describing polynomial must vanish at each graph point.
Their product $P$ is nonzero and $P(\epsilon,g(\epsilon))=0$.
The leading coefficient of $P$ as a polynomial in its second
argument is bounded below in absolute value by $c\epsilon^a$
for sufficiently small positive $\epsilon$, for some $c>0$ and
integer $a\ge0$. All the other coefficients are bounded. The
ordinary polynomial root bound gives
$g(\epsilon)+1\le A\epsilon^{-a}$, enlarging $A$ away from zero
by monotonicity. This proof separates the source of the exponent
from the geometry used to establish (11) and (12).

To conclude, take $Q=(1-E_L^2)I-pp^t$ at a worst direction.
It has operator norm at most one. By (11),
$\Phi_j^*Q+b_j I\in P_K$. Applying (1) directly to this shifted
form would also charge the shift in the cost. Instead use the
eigenvector proof of (1) with the bound $-b_j$ in place of
zero. It gives
$$
      \lambda_{\min}(\Phi_j^*Q)\ge
            -R_K\|\Phi_j\|_{1\to1}-(1+R_K)b_j .
$$
One can remove the extra factor on the defect by using (12) at
accuracy $\epsilon/2$ when $R_K\le1$. For $R_K>1$ the asserted
bound is automatic. Pair with $Q$ and enlarge $A$ to absorb the
factor $2^a$. This proves (13), with the zero case obtained by
sending $\epsilon$ to zero.

The defect in (12) is **weighted**. A vanishing defect on single
generators with a diverging sum of weights need not work. For
example, let $K=X=\mathbb R$ and let $L$ be the two coordinate
axes in $\mathbb R^2$. Use maps $z\mapsto t z pp^t$ for unit
$p$ and $t>0$. A single input square generates each test at
weight $1/t$, and the unweighted defect is at most $t$. Yet
$E_L^2=1/2$ while $E_K=0$. This also shows why testing only
operators converging to zero can give a spurious comparison.

In particular (3) plus semialgebraic generation **in closure**
on the entire test sphere already gives a power law, independent
of whether the optimal representations have bounded cost.
The argument does not supply the missing admissible maps for
the three polynomial-evaluation problems.
