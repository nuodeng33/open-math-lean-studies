# A line test for uniformity over moving eighth-power centers

This concerns six products at degree 32. Work on the centered
monic slice modulo $E=\langle1,X,X^2,X^4\rangle$ and write
$I=\{3,5,6,\ldots,30\}$. For $Q=X^4+aX^2+bX+c$, set
$\rho(Q)=\max(|a|^{1/2},|b|^{1/3},|c|^{1/4})$ and
$\mathcal S=\{Q:\rho(Q)=1\}$.

Let $\mathcal B$ be the open set covered by the regular physical
B sections of [PURE-CENTER-32](PURE-CENTER-32.md). Here we allow
every fixed real frame $U=\sigma X$, $Z=U^4-AU^2-BU-C$,
$\sigma\ne0$, the real fourth pivot nonzero and the full square
derivative invertible. The condition is semialgebraic by projection
of these algebraic conditions. It is open by local inversion with
the frame fixed. It is invariant under
$Y(X)\mapsto h^{-32}Y(hX)$, $h>0$, by changing the frame.
In particular the B cases of
[ORDINARY-356](ORDINARY-356.md) and
[PURE-RADIUS-32](PURE-RADIUS-32.md) belong to $\mathcal B$.

For $r>0$ consider the following set of scalar directions:
$$
  B(Q,r)=\left\{u\in[-1,1]:
     \exists (p_i)_{i=5}^{30}\in[-1,1]^{26},\
     Q^8+r\left(uX^3+\sum_{i=5}^{30}p_i X^i\right)
                           \notin\mathcal B\right\}.
$$
Avoiding this set means that **every** choice of the other
coefficients in the indicated box works at the same cubic entry.
For $q\in\mathcal S$ put
$$
             G(q)=\{t\in\mathbb R:q^8+tX^3\notin\mathcal B\}.
$$
The sets $G(q)$ are compact and all lie in the same region
$2^{-256}\le |t|\le C$ by the two cited estimates. The upper
bound uses boundedness of all the coefficients of $q^8$.

**Theorem.** With length denoted by vertical bars,
$$
 \boxed{\displaystyle
    \lim_{r\downarrow0}\sup_Q |B(Q,r)|
       =\sup_{q\in\mathcal S,\ \lambda>0}
          \frac{|G(q)\cap[-\lambda,\lambda]|}{\lambda} .}          \tag{1}
$$
The supremum on the left allows all centered monic quartics.
Consequently the exceptional cubic width tends to zero uniformly
over these centers exactly when $G(q)$ is finite for every normalized
shape. If it tends to zero it is $O(r^\gamma)$ for some $\gamma>0$.
This implication gives a uniform upper bound of the same order
for the fraction of missed directions in the whole box. The
equivalence in (1) concerns the projection with the existential
quantifier above.

**Proof.** For the lower bound fix a shape and $\lambda>0$.
With $\rho=(r/\lambda)^{1/29}$ take $Q(X)=\rho^4q(X/\rho)$.
Set every $p_i=0$. Dilation by $\rho$ gives exactly
$q^8+\lambda uX^3$. Hence the lower bound in (1) holds for
each $r>0$ separately.

For the upper bound take a sequence $r\to0$ and quartics
approaching the upper limit of the supremum. For $\rho(Q)\ge1$
the pure radius covers the entire box once $r<2^{-256}$.
For $\rho(Q)=0$ the three-coordinate bound gives
$|u|\lesssim r^{4/25}$ on failures.
Otherwise pass to $0<\rho=\rho(Q)<1$ and put
$\lambda=r/\rho^{29}$. Passing to a subsequence, suppose
$\lambda$ has a limit in $[0,\infty]$.

* At limit zero, $r/\rho^{32-i}\le\lambda$ for every $i\in I$,
  so the entire box is covered.
* At limit infinity, the ordinary three-coordinate estimate
  (3) of ORDINARY-356 gives
  $|u|\lesssim\lambda^{-1}+r^{4/25}$. The possible length
  again tends to zero.
* At a positive finite limit $\lambda_*$, $\rho\to0$.
  The shapes $\rho^{-4}Q(\rho X)$ have a subsequence
  converging to some $q\in\mathcal S$. The normalized perturbation is
  $$
       \lambda uX^3+\lambda\sum_{i=5}^{30}\rho^{i-3}p_i X^i .
  $$
  For each fixed $u$ it converges to $\lambda_* uX^3$ uniformly
  over all the other coefficients. When $\lambda_* u\notin G(q)$
  the entire corresponding column eventually belongs to the open
  regular image. Integrating the upper limit of the indicators on
  $[-1,1]$ proves the upper bound in (1).

Each $G(q)$ is a one-variable semialgebraic set, so zero length
is equivalent to finiteness. To obtain the power bound, the length
function $S(r)=\sup_Q|B(Q,r)|$ is semialgebraic as well. Indeed a
quantifier-free formula for the scalar fibers uses finitely many
polynomials of fixed degrees. Their roots uniformly bound the
number of component intervals after identically zero tests are
ignored. One can therefore quantify over their ordered endpoints
and sum their lengths, and the bounded supremum is again described
by real quantifiers. The graph of $S$ has empty interior and lies
in a nonzero polynomial zero set. Remove all factors of $r$ from
such a polynomial $F(r,t)$. If $S(r)\to0$, write
$F(0,t)=t^k V(t)$ with $k\ge1$ and $V(0)\ne0$. Then
$|S(r)|^k\lesssim r$ by subtracting $F(r,S(r))=0$. This proves
the rate.

**Ordinary volume.** The same proof applies to the larger open
set $\operatorname{int}\overline{\mathcal B}$. Thus a sufficient
condition for uniform density in full direction boxes is that on
each normalized cubic line only finitely many points lie outside
$\operatorname{int}\overline{\mathcal B}$. The part in this
interior but outside $\mathcal B$ has ambient measure zero by
semialgebraicity. Conversely if even one such line contains
a point outside $\overline{\mathcal B}$, a whole interval of
cubic values stays outside the closure under small perturbations.
Taking the moving quartics of the lower-bound proof, all the
other direction entries become uniformly negligible on a smaller
interval. Thus uniform density of this chart fails. This leaves
open what happens when a normalized cubic line contains an
interval on the boundary. The argument does not assert a gap in
the full six-product problem.
