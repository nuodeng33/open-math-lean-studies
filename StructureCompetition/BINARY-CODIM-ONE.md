# A single inactive critical direction is impossible for a binary form

These are independent restrictions preceding the
[all-degree classification](BINARY-CLASSIFICATION.md).

Use the real binary forms of degree $d\ge3$, with Bombieri norm
$\|\sum_k c_k x^{d-k}y^k\|_B^2=\sum_k c_k^2/\binom dk$.
Write $P(\theta)=P(\cos\theta,\sin\theta)$ and $G=P'$ for angular
differentiation, with homogeneous operator $x\partial_y-y\partial_x$.

**Proposition.** Suppose $P$ is nonconstant on the circle,
$\|P\|_\infty=1$, and $G$ has $d$ distinct real projective zeros.
If $P$ locally maximizes $\|P\|_B$ on the spectral unit ball, then
the number of projective lines with $|P|=1$ cannot equal $d-1$.
If the number is $d$, $P$ is a rotation of the degree-$d$ harmonic.

[BINARY-FORMS](BINARY-FORMS.md) proves the real and simple root
hypothesis for every nonconstant local maximum. We retain it as an
explicit input here to separate the proofs.

## 1. Normal form

Suppose there is just one inactive critical line. Rotate it to $y=0$
and write $G=yQ$. Since every line of $Q$ is a contact, and since the
contact is stationary,
$$
      (x^2+y^2)^d-P^2=Q^2 S
      \tag{1}
$$
for a real quadratic form $S$. The factors in $Q$ are distinct.
Each contact is nondegenerate because the corresponding zero of $G$
is simple. Thus $S$ is positive definite. At $(1,\pm i)$ Euler's
identity gives $G=\mp id P$ and $G\ne0$ by the real-root assumption.
Consequently
$$
           S=y^2/d^2+c(x^2+y^2),\qquad c>0.
$$
Indeed the difference from $y^2/d^2$ vanishes on both complex lines,
and positivity gives the sign of the constant.

Let $b=(1+d^2 c)^{-1/2}\in(0,1)$ and $u(\theta)=\arccos(b\cos\theta)$.
On a small interval avoiding zeros of $G$, equation (1) gives
$$
        \frac{|P'|}{\sqrt{1-P^2}}
           =\frac{d|\sin\theta|}{\sqrt{1+d^2c-\cos^2\theta}}
           =d|u'(\theta)|.
$$
Integration, then real analytic continuation on the whole line, yields
$P(\theta)=\cos(d u(\theta)+\phi)$ for some phase $\phi$. Either sign
of the integrated derivative can be absorbed into this phase. The
formula is even in $\theta$, so homogeneity gives
$P(\pi-\theta)=(-1)^d P(\theta)$. As $u(\pi-\theta)=\pi-u(\theta)$
this forces $\sin\phi=0$. We conclude
$$
            P(\theta)=\pm T_d(b\cos\theta),
             \qquad \cos(\pi/d)<b<1 .                              \tag{2}
$$
Here $T_d$ is the Chebyshev polynomial. All $d-1$ internal critical
values of its argument $\cos(j\pi/d)$ must occur in $(-b,b)$ to
supply the required contacts on $0<\theta<\pi$, giving the lower
bound. The family (2) is feasible for the entire indicated interval,
by homogenizing with $x^2+y^2$.

For comparison, if all $d$ critical lines are contacts, the same
divisibility gives $(x^2+y^2)^d-P^2=G^2/d^2$ by evaluating the constant
quotient at $(1,i)$. The angular differential equation then gives
$P(\theta)=\cos(d\theta+\phi)$.

## 2. A restriction from the top harmonic

Write the harmonic expansion on the circle as a sum of real cosine
terms of frequencies $d-2j>0$ with phases and amplitudes $a_j\ge0$,
together with a constant $a_{d/2}$ if $d$ is even. Set $a=a_0$.
Let $b_j=a_j^2$ for positive frequencies and $b_{d/2}=2a_{d/2}^2$
for the constant. Then
$$
   2^{1-d}\|P\|_B^2=\sum_j\frac{b_j}{\binom dj}.
   \tag{3}
$$
Indeed in the unitary coordinates $(x\pm iy)/\sqrt2$ the complex
monomials of a fixed degree are orthogonal with squared norms
$1/\binom dj$. A positive frequency contributes conjugate coefficients
of modulus $2^{d/2-1}a_j$ and a constant contributes one coefficient
$2^{d/2}a_{d/2}$.

A local maximum on the spectral unit ball satisfies
$\langle P,V\rangle_B\le\|P\|_B^2$ for every feasible $V$, by considering
the line segment toward $V$. Testing the unit degree-$d$ harmonic of
the same phase as the top term gives $a\le 2^{1-d}\|P\|_B^2$.
If $P^2+(P'/d)^2\le1$ pointwise, as follows here directly from
(1) and $S\ge y^2/d^2$, integration on the circle gives
$$
    \sum_j b_j\frac{1+(1-2j/d)^2}{2}\le1 .
$$
For $j\ge1$ the weight times $\binom dj$ is at least
$C=d-2+2/d$. There is equality at $j=1$, and for $j\ge2$ use
$\binom d2/2\ge C$ when $d\ge4$. Combining with (3) gives
$$
       a\le a^2+(1-a^2)/C,\qquad
       a<1\quad\Longrightarrow\quad a\le\frac1{d-3+2/d}.             \tag{4}
$$
In (2), $a=b^d$ by the leading term of $T_d$. If $d\ge6$ then
$$
 a>\cos^d(\pi/d)\ge27/64>1/(d-3+2/d),
$$
a contradiction. The monotonicity of $\cos^d(\pi/d)$ follows by
differentiating its logarithm in real $d$ and using
$\log\cos u+u\tan u>0$ for $0<u<\pi/2$.

## 3. Small orders

Set $s=b^2$. Direct homogenization and the coefficient formula for
the Bombieri norm give the following strictly increasing squared
norms along (2).

* At $d=3$ one obtains $s[(4s-3)^2+3]$, with derivative
  $12(2s-1)^2$. The isolated stationary point is not an extremum.
* At $d=4$ set $F=8s^2-8s+1$. The squared norm is
  $F^2+(2-8s)^2/6+1$. For $1/2<s<1$ its derivative is
  $16(2s-1)F+(8/3)(8s-2)\ge32(1-s)/3>0$ by $F\ge-1$.
* At $d=5$ set $F=16s^2-20s+5$. The squared norm is
  $s[F^2+10(1-2s)^2+5]$. Its derivative is
  $$
       F(80s^2-60s+5)+10(1-2s)(1-6s)+5
                  \ge20s^2-5s+35/4>0.
  $$
  Indeed $F\ge-5/4$ and $80s^2-60s+5\ge0$ for
  $s\ge\cos^2(\pi/5)=(3+\sqrt5)/8$.

In each case increasing $s$ slightly contradicts local maximality.
This proves the proposition.

## 4. A quantitative exclusion when few directions are inactive

This section retains the hypothesis of $d$ simple real projective critical
directions. Let $l$ count the inactive ones. For every sequence of
nonharmonic local maxima with $d\to\infty$ we obtain
$$
                  \liminf \frac{l}{\sqrt d}\ \ge\ \frac1{\sqrt2}.
                  \tag{5}
$$
In particular the one-direction obstruction is part of a larger
excluded range. This does not preclude nonharmonic local maxima
with many inactive critical directions.

First (4) applies without the one-direction hypothesis. The needed
pointwise inequality $P^2+(P'/d)^2\le1$ is the classical refined
Bernstein inequality for bounded trigonometric polynomials. Here is
a direct proof. If it fails at some $\theta_0$, compare with
$V=A\cos(d\theta-\phi)$ for $A>1$ sufficiently close to one, choosing
the phase so $V=P$ there with matching derivative sign and
$|V'|<|P'|$. Between each pair of successive extrema of $V$ there is
a zero of $P-V$ by strict opposite signs at the endpoints. The interval
containing $\theta_0$ has at least three zeros, by the strict derivative
comparison there. This gives more than $2d$ zeros in a period,
impossible for a nonzero trigonometric polynomial of degree at most $d$.
Consequently $a\le1$ and $a=1$ forces a pure harmonic by the integrated
inequality. For the remaining cases the upper bound in (4) applies.

Consider the $d$ consecutive critical arcs in a projective period of
length $\pi$. Let $m$ count the arcs with two active endpoints, and
put $r=d-m\le2l$. On any of these $m$ arcs, $P$ moves monotonically
between opposite signs of unit magnitude. This includes the arc
crossing the end of a period, by using an angular lift to $\mathbb R$.
Its length $h_i$ is at least $\pi/d$, by integrating the derivative
bound for $\arcsin P$. Inside each arc choose $\xi_i$ with
$|G(\xi_i)|\ge 2/h_i$ by the mean value theorem. Thus
$$
       \left(\prod_{i=1}^m |G(\xi_i)|\right)^{1/m}
                            \ge \frac{2m}{\pi}.                    \tag{6}
$$
We may assume $m\ge2$, as the other cases already give $l\ge(d-1)/2$.

List the left endpoints $\alpha_1,\ldots,\alpha_m$ of these arcs in
increasing cyclic order, extending by $\alpha_{i+m}=\alpha_i+\pi$
and similarly for $\xi_i$. The two lists strictly interlace. Then
$$
          \prod_{i,j=1}^m 2|\sin(\xi_i-\alpha_j)|\le 2^m.
          \tag{7}
$$
Indeed for each $0\le k<m$, the angles $\xi_i-\alpha_{i-k}$ lie in
$(0,\pi)$ and have mean $u+k\pi/m$, where
$u=m^{-1}\sum_i(\xi_i-\alpha_i)\in(0,\pi/m)$. Concavity of
$\log\sin$ bounds their product of doubled sines by
$[2\sin(u+k\pi/m)]^m$. Multiply over $k$ and use
$\prod_{k=0}^{m-1}2\sin(u+k\pi/m)=2\sin(mu)$.

For an arbitrary additional critical direction $\gamma$, sort the
projective distances from the $\xi_i$ to $\gamma+\pi/2$ as
$\delta_1\le\cdots\le\delta_m$. For $k\ge3$,
$2\delta_k\ge(k-2)\pi/d$. Indeed the closed centered interval
of that length contains $k$ chosen points and hence at least $k-2$
of their whole arcs, since the disjoint interiors of the arcs permit
at most two to cross its endpoints. If $\delta_k=\pi/2$ the bound
is immediate. It follows that
$$
 \begin{aligned}
  \prod_{i=1}^m2|\sin(\xi_i-\gamma)|
       &\le4\prod_{j=1}^{m-2}2\cos(j\pi/(2d))\\
       &=\frac{4\sqrt d}{\prod_{j=1}^{r+1}2\sin(j\pi/(2d))}
       \le 4\sqrt d\frac{(d/2)^{r+1}}{(r+1)!}=:B_{d,r}.
 \end{aligned}                                                      \tag{8}
$$
The equality uses the elementary product
$\prod_{j=1}^{d-1}2\sin(j\pi/(2d))=\sqrt d$, from factoring
$(z^{2d}-1)/(z-1)$ at $z=1$. The last inequality uses the chord bound
for sine.

Let $\Gamma$ contain one representative of each of the $d$ projective
roots of $G$. Comparison of its top Fourier coefficient gives
$$
       |G(\theta)|=\frac{da}{2}
            \prod_{\gamma\in\Gamma}
                               2|\sin(\theta-\gamma)|,
$$
where each of the $d$ lines occurs once. Equations (6)–(8) and (4)
yield the finite restriction
$$
             \frac{2m}{\pi d}\, B_{d,r}^{-r/m}
                         \le a\le\frac{1}{d-3+2/d}.                \tag{9}
$$

For (5), take any subsequence along which $l/\sqrt d$ stays bounded.
Passing to a further subsequence let $r/\sqrt d\to c\ge0$. Since
$m/d\to1$, (9) gives
$$
               \log d+O(1)\le\frac{r}{m}\log B_{d,r}.
$$
If $c=0$, the right side is $o(\log d)$ by (8). For $c>0$, use
$\log((r+1)!)\ge (r+1)\log(r+1)-(r+1)$ to bound the right side by
$(c^2/2+o(1))\log d$. Therefore $c\ge\sqrt2$. Since $2l\ge r$,
the claimed lower limit follows.

## 5. A stronger exclusion using the exterior inverse

With the same notation and hypotheses as §4, one in fact has
$$
 \log(d-3+2/d)\le-\log a
        \le \frac{\pi r}{2}\tan\!\left(\frac{\pi r}{2d}\right)
       \qquad(0<r<d).                                             \tag{10}
$$
Consequently any sequence of nonharmonic local maxima under
consideration with $d\to\infty$ satisfies
$$
           \liminf \frac{l}{\sqrt{d\log d}}\ \ge\ \frac1\pi.
           \tag{11}
$$
This replaces the elementary asymptotic (5) at the expense of a
complex analytic argument. The finite bounds need not be equally
strong at small $d$.

Rotate to make the top term $a\cos(d\theta)$ and define
$$
 p(z)=P\left(\frac{z+z^{-1}}2,\frac{z-z^{-1}}{2i}\right),
                 \qquad C(w)=\frac{w^d+w^{-d}}2.
$$
The leading and trailing Laurent coefficients of $p$ both equal $a/2$,
which is nonzero since $G$ has $d$ simple real projective zeros. The
finite critical points of $p$ in $\mathbb C^*$ all lie on the unit
circle. Indeed $izp'(z)$ gives $G$ there, and the $2d$ angular zeros
exhaust its Laurent degree. In particular all finite critical values
are in $[-1,1]$.

### The exterior branch

For $|w|>1$, $C(w)\notin[-1,1]$. The equation
$$
                         p(z)=C(w)
$$
has $2d$ distinct roots avoiding the unit circle. For large $w$
there are $d$ exterior roots, analytic near infinity with respective
asymptotics $\zeta^j a^{-1/d}w$, $\zeta=e^{2\pi i/d}$, $0\le j<d$.
This follows by using $z/w$ and $1/w$ in the equation and applying
the implicit function theorem at the $d$ distinct nonzero limits.
The other $d$ roots lie inside, as is seen by applying the same
argument to $1/z$. The root counts persist throughout the exterior.
Each root continues analytically along every path there by simplicity
and the nonzero fixed extreme Laurent coefficients. Monodromy is
trivial since a large circle generates the fundamental group and the
branches there are single-valued.

Write $F$ for the branch with $F(w)\sim a^{-1/d}w$. The exterior roots
are $F(\zeta^j w)$, and $F(-w)=-F(w)$ by uniqueness at infinity and
the parity of both sides. The function extends continuously to the
circle. To see this at any boundary point, the roots remain bounded
on approach and their possible limits belong to a finite set. The
cluster set of $F$ is connected, by intersecting the nested compact
closures of its images of connected exterior half-neighborhoods.
It is therefore a singleton. This also gives continuity of the
extension, by approximating boundary points by nearby exterior points.

### How the full arcs lift

On each critical arc counted by $m$, take angular lifts and match
the strictly monotone value $P(\theta)$ to $\cos(dt)$ on an interval
of length $\pi/d$ with the same monotonicity. On the open intervals
$\theta=\theta(t)$ has strictly positive derivative. The simple
solution $z=e^{i\theta(t)}$ continues analytically in $w$ across any
interior point $w=e^{it}$. The radial logarithmic derivative of this
local solution there is $\theta'(t)>0$ by the Cauchy–Riemann equations
in the coordinate $w=e^{\tau+it}$. It therefore lies outside the unit
circle for nearby exterior $w$. It agrees with one of the
$F(\zeta^j w)$ there. The index $j$ is locally constant and hence
constant along the open interval, since two different exterior
branches meeting this simple solution would coincide by uniqueness.

After shifting $t$ by $2\pi j/d$, the entire open interval is
therefore carried by $F$ to the specified angular arc. The shifted
intervals are disjoint modulo $\pi$, since $F(-w)=-F(w)$ and distinct
arcs are disjoint in a projective period. Write $E$ for their union
modulo $\pi$, and $L=\pi-|E|=\pi r/d$. On $E$ the function
$u(t)=\log|F(e^{it})|$ vanishes. It is continuous, nonnegative and
$\pi$-periodic on the full circle.

### Poisson's formula

The function $\log|F(w)|-\log|w|$ is harmonic in the exterior and
bounded at infinity, with limit $-(\log a)/d$. By the mean value
property after inversion and the Poisson formula, for $\tau>0$
$$
 \begin{aligned}
  \frac1\pi\int_0^\pi u(s)\,ds&=-\frac{\log a}{d},\\
  \log|F(e^{\tau+it})|
        &=\tau+\frac1\pi\int_0^\pi
               \frac{\sinh(2\tau)}{\cosh(2\tau)-\cos(2(t-s))}
                                     u(s)\,ds .
 \end{aligned}
$$
For $t\in E$ the boundary data vanish near $t$, so the derivative
at $\tau=0$ is
$$
             \theta'(t)=1+\frac1\pi\int_0^\pi
                              \frac{u(s)}{\sin^2(s-t)}\,ds.
$$
Here $\theta$ is the angular lift on the corresponding open interval.
Its total increase on all those intervals is at most $\pi$, since
their images are the disjoint full arcs. Thus
$$
      L\ \ge\ \int_E(\theta'(t)-1)\,dt
      =\frac1\pi\int_0^\pi u(s)
                         \int_E\frac{dt}{\sin^2(s-t)}\,ds ,
$$
understood as an integral of a nonnegative kernel, or restricting
the outer integral to $u(s)>0$. For each such $s$ the inner integral
is at least $2\cot(L/2)$. Among sets of length $\pi-L$ the smallest
integral comes from deleting the centered interval of length $L$
around $s$, since the kernel decreases with projective distance
from $s$. Integration on that complement gives the stated constant.
Consequently $L\ge2\cot(L/2)(-\log a)/d$. This proves (10), using
(4) for its lower bound.

Finally, along any subsequence with $l=O(\sqrt{d\log d})$ we have
$r\le2l=o(d)$ and (10) gives
$$
      (1+o(1))\log d
         \le (1+o(1))\frac{\pi^2r^2}{4d}
         \le (1+o(1))\frac{\pi^2l^2}{d}.
$$
The other subsequences do not weaken the lower limit in (11).
