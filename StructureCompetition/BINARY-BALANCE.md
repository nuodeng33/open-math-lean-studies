# Every balanced real binary form

Let $d\ge3$. For $u_t=(\cos t,\sin t)$ let $P(t)=P(u_t)$ be the
restriction of a real binary homogeneous form of degree $d$. Normalize
$\max_t|P(t)|=1$. A contact is a projective line with $|P(t)|=1$.
Write $\ell_t(x)=u_t\cdot x$. Call $P$ **balanced** if
$$
          P=\sum_{i=1}^k \lambda_i\sigma_i \ell_{t_i}^d,\qquad
          \lambda_i>0,\qquad P(t_i)=\sigma_i\in\{-1,1\},
                                                                    \tag{1}
$$
where the listed lines are distinct. The list is a support. Other
contacts are initially allowed. This is the usual first-order
condition for minimizing the spectral-to-Bombieri ratio, as in
[Agrachev, Kozhasov and Uschmajew, Theorem 1.11](https://arxiv.org/pdf/1904.00488).
We use the Bombieri norm in which the monomials $x^{d-j}y^j$ are
orthogonal of squared norm $\binom dj^{-1}$.

**Theorem 1 (all balances).** Up to rotations and an overall sign,
the following list exhausts the balanced real binary forms.

* In even degree there is the radial form $(x^2+y^2)^{d/2}$.
* There is the pure power $x^d$. With exactly two supported lines
  the forms are $x^d\pm y^d$ up to orthogonal changes and overall sign.
* Every other nonconstant form in the list has an integer $k\ge3$
  and $e\in\{0,1\}$ of one of the following types.
  $$
  \begin{array}{c|c|c}
    e&\text{range}&\text{contact signs in a projective period}\\ \hline
    0 & d\ \text{even},\ 2k\le d & \text{all equal}\\
    1 & k\le d,\ k\equiv d\pmod2 & \text{alternating}
  \end{array}
  $$
  The form is the spectral normalization of
  $$
                  \sum_{j=0}^{k-1}(-1)^{ej}\ell_{j\pi/k}^d .
                                                                    \tag{2}
  $$

In every nonconstant case the support consists of **all** contacts,
the positive coefficients in (1) are unique, and they are equal.
The angular contact locations are equally spaced. In odd degree
the two-axis case is separate because two lines cannot alternate
cyclically with the odd terminal sign.

**Theorem 2 (local maxima).** The only local maxima of the Bombieri
norm on the spectral unit ball are rotations of
$\operatorname{Re}(x+iy)^d$, and, in even degree, the two radial
forms $\pm(x^2+y^2)^{d/2}$. The former are global maxima. The latter
are strict, nonglobal local maxima. Equivalently the same forms
after Frobenius normalization are the local minima of the spectral
norm on the real symmetric binary tensor sphere. The global value
has square $2^{1-d}$.

The harmonic's global optimality is already known from
[Agrachev, Kozhasov and Uschmajew, Theorem 1.1](https://arxiv.org/pdf/1904.00488).
The present argument classifies the whole first-order list and
distinguishes the local maxima. It requires neither asymptotics
nor a separate real-root reduction.

## 1. The sign variation test

We use [Reznick, *On the length of binary forms*, Theorem 3.2,
pp. 8–9](https://reznick.web.illinois.edu/hdfv3.pdf#page=8),
the homogeneous form of Sylvester's sign variation rule. If a
nonzero real form of degree $h$ has a presentation
$$
              R=\sum_{i=1}^s c_i\ell_{t_i}^h,\qquad
                 t_1<\dots<t_s<t_1+\pi,\qquad c_i\ne0,\quad s\ge2,
$$
its number of real projective roots with multiplicity is at most
the number $V$ of sign changes of the coefficients, including the
comparison with $c_{s+1}=(-1)^h c_1$.

For completeness, suppose $V<h$, so $h-V$ is positive even.
Take a product $A$ of one linear equation of a line chosen inside
each sign-changing arc of the input directions. With a suitable
overall sign, $c_i A(u_{t_i})>0$ for every $i$. Hence
$A(\partial)R$ is a positive combination of the even powers
$\ell_{t_i}^{h-V}$ and is positive definite, since the directions
span the plane. Each nonzero directional derivative loses at most
one real projective root by Rolle's theorem with multiplicities.
In coordinates with derivative $\partial_x$, apply the univariate
statement to $R(x,1)$, observing that the root multiplicity at
infinity stays unchanged. All intermediate derivatives are nonzero
because the final one is positive definite. This proves the test.

## 2. Two possible sign patterns

Suppose $P$ is nonconstant on the unit circle. Its angular derivative
is a nonzero form of degree $d$, so it has at most $d$ contact lines.
If $k=1$, the contact equation gives the pure power up to sign.
If $k=2$, angular stationarity at $t_1$ forces
$$
        \cos^{d-1}(t_2-t_1)\sin(t_2-t_1)=0 .
$$
The lines are perpendicular and the contact equations give the two
coefficients equal to one. For $d>2$ neither the one- nor two-term
form has any other contacts, by $|x|^d+|y|^d<1$ when $x^2+y^2=1$
and $xy\ne0$.

Now order the $k\ge3$ support lines cyclically in a projective
period using $\sigma_{k+1}=(-1)^d\sigma_1$. Suppose both a sign
change and a sign repetition occur. Start at a support line preceded
by a change and followed by a repetition, and rotate it to $t_1=0$.
Thus $0<t_2<\dots<t_k<\pi$,
$\sigma_2=\sigma_1$ and $\sigma_k=(-1)^{d-1}\sigma_1$.
Consider the ordinary directional derivative
$$
               H=\partial_y P=
        d\sum_{j=2}^k\lambda_j\sigma_j\sin(t_j)\,\ell_{t_j}^{d-1}.
$$
Its coefficients have signs $\sigma_2,\ldots,\sigma_k$ with no
additional change at the end of the degree-$(d-1)$ period. At the
contacts, angular stationarity and Euler's identity give
$\nabla P(u_{t_j})=d\sigma_j u_{t_j}$. Thus $H(t_j)=d\sigma_j\sin t_j$
for $j\ge2$. In particular $H$ is nonzero, and each sign change in
its coefficient list already forces a root strictly between consecutive
angles among $t_2,\ldots,t_k$. But $H(t_1)=0$ is one more root,
contradicting §1.

Consequently the signs are all equal or alternate. Equal signs
require even degree. In that case, after a sign change of the form,
the nonzero binary form $(x^2+y^2)^{d/2}-P$ has a double root or
higher at each support direction, so $2k\le d$. Alternating signs
require $d\equiv k\pmod2$, and $k\le d$ was already observed.

## 3. The equally spaced comparison form

Fix an allowed pair $k,e$ and denote the normalized form (2) by $Q$.
In the angular expansion of $\ell_0^d=\cos^d t$, the coefficient
of every cosine of nonnegative frequency $h\le d$ with $h\equiv d$
modulo two is positive. Summing the rotated copies with the signs
in (2) retains precisely the frequencies
$$
                     h\equiv ek\pmod{2k}.
$$
Indeed their complex exponential coefficients are multiplied by a
geometric sum with ratio $(-1)^e\exp(-ih\pi/k)$, a $k$-th root of
unity. Surviving coefficients are multiplied by $k$. Thus after
normalization $Q$ is a convex combination with positive weights
of the surviving cosines. For $e=0$ the frequencies $0$ and $2k$
both occur. For $e=1$ frequency $k$ occurs. At angles $j\pi/k$ all
the retained cosines agree at $(-1)^{ej}$, and equality in absolute
value is impossible elsewhere by these specified frequencies.
This proves that $Q$ is balanced and has exactly the stated $k$
contacts.

## 4. A comparison of two supports

Let $P$ have support as in §2 and let $Q$ be a rotated and signed
copy of the comparison form of §3. Suppose the two supports differ,
and put $R=P-Q$. The $k$ supported points of $P$ cannot all be
contacts of $Q$, so $R$ is nonzero. Use the union of the two
support lists on a projective period, retaining even sites whose
net coefficient in $R$ vanishes. Call a site an anchor if $R$ is
nonzero there.

At every anchor the coefficient of the corresponding power in the
difference has the sign of $R$ at that site. For a support site of
$P$ alone this follows from $P=\pm1$ there and $|Q|\le1$. The same
argument applies to sites of $Q$ alone. At a common site with
different signs both assertions agree. All other sites in the union
are zeros of $R$ of multiplicity at least two, because both functions
attain the same signed extremum there. This includes any site of $Q$
alone that is an unlisted contact of $P$.

There is at least one anchor, as just noted. There are at least two
nonzero coefficients in $R$, since each of the two different supports
of equal size contributes at least one unshared site. Apply §1 to $R$,
deleting the zero coefficients, and divide the projective period into
arcs from one anchor to the next. In the case of a single anchor take
the whole period with the terminal sign convention. In such an arc
let $p$ be the number of interior union sites. If $p=0$, the number
of coefficient sign changes on the arc is precisely the indicator
of opposite endpoint signs, which is a lower bound for interior roots.
For $p\ge1$, at most $p+1$ coefficient sign changes are possible
on the arc, whereas there are at least $2p$ roots with multiplicity,
and at least $2p+1$ if the endpoint signs differ by parity of the
total root multiplicity. Each arc therefore contributes at least
as many roots as sign changes. Since §1 bounds the total number of
roots by the total number of sign changes, two configurations are
impossible.

* two or more successive union sites that are zeros,
* a single zero site between consecutive anchors of opposite signs.

### All gaps must coincide

Write $h=\pi/k$. If one gap between consecutive support sites of $P$
is exactly $h$, align two consecutive sites of $Q$ with its endpoints
and choose the sign so both values agree there. Both endpoints are
then consecutive zero sites of the difference. This is impossible
if the supports differ, so in this case the supports agree and are
equally spaced.

If no gap equals $h$, some gaps are smaller and some larger. Choose
a site of $P$ with one adjacent gap smaller and the other larger
than $h$. Align a site of $Q$ there with the same sign. The two
neighboring sites in the union are furnished one by $P$ and one by
$Q$, because of the strict gap inequalities. If either neighbor is
a zero site there are two successive zero sites. Otherwise both are
anchors, and their signs in $R$ are opposite. Indeed both functions
have the same prescribed sign pattern on their own lists, and the
two neighbors have the same sign in their respective lists, with
the $Q$ contribution subtracted. This gives the second forbidden
configuration. All cases except equal spacing have been excluded.

With equal spacing choose $Q$ to agree on every support value. Then
$P-Q$ belongs to the span of the listed powers and is orthogonal
to each one by evaluation, so $P=Q$. The powers are linearly
independent by homogeneous interpolation on $k\le d$ projective
lines. This proves uniqueness and equality of the weights.
The radial form in even degree is also balanced, by averaging
the powers over the circle and using finite convex representation
or an equally spaced grid with more than $d$ points. This proves
Theorem 1.

## 5. Local maxima within the classified list

Every local maximum on the spectral ball has spectral norm one
by scaling and satisfies (1). Indeed if the form does not lie in
the convex cone of the signed contact powers, separation gives a
strictly improving linear direction pairing nonpositively with all
contacts. Subtract a small positive multiple of $P$ from that
direction to make each pairing strictly negative. Compactness
then makes a short step feasible, a contradiction. The cone is
closed since all its compact generators pair to one with $P$.

In even degree the radial $I=(x^2+y^2)^{d/2}$ is a strict local
maximum. Any feasible $I-H$ has $H$ nonnegative on the unit circle.
By rotation invariance $\langle I,H\rangle_B$ is a fixed positive
multiple of the circle average of $H$. On the compact set of
nonnegative forms of Bombieri norm one this average has strictly
positive minimum. Thus $\langle I,H\rangle_B\ge c\|H\|_B$ for
some $c>0$. Expanding $\|I-H\|_B^2$ proves strict local maximality.
The negative radial form is equivalent by sign.

A pure power is improved by adding a small multiple of a perpendicular
power. With two perpendicular powers and $d\ge4$, add a small
multiple of $x^{d-2}y^2$. Feasibility follows from
$|x|^d+|y|^d\le1-2x^2y^2$ on the circle, and the squared norm
strictly increases. For the two-axis cubic, orient the axes to make
both signs positive and rotate to $(x^3+3xy^2)/\sqrt2$. This is
$-T_3(bx)$ on the unit circle with $b=1/\sqrt2$. Increasing $b$
slightly remains feasible. The squared norm after homogenization
is $s[(4s-3)^2+3]$ for $s=b^2$, with derivative $12(2s-1)^2$,
hence strictly increasing.

For the forms of §3, if two or more frequencies occur, vary a pair of
their positive coefficients by equal opposite amounts. Either sign
of a sufficiently small variation preserves a convex combination of
cosines, hence feasibility. Strict convexity of the squared norm
forces improvement in at least one direction.

The remaining case is $Q(t)=\cos kt$ with $3\le k\le d$ and $k\equiv d$
modulo two. If $k<d$, then $d\ge5$. Put
$$
 H(t)=\sin(kt)\sin((d-k)t)
         =\tfrac12\big(\cos((2k-d)t)-\cos(dt)\big).
$$
Both frequencies have degree-$d$ parity, so $H$ represents a degree-$d$
form. Both $(Q\pm sH)/\sqrt{1+s^2}$ are feasible by Cauchy–Schwarz
on the two coordinates $\cos kt,\sin kt$. Complex unitary coordinates
$(x\pm iy)/\sqrt2$ give orthogonality of distinct frequencies,
with the squared norm of a positive-frequency cosine $h$ equal to
$2^{d-1}/\binom d{(d-h)/2}$. Therefore
$$
       \|H\|_B^2\ge 2^{d-1}/4
          > 2^{d-1}/\binom d{(d-k)/2}=\|Q\|_B^2.
$$
Averaging the squared norms of the two perturbations gives a strict
improvement, so at least one sign improves.

This leaves $k=d$, the top harmonic. Its squared norm is $2^{d-1}$,
whereas in even degree the radial squared norm is
$2^d/\binom d{d/2}<2^{d-1}$. By compactness a global maximum exists,
so the top harmonic is global and the radial pair is nonglobal.
Radial normalization between the two norm spheres inverts the ratio
and yields the tensor statement. This proves Theorem 2.

## 6. The critical values and the equality cases of norm duality

By [Agrachev, Kozhasov and Uschmajew, Theorems 1.11 and 1.13](https://arxiv.org/pdf/1904.00488#page=9),
Theorem 1 above also classifies, in the real symmetric binary space,
all critical orbits and all nonzero equality cases of
$\|P\|_\infty\|P\|_*\ge\|P\|_B^2$. Here the nuclear norm is the one
dual to the uniform norm for the Bombieri pairing. These equivalences
are prior results. For the dual statement one can also see it
directly. The dual ball is the convex hull of the signed evaluation
powers. Pairing any norm-attaining representation with $P$ forces
every positive summand to be a signed contact at equality. Conversely
(1) gives a representation of cost $\sum\lambda_i=\|P\|_B^2$ in
spectral normalization, attaining the lower bound.

The top alternating expansion $k=d,e=1$ in (2) is already
[Agrachev, Kozhasov and Uschmajew, Theorem 1.14](https://arxiv.org/pdf/1904.00488#page=10).
For the nonconstant orbit (2) put
$$
      b_{d,k,e}=2^{-d}\sum_{\substack{0\le j\le d\\
                          d-2j\equiv ek\bmod 2k}}\binom dj .
$$
Its squared spectral-to-Bombieri ratio is exactly $b_{d,k,e}$.
Indeed the unnormalized sum has value $k b_{d,k,e}$ at zero by
the geometric sum of §3. Each positive coefficient in (1) is
therefore $1/(k b_{d,k,e})$. Pure powers and two-axis orbits
have squared ratio one and $1/2$ respectively, while the radial
orbit has $\binom d{d/2}/2^d$.

There are exactly $(d+3)/2$ critical orbits for odd $d$ and $d+1$
for even $d$, counting up to nonzero scaling and orthogonal changes.
For $d=2r+1$ the $r$ alternating choices join the single-axis and
two-axis orbits. For $d=2r$ there are $r-2$ equal-sign choices and
$r-1$ alternating choices with $k\ge3$, plus the radial orbit,
one pure-power orbit and two two-axis orbits. The counts are
distinct by number of contacts and whether both contact signs
occur in even degree. This counts orbits, allowing numerical
critical values to repeat.
