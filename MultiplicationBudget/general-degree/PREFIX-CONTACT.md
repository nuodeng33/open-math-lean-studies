# Failure of contact propagation after a genuine four-product prefix

This is a theorem about **restricted prefixes** of MF-25. All
continuations use ordinary polynomial multiplication. There is no
replacement output operator, artificial sign partition, intermediate
degree cap, or requirement of a continuous inverse. The result does
**not** give a counterexample to local convexity for the unrestricted
problem.

[Allowing all input translations](AFFINE-PREFIX.md) changes the real
maxima of the finite-list model to $6,12,22$. A cubic discriminant
decides the result for all affine changes. [Two other prefix
families](AFFINE-COUNTEREXAMPLES.md) retain the convexity violation
even with all affine changes allowed.

## 1. The model and the result

Write $\Pi_d=\mathbb R[X]_{\le d}$ and $P_i=[X^i]P$. For
$\theta=(u,v,w)$ set
$$
 \ell_\theta(P)=P_3-uP_4-vP_5-wP_6,\qquad
 V_\theta=\Pi_6\cap\ker\ell_\theta .
$$
These are *all* six-dimensional register spaces with pivots
$0,1,2,4,5,6$ containing $\Pi_2$. Each is an actual four-product
prefix from $1,X$. After forming $X^2$, use the following three
products and free readouts:
$$
 A=X^2(X^2+uX),\qquad B=X(A+(v+u^2)X^2)-uA,\qquad
 C=X(B+(w+uv)X^2)-vA.
$$
They equal $X^4+uX^3,X^5+vX^3,X^6+wX^3$. Conversely row reduction
gives precisely such a basis.

Fix a nonempty set $\Theta$ before seeing the target. After seeing
it, one may choose **any** $\theta\in\Theta$, then use up to $j$
additional products, starting with the whole of $V_\theta$.
Keep the same exact-degree Euclidean closure as in
[MF-25](TYPICAL-COST.md). Denote the largest dense degree by
$d_\Theta(j)$ and the largest degree with a real open image by
$D_\Theta(j)$. The latter agrees here with the full-dimensional
algebraic test. We allow a new choice of prefix and all coefficients
at every approximation step.

**Theorem.** For a finite nonempty union of real affine subspaces
of $\mathbb R^3$, let $k$ be their largest dimension. Then

| $k$ | $D_\Theta(2)$ | $d_\Theta(2)$ |
|---:|---:|---:|
| 0 | 22 | 20 |
| 1 | 24 | 22 |
| 2 or 3 | 24 | 24 |

For every such menu $D_\Theta(1)=d_\Theta(1)=12$. For $k=0$,
$D_\Theta(0)=d_\Theta(0)=2$. In particular, for **every finite
list of prefixes of these pivots**, however large,
$$
  (D_\Theta(0),D_\Theta(1),D_\Theta(2))=(2,12,22),\qquad
  (d_\Theta(0),d_\Theta(1),d_\Theta(2))=(2,12,20).
$$
There is contact at the interior budget of an affine algebraic
interval, but $2d_\Theta(1)=24>22=d_\Theta(0)+d_\Theta(2)$.
The last gap is open even though degree 22 has open image for
*each* prefix. Indeed **every bounded set** of such parameters
has a common open miss at degree 22. Every finite list of affine
lines, with unbounded motion allowed along them, has a common open
miss at 24.

The loss here is entirely real. It results from the positivity of
one squared coefficient after eliminating all final products.
The test for that sign is global. In particular taking the closure
of the joint image, including limits with diverging parameters,
does not change the table. This strengthens the distinction made
by the [comparison model](../../StructureCompetition/ISOLATED-GAPS.md)
in a different direction. Here even the final operation and **every**
allowed continuation are actual MF-25 operations. The restriction
is on which initial spaces can be selected. Such a restriction need
not be invariant under translating the input.

## 2. The first product

At zero additional cost, any single space misses $X^3$, and
restricting to polynomials of each exact degree from three to six
imposes one nontrivial linear condition. Finitely many such
subspaces cannot be dense. At cost one every monic polynomial of
degree 10, 11 or 12 is exact over **each** $V_\theta$.

To prove this, use a product $F G$ and readouts in $V_\theta$.
Set
$$
 F=X^6+aX^5+bX^4+(ub+va+w)X^3+cX^2+dX.
$$
We must match every coefficient above six, and one scalar
$\ell_\theta(FG)=\ell_\theta(Y)$.

* At 12 take $G$ of the same form with letters $A,B,C,D$.
  Row 11 sets $a+A$, with $a\ne A$ at our choice. Row 10 sets
  $b+B$ and row 9 then sets $aB+Ab$, so $b,B$ are determined.
  Row 8 fixes $c+C$ and row 7 fixes $d+D$ after $c$ is chosen.
  With these sums fixed the coefficient of $d$ in the scalar
  equation is
  $C-c-u(G_3-F_3)-v(B-b)-w(A-a)$. Avoid its single zero by
  choosing $c$, then solve for $d$.
* At 11 take $G=X^5+AX^4+(uA+v)X^3+CX^2+DX$.
  For arbitrary $A$, rows 10, 9 and 8 successively determine
  $a,b,C$. In particular $a=Y_{10}-A$,
  $b=Y_9-aA-G_3$, $C=Y_8-aG_3-bA-F_3$, so $C$ has leading term
  $-A^3$. Row 7 fixes $D$ for any $c$. The coefficient of $d$
  in the last test is $C-uG_3-vA-w$, nonzero for general $A$.
* At 10 take $G=X^4+uX^3+CX^2+DX$. Choose $C\ne u^2+v$.
  Rows 9, 8 and 7 solve for $a,b,D$. The scalar test has
  coefficient $C-u^2-v$ on $d$.

No greater degree than 12 is possible with that single product.

## 3. Exact elimination of all two-product continuations above 18

For a monic output $Y$ of degree greater than 18 the second product
must use the first new direction in both operands. Otherwise the
degree is at most $12+6$. Write $P$ for the first product.
In an expression with a nonzero $P^2$ term no other term can
cancel its head when $\deg P>6$. Hence the degree is $2s$,
$s=\deg P\in\{10,11,12\}$. In particular 21 and 23 are impossible
even allowing arbitrary intermediate cancellation.

Normalize $P$ to be monic. After leading normalization the last
product and the final readout have the form
$(P+U)(P+V)+aP+B$ with $U,V,B\in V_\theta$. Completing the
square and absorbing constants gives precisely
$$
             Y=M^2-N^2+B',\quad B',N\in V_\theta,\quad
             N_0=0,\quad M\text{ monic of degree }s.              \tag{1}
$$
Indeed use $M=P+(U+V+a)/2$, and discard the constant of
$(U-V)/2$ by changing $B'$. Conversely §2 supplies **any** such
$M$ by one product. Use $(M+N)(M-N)$ for the second. At $s=12$
the parameter count for fixed $\theta$ is $12+5+6=23<24$,
so its degree-24 image is nowhere dense by semialgebraicity, also
for a finite list of prefixes.

Here is a common inverse calculation. Define
$$
 W=[\sqrt Y]_+,\qquad R=W^2-Y\in\Pi_{s-1},
$$
where the monic square root is expanded at infinity through the
constant term. These are polynomial coordinates with polynomial
inverse. First take $N_6\ne0$, and write
$$
 t=N_6^{-2}>0,\quad
 n=N/N_6=X^6+zX^5+yX^4+L X^3+bX^2+cX,\quad
 M=W+D/t.
$$
The degree of $M-W$ is at most $12-s$ by (1). Comparing from
the top in $M^2-Y=N^2-B'$ gives
$$
\begin{array}{c|l}
 s&D\\\hline
 12&1/2\\
 11&X/2+z-W_{10}/2\\
 10&X^2/2+(z-W_9/2)X+y+((z-W_9)^2-W_8)/2 .
\end{array}                                                       \tag{2}
$$
Set
$$
 H=tR+2WD+D^2/t,\qquad J=H-n^2.
$$
Thus $H$ is monic of degree 12. Exactly the following tests remain:
$$
  J_{11}=\cdots=J_7=0,\qquad
      \ell_\theta(n)=\ell_\theta(J)=0 .                             \tag{3}
$$
The final readout in (1) is $-J/t$. For $s=11,12$ the term
$D^2/t$ can be omitted in (3) since its degree is at most two.
For any $s$, once $z,y,L$ are known the final two high rows give
$$
        2b=H_8-y^2-2zL,\qquad 2c=H_7-2zb-2yL.                       \tag{4}
$$
If $N_6=0$, at $s=12$ necessarily $R_{11}=0$, since $M=W$.
At $s=11$ the same comparison gives $M=W$ and $R_{10}=N_5^2\ge0$.
These exceptions will be excluded strictly in the open misses.

## 4. Twenty is dense for every single prefix

At $s=10$ fix $t=1$ and put $h=W_9$. With $z$ free, take
$L=uy+vz+w$. Row 9 has the form
$$
 2(z+u-h)y=R_9+W_7+2(z-h/2)W_8
            +h((z-h)^2-W_8)-2(vz+w).                              \tag{5}
$$
The preceding rows hold by (2). Determine $b,c$ by (4).
The last equation $\ell_\theta(J)=0$ is continuous on either
side of $z_0=h-u$. At infinity
$$
 y=(h/2)z+O(1),\quad b=\delta z^2+O(|z|),\quad
 c=-\delta z^3+O(z^2),\qquad
 \delta=(W_8-h^2/4-uh-2v)/2.
$$
Consequently $\ell_\theta(J)=2\delta^2 z^5+O(z^4)$. At the pole,
provided the right side of (5) is nonzero there,
$$
 b=-y^2/2+O(|y|),\quad c=(z_0-2u)y^2/2+O(|y|),\qquad
 \ell_\theta(J)=(h/2-5u/4)y^4+O(|y|^3).
$$
For these leading terms one uses
$[n^2]_3=2bc,\ [n^2]_4=b^2+2Lc$.
The two ends at infinity have opposite signs and the two sides
of the pole have equal signs. On one of the two intervals there
is a real zero away from the pole. The stated nonvanishings and
$\delta(h/2-5u/4)\ne0$ hold on a dense open set, by the free
choices of $R_9,W_8,h$. This proves same-degree density.

## 5. Twenty-two with one or finitely many fixed prefixes

Here $s=11$. Put $a=W_{10}$, $f=W_9$, $g=W_8$,
$y_0=(f+2az-a^2-z^2)/2$. Rows 10 and 9 give
$$
 y=y_0+tR_{10}/2,\qquad
 t\big(R_9-(z+u)R_{10}\big)=
 P_\theta(z):=2(z+u)y_0+2(vz+w)-g-(2z-a)f.                         \tag{6}
$$
This is a cubic with leading coefficient $-1$. It fixes the sign
restriction $t>0$ before (4) and the remaining low test.

### A stable exclusion

Take $\theta=0$ and
$$
 W=X^{11}+X^9+X^2,\quad
 R=-X^{10}-X^9+X^3,\qquad Y=W^2-R.                               \tag{7}
$$
We have $R_{10}=-1$, which excludes $N_6=0$. Equation (6) says
$$
    t=\frac{z^3+z}{1-z}>0,\quad 0<z<1,\qquad
    y=(1-z^2-t)/2,\quad L=0,\quad b=-y^2/2,\quad c=zy^2/2.
$$
Thus $J_3=t+1+zy^4/2>0$. This calculation by itself would
exclude only exact solutions. To check closure, allow
$(Y',\theta')$ to tend to (7) and zero, respectively. The
cubic in (6) stays strictly decreasing with one real root tending
to zero, and the linear factor of $t$ has positive slope and
root tending to one. The roots stay distinct, and $t>0$ traps
$z$ between them. Pass to a convergent subsequence.

* A limit in $(0,1)$ contradicts strict positivity at (7).
* At zero, $t\to0$. After omitting $D^2/t$ in the tested rows
  the equations extend continuously, and $\ell_{\theta'}(J)\to1$.
* At one, $t\to\infty$, $y/t\to-1/2$ and $L/y\to0$.
  Equations (4) give $b/y^2\to-1/2$, $c/y^2\to1/2$.
  The normalized rows $J_i/y^4$, $3\le i\le6$, stay bounded
  with $J_3/y^4\to1/2$. Again the last test cannot vanish.

There is therefore a **common open neighborhood** of (7) missed
even in closure for all sufficiently small $\theta$. This also
rules out jointly varying targets, prefixes and unbounded program
parameters. Under the reversible monic change $Y(X)\mapsto
\lambda^{-22}Y(\lambda X)$, the input space becomes
$V_{(u/\lambda,v/\lambda^2,w/\lambda^3)}$. For any bounded
$\Theta$, take one large $\lambda$ and pull the open miss back.
The scaling compares different spaces, without assuming that the
selected list is itself invariant.

### An open image

At $\theta=0$ keep $W$ and all other $R_i$ in (7) but set
$R_3=-3$. Now $J_3=1-3t+zy^4/2$. At $z=1/4$ it is negative
since $t=17/48$ and $y=7/24$. Near $z=0$ it is positive.
Use $z=1/8,1/4$ for the two fixed interior test values. The strict signs and
$t>0$ on the closed segment persist under perturbing all
coefficients and $\theta$. The intermediate value theorem and
§3 give an open image. The same dilation as above gives an open
image for each fixed prefix. Together with §§2–4 this proves
the finite-menu assertion.

## 6. Twenty-two on every affine line of prefixes

Still take $s=11$. For arbitrary $t>0,z\in\mathbb R$ set
$$
 y=y_0+tR_{10}/2,\qquad
 L=\big(tR_9+g+(2z-a)f\big)/2-zy
$$
and use (4). This time leave the two linear tests in (3)
until last. For a fixed $\theta_0$ and a nonzero direction
$\xi=(\alpha,\beta,\gamma)$ put $p(P)=\alpha P_4+\beta P_5+\gamma P_6$.
A prefix $\theta_0+\mu\xi$ must satisfy
$$
 K=p(n)\ell_{\theta_0}(J)-p(J)\ell_{\theta_0}(n)=0.                 \tag{8}
$$
This suffices if $p(n)\ne0$, by taking $\mu=\ell_{\theta_0}(n)/p(n)$.

For fixed $t$ and $|z|\to\infty$, the leading terms of
$(y,L,b,c)$ are
$$
        -z^2/2,\quad z^3/2,\quad -5z^4/8,\quad 7z^5/8.
$$
In rows $3,4,5,6$ the corresponding leading terms of $J$ are
$35z^9/32,-81z^8/64,3z^7/2,-21z^6/8$. Thus the leading term of
the polynomial $K$ is
$$
 \begin{cases}
    (11\alpha/128)z^{11}&\alpha\ne0,\\
    (11\beta/32)z^{10}&\alpha=0,\ \beta\ne0,\\
    (77\gamma/32)z^9&\alpha=\beta=0 .
 \end{cases}                                                       \tag{9}
$$
In the last case $p(n)$ is a nonzero constant, so every target
is exact. In the first case take $t=1$. For general target data
$K$ and $p(n)$ have no common root. Indeed $p(n)$ is quadratic,
and at its finitely many roots $\ell_{\theta_0}(n)$ can be kept
nonzero by the free entry $R_9$, then $p(J)$ by the free entry
$R_4$. Equivalently these are nonzero resultant conditions. Odd
degree now gives an admissible real root.

For the middle case divide the direction by $\beta$, write it
as $(0,1,h)$, and arrange $\theta_0=(u,0,w)$ by shifting the
origin on the line. For $R_{10}\ne0$ let
$A=R_{10}/2,\ \eta=R_9/R_{10}$. At **fixed** $z$ and
$t\to+\infty$ we have
$$
 (y/t,L/t,b/t^2,c/t^2)\longrightarrow
 (A,A(\eta-z),-A^2/2,A^2(3z/2-\eta)).
$$
Substitution in (8) gives
$$
 \lim_{t\to\infty}\frac{K}{A^4t^4}=
 (z+h)(3z/2-\eta+u/4)+(\eta-z-u)(4z-3\eta-h).                     \tag{10}
$$
Its quadratic coefficient is $-5/2$. Choose a fixed $z>-h$
large enough to make it negative and then a finite $t>0$
large enough to preserve that sign. With this $t$ fixed, (9)
is positive at the right end. Between the two tests there is
a zero with $p(n)=z+h>0$. This proves density for every line.

## 7. Twenty-four distinguishes lines from planes

Now $s=12$. Modulo constants put $H=W+tR$.
The top equations in (3) specify
$n=[\sqrt H]_{\ge1}$, retaining only the positive powers.
The last two tests again use $n,J=H-n^2$. At general data the
three-vectors of coefficients $4,5,6$ of $n,J$ impose
independent equations on **any prescribed affine plane** of
parameters. To see this, take $t=1$. One can prescribe any monic
six $n$ without constant and any $J\in\Pi_6$ by making
$H=n^2+J$. The vector $(n_4,n_5,1)$ can be chosen not to
annihilate the direction plane. Choose the unrestricted vector
$(J_4,J_5,J_6)$ to complete the rank. Thus a nonzero determinant
condition suffices, proving density on every such plane.

For a line use (8). Take $Z>0$ and prescribe
$$
 W=X^{12}+2ZX^{11},\qquad R=2ZX^{11},\qquad z=Z(1+t).
$$
Here $R_{11}\ne0$. The four entries after $z$ in $n$ and the
four rows of $J$ in §6 are **exactly** the listed leading
monomials, by the square root of $1+2z/X$. Formula (9) therefore
gives the top term of (8) in $z$ as well. As a polynomial in
$t$ its degree for general target data is at most 11, 10 or
9 in the respective cases. Indeed $n_{6-j}$ has degree at most
$j$ by successive square root extraction, and $J_i$ at most
$12-i$. For the prescribed data, each coefficient of $t^i$
through that bound has the same nonzero sign for large $Z$,
since its leading term in $Z$ is the leading coefficient from
(9) times a positive binomial coefficient and the corresponding
power of $Z$. This excludes **all** $t>0$, even allowing
$p(n)=0$. The signs persist on a full open neighborhood.
One $Z$ works for any finite list of lines. This proves a common
open exclusion without taking a limit inside the feasible set.

On the other hand, for a single line, take the same data with $Z$
large. At $t=0$, $p(n)$ is nonzero. In fact it is nonzero for
every $t\ge0$ since $z\ge Z$ and it is a fixed nonzero polynomial
in $z$. Vary just $W_3$. This does not change $n$ or $p(J)$ and
adds $p(n)\Delta W_3$ to $K$. Thus $K(0)$ can be made to have
the opposite sign to its leading coefficient in $t$, which is
unchanged. Use two finite strictly positive test values and
perturb on the intervening compact segment. A zero of $K$ with
$p(n)\ne0$ still exists there, giving a real open image at
degree 24. This completes the table.

## 8. Scope and verification

This counterexample concerns an actual subproblem of the
multiplication-space recursion. Even within one pivot history,
the dimension and position of the available prefix family matter.
An induction claiming contact propagation independently at every
reachable space, or after any prescribed finite union of spaces,
would fail here. The unrestricted six-product problem is free to
replace all four initial gates, and its dominant pivots at 32
are different. The result proves none of the three
[scalar implications](TYPICAL-COST.md#3-the-exact-logical-content-of-local-convexity)
and contradicts none of them.

[Exact coefficient checks](prefix_contact.py) reconstruct the
products in §§1–2, derive the residual equations from the full
last product, verify the stable obstruction and verify the leading
coefficients in both independent orders of limits. See the
[local replay](prefix-contact-replay.txt). The exhaustion of
continuations, compactness argument, and uses of continuity are
classical proofs, not a Lean formalization.
