# What input translations and dilations do to a four-product prefix

Use the actual four-product spaces of [PREFIX-CONTACT](PREFIX-CONTACT.md)
and all possible continuations. For a nonempty initial list $\Theta$
put
$$
 V_\theta=\{P\in\Pi_6:\ell_\theta(P)=0\},\qquad
 \ell_\theta(P)=P_3-uP_4-vP_5-wP_6,\quad \theta=(u,v,w).
$$
Here $\Pi_r=\mathbb R[X]_{\le r}$ and $P_i=[X^i]P$. Fix the list in
advance. The target may determine the member, the input change
and all subsequent products. We take closure only among outputs
of the requested degree. As usual $D$ is the largest degree with
a real open image, and $d$ the largest with dense real image.

## 1. Two distinct tests on the same cubic

For a finite nonempty list, let the additional budget run from zero
to two. The third column records exact maxima for density.

| Available choices | $(D_0,D_1,D_2)$ | $(d_0,d_1,d_2)$ |
|---|---|---|
| The list alone | $(2,12,22)$ | $(2,12,20)$ |
| All real translates | $(6,12,24)$ | $(6,12,22)$ |
| All invertible real affine input changes, no cubic with three distinct real roots | $(6,12,24)$ | $(6,12,22)$ |
| All invertible real affine input changes, some cubic with three distinct real roots | $(6,12,24)$ | $(6,12,24)$ |

The cubic for a member is
$$
        p_\theta(x)=\ell_\theta((X+x)^6)
                    =20x^3-15ux^2-6vx-w .
$$
The two affine rows hold for **arbitrary nonempty lists**, including
infinite ones. The translate row holds for any nonempty bounded list.
The degree-22 conclusion with translations is exact for **every**
real target of that degree. Degrees 21 and 23 are impossible in every
row. Thus the maximum need not describe all lower degrees.

At budget zero, for any target of degree six the map
$q\mapsto\ell_\theta(P(X+q))$ has leading term $20P_6q^3$.
A real zero puts the translated polynomial in the space. Undo the
translation to realize the target. This proves $d_0=D_0=6$ when all
translates are offered. One product suffices for every degree-12
target in each single space by [the one-step calculation](PREFIX-CONTACT.md#2-the-first-product).
The first row is proved in the same note.

In particular translating already changes the second difference of
the dense maxima from $-2$ to $4$. It changes the second difference
of the open-image maxima from $0$ to $6$. The original affine
line of open-image maxima does not survive this change of rules.
[Other families](AFFINE-COUNTEREXAMPLES.md) retain the line and
disprove propagation even with all affine changes allowed.

## 2. Translating the two remaining equations

Define
$$
 A=v+5u^2/8,\qquad B=w+3uv/2+5u^3/8 .
$$
For $a\ne0$, the test $a^{-3}\ell_\theta(P(aX+q+au/4))$
equals
$$
 L(P)=P_3+4qP_4+(10q^2-A')P_5+(20q^3-6A'q-B')P_6,                 \tag{1}
$$
where $A'=a^2A$ and $B'=a^3 B$. We parameterize the inverse input
change, which gives the same family. For translations use $a=1$.
In these coordinates $p_\theta(x+u/4)=20x^3-6Ax-B$ and its
discriminant is $2160(8A^3-5B^2)$.

Normalize a target $Y$ of degree $2s$, $s=11,12$, to be monic and write
$$
 W=[\sqrt{Y}]_+,\qquad R=W^2-Y\in\Pi_{s-1}.
$$
The brackets retain nonnegative powers in the Laurent expansion at
infinity. These are independent polynomial coordinates on monic targets.
We recall the full elimination from [PREFIX-CONTACT §3](PREFIX-CONTACT.md#3-exact-elimination-of-all-two-product-continuations-above-18).
An output above degree 18 must use the first product twice at the
last gate. Completing the square gives $Y=M^2-N^2+C$ with $M$ monic
of degree $s$, $N,C\in\ker L\cap\Pi_6$, $N_0=0$. Conversely any
such $M$ can be prepared by one product. When $N_6\ne0$ put
$t=N_6^{-2}>0$. For $s=11$ take $z$ free, and for $s=12$ the
equations below determine $z$. Set
$$
 \begin{aligned}
 D_*&=X/2+z-W_{10}/2 &&(s=11),\qquad D_*=1/2 &&(s=12),\\
 H&=tR+2WD_*,\qquad
 n=[\sqrt H]_{\ge1}=X^6+zX^5+yX^4+lX^3+bX^2+cX,\\
 J&=H-n^2\in\Pi_6,\qquad E=J-J_6 n\in\Pi_5 .
 \end{aligned}
$$
Here $H$ is monic of degree 12. The term $D_*^2/t$ has degree at
most two and may be omitted in the tests. With $M=W+D_*/t$
and $N=n/\sqrt t$ the only remaining requirements are
$$
 \begin{aligned}
 F(q)&=L(n)=20q^3+10zq^2+4yq+l-A'(z+6q)-B'=0,\\
 G(q)&=L(E)=E_3+4qE_4+(10q^2-A')E_5=0 .                          \tag{2}
 \end{aligned}
$$
At $s=12$, $N_6=0$ would give $M=W$ and $R_{11}=0$, so it
cannot evade any exclusion below.

### A common limiting calculation

The reference polynomial is $H=X^{12}+2zX^{11}$. The next
coefficients of its positive square root are
$$
 (y,l,b,c)=(-z^2/2,z^3/2,-5z^4/8,7z^5/8).
$$
The three entries $(E_5,E_4,E_3)$ are
$$
           (33z^7/8,\ -165z^8/64,\ 77z^9/32).
$$
Whenever $|z|\to\infty$ with $H_i/z^{12-i}\to0$ for $i\le10$,
the displayed coefficients divided by their respective powers
of $z$ approach these same constants. This follows by the
triangular square root equations after rescaling $X$ by $z$.
In particular with $x=q/z$,
$$
 \frac{E_3+4qE_4+10q^2 E_5}{E_5 z^2}
       \ \longrightarrow\ g_0(x)=10x^2-\tfrac52x+\tfrac7{12}
                   =10(x-\tfrac18)^2+\tfrac{41}{96}.                \tag{3}
$$
Convergence is in coefficients. A strictly positive quadratic
with positive leading coefficient stays positive for **all** real
$x$ under sufficiently small coefficient changes.

## 3. Translations give every degree-22 target

Fix $s=11$, $t=1$ and any one $\theta$. As $z$ tends to either
infinity, $H_{11}=2z$ and all lower entries are at most linear
in $z$. Thus (3) applies. The extra $-A/z^2$ has no effect on
the limit. For all sufficiently large $Z$, $G$ is strictly
positive for every real $q$ at $z=Z$ and strictly negative for
every real $q$ at $z=-Z$, since $E_5$ has the sign of $z$ there.

For completeness, suppose no common real root exists between
these endpoints. As $z$ varies, count the real roots of the
cubic $F$ at which $G>0$, with multiplicity, modulo two. This
count is locally constant. Indeed the roots in small separate
complex discs about the distinct roots at any one parameter
retain their total multiplicities by continuity of polynomial
roots. Discs about nonreal roots can avoid the real axis. In a
disc centered at a real root, $G$ keeps its sign on nearby real
points, and nonreal roots in the disc occur in conjugate pairs.
The count is zero at $-Z$ and one at $Z$, a contradiction.
This proof requires no continuous choice of a root of the cubic.
Equation (2) therefore gives an exact program.

## 4. Translations give an open image at 24 but can miss an open set

For any single translate family take $s=12$ and
$$
 n_*=X^6+yX^4+BX^3,\quad 4y\ne6A,\quad W=n_*^2-X^3,\quad R=X^3 .
$$
At $t=1,q=0$, (2) holds. For this fixed target $n=n_*$ for
all nearby $t$, and $G=t-1$. Thus the two equations have
invertible derivative in $(q,t)$, of determinant $4y-6A$.
The implicit function theorem keeps a real solution with $t>0$
on a full neighborhood of monic targets. Vary the output scalar
to get a real open image at 24.

For the exclusion choose $Z>0$ and take
$$
       W=X^{12}+2ZX^{11},\qquad R=2ZX^{11}.                         \tag{4}
$$
Then $H$ is exactly the reference polynomial, with $z=Z(1+t)$.
For a bounded list of original parameters take $Z$ large enough
that $g_0(x)-A/z^2>0$ for all $t>0$, all real $x$ and all
members of the list, with a uniform margin. This contradicts
$G=0$. The strict exclusion persists on an open neighborhood.
Indeed put $\lambda=t/(1+t)$. Now $z/(1+t)$ is the affine
average of $W_{11}/2$ and $R_{11}/2$ and remains bounded away
from zero. Each $H_i/z^{12-i}$ for $i\le10$ extends continuously
over $0\le\lambda\le1$. All normalized coefficients are therefore
uniformly close to the reference values, $E_5/z^7$ stays nonzero,
and the quadratic stays strictly positive. This controls all
translations and all unbounded choices of the remaining parameters.

## 5. The sharp affine criterion, including the repeated-root case

For $s=12$, $E_5\ne0$ eliminate the transformed parameters in (2).
They must be
$$
 \begin{aligned}
 A'&=g(q)=10q^2+4(E_4/E_5)q+E_3/E_5,\\
 B'&=N_*(q)=20q^3+10zq^2+4yq+l-(z+6q)g(q).
 \end{aligned}                                                      \tag{5}
$$
If $8A^3>5B^2$, then $A>0$. Fix **any** target with $R_{11}\ne0$.
As $t\to+\infty$, $z=(W_{11}+tR_{11})/2$ tends to one of the
two infinities. All $H_i$ with $i\le10$ are at most linear in $t$.
By (3) a sufficiently large finite $t$ gives $E_5\ne0$ and
$g(q)>0$ for every real $q$. The function
$N_*(q)/g(q)^{3/2}$ has limits $+\sqrt{8/5}$ at the left and
$-\sqrt{8/5}$ at the right. It must take the value $B/A^{3/2}$.
Use the corresponding $q$ and $a=\sqrt{g(q)/A}$. This proves exact
attainment off the hypersurface $R_{11}=0$, hence density.

Conversely return to (4), even with $Z=1$. In the variable
$x=q/z$ the polynomial $g(q)/z^2$ is $g_0(x)$ and
$$
      N_*(q)/z^3=N_0(x)=-40x^3+15x^2-3x-1/12 .
$$
For $b=x-1/6$ we have the exact identity
$$
 108(8g_0^3-5N_0^2)
  =(9-80b+260b^2)+b^2(2800-2700b+62100b^2)>0 .                      \tag{6}
$$
Both quadratics have negative discriminant and positive leading
coefficient. In particular the degree-four coefficient is positive.
It is essential that perturbation cannot introduce higher powers.
For arbitrary data write $g(q)=10q^2+cq+d$. Then
$N_*(q)=-40q^3-6cq^2+O(q)$, so degrees six and five of
$8g^3-5N_*^2$ vanish identically. Thus (6), homogenized to degree
four, remains positive on the compact unit circle for every
sufficiently small coefficient perturbation. The same uniform
normalization in $\lambda$ as in §4 applies, including division by
$E_5/z^7$. Consequently a whole open neighborhood requires
$8(A')^3-5(B')^2>0$ at every solution. This quantity is
$a^6(8A^3-5B^2)$. We have excluded all nonpositive discriminants
**simultaneously**, with no restriction on the number of available
orbits, their parameter sizes, or the rate of escape of $q,a,t$.

For example $(0,1,0)$ and $(0,-1,0)$ give two-dimensional affine
orbits with different real maxima at the second step. The positive
discriminant of the former is equivalent to three distinct real
roots of the original cubic. A double or triple root belongs to
the excluded side. The necessity of a positive discriminant applies even to an
arbitrary subset of the spaces $V_\theta$. For sufficiency it
is enough to have the positive-scale orbit of one such space.

[Symbolic checks](affine_prefix.py) verify the coordinate changes,
two limiting calculations, derivative and positivity in (6).
[Replay](affine-prefix-replay.txt). These are classical arguments
with exact arithmetic, without a Lean formalization.
