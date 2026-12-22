# A leading degree-eight readout and the nine-quartet calculation at 44

Use the centered monic seven-product problem of
[OUTER-44](OUTER-44.md). Consider a general point on a smooth
separating boundary patch transverse to the cubic. The rows
$Y_5,\ldots,Y_{42}$ are local coordinates there. As in that note
assume the prefixes $H,L$ stay bounded, with the same notation
$T=HL$, $u,v,h$, $V$, $\mathcal A$ and
$D=\mathcal A(H)-2\mathcal A(L)$. Write $E=\langle1,X,X^2,L\rangle$.

**Theorem.** Suppose $Y=FG+W$ are approaching ordinary programs
with the two terminal factors monic and
$$
 W=\omega T+bS,\qquad S\in H+E,\quad S\ \text{bounded},\qquad
 |b|\to\infty,\quad \omega=o(|b|).
$$
Thus the limiting direction of the old readout has degree eight.
Then necessarily
$$
              h\to0,\qquad |\omega|=O(|b|^{5/6}) .                 \tag{1}
$$
In particular an escape with the prefix residue separated from
zero cannot have this limiting degree, with no assumption on the
boundedness of the product classes. The proof includes the vanishing
discriminant of the outer root equation. The remaining residue
degeneracy in (1) is treated in [SMALL-44](SMALL-44.md).

## 1. Low factors and the three relative rates

There are exactly eight bounded roots with multiplicities, tending to
the roots of $S$ along a converging subsequence. Indeed divide by $b$
on a large fixed circle. Any limit of the monic bounded-root factors
$f,g$ assigned to $F,G$ satisfies $fg=S$. The line test of
[OLD-SHIFTS-44](OLD-SHIFTS-44.md) gives
$n(fV)=n(gV)=0$ for the conormal normalized by $n(X^3)=1$.
To see this scale each factor by the reciprocal of the constant
of its unbounded-root part and move the opposite factor by old
vectors. This works for every assignment.

Nonconstant factors of degrees one, two or three are excluded
by using $X^2,X,1$ respectively. Degree seven is excluded when
the other factor has degree one, and degrees five and six are
excluded similarly. Thus the degree choices are $(0,8),(8,0)$
and $(4,4)$. A quartic here is centered since $n$ kills $E$.
In the last case $f-g$ is constant since the $X^2,X$ entries are
fixed by $n(fX)=n(fX^2)=0$ and likewise for $g$. Consequently
$$
      f,g\in L+(uX^2+vX)/2+\mathbb R,\qquad h=uv/2 .                 \tag{2}
$$
All three degree choices have centered low factors at the limit.
We may assume $h-7uv/11$ has nonzero limit, by the initial
cubic-transverse condition of OUTER-44.

Take limits in $\omega/|b|^{8/9}$. A finite nonzero limit is
treated in §§2–5, an unbounded ratio in §6 and zero in §7.
The first two are impossible.

## 2. The degree-36 exterior polynomial

For a bounded ratio put $t=|b|^{-1/36}$, $\lambda=\omega t^{32}$
and $\rho=\operatorname{sgn}b$. The scaled variable is $x=tX$.
At the limit the scaled $Y-W$ is
$$
     x^8 \Pi(x^4),\qquad \Pi(Z)=Z^9-\lambda Z-\rho .
$$
Write $\lambda$ also for its limit where clear. Every assigned
outer factor in this formula is a polynomial in $x^4$. We prove
this even at multiple roots.

First, at the $t$ scale the limiting factors have allowed supports
$$
 \begin{array}{ll}
 F:&24,20,16,14,13,12,11,10,9,8,6,5,4,3,2,1,0,\\
 G:&20,16,12,10,9,8,6,5,4,3,2,1,0 .
 \end{array}
$$
Indeed the direct basis of [PENCIL-44](PENCIL-44.md) limits to its
distinct pivots after monic normalization at this scale. These
are coefficient bounds on the scaled factors since their roots
are bounded at this scale. Vanishing product rows at drops
6,7,9 then force the missing entries 14,13,11 of $G$.
For $(0,8)$ the assigned exterior part of $G$ therefore has
degree 12 and shape
$Q=L_3(x^4)+d x^2+e x$ with $L_3$ monic cubic. In either other
case there is a degree-16 divisor with no drops $1,2,3,5,6,7,9$.
Use $F/x^8$ or $G/x^4$ respectively in the limiting polynomials.

**Degree 12.** If $e\ne0$ then $Q(x),Q(-x)$ are coprime, since
their difference is $2ex$ and the constant is nonzero. Their
product, as a polynomial of $a=x^2$, is
$$
              (L_3(a^2)+da)^2-e^2a .
$$
This degree-12 polynomial and its reflection in $a$ both divide
$\Pi(a^2)$, so their gcd has degree at least six. It divides
$2dL_3(a^2)-e^2$ by subtraction. For $d=0$ this is impossible.
For $d\ne0$ this entire last polynomial would divide the product,
whose remainder is $e^4/(4d^2)+d^2 a^2$, also impossible.
Now if $d\ne0$ with $e=0$, the two relatively prime conjugates
give $L_3(Z)^2-d^2 Z\mid\Pi(Z)$. Scale over $\mathbb C$ to make
$d^2=1$. The remainder test of §8 is inconsistent.

**Degree 16.** Put $Z=a^2$, and write the divisor as
$$
          Q=L_4(Z)+a M(Z)+x D_2(a),\quad
          \deg M\le1,\quad \deg D_2\le2 ,
$$
where $L_4$ is monic quartic. If $D_2\ne0$ put
$H_0=\gcd(L_4+aM,D_2)$ in $a$. Then
$H_0\Pi=Q(x)Q(-x)B$ with $B$ monic in $a$ of degree
$2+\deg H_0$, by the least common multiple.
Since $Q(x)Q(-x)$ in $a$ misses drops one and three,
$B/H_0$ has no terms at $a^1,a^{-1}$. Therefore
$B=(a^2+c)H_0+d$, where $d=0$ if $\deg H_0<2$.
An even ratio would make $Q(x)Q(-x)$ even in $a$.
Its odd part divided by $a$ is $2L_4 M$ minus the even part
of $D_2^2$. Degrees force $M=0$ and then $D_2=0$
by the highest nonzero power in $D_2^2$. Thus $\deg H_0=2$,
and its middle coefficient is nonzero. Scale $a$ to make it one.
Dividing $Q$ by $H_0$ now yields a monic sextic $A(a)$ plus
a nonzero multiple of $x$. Hence
$$
                 \Pi(a^2)=H_0 B(A^2-ea),\qquad e\ne0 ,
$$
excluded in §8. Finally if $D_2=0$ and $M\ne0$, a common
linear factor of $M,L_4$ reduces to the degree-12 case.
With no common factor, the two conjugates in $a$ force
$\Pi(Z)=(Z+c)(L_4^2-Z M^2)$, also excluded in §8.
This proves the assertion.

## 3. Three coefficients of a simple quartet

For a nonzero simple root $z$ of $\Pi$ put
$$
       \theta=\lambda/z^8,\qquad C_z=3/(9-\theta),\qquad
       B_z=C_z^3\theta(1-\theta)/3 .
$$
The monic quartic factor comprising the four outer roots near
$x^4=z$ has limiting logarithmic drops in the **original**
variable
$$
       \mathcal A(L)+C_z D-(0,0,B_z uv).                           \tag{3}
$$
If $e_z=C_z h+(C_z^2-C_z-B_z)uv$, its third coefficient
(the coefficient of $X^3$) is $t^4(e_z/z+o(1))$.
Here and below a varying $\lambda$ is handled by using its current
root $z$ near the simple limiting root.

To verify (3) write $L_t=t^4L(x/t)$ and analogously for $H,T,Y$.
Set $a=H_t/L_t^2-1$. On an annulus about the quartet,
divide the scaled equation by $H_t$. Through order five it becomes
$$
         L_t^9(1+a)^3-\lambda L_t-\rho
                 +t^4 R(x^4)+O(t^6)=0 .                            \tag{4}
$$
Here $R$ is analytic near $z$, with bounded coefficients.
Indeed $Y_t-H_t^4 L_t^3$ starts at drop four with missing next
row, and $S_t-H_t$ starts at the same drop, again with the
next row missing. The $t^4$ correction has no order-five change
from the leading arguments. It affects only the constant of the
quartet through this order.

Let $z(a)$ continue $z$ in $z(a)^9(1+a)^3=\lambda z(a)+\rho$.
In the variable $\log(1+a)$ the first and second derivatives of
$\log z(a)$ at zero are $-C_z,B_z$. The relevant Laurent expression
in the original variable is $L\,z/z(a)$, using $a=H/L^2-1$ there.
Since $a$ starts at drop two, its logarithm gives precisely (3).
More explicitly its coefficient at $X^{-1}$ is $e_z$ by the
centered fourth-order identity of OUTER-44. After scaling,
the term $t^5 e_z/x$ may be replaced by $t^5 e_z x^3/z$
at each of the four roots, up to $O(t^6)$, since $x^4=z+O(t^2)$.
This gives a monic quartic in $x$ agreeing at the four separated
roots up to $O(t^6)$, hence the same accuracy in its coefficients
by interpolation. On returning to $X$, the large constant
$(-z+o(1))/t^4$ times the small cubic entry accounts for $e_z$
in the fifth logarithmic drop, as asserted.

**When the limiting polynomial has a repeated root.**
For $\lambda\ne0$ there can be just one double root $z$ and
no higher multiplicity, by the derivative. A factor assigned
both quartets there is analytic in the coefficients and $\lambda$
near the limit, by coprime factorization from the other groups.
Its limiting drops are the continuous limits of the sums in (3).
Indeed the Taylor coefficients in the scale through order five of
the scaled group factor extend across the repeated root. Any
terms of lower order in its logarithmic drops that vanish for
simple roots vanish there too.

A split assigning one of the repeated quartets to each factor is
impossible. Here are details to avoid a separation assumption on
the individual near-colliding roots. In each scaled factor let $C$
be that monic quartic. The log coefficients of $C$ at drops
$1,2,3,5$ are $O(t^j)$ for drop $j$, by subtracting the simple
quartets and bounded-root factor from the known log coefficients.
Therefore $C_3=O(t)$, $C_2=O(t^2)$, $C_1=O(t^3)$. In fact
$C_3=O(t^5)$ by the fifth log coefficient, whose only other
potentially larger term is $-C_3 C_0$ with $C_0\to-z\ne0$.

Reduce the full scaled product modulo $L_t-z$. Each such quartic
has remainder with constant tending to zero and entries in
rows $2,1,3$ respectively $O(t^2),O(t^3),O(t^5)$. All other
groups have the same bounds with bounded constants. For the
bounded-root factors this follows from scaling and the vanishing
of their first drop to order $O(t^5)$, by centering of the whole
factor and the just-established estimate on $C_3$.
These bounds are stable under multiplication in this quotient
by $x^4=z-lt^2 x^2-mt^3 x$. The two small constants force the
product's second and first rows to be $o(t^2),o(t^3)$.
But directly from the scaled $Y-W$, after reduction the leading
terms in those rows are
$3z^{10}u t^2,3z^{10}v t^3$, respectively.
Here $z^9=\lambda z+\rho$ at the limit. Thus $u,v$ have zero
limit. Then (2) is impossible by the nonzero high-row exclusion,
so one bounded-root factor is constant and the other tends to $S$.
At drops 2 and 3 all groups now have exactly the leading behavior
of powers of $L_t$ by (3) and the log triples of the full factors
and $S$. In particular on each split quartic $C_2=l t^2+o(t^2)$
and $C_1=m t^3+o(t^3)$, by subtracting the other contributions
to these logarithmic drops. The product's third row after reduction
is now $o(t^5)$: all mixed $2,1$ terms from the two split factors
have smaller order. Directly the third row has leading term
$3z^9h t^5$ since $u,v\to0$, a contradiction.

## 4. Necessary subset sums

For the constant bounded-root factor use its set of $n=6$
or $5$ exterior quartets. When both low degrees are four, use
the $n=5$ assigned to $F$, or equivalently the $n=4$ assigned
to $G$. Let $\mu=2$ in the constant case, $3/2$ in the other.
The top triples, (2) and (3), give
$$
                          \sum C_z=\mu .                           \tag{5}
$$
For the quartic case subtract
$\mathcal A(L)+D/2$ from the full factor's log triple.
The required multiple of $D$ is $3/2$ in both factors.
In the constant case the multiple is 2. Compare the first two
entries when $(u,v)\ne0$, otherwise the last one using $h\ne0$.
If $uv\ne0$ the fifth entry also forces
$$
                          \sum B_z=0.                              \tag{6}
$$

For $uv=0$ only the constant case is possible and $h\ne0$.
Assume the roots simple, as §5 will exclude repeated roots by
(5) alone. Use the complementary assignment with bounded-root factor
tending to $S$. Divide its outer polynomial by its constant.
The change from one at order $t^4$ is
$$
      -\sum_z \frac{X^4+(l+C_z u)X^2+(m+C_z v)X}{z}.
$$
The seventh coefficient of the bounded-root octic divided by
$t^4$ tends to $-\sum_z e_z/z$ by centering. Since $S/H$ has
zero coefficients at $-1,-2,-3,-5$, the displayed change has
zero residue after multiplication by $S/H$. The exact residue
condition on the full factor divided by $H$ therefore gives
$\sum_z e_z/z=0$. Since $e_z=C_z h$ here, this gives
$$
                         \sum C_z/z=0                              \tag{7}
$$
also on the original set, as the full sum vanishes by interpolation
of $3z^7$ at the roots of $\Pi$.

More generally, when $\lambda=0$, the same proof gives the
condition $\sum_z e_z/z=0$ on the octic side without assuming
$uv=0$. We use this in §7.

## 5. Exclusion of the finite nonzero ratio

Assume $\lambda\ne0$. Put
$$
 r=\lambda z/\rho,\quad a=\lambda^9/\rho^8,\quad
 q=1/(8r+9),\quad y=9^9/(9^9-8^8 a).
$$
Then $r^9=a(r+1)$ and the nine values of $q$ satisfy
$$
     q^9-q^8-y\sum_{i=0}^7\binom9i(-9)^i q^i/9^9=0 .
$$
Also $C_z=3(1-q)/8$. Define
$$
 P_{n,\mu}(y)=
    \prod_{|I|=n}\left(\sum_{i\in I} q_i-(n-8\mu/3)\right).
$$
This is a polynomial. The exact degrees and gcds with its
derivative, using the method in §8, are

| $n$ | $\mu$ | Degree | Monic gcd |
| ---: | ---: | ---: | --- |
| 6 | 2 | 21 | $(y-1)^9$ |
| 5 | 2 | 35 | 1 |
| 5 | $3/2$ | 35 | $y^9$ |
| 4 | $3/2$ | 35 | $y^9$ |

At a simple-root parameter one has
$\lambda\,dC_z/d\lambda=3B_z$. This follows from
$\lambda\,d\log z/d\lambda=\theta/(9-\theta)$, or by differentiating
$C_z$. Thus (5),(6) would give a repeated zero at $y\ne0,1$,
excluded by the table.

For (7), since $(r+1)/(r(8r+9))=(1/r+1/(8r+9))/9$,
one would have
$\sum 1/r_i=-(n-8\mu/3)$. The nine reciprocal roots satisfy
$x^9+x^8=1/a$. The corresponding subset product polynomial in
$1/a$ is of degree 8 for $n=6$ and 14 for $n=5$.
At $\mu=2$, substituting
$1/a=8^8 y/(9^9(y-1))$ and clearing denominators gives a
polynomial relatively prime to $P_{n,\mu}$ in each case.

At a double root $a=9^9/8^8$. Exactly two of the nine $q_i$
grow at order $|y|^{1/2}$ as $|y|\to\infty$, with bounded sum.
Indeed $r=-9/8$ is an ordinary double root there and the other
seven stay separated from it. All subset factors containing
neither or both stay bounded, and exactly $2\binom7{n-1}$ factors
contain just one. The table attains degree $\binom7{n-1}$ in
every case. Hence none of the bounded factors can tend to zero.
The assigned sets here include either both or neither by §3.
This completes the contradiction to (5).

## 6. When the ratio is unbounded

Put $q=|\omega|^{-1/32}$, $\delta=b/\omega$. Now $|\delta|\to\infty$
and $q^4|\delta|\to0$. There are 32 large roots at scale $1/q$,
four intermediate roots at scale $|\delta|^{1/4}$ and eight
bounded roots. Indeed the first scaled equation has limit
$x^{12}(x^{32}-\operatorname{sgn}\omega)$ and the intermediate
equation after division by the two dominant terms gives the four
simple roots $x^4=-\operatorname{sgn}\delta$ off zero.
As in OUTER-44 §1 the first two moments force the 32 large
roots into four-element orbits, since all other roots are
$o(1/q)$. Thus the four intermediate roots all belong to
one factor.

The log triple of their monic quartic tends to $\mathcal A(L)$.
To justify the two-scale limit, use $R=|\delta|^{1/4}$.
At the intermediate scale the coefficient functions of the
isolated quartic are analytic near $1/R=0,R^{32}/\omega=0$,
the latter ratio entering as a separate parameter. Under the
rotation of both the scaled variable and $1/R$ by a fourth
root of unity each group of four roots is preserved, since
the three terms have degrees $44,12,8$ before scaling.
The perturbations start at order two in $1/R$ by centering.
Thus the third coefficient in the scaled monic quartic starts
at order five, and the second and first at orders two and three.
These orders are sufficient for the unscaled log triple to have
a continuous limit in the other parameter. At $R^{32}/\omega=0$
the equation is $T/S+\delta=0$. Here $[T/S]_+=L+\mathrm{const}$
and $\operatorname{res}(T/S)=0$ by division, since $S-H\in E$.
The quartet expansion of §3, or replacing the $O(X^{-2})$
remainder at the four simple roots, gives the stated triple.

For the 32 large roots the log triples of OUTER-44 §1 still
apply with
$$
        D_1=(Y/(T+\delta S))^{1/32}.
$$
We detail uniform estimates below. Hence if a factor has $n$
large roots and bounded-root degree $d$, its bounded-root
triple is
$$
              (d/4)\mathcal A(L)+(2-3n/32)D .                     \tag{8}
$$
The factor of bounded-root degree zero would require $n=64/3$
since $D\ne0$, impossible. In the remaining case (2) and
$h-7uv/11\ne0$ force $uv\ne0$. Thus $n=16$ on each side
and the intermediate quartet belongs to $F$.

Write $\hat f$ for the product of the quartic $f$ and the
intermediate quartet. It has limiting triple
$\mathcal A(H)/2+\mathcal A(L)$ and $\hat f/\delta\to f$
coefficientwise. Write $S_b$ as in OUTER-44 §1 for harmonic
sums on the large roots, using an integer subscript $b$ in
the next few paragraphs.

**Estimates for varying $\delta$.** In a large-root assignment let
$b$ be the first nonzero harmonic and set $m=b/4$. For every
positive coefficient $i$ of the large-root polynomial divided by
its constant, (2) of OUTER-44 gives
$$
          -S_b q^b [X^i]D_1^b/b
                    + o(q^b |\delta|^{m-\lceil i/4\rceil}),        \tag{9}
$$
with a further power of $|\delta|$ saved in the error for $i=3$.
The sum of the large roots is
$-S_b q^b\operatorname{res}(D_1^b)/b
  +o(q^b|\delta|^{m-1})$.
Here is the verification. For a harmonic $4a$ the logarithmic
coefficient in the inverse series uses
$$
      D_1^{4a}=(Y/T)^{a/8}(1+\delta S/T)^{-a/8}.
$$
Each power of $\delta$ costs four drops and drop one is missing.
The coefficient at $i>0$ is therefore bounded by
$C^a|\delta|^{a-\lceil i/4\rceil}$, saving a further power when
$i\equiv3\bmod4$. At $-1$ the bound is $C^a|\delta|^{a-1}$,
and at $-2,-3,-5$ it is $C^a|\delta|^a$. The exponential
coefficient bounds follow by the binomial expansion in $\delta$
and coefficient estimates on a fixed large circle for the bounded
monic data $Y,T,S$. The inverse expansions apply at $q$ since in
the large-root scale the equations are regular near the 32 simple
roots with parameters $q$ and $q^4\delta$. Equivalently for each
fixed $\delta$ the inverse series converge uniformly for
$|q|<c|\delta|^{-1/4}$ by the implicit function theorem on those
two parameters. The tail bounds now follow by a geometric sum.
Exponentiation preserves the ceiling bound, and for $i=3$ each
product of two or more positive entries costs at least two powers.
This proves (9), the sum formula and the log triple assertion used
in (8).

If $b$ is the first nonzero harmonic for $F$, the residue test is
$$
                  \operatorname{res}(\hat f D_1^b/H)
                                =o(|\delta|^{m-1}).                  \tag{10}
$$
Indeed $\hat f_7$ is the sum of the large roots by centering.
In multiplying (9) by $\hat f/H$, the coefficients at
$-2,-3,-5$ of this quotient stay bounded by its bounded log
triple and $\delta\hat f_7=o(1)$, and all other tested coefficients
are $O(|\delta|)$. At row three the extra power saved in (9)
is used. The negative part of $D_1^b$ contributes just its residue,
accounted for by $\hat f_7$. Its constant times $\hat f_7$
is negligible in (10), since it has bound $O(|\delta|^m)$ before
multiplication and $|\delta|\hat f_7\to0$.

The fourth harmonic is impossible by (10) and the same nonzero
residue at $\theta=-1/8$ as in OUTER-44 §2. Indeed the
$\delta$ correction in $D_1^4$ has order zero and is centered
after factoring out $\delta$, so only an $O(|\delta|\cdot|\hat f_7|)$
term can be added. The eighth harmonic on $G$ would give
$\operatorname{res}(gD_1^8/H)=o(1)$ by (9). For this bound
$g/H$ starts at $-4$, the coefficient $g_3=O(q^8|\delta|)$
and $|\delta|g_3\to0$. Thus only rows at least three of (9)
enter, and for row three one uses the extra saving. The linear
$\delta$ correction to $D_1^8$, of order four and centered, adds
only $O(|\delta|\cdot |g_3|)$. The same nonzero residue at
$\theta=1/4$ again excludes it. Consequently the large assignments
are the two regular 16-gons of OUTER-44 §2.

Finally take $b=16$ in (10) and divide by $\delta^3$. In the
binomial expansion only powers two and three can contribute
to the limit. Lower powers give $O(|\delta|^2)$ before division,
the fourth multiplies the centered order-zero series by
$\hat f/H$ with residue $\hat f_7$, and later ones start below
$-1$. Thus the necessary limit is
$$
 \frac38\,\operatorname{res}\!\left(
        \frac{f}{H}(Y/T)^{1/2}(S/T)^2\right)
  -\frac5{16}\lim\operatorname{res}\!\left(
        \frac{\hat f}{H}(Y/T)^{1/2}(S/T)^3\right)=0.
$$
Both order-four series have limiting triple
$\mathcal A(H)-\mathcal A(L)=\mathcal A(L)+D$.
The fourth drop in the second can grow as $O(|\delta|)$,
but its first drop is $\hat f_7$ with $|\delta|\hat f_7\to0$.
Thus both residues tend to $h$, giving $h/16=0$, a contradiction.

## 7. When the ratio tends to zero

Now $\lambda\to0$. The nine roots of $\Pi$ are simple and
$C_z=1/3,B_z=0$ in the limit. Thus (5) forces the constant
bounded-root factor to be $f$. All 24 roots of $F$ are large.
Write $I$ for the three quartets assigned to $G$.
We first prove $\sum_{z\in I}1/z=0$.
Otherwise §4 applied to the octic side gives $h=2uv/3$.
On the $F$ side, the first nonconstant correction after division
by the outer constant has order $t^4$ by (3), and is a nonzero
multiple of $L+(uX^2+vX)/3$. Indeed the other six inverse roots
have the opposite sum. Remove the constant from $F$ and apply
the line test to this limit. As in OUTER-44 §2 the conormal
forces $h=4uv/9$, contrary to the nonzero high-row exclusion.
Three equal-modulus complex numbers summing to zero form an
equilateral triangle, so $G$ has a single group of twelve large
roots, and $F$ the remaining two groups.

Put $s^3=-b$ with $s$ real, $\epsilon=1/s$,
$\delta=\omega/b$ and $\eta=s\delta^3$. Here $\eta\to0$ since
$|\delta||s|^{1/3}\to0$. Introduce Laurent series
$$
         A=T/S,\qquad B=(Y/S)^{1/3},\qquad
         B_\delta=B(1+\delta A)^{-1/3}.
$$
Take the monic cube root at infinity before the small-$\delta$
expansion. On the large root scale the group assigned to $G$
must be that of $B_\delta+s$, by reality. The two other
groupings are conjugate there. Thus $F$ is the monic polynomial
from the large zeros of $B_\delta^2-sB_\delta+s^2$.
Let $G_{\rm out}$ denote the corresponding degree-twelve
outer polynomial. We need the following low-side expansions,
each divided by its own constant:
$$
 \begin{aligned}
 F/F_0
   &=1+\tfrac23\delta L-\epsilon[B]_{>0}
                  + O(\delta^2+\epsilon^2+|\delta\eta|),\\
 G_{\rm out}/G_{\rm out}(0)
   &=1+\tfrac13\delta L+\epsilon[B]_{>0}
                  + O(\delta^2+\epsilon^2+|\delta\eta|).
 \end{aligned}                                                     \tag{9}
$$
Also write $\mathcal T$ for the entries at $-2,-3,-5$.
Then
$$
 0=-\tfrac23\delta\mathcal T(A)
       -\tfrac5{81}\eta\mathcal T(A^3/B)
       +\epsilon\mathcal T(B)
       +O(\delta^2+\epsilon^2+|\delta\eta|+\eta^2).                 \tag{10}
$$

Here are residue details. For a function with just the indicated
zeros in an annulus, the positive powers of the log of the
polynomial formed from the zeros are the positive powers of
the inner log minus the outer log. The negative powers of its
log at infinity take the opposite difference. Indeed integrate
the logarithmic derivative against $X^j$ on both circles and
use the sum of the $j$-th powers of the zeros, for any positive
or negative integer $j$. Separate the leading monomial when
taking a logarithm. One may use as inner circle a sufficiently
large fixed radius, and as outer circle a sufficiently large
fixed multiple of $|s|^{1/12}$. The three simple-root groups
lie between by the scaled equation. All series for $B_\delta$
are analytic on this annulus for small parameters.

For $F$ the inner and outer logs up to constants are
$$
  \log(1-\epsilon B_\delta+\epsilon^2 B_\delta^2),\qquad
  2\log B-\tfrac23\log(1+\delta A)
          +\log(1-s/B_\delta+s^2/B_\delta^2).
$$
For $G_{\rm out}$ use $\log(1+\epsilon B_\delta)$ and
$\log B-\tfrac13\log(1+\delta A)+\log(1+s/B_\delta)$.
At a positive power, the last outer series have terms from
$s^a B^{-a}(1+\delta A)^{a/3}$ only at $\delta$ powers
$k\ge3a+1$, hence total $O(|\delta\eta|)$. At the three
negative entries the threshold is $k\ge3a$, since at $k=3a-1$
the order is $-4$ with missing next entry. For the $F$ log
the first term is thus $-\binom{1/3}{3}\eta\mathcal T(A^3/B)$.
These bounds follow by geometric summation: coefficients of
$B^{-a}A^k$ at the finitely many entries have bounds
$C^{a+k}$ on the fixed large circle, as do the binomial
coefficients after increasing $C$. The leading log $2\log B$
has exactly the three prescribed drops of $F$ since
$\mathcal A(S)=\mathcal A(H)$. The same negative-entry formula holds at $-1$, since the leading
logarithmic first drop is zero on each side. These computations
give (10) and, by exponentiation and $[A]_{>0}=L$, (9).

If $|\delta/\epsilon|\to\infty$, (9) gives a nonconstant
limit proportional to $L$ after removing $F_0$ and scaling.
The old-space test forces $h\to0$ and hence $uv$ stays away
from zero. Now $|s\delta^2|$ must stay bounded. Otherwise
divide (10) by $\eta$ to get $\mathcal T(A^3/B)\to0$.
But $A^3/B$ is monic of order zero and its log triple is
$-D$, so the first two entries would give $u,v\to0$.
This proves the bound on $\omega$ in (1).

It remains to prove $h\to0$ when $\delta=O(\epsilon)$.
Suppose instead it stays away from zero. The bounded-root octic
is $g=S+O(\epsilon)$ by monic division: $g$ divides
$S+\delta T-Y/b$, with bounded coefficients of $g$.
By (9) and monicity $G_{\rm out}(0)=s+O(1)$, so $G$ is bounded
modulo $V$. In fact its entries from 11 up agree to $O(\epsilon)$
with those of
$$
                  S(P+\delta L/(3\epsilon)),\qquad P=[B]_+ .
$$
Indeed the constant part times $g$ does not enter those slots.
Taking the quotient $[Y/G]_+$ shows that at rows at least 15
of $F$ one has
$$
                  F=P^2-\delta P L/(3\epsilon)+O(\epsilon)
                   \qquad\text{in the tested rows}.
$$
Use $Y=SB^3$ and $B-P=O(X^{-1})$. The square of the relative
quartic correction first enters at drop 16. Also $P$ and $T$
have identical log triples, so
$P=T+aH+J+E'$ with $J$ on $X^6,X^5,X^3$ and $E'\in E$.
The high tests (5) for $P^2$ now give $J=O(\epsilon)$ by
triangular comparison at $18,17,15$. The $PL$ correction has
degree 16 and zero entry at 15. Since $F_0=O(s^2)$ by its
24 large roots, (9) shows that $F$ too is bounded modulo $V$.
This contradicts [OLD-SHIFTS-44](OLD-SHIFTS-44.md).

Thus even the remaining scales in (1) must have $h\to0$.
The bounded-root degree choices there are $(0,8)$, with
twelve exterior roots assigned to $G$ as above. The argument
leaves the limiting rank drop of the old product space open.

## 8. Arithmetic and reproduction

Run [balance44.py](balance44.py) with SymPy, python-flint and
assertions enabled. See the [replay](balance44-replay.txt).
The degree-12 test sets to zero the coefficients at $2,3,4,5$
of the remainder of $Z^9$ modulo $L_3^2-Z$. The odd degree-16
case sets $H_0=a^2+a+b$, recovers $A$ by the leading six
zero coefficients in $H_0 B(A^2-ea)$, and requires the remaining
entries at $a^3$ through $a^{11}$ to vanish with $e\ne0$.
In the even case recover $L_4$ by the leading four zero entries,
then impose zeros at $Z^2,Z^3,Z^4$. Scale $c$ to one if nonzero.
At zero test separately that neither coefficient of $M$ can
be nonzero. In each inconsistent system the script checks
membership of one by rational Gröbner reduction.

For the subset products take the matrix of multiplication by
the root in the monomial basis of the monic degree-nine equation.
On a basis wedge of size $n$, sum the operations applying that
matrix to one slot at a time. The eigenvalues are exactly the
subset sums by triangularization. Subtract the desired sum times
the identity and take the determinant. Only entries from the
highest monomial column vary, so at most $\binom8{n-1}$ wedge
columns vary affinely. Thus exact rational interpolation through
this degree is sufficient. The script computes the full univariate
polynomials and the gcds of §5 over the rationals.

[balance44_check.py](balance44_check.py) checks the derivative
and reciprocal identities and independently recomputes each of
the six subset products at the rational argument $-2/7$.
It applies Newton's identities to the exponential series of
the nine roots, obtaining the exponential series of the subset
sums. After translation of those sums, a second Newton recursion
recovers their product. All six rational values agree with the
determinant computation in the [second replay](balance44-check-replay.txt).
