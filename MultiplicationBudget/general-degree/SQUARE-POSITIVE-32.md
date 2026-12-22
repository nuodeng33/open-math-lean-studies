# A moving negative branch for $(Q^4+A Q^2+D)^2$ with $A>0$

Let $Q=X^4+a_2X^2+a_1X+a_0$ be any centered monic real quartic.
Use ordinary six-product programs and the centered monic slice
of degree 32. Write $E=\langle1,X,X^2,X^4\rangle$.

**Theorem.** For every fixed $A>0$, $D\in\mathbb R$ and $e\in E$,
the regular exact six-product image has volume density one at
$$
                   Y_0=(Q^4+A Q^2+D)^2+e.
$$
For almost every direction through this center there is an open
neighborhood of the direction and a uniform two-sided punctured
interval giving regular A programs. If $D<A^2/4$, at least two
different terminal factor pairs are available there, even after
identifying pairs exchanged at the last multiplication.
All conclusions hold locally in the full degree-32 space as well.

This extends [the constant-shift theorem](CONSTANT-SQUARE-32.md)
which treats $A=0$. No sign of $D$ is omitted and the proof covers
the fourth powers $(Q^2+A/2)^4$ on the separating value $D=A^2/4$.
The proof concerns a set of centers of codimension 22 in the
centered monic space. It does not settle arbitrary square centers
or the whole degree-32 problem.

## 1. Limiting rows

Use the scaling and ordinary product recovery of
[NEGATIVE-A-32 §§1–2](NEGATIVE-A-32.md) and
[CONSTANT-SQUARE-32 §1](CONSTANT-SQUARE-32.md).
Discard $e$ by the free readout. In $\mathbb R[l,U]/(U^4)$ the
scaled square root and remainder are now
$$
 \begin{aligned}
 S&=l^4+\alpha l^2+\rho+U^3(3l^2/2+bt l+ct^2),\\
 R&=U^3(wt^3l^3+xt^4l^2+yt^5l+zt^6),\qquad
             \alpha=At^2,\quad \rho=Dt^4 .
 \end{aligned}                                                       \tag{1}
$$
The six labels $b,c,w,x,y,z$ are free. Indeed take $p_i$ to be the
coefficient of $X^3Q^i$ in a centered monic perturbation direction.
For $p_6\ne0$ the lower six coefficients of its normalized cubic
layer are
$$
 \frac3{p_6}(p_5,p_4,p_3,p_2,p_1,p_0)
   =(2b,2c+3A,w+2Ab,x+2Ac+3D,y+2Db,z+2Dc).
$$
This is triangular. In a direction before centering first differentiate
the leading normalization and the input shift. The actual basis
uses the signed real cube root of the perturbation times $p_6/3$.
As previously, in the **limiting** equations $t$ can have either
nonzero sign. Reflection in $l$ converts negative $t$ to positive
for the ordinary lift and preserves $\alpha,\rho$.

In (4)–(9) of NEGATIVE-A-32 call the gate coordinate previously
named $A$ by the name $V_g$ to distinguish it from the fixed
quadratic coefficient. Set $s=j^2$ for $j>0$. Write
$$
 \begin{aligned}
    g&=\alpha/2-a,\qquad H=2g-2\alpha-2s-1,\qquad
    r=\frac{j(4s+2\alpha+3)}{H},\\
    \nu&=\frac{6s+\alpha+3/2-r^2}{H},\qquad
    W=rf,\qquad V_g=rd+\nu f^2 .
 \end{aligned}                                                       \tag{2}
$$
These are the first two pivots with $H\ne0$. Put $C=f^3,G=fd$.
The next equation is
$$
     T(a,s,\alpha)=2H^3(WA_*-V_gB_*)/f^3=0 .                         \tag{3}
$$
After substitution this is a polynomial independent of $C,G$
and all six cubic labels. The remaining four rows (9) in that
paper are affine in $C,G,1,bt,ct^2,wt^3,xt^4,yt^5,zt^6$.
This includes division of the last equation by $f$. We allow
independent $C,G$ until the regularity argument in §5.

The [exact computation](square_positive32.py) substitutes (1)
into the original seven equations, then performs (2) with cleared
denominators. Each $V_g^k$ is expanded binomially. For a power
$f^u d^v$ the replacement is $C^{(u-v)/3}G^v$ after any indicated
division by $f$. The code checks integrality of the exponents
and exact cancellation of all terms outside the stated columns.

## 2. A simple branch and a nonzero pivot for every $j,t$

There is a unique simple solution $0<a<1$ of (3).
For the proof form
$$
    (1+v)^4T\big(v/(1+v),s,\alpha\big)=\sum_{i=0}^4 t_i v^i .
$$
The constant is strictly negative and the last coefficient
strictly positive. Also $t_1<t_2<t_3$.
These are polynomial sign checks. The coefficients of $-t_0,t_4$
and $t_3-t_2$ are positive where nonzero. In $t_2-t_1$ the terms
involving $\alpha$ have positive coefficients and the rest is
$120s^2-48s+30$. Descartes' rule gives exactly one positive root
with multiplicity. At $j=0$ the branch extends analytically by $a=0$,
since then
$$
        T=a(2\alpha+3)(\alpha+2a+1)^2(2\alpha+4a+1).
$$
At $\alpha=0$ this is the negative $g$ branch used previously.

Multiply rows one and three of (9) by $H^4,H^5$ respectively.
Their determinant in $C,G$ is $H^4 K$, with $K$ polynomial
in $a,s,\alpha$. We have $K>0$ on the chosen branch.
Here is a small exact sign certificate. For $n=6,4$ respectively
divide $K,T$ by $(1+s+\alpha)^n$ and use the unit cube with coordinates
$$
        a,\qquad v=\frac{s+\alpha}{1+s+\alpha},\qquad
                      u=\frac{s}{s+\alpha}.
$$
A monomial $a^w s^i\alpha^k$ becomes
$a^w v^{i+k}(1-v)^{n-i-k}u^i(1-u)^k$.
In the tensor Bernstein basis of degree n along each axis, take
the coefficient arrays. The script multiplies by the common positive
scale $2(n!)^3$. Subdivide cyclically along the three axes at their
midpoints by exact de Casteljau arithmetic, discarding boxes where
$K>0$ or $T$ has a strict sign. Eight leaves certify $K>0$ and
four discard $T=0$, with maximum depth six. This covers the closed
cube and also handles $s=\alpha=0$ by continuity.
A second [polynomial proof](SQUARE-POSITIVE-32-AUDIT.md)
replaces subdivision by adding a multiple of the shape equation.
All 196 coefficients of the result are positive. For comparison
the K used here equals the quantity $K_0$ in that proof.

Thus we may always solve rows one and three for $C,G$. Let $L(j,t)$
and $B(j,t)$ denote the remaining second and fourth rows, respectively.
They are real analytic semialgebraic functions of $j,t$.
The last label enters $B$ with coefficient $r t^6$.
At $t=0$ the two functions agree exactly with $A(j,0),B(j,0)$ of
[the constant-shift argument](CONSTANT-SQUARE-32.md).
The sole $j>0$ giving $B(j,0)=0$ lies in $(0.1333,0.1334)$,
and there $L(j,0)>0$. This crossing will again contribute $+2$.

## 3. Why no roots are lost when $t$ varies with $j$

Set
$$
       Y=y-Aw/2,\qquad Z=z-Ax/2,\qquad V=D-A^2/4 .
$$
Assume $bYZ\ne0$ and general remaining labels. With $R_*^2=\alpha+2j^2$
the part of (3) of greatest weight, counting $j,t$ with weight one, is
$$
       4R_*^6(R_*^2 a-2j^2).
$$
All lower weights are at most six. Since $a$ is bounded, it follows
uniformly at infinity that
$$
         a=2j^2/R_*^2+O(R_*^{-2}).
$$
In fact the error is $O(j^2/R_*^4)$ if $j=o(R_*)$.
Indeed put $v=R_*^{-2}$ and $u=j^2/R_*^2$ and divide (3)
by $R_*^8$. The equation is analytic in $a,u,v$ with derivative
4 in $a$ at $v=0$. The branch is analytic there uniformly for
$0\le u\le1/2$, and is zero at $u=0$. Thus $a-2u$ is divisible
by $uv$. The same argument justifies differentiating the scaled
limits below on compact neighborhoods of any simple limiting root.

After cancelling common factors the two rows have denominators of
top forms proportional to $R_*^{12}$ and $R_*^{14}$, respectively.
Write $B=\sum_{i=0}^6 B_i(j,t) p_i' t^i$ with
$(p_0',\ldots,p_6')=(1,b,c,w,x,y,z)$. The script verifies these
leading expressions, with an error smaller by **two powers of
$R_*$** than the stated degree.

| $i$ | degree | leading expression for $B_i$ |
|---|---:|---|
| 0 | 5 | $3\alpha j(\alpha-10j^2)/4$ |
| 1 | 4 | $4j^4-4\alpha j^2$ |
| 2 | 3 | $-j(\alpha-10j^2)$ |
| 3 | 4 | $2\alpha j^2$ |
| 4 | 3 | $\alpha j$ |
| 5 | 2 | $-4j^2$ |
| 6 | 1 | $-2j$ |

For even i both the expression and its remainder have an additional
factor $j/R_*$ in the bound by degree, by oddness in $j$.
For odd i they have a factor $j^2/R_*^2$, by evenness and the
identically zero value at $j=0$. These estimates follow also from
analyticity in the two compact variables just introduced. In
particular the leading expression for $B$ has degree seven:
$$
                 -2jt^5(2Yj+Zt).                                    \tag{4}
$$
The next possible degree is five. Thus for $j=o(|t|)$ with $|t|$
large we have $B/(jt^6)\to-2Z$, uniformly down to the removable
extension of $B/j$ at $j=0$. There are no escaping roots at finite
$j$. Each section has only finitely many real roots by analyticity
and semialgebraicity.

Consider the integer
$$
 I(j)=\sum_{B(j,t)=0,\ t\in\mathbb R}\deg_t B\ \operatorname{sgn}(tL(j,t))
$$
away from intersections and the crossing at $t=0$.
At $j\downarrow0$ put $\alpha=At^2$ as before. For bounded real t
we obtain
$$
\begin{aligned}
 B/j &\longrightarrow
   \frac{3(1+\alpha)(2\alpha+1)^2-4ct^2(2\alpha+1)^2+
      8xt^4(1+\alpha)(2\alpha-1)-16zt^6(2\alpha+3)}
        {16(1+\alpha)},\\
 L &\longrightarrow
    -\frac{(2\alpha^2+2\alpha+1-8Dt^4)t}{16(2\alpha+1)}
     \big((2\alpha+3)(2\alpha+1)b-(4\alpha^2+10\alpha+1)wt^2+
                               8(\alpha+2)yt^4\big).
\end{aligned}                                                       \tag{5}
$$
The first limit has simple real roots and the two have no common
real root for general labels. For example on $t\ne0$ the first
equation solves for $z$ as a nonconstant rational function of t
with a pole at zero. Its critical values form a finite set.
The nonzero zeros of the second limit likewise exclude only
finitely many $z$. This reasoning also shows that all exceptions
are contained in a proper algebraic set by semialgebraicity.
The first limit is even, the second odd, so opposite roots cancel
and $I(0+)=0$.

## 4. Three scales at positive infinity

At $j\to+\infty$ with $t=o(j)$, the table yields the expansion
$$
 B=-12j^3+4bj^4t-4Yj^2t^5
                 +o(j^3+j^4|t|+j^2|t|^5).                           \tag{6}
$$
Here the coefficient of $j^3$ at $t=0$ comes from the constant-shift
calculation. For clarity, $B_0$ is equal to its displayed leading
term plus $-12j^3+o(j^3)$ when $t=o(j)$, by analyticity at the
angular endpoint $\alpha/R_*^2=0$. Its other terms and the $c,x,z$
terms are negligible on the scale of (6). For example
$j^3t^2/(j^4|t|)=|t|/j$, and $j|t|^6/(j^2|t|^5)=|t|/j$.
The error $O(j^2|t|^3)$ from column three is negligible too.
Thus along any sequence of real roots with $t=o(j)$, at least
two of the three scales in (6) are comparable and maximal.
For $t$ comparable to $j$ use (4), and the larger range is excluded
by §3. The following list therefore exhausts the real roots,
including those with unbounded $t$. Each displayed nonzero
limiting root is simple. The scaled equations extend analytically
in $1/\sqrt j$ at the indicated limits, ensuring uniqueness and
the stated derivative signs.

* **Small scale.** For $t=u/j$ we have
  $B/j^3\to-12+4bu$, $L/j^3\to45/2-9bu$. At $u=3/b$ the
  second limit is $-9/2$. The contribution is $-1$.
* **Middle scale.** Take $t=u\sqrt j$ and
  $m(u)=((A^2-4D)u^4-18)/8$.
  Then
  $$
   \begin{aligned}
   B/j^{9/2}&\longrightarrow 4u(b-Yu^4),\\
   (L-m(u)B)/j^4&\longrightarrow
              \tfrac12 u^2m(u)(3A-4c+4Zu^4).
   \end{aligned}
  $$
  For this computation $a=1+O(1/j)$, so the coefficients at
  orders $j^{9/2}$ and $j^4$ use only $a=1$.
  Require $m(u)(3A-4c+4Zu^4)\ne0$ at $u^4=b/Y$, a generic
  condition after clearing $Y$. A real pair, if present, has the
  same derivative sign and the same sign of L. The signs of t
  are opposite, giving zero in total.
* **Large scale.** At $t=uj$ the limit of $B/j^7$ is
  $-2u^5(2Y+Zu)$. At the root $u=-2Y/Z$ the derivative in u
  is $4Yu^4$. For $V\ne0$ we have $L/j^9\to2VYu^9$,
  yielding $\operatorname{sgn}V$. For $V=0$ the entire term of
  weight nine vanishes identically before substitution for a and
  $L/j^7\to Yu^5(18-Au^2)/2$. Exclude $18Z^2=4AY^2$ in this
  case. The contribution is $\operatorname{sgn}(18Z^2-4AY^2)$.

In particular $I(+\infty)\in\{0,-2\}$. Without an intersection
with $t\ne0$ the jump would have been $+2$ as in §2.
This contradiction gives a real solution for general labels.
When $V<0$ the change excluding the axis crossing is $-4$.

## 5. Removing spurious solutions

We check the sign needed for the true gate recovery as the branch
moves. With $\beta=B_*/f$ and $\mu=\beta/r$ we obtain
$$
 \beta=-2a(\alpha+2s)-a-4a^2+
       s\left(\frac{(4a-1)^2}{\alpha+2s+1+2a}-2\right) <0 .
$$
Indeed $(4a-1)^2/(1+2a)\le3$ on $0\le a\le1$ by convexity
of the corresponding quadratic difference. For $a\ge1/4$ the
first term already offsets $s$. For $a<1/4$ the ratio is at most
one. Since $r<0$, $\mu>0$.

In (2), the first layer has nonzero $f$ after the genericity
exclusions. The calculation of the second row remains
$$
        2\mu(r^2G+r\nu C)=nP_* ,
$$
as a polynomial identity in the two affine coordinates, by (3)
and $B_*=\beta f$. Here
$$
 P_*=\alpha^2-2\alpha g+\alpha s+3\alpha/4
          +g^2-(2s+1)g-s/2+1/8-\rho .
$$
It is independent of the labels and real analytic on the connected
domain $j>0,t\in\mathbb R$. It is positive for $t=0$, so its zero
set has dimension at most one. There the second row fixes $G$ given
$C$, and even with $w$ left free we get dimension at most five
after solving for $x,y,z$. Elsewhere the four pivots in $w,x,y,z$
are $P_*t^3/2,t^4,t^5,rt^6$. The argument of
[CONSTANT-SQUARE-32 §5](CONSTANT-SQUARE-32.md) applies to this
smooth six-dimensional incidence calculation. In particular
$C=0$, $r^2G+r\nu C=0$ and the two guard zeros all have exceptional
images of dimension at most five. The guard formulas stay unchanged
because the additional pure terms in S cannot enter $S_{11}$ or
the cubic remainders $T$ and $B$ of (4) in NEGATIVE-A-32.
For example the term $\alpha l^2$ has slot eight. Modulo $e^2$
its slot seven is zero, and modulo $e^3$ its slot eleven is zero.

Thus general labels give genuine, simple roots. Each such root
contributes $+2$ or $-2$ to the signed count by local degree.
There are at least two when the change excluding the axis is $-4$.
The sign of t and the positive value of j distinguish the solutions
after unscaling via the two pure half-difference entries
$1/|t|,\operatorname{sgn}(t)j/t^2$. The reflection, ordinary
multiplication, smooth right inverses and volume argument now follow
as in the constant-shift theorem. In particular the fraction possibly
missed in a radius-$r_0$ ball is $O_{Y_0}(r_0^\varepsilon)$ for some
$\varepsilon>0$. This exponent is existential.

## 6. Computation

Run `python -B square_positive32.py` with assertions enabled,
SymPy and python-flint. The [replay](square-positive32-replay.txt)
includes the cleared rows, the two polynomial sign checks,
the closed cube test, both ends of the moving branch and the
subleading equation at $V=0$. It uses the optional pure coefficients
of [the seven-equation calculator](negative_a32.py).
All computations in this proof use exact coefficients.
