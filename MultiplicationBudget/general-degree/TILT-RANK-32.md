# A moving real branch for a tilted quartic square

This note supplies the global signed intersection calculation for
[the six-product open set of square centers](SQUARE-REGION-32.md).
Only degree 32 is used. Write the center as
$$
      P(Q)^2+E,\qquad P(l)=l^4+A l^2+B l+D,\qquad
      E=\langle1,X,X^2,X^4\rangle .
$$
The six real directional labels $b,c,w,x,y,z$ and the square
root and remainder are those of [SQUARE-ZERO-32](SQUARE-ZERO-32.md).
Generality throughout allows removal of a proper algebraic set
in the labels for each fixed center.

**Proposition.** Take $D=1$, $A>0$ and $B\ne0$ with both
$A,\delta=|B|/A^{3/2}$ sufficiently small. Suppose general labels
give neither a zero-first-layer A solution nor a regular A solution
on the branch constructed below. By simultaneous reversal of
$B,b,w,y$ we may take $w>0$. Then
$$
 \begin{gathered}
     b<0,\qquad y/w>A+(x/w)^2+\sqrt{P(x/w)},\\
     |w|+|x|+|y|\le C |B|^5 |z|,\qquad Bz<0 .                     \tag{1}
 \end{gathered}
$$
Moreover a signed count at **every** fixed section $p>1$ equals 2.
The second assertion will rule out escape in the other labels.

## 1. The analytic branch

Use $T$ for the signed scale called $t$ in SQUARE-ZERO-32, and put
$\alpha=AT^2,\ \eta=BT^3,\ \rho=DT^4$. The six labels in the
equations carry $T,T^2,\ldots,T^6$ respectively. Use the following
abbreviations from §5 there, with $V_g$ the gate coordinate:
$$
\begin{aligned}
 k&=6j^2+\alpha+3/2,\qquad n_0=4j^3+(2\alpha+3)j+\eta,\\
 H&=2(g-\alpha)-2j^2-1,\quad Hr=n_0,\quad H\nu=k-r^2,\\
 W&=rf,\quad V_g=rd_g+\nu f^2,\qquad C=f^3,\quad M=fd_g,\\
 \beta&=-H^2-4Hjr-H(k+r^2)-k/2+1/4,\qquad
 A_*=d_g\beta+f^2\theta,\quad B_*=f\beta .
\end{aligned}                                                       \tag{2}
$$
Here $d_g$ is the variable called $d$ in the old equations.
The shape equation is $r\theta-\nu\beta=0$. Multiplication by
$2H^3$ gives $\mathcal T(-H,j,k,n_0,1)=0$ with
$$
 \begin{aligned}
 \mathcal T(h,j,k,n,Z)={}&2kh^4+(12nj-2k^2)h^3\\
 &+(k^2Z-kZ^2/2-10n^2-6njZ)h^2+6kn^2h\\
 &-kn^2Z-8n^3j+n^2Z^2/2 .
 \end{aligned}                                                     \tag{3}
$$
The expressions are exact. The [symbolic replay](tilt_rank32.py)
starts with coefficient operations on the seven A rows.

For $\eta=0$ use the simple branch
$H=-\alpha-2j^2-1-2a,\ 0\le a<1$ of
[SQUARE-POSITIVE-32 §2](SQUARE-POSITIVE-32.md).
At bounded $R=\sqrt{2j^2+\alpha}$, one has
$|\eta|\le\delta R^3$, so the branch continues uniformly by
compactness. Near infinity use
$$
 \lambda=1/R,\quad u=j\lambda,\quad e=\eta\lambda^3,\quad
 h=-H\lambda^2,\quad k'=1+4u^2+3\lambda^2/2,\quad
 n'=2u+3u\lambda^2+e .
$$
The equation becomes $\mathcal T(h,u,k',n',\lambda^2)=0$.
At $e=\lambda=0$ it has the root $h=1$ with derivative 2
for all $|u|\le1/\sqrt2$. The old branch tends uniformly to this
root. The uniform implicit inverse and the bounded construction
therefore agree on their overlap for small $\delta$. This gives
one simple real analytic semialgebraic branch with $H<0$.
In this chart $r\lambda\to-2u,\ \nu\to-1$ as $e,\lambda\to0$.

Take sections $p=j-j_c(T)\ge0$, where $j_c$ is the unique real
zero of $n_0$ as a function of j. Thus $p>0$ implies $r<0$.
At $p=0$ we have $H=-k+1/2$ and $\beta=0$. Indeed these are
the solution at $n_0=0$ in (3) continuing the selected root
(the other nonzero possibility is $-H=1/2$). Here $\nu=k/H\ne0$,
so $\mu=\beta/r$ extends by $\mu=\theta/\nu$.

## 2. A determinant that tolerates a change of pivots

In (9) of [NEGATIVE-A-32](NEGATIVE-A-32.md) write
$F,G,rR_4,L$ for rows 1,3,4,2 in this order, so
$$
           R_4=U_*-\mu n,\qquad
           L=2\mu(r^2M+r\nu C)-nP_* .
$$
Use these formulas on the whole branch. Each row is affine in
$C,M$ and the six scaled labels, with coefficients analytic in
$j,T$ and independent of the labels. Write $[F,G]$ for the
two-column determinant in $C,M$. On every bounded R set the
determinant $[F,G]$ stays negative for sufficiently small
$\delta$, by the sign at $\eta=0$ and compactness. At infinity
the exact jets of the two minors are
$$
 \begin{aligned}
 \lambda^4 [F,G]&=4e^2(8u^2-3)(32u^4-20u^2+1)-2\lambda^2
                           +O((|e|+\lambda)^3),\\
 \lambda^6 [F,rR_4]&=-4ue+O((|e|+\lambda)^2).
 \end{aligned}                                                     \tag{4}
$$
They follow by solving (3) at $h=1$ to degree two and inserting
$r\lambda=-n'/h$, $\nu=((r\lambda)^2-k')/h$. The remainders
are uniform on the compact u interval. If the first vanishes
at infinity as $\delta\to0$, then $\lambda=O(|e|)$ and $u$
is bounded away from zero since the displayed coefficient of
$e^2$ at $u=0$ is negative. Hence the second is nonzero.
In particular the three rows $F,G,R_4$ always have column rank
two, even at $p=0$.

Let $\mathcal B$ be the determinant of those three rows in columns
$C,M,1$ in that order. Define $\mathcal L$ by evaluating L at their
unique least-squares pair $(C,M)$. These are analytic semialgebraic
functions. At $\mathcal B=0$ the pair is the exact solution.
Where $[F,G]\ne0$, $\mathcal B$ is $[F,G]/r$ times the old
fourth row evaluated after solving $F=G=0$. In particular this
factor is positive at $T=0,p>0$ and on compact sets of $p>0,T$
as $A,B\to0$. No change of orientation is imposed when
$[F,G]$ vanishes.

## 3. Genericity and the starting section

At $p>0$ and $T\ne0$, any simultaneous zero of
$\mathcal B,\mathcal L$ gives an actual regular solution for
general labels. Here are details to handle possible zero pivots.
The functions $\beta,P_*$ are analytic on this connected branch
and neither is identically zero, by their values at $T=0,p>0$.
Their simultaneous zeros form a **finite** set. For this use
$$
  P_*=H^2/4-j^4-(\alpha+3/2)j^2-\eta j-\rho-\alpha/4-1/8 .
$$
Form the two resultants in H of $4P_*$ with $H\beta$ and with
(3) respectively. The first has degree ten in j with leading
coefficient $-480$ for every $\alpha,\eta,\rho$. The two are
coprime in j at $T=0$ by the replay. Their resultant in j is
therefore a nonzero polynomial in T (the first degree is retained
at specialization). At any of its finitely many roots j has only
finitely many choices.

When $P_*\ne0$, L solves for w with pivot $P_*T^3/2$, and
$F,G,R_4$ solve successively for $x,y,z$ with pivots $T^4,T^5,T^6$.
In this parametrization use $j,T,C,M,b,c$ freely. The locus
$\beta=0$ has dimension at most five. At $P_*=0,\beta\ne0$
the L equation fixes M given C, since $r\ne0$. Allowing w
free still gives dimension at most five. At simultaneous zeros
we have only $C,M,b,c,w$ over finitely many points.
Thus these cases drop out for general labels. Also exclude
$C=0$ and $r^2M+r\nu C=0$ by the same argument on the open chart.

The reconstruction uses $f=\sqrt[3]C,\ d_g=M/f$ and (2).
Then $n\ne0$, and the parameter of the actual product recovery
in [NEGATIVE-A-32 §2](NEGATIVE-A-32.md) is $\mu/P_*$.
The two guards (6) there are affine in $C,M$ with constant $3/2$
after the substitution for w. Indeed $n$ is linear homogeneous
in the pair, and the added pure terms of the square root have
no effect on slots 11, 7 and 3 of the pertinent high remainders:
an added term of degree at most two in l cannot create slot 11
modulo the cubic, and in the remainder modulo the square the
coefficient at $lU^3$ of the added quadratic is zero. This follows
also by direct division by $l-fU-d_gU^2$. The guard exclusions
are again proper. As in [CONSTANT-SQUARE-32 §5](CONSTANT-SQUARE-32.md),
remove the critical values of the label projection. The inverse
is simple by the first two pivots H, the simple shape, the
invertible change to $C,M$ and the four label pivots. The resulting
exceptional images are semialgebraic of dimension below six.
These arguments apply just as well on compact subrectangles of a
continued branch. Use reflection in l for negative T as in
[SQUARE-ZERO-32](SQUARE-ZERO-32.md), reversing j as well.
A negative scaled $\eta$ thereby becomes the required coefficient
at positive scale. The physical implicit inverse gives a smooth
local choice on the two punctured sides in ordinary degree 32.

At $p=0$, the pivot $[F,G]$ is nonzero. This follows on compact
R sets as above, and in (4) from $|j_c|\le\delta\sqrt\alpha/2$
at the unbounded end. With $F=G=0$ the value of $R_4$ at $T=0$
is $-1/16$, and the slope of L in T is $-3b/16$.
Under $T\mapsto-T$ one has $j_c\mapsto-j_c$, with
$H,\nu,M$ unchanged and $r,C,\mu$ negated. Consequently
$\mathcal B$ is even, and on its zeros $\mathcal L$ is odd.
In the calculation with $F=G=0$, L is independent of z and has
only finitely many zeros for $b\ne0$, by analyticity and
semialgebraicity. Since $R_4$ there has z coefficient $T^6$,
there are no simultaneous zeros at $p=0$ for general labels.

Suppose henceforth that no simultaneous zero with $p>0,T\ne0$
exists. Use the integer
$$
       I(p)=\sum_{\mathcal B(p,T)=0}
             \deg_T\mathcal B(p,T)\ \operatorname{sgn}(T\mathcal L(p,T)).
                                                                    \tag{5}
$$
The local real degree is the half-difference of the right and
left signs. All roots stay bounded on bounded p intervals:
for $|T|\to\infty$ one has $j/T\to J_c$ as defined in
[TILTED-SQUARE-32 §3](TILTED-SQUARE-32.md), and
$\mathcal B/T^{10}$ tends to the stated nonzero multiple of
the angular g at $J_c$. This last value is nonzero for general
labels since y shifts g by one. The fixed-parameter sections
have finitely many roots by the same nonvanishing and
semialgebraic analyticity.

By symmetry $I(0)=0$. The signed cluster argument of
[CONSTANT-SQUARE-32 §3](CONSTANT-SQUARE-32.md) applies verbatim.
There is one crossing at $T=0$, $0.1333<p<0.1334$.
Indeed there $j=p$, the section agrees with the old one up to
a positive factor, and L is positive at the crossing.
The determinant changes from positive to negative as p increases.
In (5) the contributions near zero have a constant sum minus
$\operatorname{sgn}\mathcal B(p,0)$, so the jump is $+2$.
Consequently $I(p)=2$ for every $p>1$.

## 4. Two small-angle roots with cancelling contributions

To use the limit $p\to\infty$, first consider roots with
$|j/T|\to\infty$. Then $j\to+\infty$ since
$|j_c(T)|=O(|T|)$. Set $q=T/j,\ e_0=j^{-2}$ and use
$Y=y-Aw/2,\ Z=z-Ax/2,\ V=D-A^2/4$.
Divide $F,G,R_4,L$ by $j^4,j^5,j^6,j^7$ and use variables
$C/j^3,M/j^2$. Solve the first equation for the second
variable. The pivot tends to $-4$. Write the three remaining
rows as
$$
   K C/j^3+G_0,\quad J C/j^3+U_0,\quad P_1 C/j^3+L_0.
$$
The signs of $\mathcal B$ and $K U_0-JG_0$ coincide. On a root
where $K\ne0$, the last equation has value
$(K L_0-P_1 G_0)/K$ after division by $j^7$.

These are analytic expressions in $q,e_0$ near zero by (3).
In particular set
$$
       S=e_0^3+|q|e_0^2+|q|^4 e_0+|q|^8 .
$$
The first terms checked in the replay are
$$
 \begin{aligned}
 K&=-e_0-B^2q^6/2+o(e_0+q^6),\\
 K U_0-JG_0
    &=-6e_0^3+2bq e_0^2+Bb q^4e_0-BY q^8+o(S),\\
 K L_0-P_1G_0
    &=-45e_0^3/2+9bq e_0^2+4Bb q^4 e_0-4BY q^8+o(S).
 \end{aligned}                                                     \tag{6}
$$
For the last two expressions, terms of $e_0$ powers $0,1,2,3$
are checked through q powers $8,4,1,0$ respectively.
The unused terms are $O((|q|+e_0)S)$ by analyticity.
The series computation uses the simple root $-H/j^2=2$
at the origin, with weights one and four for $q,e_0$.
It retains all terms required above.

Failure of the zero-first-layer test implies $b<0,\ Y>0$
and the first inequality of (1), by
[TILTED-SQUARE-32 §4](TILTED-SQUARE-32.md).
Here $P$ is strictly positive by $D-B^2/(4A)>0$.
For fixed labels a zero in (6) requires two consecutive
magnitudes in S to be comparable. More explicitly the successive
ratios are $|q|/e_0, |q|^3/e_0, |q|^4/e_0$ in decreasing order.
The three possible balances give respectively
$$
      q/e_0\to3/b,\qquad
      q^3/e_0\to-2/B,\qquad q^4/e_0\to b/Y .
$$
The last is impossible. Each of the first two limiting roots
is simple. For the section coordinates use $T=u/p$ and
$T=u p^{1/3}$ respectively, so $j/p\to1$ and the limiting
equations are $-6+2bu=0$ and $2bu+Bbu^4=0$ at nonzero u.
Convergence is differentiable near these roots. This follows
by the analytic expansions and $j_c'(T)=O(1)$ for fixed A and B;
the latter follows by implicit differentiation or the large-angle
expansion. Thus there is exactly one root on each scale.

At the first root the sign of $\partial_T\mathcal B$ is that
of b and the last numerator divided by $e_0^3$ tends to $9/2$.
Since K is negative the contribution to (5) is $-1$.
At the second it has derivative sign $-\operatorname{sgn} b$
and last numerator asymptotic to $bq e_0^2$.
Here $K\sim-e_0$ again, so the contribution is $+1$.

## 5. The remaining directions

Every other sequence of roots has a subsequence with $|T|\to\infty$
and $j/T$ converging to a finite limit. These are exactly the
angles treated in [TILTED-SQUARE-32 §§1–4](TILTED-SQUARE-32.md).
Its three-row determinant and sign convention are those used here.
Since the first two contributions cancel, its sum must equal $+2$.
That sum forces
$$
       BZ<0,\qquad
       |Z|\ge (1-O(\delta))\frac{V^4Y}{8|B|^5}.
$$
In particular $|w|+|x|+|y|=O(|B|^5|z|)$, and $Z/z\to1$,
proving (1). The argument at infinity here is for a fixed
center and fixed general labels. Passing to varying centers
requires [a separate bound on each fixed section](FINITE-ESCAPE-32.md).

Run `python -B tilt_rank32.py` with assertions, SymPy and
python-flint. The [exact transcript](tilt-rank32-replay.txt)
also includes the pivot projections and small-angle faces.
