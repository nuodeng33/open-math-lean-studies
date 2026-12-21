# Moving one missing pivot changes real coverage for a complete history

Work in the real [MF-25](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md) model. A pivot list specifies all successive
increases of the available space, starting with $1,X$. Throughout
this note the list is strictly increasing. Thus each new product has
the stated degree, larger than all previous ones. By the *complete
pivot history* we mean the union over every admissible choice of the
two input degrees at each step, with **all** old registers allowed
in both linear combinations and with arbitrary final readout.
Write $P_j=\mathbb R[X]_{\le j}$. The initial list
$0,\ldots,l$ therefore supplies all of $P_l$.

**Theorem.** For each $d\ge8$ consider these histories of $d-1$
products, both ending with two doublings.

| History | Pivots before the last two gates | Final pivots |
|---|---|---|
| A | $0,\ldots,d-4,d-1,d$ | $2d,4d$ |
| B | $0,\ldots,d-5,d-3,d-1,d$ | $2d,4d$ |

Both histories have a nonempty open set of attainable real degree-$4d$
targets, so both are algebraically dominant. A misses an explicit
nonempty open set, whereas B attains every target off one hypersurface.
The positive assertion for B also holds for $d=7$.
For history A the two explicit opposite examples are
$$
 \gamma=\binom{1/2}{d+1},\qquad
 J_\pm=X^{2d}+2\gamma X^{d-1}\pm2\gamma X^{d-3},
 \qquad Y_\pm=J_\pm^2-X^{2d-1}.                                    \tag{1}
$$
A neighborhood of $Y_+$ is attainable. A neighborhood of $Y_-$ is missed.
Thus algebraic dominance of a specified complete pivot history, even
with strictly increasing pivots, does not imply its real density.
This is not an open gap for the union over histories. In fact B attains
both examples.

A one-hole version gives every general real degree-$4d$ target with d
products for all $d\ge5$, via pivots $0,\ldots,d-3,d-1,d,2d,4d$.
It gives an alternative proof of the same-degree density lower bound
20 for five products. None of the general-target claims requires
exact solvability at a target on the excluded hypersurface.
For either two-hole history the tested degrees at seven through ten
products are $32,36,40,44$ respectively. These do not decide the
maximal degree at those budgets. Here A and B are names for these pivot
lists only. They are unrelated to the degree-32 endings sharing the
four-product prefix.

## 1. Data forced by the last two gates

Normalize the leading coefficient and translate to make the target Y
monic with $[X^{4d-1}]Y=0$. These operations preserve the pivot
history and are reversible. Define
$$
      J=[\sqrt Y]_+,\qquad R=J^2-Y,\qquad r_1=[X^{2d-1}]R .
$$
The square root is the monic formal Laurent series at infinity,
and $[\,]_+$ denotes its polynomial part including the constant.
We assume $r_1\ne0$, the only target exclusion needed for B or
the one-hole theorem. These coefficients are polynomial in the
centered monic target, and $r_1$ is nonzero in (1). In the original coordinates one can
clear powers of the nonzero leading coefficient after centering to
obtain the hypersurface. All open sign statements in the centered
monic slice pull back to open statements in the original coefficient
space by continuity. In particular attaining $r_1\ne0$ implies
same-degree Euclidean density.

Write V for the space immediately before the last two gates.
It contains 1 and has maximum degree d. The product of degree $2d$
is a product of two degree-d factors, and the last gate must use its
line twice. Completing the square and absorbing the linear readout
on that product into the mean, as in [DOUBLE-CHAIN](DOUBLE-CHAIN.md),
gives $Y=S^2-D_0^2+E$, where $D_0,E\in V$ and S is monic of
degree $2d$ in the enlarged space. Since $\deg(S^2-Y)\le2d$,
$S=J+c$ for a scalar c. Thus $D_0^2=R+2cJ$ modulo V. If $\deg D_0<d$
then $c=0$ and $r_1=0$, impossible. Consequently $2c>0$.

For $u=1/(2c)>0$ write
$$
 K=[\sqrt{J+uR}]_+,\qquad W=J+uR-K^2.
$$
The degree-d polynomial $\sqrt u\,D_0$ after a sign choice agrees
with K up to a constant, since its square agrees with $J+uR$
modulo V. Therefore $K,W\in V$. Conversely, if $K,W\in V$ and
$J=M^2-N^2$ modulo V for some $M,N\in V$, the last two gates work.
First obtain J by multiplying $M-N$ by $M+N$ and adding the
correction from V. Then use
$$
     (J+c-K/\sqrt u)(J+c+K/\sqrt u)
                    =Y+c^2+W/u .
$$
This is an exact reconstruction. Necessity of the representation
of J follows because it agrees with S up to a constant, so it
represents the first product modulo V.

## 2. The first two holes

Write $J_j=[X^{2d-j}]J$, and let
$c_j=[X^{d-j}]\sqrt{J+uR}$ for all $j\ge0$. Put
$$
 A=c_{d+1},\quad B=c_{d+2},\quad C=c_{d+3}.
$$
In formulas A and B denote scalars, distinguished from the names
of the histories in the text. When $A\ne0$, normalize
$W_1=W/(2A)$ and put $Q=K-c_1W_1$. Their top coefficients are
$$
 \begin{array}{c|ccccc}
 &d&d-1&d-2&d-3&d-4\\ \hline
 W_1&0&1&a&a'&a''\\
 Q&1&0&b&b'&b''
 \end{array}
 \quad
 \begin{cases}
 a=c_1+B/A,\quad a'=c_2+c_1 B/A+C/A,\\
 b=c_2-c_1 a,\quad b'=c_3-c_1 a'.
 \end{cases}                                                       \tag{2}
$$
Indeed the first three coefficients of W are
$2A,2B+2c_1A,2C+2c_1B+2c_2A$.
Both histories omit $d-2$. Take M monic and N of degree below d
in the difference of squares, as obtained from the mean and half
difference of monic factors. The zero $J_1$ forces $M_{d-1}=0$.
From here on subscripts on M, N and remainders denote ordinary
powers of X. Hence $M_{d-2}=b$ and $N_{d-2}=a n$ where
$n=N_{d-1}$. Comparison at degree $2d-2$ gives
$$
                     n^2=2b-J_2=:D.                                \tag{3}
$$
In history A also $M_{d-3}=b'$ and $N_{d-3}=a'n$, so we need
$$
                   2b'-2aD-J_3=:F=0 .                             \tag{4}
$$

For any fixed target with $r_1\ne0$ and $u\to+\infty$ put $v=ur_1$.
The leading term of $c_j$ as a polynomial in u is
$\binom{1/2}{j}v^j$, by the Laurent expansion. In particular
$A\ne0$ eventually. With
$$
  \rho=\frac{d+1/2}{d+2},\qquad \rho'=\frac{d+3/2}{d+3},\qquad
  \kappa=(1-\rho)^2+\rho^2-\rho\rho'
         =\frac{3(d+8)}{4(d+2)^2(d+3)}
$$
the leading terms are
$$
             D\sim\frac{d-4}{4(d+2)}v^2,\qquad F\sim\kappa v^3.     \tag{5}
$$
These follow from (2) with $c_1=v/2$, $c_2\sim-v^2/8$,
$c_3\sim v^3/16$, $B/A\sim-\rho v$, $C/A\sim\rho\rho'v^2$.
Thus the first hole has the correct real sign for large u as soon
as $d>4$.

## 3. History A and its two stable signs

For (1) we have $r_1=1$. Writing $t=u^{d+1}$ gives
$$
 A=\gamma(1+t),\quad
 B=-\gamma u(1/2+\rho t),\quad
 C=\gamma u^2(3/8+\rho\rho't)\pm\gamma .
$$
Indeed the first three perturbed coefficients of the root come from
the product of $\gamma X^{-(d+1)}\pm\gamma X^{-(d+3)}$ with
$(1+u/X)^{-1/2}$ after removing the leading power.
Substituting into (3) and (4) gives
$$
 \begin{aligned}
 D&=u^2\frac{(\rho-3/4)t-1/4}{1+t},\\
 \frac{A^2F}{u\gamma^2}
   &=u^2\left(\kappa t^2+(5/8-\rho\rho')t+1/8\right)\mp(1+t).       \tag{6}
 \end{aligned}
$$
In fact $A^2F/u=(uA+B)^2+B^2-AC$ at these targets.

On the minus target (6) is strictly positive everywhere on
$u\ge0$. For $t\ge d^2$ use $\kappa d^2>3/8$ and
$5/8-\rho\rho'>-3/8$. For $t\le d^2$ use
$(3/8)u^2\le(3/8)d^{4/(d+1)}<1$. The last bound holds at 8 and
$d^{4/(d+1)}$ decreases thereafter by differentiation.
These strict signs exclude **all** possible V of history A.
They are open in the centered monic target. Indeed $A$ and
$A^2F/u$ are polynomials of degrees at most $d+1$ and $2d+4$
with coefficients polynomial in the target. Divisibility by u follows
from $c_1=0$, $2c_j=J_j$ for $j=2,3$ at $u=0$ after clearing
denominators. Both leading coefficients are nonzero by (5).
Divide by $(1+u)$ to the respective degree and use compactness of
$u/(1+u)\in[0,1]$.

On the plus target (6) is negative at $t=3$ and positive for large t.
For the first sign one can use $\kappa<1/60$,
$5/8-\rho\rho'<0$, and $3^{2/(d+1)}<2$. Also $D>0$ for every
$t\ge3$ since $d\ge8$. Take a finite compact interval between
the two signs. Throughout it $A\ne0,D>0$. These facts persist in
a neighborhood and the intermediate value theorem gives an admissible
root for every target in that neighborhood.

We verify sufficiency whenever (3) is strictly positive and (4) holds.
The space $V=P_{d-4}+\langle W_1,Q\rangle$ is available. After
preparing the initial powers by successive multiplications by X, use
$X^{d-4}(X^3+aX^2+a'X)$ and $X^{d-4}(X^4+bX^2+b'X)$.
Set $n=\sqrt D$, take the prescribed high entries of M and N, and
set their constants to zero. Choose $N_j$ arbitrarily for
$3\le j\le d-4$, leaving $N_1,N_2$ free. Eliminate successively
the rows of $E=J-M^2+N^2$ in degrees $2d-4,\ldots,d+1$ by solving
for $M_{d-4},\ldots,M_1$. The multiplier is $-2$. Only $M_1$
depends on $N_2$, with derivative n, and none depends on $N_1$.
Membership of the remainder in V asks for
$$
           E_{d-2}-a E_{d-1}-b E_d=0,\qquad
           E_{d-3}-a'E_{d-1}-b'E_d=0 .
$$
These are affine in $N_1,N_2$ since $d-3\ge5$.
Divide their Jacobian by 2. Its first row is
$(n(a'-a^2-b),N_{d-4}-n b'-n aa')$ and its second row begins
with that same second entry. Its last entry is independent of
$N_{d-4}$ because $M_{d-4}$ was determined without $N_{d-4}$.
Hence its determinant has leading term $-N_{d-4}^2$ in that
free coordinate. Avoid its zeros and solve the two affine equations.
This proves open attainability for A. The negative conclusion above
used only the forced space conditions (2)–(4), including every
possible factorization of the two preterminal pivot vectors. Therefore
choosing a different earlier wiring with the same pivots cannot
restore any point of the missed open set.

## 4. History B

Take u large, with $A\ne0,D>0,F\ne0$ by (5). Write
$C_0=X^{d-3}+pX^{d-4}$ and
$V=P_{d-5}+\langle C_0,W_1,Q\rangle$. Here p is free.
The required pivot vectors modulo $P_{d-5}$ are
$$
 C_0,\quad X^{d-1}+aX^{d-2}+\alpha X^{d-4},\quad
 X^d+b X^{d-2}+\beta X^{d-4},
 \qquad \alpha=a''-pa',\quad\beta=b''-pb'.
$$
For $d\ge8$ compute $C_0=X^{d-5}(X^2+pX)$.
Then use $(C_0+hX^{d-6})(X^2+(a-p)X)$ and subtract the $C_0$
coordinate. The remaining $d-4$ coefficient is arbitrary through h.
To generate the degree-d vector multiply
$(C_0+vX^{d-5}+wX^{d-7})X^3$ and subtract the degree-$(d-1)$
coordinate. Choose v and w for the two prescribed positions.
More explicitly set $h=\alpha+p^2(a-p)$ in the second product,
then $v=b+pa$, $w=\beta+p\alpha$ in the third.
At $d=7$ the same first two products work, and for the last multiply
$(X^6+aX^5+\alpha X^3+v C_0+wX^2)X$. Reduction at degrees 6
and 4 leaves the two coefficients $v-a^2$ and
$w-(a+p)\alpha-vp^2$, which are freely adjustable. Indeed the degree-four coefficient before the second reduction is $\alpha+vp$, so the new degree-three term includes $-p(\alpha+vp)$.

Choose $n=\sqrt D$ and put
$$
 \begin{aligned}
 M_{d-3}&=x=J_3/2+aD,\qquad M_{d-4}=b''+p(x-b'),\\
 N_{d-3}&=y=\big(2M_{d-4}+b^2-a^2n^2-J_4\big)/(2n),
           \qquad N_{d-4}=na''+p(y-na').
 \end{aligned}
$$
The higher coordinates are those of §2. These choices kill the rows
of $E=J-M^2+N^2$ through degree $2d-4$ and give the required V
coordinates. Because $x-b'=-F/2\ne0$, y varies with nonzero slope
in p. Again take zero constants. Choose $N_j$ for $1\le j\le d-5$
and solve the rows $2d-5,\ldots,d+1$ for $M_{d-5},\ldots,M_1$.
The two remaining equations, after reducing by the three displayed
monic directions, are
$$
 \begin{aligned}
 G_1&=E_{d-2}-a E_{d-1}-b E_d=0,\\
 G_2&=E_{d-4}-p E_{d-3}-\alpha E_{d-1}-\beta E_d=0 .
 \end{aligned}
$$

For $d\ge9$ these are affine in $N_1,N_2$.
Their Jacobian divided by 2 has first entry $y-n(a^2+b)$,
which can be made nonzero by choosing p. Its first row and its
lower left entry are independent of $N_{d-6}$.
The lower right entry has the form $N_{d-6}$ plus terms independent
of that coordinate. Indeed the only varying M coordinate is
$M_1$ with derivative n in $N_2$, and $M_{d-5}$ is solved without
$N_{d-6}$. Choose $N_{d-6}$ to make this matrix invertible.

For $d=8$ choose p with the same first entry nonzero and put $N_2=0$.
Then $G_1$ is linear in $N_1$ with that coefficient times two,
and its remaining part has leading term $N_3^2$. Here $M_3$ is
independent of $N_3$ and $M_2,M_1$ are affine in it. Consequently
$N_1$ is quadratic in $N_3$ with nonzero leading coefficient.
In $G_2$ the term $2N_1 N_3$ is the only term which becomes cubic.
Thus a real solution always exists.

For $d=7$ let $p\to+\infty$ and set
$z_0=(x-b')/n\ne0$, $N_2=p^2 z_0 z,\ N_1=p^3 z_0 w$.
Then $y\sim p z_0$, $N_3\sim p^2 z_0$, $M_3=O(p)$ and
$M_2,M_1=O(p^2)$ by the two high equations. The normalized low equations
are
$$
  G_1/(p^4 z_0^2)=2w+2z-a+O(1/p),\qquad
  G_2/(p^6 z_0^2)=-2w+O(1/p).
$$
Indeed $E_5$ gets its leading terms from $2N_1 y+2N_2N_3$,
$E_6$ from $N_3^2$, and $-p E_4$ from $-2p N_1N_3$.
For example the equations at degrees 9 and 8 explicitly give
$$
  M_2=J_5/2+nN_3+an y-bx,\qquad
  M_1=J_6/2+nN_2+anN_3+y^2/2-bM_3-x^2/2 .
$$
The normalized expressions are polynomial in $1/p,z,w$ near $1/p=0$.
The limiting two equations have a simple real root, so a finite
large p gives a solution by the implicit function theorem.

## 5. One hole

For $d\ge5$ take $V=P_{d-3}+\langle W_1,Q\rangle$. This space
requires $d-2$ products. The last two generators are obtained by
$X^{d-3}(X^2+aX)$ and $(X^{d-1}+aX^{d-2}+vX^{d-3})X$
after reduction, with v adjusting b. Take u large as in (5).
Choose $M_{d-3}$ to make the coefficient at $2d-3$ correct,
and choose $N_{d-3}$ avoiding $n(a^2+b)$. Choose the remaining
$N_j$ for $j\ge2$ arbitrarily and solve for the lower M coefficients
down to $M_1$ as before. The final missing row
$E_{d-2}-a E_{d-1}-b E_d$ has coefficient
$2(N_{d-3}-n(a^2+b))\ne0$ on $N_1$, so it is solvable.
