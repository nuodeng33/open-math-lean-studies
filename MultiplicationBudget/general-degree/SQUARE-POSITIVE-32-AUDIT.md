# Independent signed-count check for the center $(Q^4+A Q^2+D)^2$

Assume $A>0,\ D\in\mathbb R$ and use the labels of
[SQUARE-ZERO-32 §1](SQUARE-ZERO-32.md) with $\eta=0$, $h=At^2$ in
place of $\alpha$, and $\rho=Dt^4$. This note verifies that a
nonzero first layer gives a regular six-product A solution for general
real labels. It includes a positive polynomial certificate for the
two-row pivot and a compactification of all real escape scales in t.

The [check](square_positive32_check.py) uses the raw seven rows of
[square_zero32.py](square_zero32.py). It substitutes into each monomial,
collects only the nine indicated columns, and eliminates by two-row
determinants. It uses no precomputed endpoint or determinant data.
See the [replay](square-positive32-audit-replay.txt).

## 1. Branch and determinant

In [NEGATIVE-A-32](NEGATIVE-A-32.md) write $V_g$ instead of the
gate variable A. Set
$$
 s=j^2,\quad g=h/2-a,\quad H=-2s-h-1-2a,\quad
 r=j(4s+2h+3)/H,\quad \nu=(6s+h+3/2-r^2)/H .
$$
Use $W=rf,\ V_g=rd+\nu f^2,\ C=f^3,\ G=fd$. Define
$$
 \mathcal T=2H^3(WA_*-V_g B_*)/f^3,\qquad \beta=B_*/f.
$$
On $\mathcal T=0$ and $j>0,\ 0<a<1$ one has $\beta<0$,
since $H\beta$ has nonnegative coefficients in $s,h,a$ with
coefficient one on s. Thus $\mu=\beta/r>0$.

Write $T_i$ for the coefficients of
$\widehat T=(1+u)^4\mathcal T(s,h,u/(1+u))$ in increasing powers of u.
For $s>0,\ h\ge0$ the outer coefficients satisfy $T_0<0<T_4$.
The polynomials $T_3-T_2$ and
$T_2-T_1-(30-48s+120s^2)$ have nonnegative coefficients.
The quadratic in parentheses is strictly positive. Hence there is
exactly one positive simple root by Descartes' rule, giving an
analytic semialgebraic branch $a(s,h)$. At $j=0$ one has
$$
 \mathcal T=a(2h+3)(2a+h+1)^2(4a+2h+1).
$$
Thus the branch continues to zero there with a simple pivot.

Use (9) in NEGATIVE-A-32, taking K to be the determinant of the
**unscaled** rows one and three in columns $C,G$. The following is
a single polynomial positivity check. Put $K_0=H^5K$, a polynomial.
The polynomial
$$
 (1+u)^6 K_0(s,h,u/(1+u))
      +(3u^2-2s-2s^2)\widehat T
$$
has 196 coefficients on $u^i s^k h^m$, $0\le i\le6,\ k+m\le6$,
all positive with minimum $3/2$. In particular $K_0>0$ on the
branch, so $K<0$. For clarity the code first forms $H^8K$ and
divides it exactly by $H^3$.

Solve rows one and three for $C,G$ and denote the remaining rows
four and two by B and L, respectively. They are real analytic for
$j>0$ and all real t. Their columns multiply
$1,bt,ct^2,wt^3,xt^4,yt^5,zt^6$. Write
$$
                Y=y-Aw/2,\qquad Z=z-Ax/2,\qquad V=D-A^2/4 .
$$
Throughout we take general labels with $bYZ\ne0$.

## 2. Finite sections and the end at zero

At $t=0$ the only positive j zeros of $B(j,0),L(j,0)$ lie
respectively in $(.133,.134)$ and $(.128,.129)$, one in each.
The script checks this by taking the resultant in a of $\mathcal T$
and each numerator, isolating all positive j roots and checking the
sign of the root of the linear subresultant. Each surviving candidate
must occur since at $j\downarrow0$ the two terms are $3j/16,-3j/8$
and at $j\to\infty$ they are $-12j^3,45j^3/2$.
Consequently the unique crossing of $B(j,0)$ is downward and L is
positive there.

For bounded t, uniformly on compact intervals, put $C_0=2h+1$ and
$P_0=2h^2+2h+1-8\rho$. The origin limits are
$$
\begin{aligned}
 B/j &\longrightarrow
 3C_0^2/16-\frac{C_0^2ct^2}{4(h+1)}+(2h-1)xt^4/2
                   -\frac{(2h+3)zt^6}{h+1},\\
 L &\longrightarrow P_0\left(
 -(2h+3)bt/16+\frac{(4h^2+10h+1)wt^3}{16C_0}
                   -\frac{(h+2)yt^5}{2C_0}\right).
\end{aligned}
$$
The first limit is even with value $3/16$ at zero. The second is odd
and not identically zero. Generic z makes the real roots of the first
simple and disjoint from those of the second. Indeed at $t\ne0$ solve
the first for z, obtaining a nonconstant rational function with a pole
at zero. Avoid its finitely many critical values and the values at the
nonzero real roots of the second. Section 3 rules out roots escaping
to infinity. These real algebraic exclusions are proper, by elimination
or semialgebraic dimension.

## 3. A uniform expansion at infinity

Set $R=(2j^2+At^2)^{1/2}$, $p=2j^2/R^2$, $e=R^{-2}$.
The highest homogeneous part of $\mathcal T$ with weights one on j
and two on h is
$$
             4(h+2j^2)^3\big(a(h+2j^2)-2j^2\big).
$$
Consequently $R^{-8}\mathcal T=4(a-p)+O(e)$ as a polynomial in
$a,p,e$ on the compact range $0\le a,p\le1$. The simple pivot 4
at every point of $e=0$ gives an analytic solution near the entire
segment. It coincides with the chosen branch there by compactness
and the leading equation. At $p=0$ the solution is identically zero.
Dividing analytically by p therefore gives
$$
                        a=p(1+O(e))
$$
with bounded analytic remainders also at $p=0,1$.

In the reduced rational expressions of the script the highest
denominators of B and L are respectively
$256(2j^2+h)^7$ and $-256(2j^2+h)^6$.
Every term in a numerator has odd total weight counting also the
power of t in its label, with $\rho$ of weight four.
For B the numerator coefficients of the even label powers contain
j, and those of the odd label powers belong to the ideal $(j^2,a)$.
These statements follow by the parity and origin checks of the
script. Thus after radial normalization the numerator of $B/R^7$
has a smooth factor $j/R$ even at $p=0$. In detail any j factor
becomes $j/R$ in its homogeneous part, and a is a multiple of p.
With the nonzero leading denominators this proves the uniform formula
$$
 \frac{B}{j R^6}
       =-2(t/R)^5(2Yj/R+Zt/R)+O(R^{-2}).                             \tag{1}
$$
The leading expression follows from the calculation at $t=uj$ below,
extended to $p=0$ by continuity. All remainders here come from analytic
functions of the normalized variables. In particular $B/(jt^6)\to-2Z$
when $|t|\to\infty,\ j=o(|t|)$, even with $j\downarrow0$.

For fixed bounded u, substitution of $t=uj$ and
$a=2/(2+Au^2)+O(j^{-2})$ gives
$$
 \begin{aligned}
 B/j^7&=-2u^5(2Y+Zu)+O(j^{-2}),\\
 L/j^9&=2VYu^9+O(j^{-2}).
 \end{aligned}                                                       \tag{2}
$$
If $V=0$, first substitute $\rho=h^2/4$ in the entire numerator.
Its weighted degree drops by two and
$$
                 L/j^7=Yu^5(18-Au^2)/2+O(j^{-2}).                    \tag{3}
$$
These formulas hold with first derivatives in u. Thus when $t/j$
has a finite nonzero limit, the sole root scale is
$t/j\to-2Y/Z$, with one real simple root for all sufficiently large j.
In (3) exclude $18Z^2=4AY^2$.

## 4. All smaller scales

At $t=u/j$ direct extraction gives
$$
 B/j^3\to4bu-12,\qquad L/j^3\to45/2-9bu .
$$
In particular the unique small root satisfies $jt\to3/b$ and
$L/j^3\to-9/2$.

For $t=u\sqrt j$ write $Q_0=2Vu^4+9$. The terms through the next
power are
$$
\begin{aligned}
 B/j^{9/2}&=4u(b-Yu^4)
       -j^{-1/2}u^2(15A+4Zu^4-20c)/2+O(j^{-1}),\\
 L/j^{9/2}&=-Q_0 u(b-Yu^4)
       +j^{-1/2}u^2(3A-4c)Q_0/2+O(j^{-1}).
\end{aligned}
$$
Here $a=1+O(j^{-1})$, so a may be set to 1 in both displayed
coefficients. The normalized denominators have no $j^{-1/2}$ term.
Hence
$$
        (L+Q_0 B/4)/j^4
           \longrightarrow -u^2 Q_0(3A-4c+4Zu^4)/8 .                 \tag{4}
$$
At the nonzero roots $u^4=b/Y$ we exclude
$(2Vb+9Y)((3A-4c)Y+4Zb)=0$. The real roots, when present,
are a pair with the same signs of $B_t$ and L and opposite signs of t.
All displayed scaled limits are analytic near their nonzero real roots.

To see exhaustion, consider $t=o(j)$ and expand (2) one step further
in the two variables $v=t/j$ and $j^{-2}$. Write
$B/j^7=-2v^5(2Y+Zv)+j^{-2}b_5(v)+j^{-4}b_3(v)+O(j^{-6})$
with analytic $b_i$. Substituting $v=u/j^2$ and comparing with the
small-root computation gives $b_5(0)=0,\ b_5'(0)=4b,\ b_3(0)=-12$.
Consequently
$$
 B=-2jt^5(2Yj+Zt)+4bj^4t-12j^3
            +O(j^3 t^2+j^2|t|+j).                                    \tag{5}
$$
When $|jt|\to\infty$ and $|t|/\sqrt j\to0$, division by $j^4t$
gives limit $4b$. When $|t|/\sqrt j\to\infty$ and $t=o(j)$,
division by $j^2t^5$ gives $-4Y$. Neither allows a root.
Together with (1)–(2), subsequences and local uniqueness at the
simple scaled roots, this excludes any additional real root.

## 5. Signed conclusion

Use $I(j)=\sum_{B(j,t)=0}\deg_t(B)\operatorname{sgn}(tL(j,t))$ on
sections with no common real zero of B and $tL$. Real roots only are
counted. These sections have finitely many real roots by analyticity
and (1). Conservation on small intervals is by differences of endpoint
signs. There is no escape on compact positive j intervals.

At zero the two parity limits give $I(0+)=0$. At infinity the small
root contributes $-1$, the middle pair zero and the large root
$$
  \sigma=\begin{cases}\operatorname{sgn} V,&V\ne0,\\
             \operatorname{sgn}(18Z^2-4AY^2),&V=0 .
         \end{cases}
$$
Indeed $B_t$ has sign Y at the large root. Thus $I(+\infty)=-1+\sigma$.
The zero at $t=0$ instead forces a jump of $+2$ by §2. This jump
holds even for a multiple root in t, by splitting a short interval
at zero where $L>0$. The two endpoint signs contribute a constant
and the variable term is $-\operatorname{sgn}B(j,0)$.
Thus there must be an intersection with $t\ne0$. At regular labels
the signed sum for the genuine intersections in the orientation
$t(B_tL_j-B_jL_t)$ is $(-3+\sigma)/2$.

For completeness the usual genericity argument still applies.
Where $P_*\ne0$ the label pivots in $w,x,y,z$ are
$P_*t^3/2,t^4,t^5,rt^6$. The shared variables are $j,t,C,G,b,c$.
The analytic function $P_*(j,t)$ is not identically zero by $t=0$,
so its zero set has dimension at most one. There the second row
requires $r^2G+r\nu C=0$ by $\mu>0$, and one solves for $x,y,z$
after choosing $C,b,c,w$. The resulting label image has dimension
at most five. On the regular-pivot stratum exclude the critical values,
$C=0$, $r^2G+r\nu C=0$, and the two guard zeros as in NEGATIVE-A-32 §6.
The guards are affine in $C,G$ with constant $3/2$. All these exclusions
have label images in proper algebraic subsets. Regularity and nonzero
pivots give the regular two-row intersection, with the signed jump
formula also valid at tangencies by a small local perturbation.
The negative-t involution preserves $h,\rho$ since $\eta=0$.
This supplies actual programs after the physical specialization (3)
of SQUARE-ZERO-32 and gives density one at the stated centers.

Run `python -B square_positive32_check.py` beside
`square_zero32.py` with SymPy and python-flint. The sign and compactness
arguments are classical.
