# Optimal inverse-distance growth and a compulsory limit of two marks

This proves the quantitative assertion of [FIXED-FACTOR](FIXED-FACTOR.md).

Use the real pencil and all notation of [TWO-MARK-PROJECTION](TWO-MARK-PROJECTION.md) §1,
in particular (1) and (2). Fix a true prefix $H,L,T=HL,V$
with $h\ne0$, and a monic $F_0$ having
$$
 p_0>0,\qquad b^0=0,\qquad z^0=a(D,h),\qquad a>0 .
$$
Equivalently its difference-square class is $p_0H^2-aL^2$
modulo $V$. There is no restriction on its cross coefficients
$P_0$. Fix a sufficiently small positive $\epsilon$. The
following assertions are uniform in a sufficiently small closed
neighborhood of the high twenty data
$$
       p_1=0,\qquad \beta=(\epsilon,0),\qquad
       b'=(0,\epsilon),\qquad r=0 .                                 \tag{1}
$$
One can also hold these high coefficients fixed at any one of these
values. Constants may depend on the neighborhood, the prefix and
$F_0$. There is no need for $D\ne0$.

**Result.** There is no real completion with two distinct finite
positions at $F_0$. If $F$ is close enough to $F_0$ and
a completion is possible, write $\delta=\|F-F_0\|$, with the
ordinary coefficient norm. There are uniform positive constants
such that, with $x,y$ the reciprocal positions,
$$
 \begin{gathered}
  \max(|x|,|y|)\ge c_1/\delta,\qquad
  |z^1_3|\ge c_2\max(|x|,|y|),\\
  \left\|\frac{z^1}{z^1_3}-(D/h,1)\right\|\le C\delta .             \tag{2}
 \end{gathered}
$$
Both estimates of size are sharp, simultaneously. For every nearby
high twenty as above one may vary **only the two planar entries**
of $z^0$, attaining $\|z^1\|=O(1/\delta)$ with either sign of
the two positions and with either sign of $z^1_3$ as a consequence
of that choice. At the ends these signs are linked by
$\operatorname{sgn}z^1_3=-\operatorname{sgn}(h x)$ for the
position of larger reciprocal magnitude.

All such completions, even much faster escapes, have the unique
limiting preterminal space
$$
              V+\langle F_0,L^2\rangle .                            \tag{3}
$$
The product has an unavoidable divergence already on the three
ordinary rows $30,29,27$. See §4 for its leading vector.
These claims are at fixed prefix and the indicated open high
neighborhood. They do not exclude different inverse data for
the same target.

## 1. The forbidden unperturbed data on the entire real line

In this note $p_0,a=z^0_3/h,\beta,b',p_1,r$ may also denote
their nearby values. For $F$ near $F_0$, $p_0,a$ are bounded
below by positive constants and the first quadratic $p(\ell)$
is strictly positive on the whole real line. Its reciprocal
$P(x)$ is bounded above and below by fixed positive multiples
of $\langle x\rangle^2=1+x^2$. The position $\ell=0$ is
impossible even after a sufficiently small perturbation. In fact
the last entry of (1) of TWO-MARK-PROJECTION at zero would require
$$
                  a=2 b^0_1 b^0_2/(h p_0)-\rho^2 p_0 .
$$
Thus (2) of that note accounts for **every** possible pair of
true positions, and we may also use zero reciprocal position
in auxiliary estimates.

At $F_0$, $B(x)=\beta+b'x,\ c=0$, and
$$
 R_*(x)=\frac{\beta_1 b'_2+\beta_2 b'_1-p_1\beta_1\beta_2+
              (b'_1 b'_2-p_0\beta_1\beta_2)x}{P(x)} .
$$
For $J[x,y]=(J(x)-J(y))/(x-y)$ use the continuous diagonal
extension. Uniformly in both real arguments
$$
          |R_*[x,y]|\le C\epsilon^2/
                                  (\langle x\rangle\langle y\rangle).
$$
Indeed the two divided differences for $1/P,x/P$ have numerators
$-p_1-p_0(x+y),1-p_0xy$ over the common denominator $P(x)P(y)$.
Here we choose the neighborhood in (1) small enough that
$|\det(\beta,b')|\ge\epsilon^2/2$ and $\|\beta\|+\|b'\|\le4\epsilon$.

At any two distinct $x,y$ the projected equality uniquely gives
$$
 t_x=-\frac{\det(D/h,B(y))}{\det(\beta,b')}R_*[x,y],
 \qquad t_y=-\frac{\det(D/h,B(x))}{\det(\beta,b')}R_*[x,y].
$$
Consequently $|t_x|\le C\epsilon/\langle x\rangle$,
$|t_y|\le C\epsilon/\langle y\rangle$ and
$$
       \left|\frac{t_x-t_y}{x-y}\right|
              \le C\epsilon/(\langle x\rangle\langle y\rangle).
$$
Assume $|x|\ge|y|$. The divided difference of
$P(x)(2rt_x+xt_x^2)$ is $O(\epsilon |r|+\epsilon^2)$.
For example write it as
$$
 \begin{split}
   &(p_1+p_0(x+y))(2rt_x+xt_x^2)\\
   &\hspace{6mm}+P(y)
       \left\{t_x^2+(2r+y(t_x+t_y))\frac{t_x-t_y}{x-y}\right\}.
 \end{split}
$$
Thus the remaining scalar satisfies on the whole plane, including
its continued diagonal,
$$
       \frac{W(x,t_x)-W(y,t_y)}{h(x-y)}
               =-\tfrac12(a+p_0r^2)+O(\epsilon |r|+\epsilon^2)<0 .   \tag{4}
$$
The sign is uniformly strict for small enough $\epsilon$.
In any fixed compact square the divided determinant and divided
scalar then keep their nonvanishing for small perturbations
of $F$. For the latter assertion, first cancel $x-y$ in
Cramer's formulas for $t_x,t_y$. The resulting smooth functions
are exchanged by swapping the two arguments, so the vertical
difference also divides smoothly by $x-y$. This deals with
arbitrarily close roots in a compact square.

## 2. The lower bound without a determinant guard at infinity

Put $e_*=b^0$, so $|e_*|+|c|\le C\delta$, and
$B(x)=\beta+b'x+e_* x^2$.
Polynomial division in the rational function $R_*$ gives
$$
          R_*(x)=\lambda x+\mu+(a_1 x+a_0)/P(x),
            \qquad\lambda=e_{*,1}e_{*,2}/p_0=O(\delta^2),
$$
where the remaining coefficients are bounded. In particular
$$
     |R_*(x)|\le C(1+\delta^2 |x|),\qquad
     |R_*[x,y]|\le C(\delta^2+1/(\langle x\rangle\langle y\rangle)).
                                                                    \tag{5}
$$
For $X=x t_x$, the other coordinate has the exact expression
$$
    \frac{W(x,t_x)}h
    =\frac{R_*(x)}h-\frac x2\{a+p_0(r+X)^2\}
                        -\frac12(p_1+1/x)(2rX+X^2).                \tag{6}
$$
In particular for large $|x|$ its sign after division by $h$
is $-\operatorname{sgn} x$, and
$$
                      |W(x,t_x)|\ge c|x|(1+X^2).                    \tag{7}
$$
Indeed $a+p_0(r+X)^2$ is uniformly bounded below by a positive
multiple of $1+X^2$, and (5) absorbs the perturbative slope.
This is uniform even with unbounded differences of the marked
inputs.

Suppose for contradiction there were true pairs with
$\delta\to0,\ R=\max(|x|,|y|)=|x|,\ \delta R\to0$.
By compact stability in §1 we may pass to a subsequence with
$|x|\to\infty$. If $y$ stays bounded, the projected equation
uses the two columns $B(x)/x,B(y)$ for $X,t_y$.
Their determinant is bounded away from zero, since their limits
along subsequences are $b',\beta+b'y$ at the limiting high data.
The right side is bounded by (5) and $\delta R\to0$.
Thus $t_y$ is bounded, contradicting (7).

Otherwise take $|y|\to\infty$ and put $Y=y t_y$.
One need not divide by any direction determinant in this case.
The equality of the planar projections gives
$$
  (b'+e_*x+\beta/x)\frac{X-Y}{x-y}
        =-c+(D/h)R_*[x,y]-(e_*-\beta/(xy))Y .
$$
The vector multiplying the scalar is bounded away from zero by
$\delta R\to0$ and $b'\ne0$. Therefore
$$
       \left|\frac{X-Y}{x-y}\right|
          \le C(\delta+1/|xy|)(1+|Y|).                            \tag{8}
$$
It follows that $|X-Y|=o(1+|Y|)$ and
$|y|\,|(X-Y)/(x-y)|=o(1+|Y|)$. In (6) subtract the
corresponding formula at $y$ and multiply by $-2/(x-y)$.
The result is
$$
 \begin{aligned}
 a+p_0(r+X)^2
 &+(yp_0+p_1+1/x)(2r+X+Y)\frac{X-Y}{x-y}\\
 &-\frac{2rY+Y^2}{xy}-\frac{2R_*[x,y]}h .
 \end{aligned}
$$
The first term is bounded below by a positive multiple of
$1+Y^2$, and the remainder is $o(1+Y^2)$.
It cannot vanish. This proves the required uniform lower bound
on $R$, without assuming that the two large arguments are
separated by a prescribed angle or relative length.

Now $z^1_3=2W-h r^2 p_1$. By (7) it has magnitude at least
$c'R(1+X^2)$. The projected equality at $x$ gives
$$
 \|\Pi(x,t_x)\|\le C(1+\delta R)(1+|X|).
$$
Since $z^1_{\rm pl}-(D/h)z^1_3=2\Pi+2rb'$, the ratio of
this difference to $|z^1_3|$ is $O(\delta+1/R)=O(\delta)$.
This proves (2) for **all** real completions.

## 3. Sharpness with a two-coordinate perturbation

Keep every datum of $F_0$ fixed except $c$. In particular
$b^0=0$ and $R_*$ stays unchanged. Take signed reciprocal
scale $s\ne0$ near zero and set
$$
          x=1/s,\quad y=\eta/s,\quad x t_x=1,\quad y t_y=0 .
$$
By (6), $s(W(x,t_x)-W(y,t_y))$ extends analytically to zero
near the solution
$$
            \eta_0=\frac{a+p_0(r+1)^2}{a+p_0 r^2}>0.
$$
Its derivative in $\eta$ there is $h(a+p_0r^2)/2\ne0$.
Also $\eta_0\ne1$ uniformly for $r$ near zero. Solve for
$\eta=\eta_0+O(s)$ by the real implicit function theorem.
Now set
$$
        c=\frac{(D/h)(R_*(x)-R_*(y))-B(x)/x}{x-y}
                 =-\frac{s b'}{1-\eta_0}+O(s^2).
$$
This enforces the planar equation exactly. The change of $F$
can literally be taken as
$$
                   F-F_0=\tfrac12 L(c_1X^2+c_2X),
$$
since the two planar entries of $z^0$ change by $-2c$.
The coefficient norm is a nonzero constant times $|s|$
to first order. In particular it can be set to any sufficiently
small positive value by reparametrization on either side.
Both positions are distinct and nonzero, all first squares
are positive, and restoring the common low data gives
$$
                s z^1\longrightarrow
                         -(a+p_0(r+1)^2)(D,h) .
$$
Thus the rate is attained by actual real programs.
The construction is uniform upon restricting (1) to a
sufficiently small compact neighborhood of the stated data.

## 4. Limiting space and a compulsory upper-product blowup

Modulo $V$ the three free coefficients of the twenty are
$-z^1/4$ plus a bounded vector. Since
$L^2\equiv -D_1 LX^2-D_2 LX-hX^3\bmod V$, (2) gives
$$
                 G/z^1_3\equiv L^2/(4h)+O(\delta)\pmod V .
$$
The classes of $F_0,L^2$ are independent modulo $V$ by
their degrees and $h\ne0$. Consequently the preterminal
spaces in (3) converge at distance $O(\delta)$.

In ordinary coefficients the free rows of $G$ satisfy
$$
 \frac{(G_6,G_5,G_3)}{z^1_3}
   =-\frac1{4h}(D_1,D_2,h+eD_1+dD_2)+O(\delta) .
$$
Even the arbitrary quartic row of $G$ cannot affect the
following vector, since $F_{23}=0$. At bounded high data,
for any readout $w_*$ of degree at most 24,
$$
 \frac{((FG+w_*)_{30},(FG+w_*)_{29},(FG+w_*)_{27})}{z^1_3}
   =-\frac1{4h}
       (D_1,D_2,h+(e+(F_0)_{21})D_1+(d+(F_0)_{22})D_2)
       +O(\delta) .                                                  \tag{9}
$$
Its limiting vector is nonzero, including when $D=0$.
Thus a bounded upper target on these three rows excludes the
whole nearby factor regime uniformly. The magnitude in (9)
before normalization is $\Omega(1/\delta)$, sharp by §3.
This assertion holds for the actual factors $F,G$ under the
given hypotheses. It does not claim invariance under changing
the factors to new representatives that leave the hypotheses.

## 5. Exact independent rate check

The script [two_mark_rate.py](two_mark_rate.py) uses $L=X^4,\ H=X^8+X^6+X^5+X^3$,
so $D=(1,1),\ h=1$. Take $a=p_0=1,\ \epsilon=1/128$, and
the central high data of (1). The unperturbed divided scalar in
(4) differs from $-1/2$ by at most $6\epsilon^2$.
Indeed $|x+y|\le\langle x\rangle\langle y\rangle$,
so the bounds on the two $t$'s have constant $\sqrt2$,
and on their divided difference constant one. The displayed
difference for $P(x)xt_x^2$ is bounded by
$(4+2+2\sqrt2)\epsilon^2$.

For a check independent of the implicit function theorem, use
$x=1/s,\ y=2/s,\ y t_y=0$ and the **positive** square root
$$
              (x t_x)^2=
            \frac{1+2s(R_*(1/s)-R_*(2/s))}{1+s^2}.
$$
Use the exact planar formula of §3 with $B(x)/x$ replaced by
$(x t_x)B(x)/x$. The checker verifies all low square equations
and both original products modulo $V$ in the quadratic algebra
of this root. The exact asymptotics are
$$
 \delta/|s|\to1/256,\qquad s z^1\to(-2,-2,-2),\qquad
           s(FG)_{30,29,27}\longrightarrow(1,1,5)/2 .
$$
See the [replay](two-mark-rate-replay.txt).

## 6. The whole half-line of real C products in the limit

We can prescribe any two **different** finite members of a
particular ray simultaneously, while keeping the same actual high
part of $G$ as in §3. On the monic degree-24 line of (3) the
product classes are **exactly**
$$
       P_\lambda=F_0-\lambda L^2/4\pmod V,\qquad \lambda\ge a .
$$
Indeed their difference-square class is $p_0H^2+(\lambda-a)L^2$.
Its first coefficient is positive and the two cross entries vanish,
so the difference must be of form
$\pm\sqrt{p_0}H+bL$. Since $HL\in V$ and $L^2\notin V$,
the last condition is $b^2=\lambda-a$. This also gives the actual
two twelves from [TWO-MARK-PROJECTION §1](TWO-MARK-PROJECTION.md).

For prescribed $\lambda_1,\lambda_2\ge a$, $\lambda_1\ne\lambda_2$,
choose real $d_i$ with $a+p_0 d_i^2=\lambda_i$. Replace the two
specified values of $x t_x,y t_y$ in §3 by $d_1-r,d_2-r$. The
same vertical calculation has
$$
       \eta_0=\lambda_1/\lambda_2,\qquad
       \partial_\eta \{s(W(x,t_x)-W(y,t_y))\}|_{s=0}=
                                                   h\lambda_2/2.
$$
In the formula for $c$ replace $-B(x)/x$ by
$B(y)(d_2-r)/y-B(x)(d_1-r)/x$. Its linear coefficient in $s$
becomes $(d_2-d_1)b'/(1-\eta_0)$, nonzero.

Thus $sG\to-\lambda_1 L^2/4$ modulo $V$ and the marked classes
$F+sG,F+(s/\eta)G$ tend to $P_{\lambda_1},P_{\lambda_2}$
respectively. This holds even when one of the two $d_i$ is zero.
The positions have either prescribed common sign. Any finite
limit of a monic marked class in (3) along these escapes must be
on that ray. Indeed the nonzero class of $G$ diverges, so a
bounded mark requires its position to tend to zero. The input
difference coordinates remain bounded by (1) of TWO-MARK-PROJECTION
since $p$ stays away from zero, $b$ is bounded and $h\ne0$. Thus
the limiting mark is real.

Each of the two products gives an actual six-product C continuation
with any octic in $H+E$ as last factor, arbitrary old shifts and
old readouts. The two choices can be different. The additional
direction $L^2$ of (3) occurs in the closure of **each** fifth-space
type A, B and C at this prefix. Use respectively
$(T+mL)L$, $(T+mL)(H+L)$ and $(T+mL)^2$ as $m\to+\infty$.
After dividing out $m,m,m^2$ modulo $V$ these tend to $L^2$.
Availability as a limiting direction does not make it a fifth
gate at its original pivot. Formula (9) proves that this same
common space cannot pass the bounded degree-44 output test along
the stated escapes.
