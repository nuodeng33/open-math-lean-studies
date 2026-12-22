# Six products at loss seven — audit and additional real selection tests

Use $F,G,J,A,B,C,P,T$ and the order $(m,n,r,d,t)$ of
[LOSS-SEVEN-32](LOSS-SEVEN-32.md), with $h=c_9\ne0$.
All conclusions concern the same uniform choice of the high point
before prescribing the nineteen lower coefficients.
A *solution* here means a real triple $(a,\ell,s)$ with
$F+sA=G+sB=J+sC=0$. Its implication for six products is through
the [vertical construction](VERTICAL-LINES-32.md) in the same-degree
Euclidean closure.

The length and signed tests in the original note pass the checks below.
The additional tests give instances beyond them, including $m=r=0$.
No conclusion of noncoverage follows if a test fails.

## 1. Rebuilding the rows and checking the ends

The [script](audit_loss_seven32.py) calls
[audit_vertical32.get_chart](audit_vertical32.py), which starts with
the unshifted seven equations from the pinned six-product source.
It differentiates in the specified direction and takes the two minors.
On rational examples it computes the matrix of multiplication by P
modulo the monic associate of T and by A modulo the monic associate of F,
then uses fraction-free determinant elimination in $\mathbb Q[\ell]$.
Thus the determinant computation does not invert $\ell+2t$ or $t-\ell$.
Its degrees count the lengths even at drops of the degree of P or A.

The angular quartic in the original note has four real simple roots,
three negative and one positive. At these roots the signs of the product of
the leading $P_a$ and T at $\ell\to+\infty$ sum to 2.
After division by the angular coordinate z they sum to $-4$.
These assertions follow by signed polynomial remainders in the script.
For the smaller scales it expands at $\ell=\eta L^2$ with $\eta=\pm1$
and $L\to+\infty$.

| Conditions | Length of $(P,T)$ | Length of $(A,F)$ | Difference |
|---|---:|---:|---:|
| $m\ne0$ | 99 | 12 | 87 |
| $m=n=0,\ r\ne0$ | 87 | 6 | 81 |
| $m=0,\ nr\ne0$ | 90 | 6 | 84 |

The first two computations agree with the original powers.
In the last row, at the two roots $a^2\sim r/(42\ell)$ the leading term is
$T\sim-32na\ell^{10}$, giving the combined exponent 19.
At $a\sim(h/2)\ell^{-7}$ use $T=A(J-CG/B)$ on $P=0$.
Its leading term is $-32nh^2/(r\ell)$, giving exponent $-1$.
Together with the fourth-power count of the outer roots and the leading
coefficient of P this gives $8+64+19-1=90$.

**Signs at the finite cuts.** In the original signed test the following
checks cover the exceptional values of $\ell$.

* At $\ell=-2t\ne0$ the reciprocal expression for the summand has the
  factor $v^{-12}>0$, $v=1/a$. The coefficient of $a^6$ at this slice is
  $48t(1232t^2-c_2)$. It can vanish. Conservation of local degree in
  the reciprocal variable still works since the other two reciprocal
  factors have values $12t,-1568$. If P vanishes identically in a on this
  slice, the continuous last residual already changes sign between its ends.
* When $t=0$, $P(a,0)=2rF(a,0)$. At the reciprocal origin
  $v^7P(1/v,\ell)=224\ell+112rv^2+O(\ell v)+O(v^3)$.
  The two escaping roots occur on the same side. Their leading
  $P_a=-224rv^{-4}(1+o(1))$ has equal signs and their last residual
  $-784v^{-9}(1+o(1))/r$ has opposite signs.
* At $\ell=t,\ rt<0$, the two points $a=\pm\sqrt{-r/(6t)}$ have
  $\det D(A,B)=-96ta^2$. Locally write $(A,B)=v(F,G)$.
  The derivative formula in the original test follows from
  $P_a=(A_a-vF_a)G-(B_a-vG_a)F$ on this curve.
  For $\ell-t\sim qv^e$ the summand is one half the sign of
  $eqv^{e-2}C\det D(A,B)$. At odd e the summands change sign on
  crossing the cut. At even e both roots lie on one side.
  In either case the jump equals $\operatorname{sgn}(C\det D(A,B))$.
  The leading coefficient 56 of $F(a,t)$ prevents a constant $\ell$
  on the local arc.

At the two unbounded $\ell$ ends the original test therefore has the
stated difference $\operatorname{sgn}(nr)-\operatorname{sgn}(nh)$.
In particular at the first small pair, $\operatorname{sgn}j=
\operatorname{sgn}(n\ell)$ and $\operatorname{sgn}P_a=-\operatorname{sgn}r$.
This pair is real at only one end.

## 2. A second signed criterion, without any finite escape calculation

For real one-variable polynomials $p,q$ with no common real zero put
$$
 \mathcal I(q/p)=\sum_{p(x)=0,\ x\in\mathbb R}
                         \deg_x(p)\operatorname{sgn}q(x).
$$
Here $\deg_x$ is the local real mapping degree, including its sign.
This is the Cauchy index in the convention that $1/x$ contributes $+1$.
It is the difference of sign variations at $-\infty$ and $+\infty$
in the negative remainder chain for $p,q\bmod p$.

Assume $m=0,\ nr\ne0$ and no common real zero of $A,B,C$.
Write $H=BJ-CG,\ f(a)=F(a,t),\ \ell_0=-c_{10}/h$.
Define
$$
 b(a)=H(a,t)+
 \begin{cases}
 \displaystyle\frac{H(0,\ell_0)-H(0,t)}{f(0)}\,f(a),&\ell_0\ne t,\\
 0,&\ell_0=t .
 \end{cases}
$$
A sufficient test for a solution is either a common real root of $af,b$
or
$$
                 \boxed{\quad\mathcal I\big(b/(af)\big)
                                     \ne 3-\operatorname{sgn}n.\quad}        \tag{1}
$$
The test requires only polynomials on the slice $\ell=t$ and one value
on the axis. No hypothesis of simple roots is made.

**Proof of the total degree.** For the order $(a,\ell)$, the sum of the
local Brouwer degrees of $(P,T)$ is the change from $-\infty$ to $+\infty$
of the section number
$$
             D(\ell)=-\tfrac12\mathcal I(P/T).
$$
Indeed T has constant nonzero leading coefficient in a.
On any compact $\ell$ interval its roots stay bounded.
A simple transverse crossing has jump
$\operatorname{sgn}(P_a T_\ell-P_\ell T_a)$ by following a root of T.
For arbitrary crossings, take a large rectangle with no zeros on its
boundary, and perturb by small regular values. Conservation of degree
on each boundary section gives the same formula. The length computation
ensures all common points are finite. This argument avoids any special
case for the leading coefficient of P.

At the two far sections one has
$$
 D(\ell)=\tfrac12\mathcal I(T/P)+\tfrac12\operatorname{sgn}(\ell+2t).
$$
In fact $\mathcal I(P/T)+\mathcal I(T/P)$ equals the one-variable
degree of the product PT, here $-\operatorname{sgn}(\ell+2t)$.
At the four outer ends the first term gives a total change of 2 by §1,
since $P_a$ has odd leading power and T even leading power in $\ell$.
At the pair on the $r\ell>0$ side its two summands cancel.
At the last branch $P_a\sim 8r\ell^8$ and $T\sim-32nh^2/(r\ell)$,
giving change $-\operatorname{sgn}n$. The second term adds one.
The resulting total degree is $3-\operatorname{sgn}n$.

**Proof of the subtracted degree.** If there is no solution, the real
common zeros of P and T are precisely those of $A,F$ and H is nonzero
there. The local degree is that of $(A,F)$ multiplied by
$\operatorname{sgn}H$, by the matrix of the two minors.
At the nonzero a roots on $\ell=t$ the sign multiplier for
$(A,F)$ relative to the local degree of f is $\operatorname{sgn}a$,
since $A=4a(t-\ell)$. At $a=0,\ \ell_0\ne t$ its degree is
$\operatorname{sgn}[-8h(t-\ell_0)]=\operatorname{sgn}f(0)$.
These are exactly the contributions in (1).
If $\ell_0=t$, solve $F=0$ as $\ell=\phi(a)$ near the origin of the
slice. Then $f(a)=(t-\phi(a))$ times a unit of sign
$\operatorname{sgn}F_\ell(0,t)$.
Eliminating F gives local degree $\deg_0(af)$ including the case of a
multiple zero. Thus (1) applies here too.
A common real root with b means $H=0$ at the corresponding point,
which gives a solution because at least one of B and C is nonzero.

## 3. Allowing transverse simultaneous zeros of the direction

For any row of the length table, suppose that at every simultaneous **real**
zero of $A,B,C$ the determinant
$$
  \chi=\det\big[\,X,\ V_a,\ V_\ell\,\big],\qquad
              X=(F,G,J)^t,\qquad V=(A,B,C)^t
$$
is nonzero. A solution exists if the number of these points has opposite
parity from the last column of the table.

To see this, under the no-solution assumption all other real points
have cancelling lengths as in the original argument.
Each simultaneous zero contributes exactly one extra unit of length.
For $F\ne0$, the Jacobian determinant of $(P,T)$ there is $F\chi$.
For $G\ne0$ use $GT-JP=FH$ and the determinant of $(P,H)$, which is
$G\chi$. Thus P and H form local coordinates and modulo P the equation
is $FH=0$. The F factor has intersection length equal to that of $(A,F)$
because G is a unit. The H factor adds one. The same reasoning for $J\ne0$
uses $(T,H)$, with determinant $J\chi$.
At least one of these alternatives holds. Nonreal points have paired lengths.
In particular one transverse simultaneous real zero suffices in the third row.

## 4. The previously excluded case $m=r=0$

In this section set
$$
 R=G-3(\ell^2+2a)F,\qquad
 W(\ell)=G(0,\ell)-3\ell^2F(0,\ell),\qquad
 Q(\ell)=J(0,\ell)+\ell(c_2-4\ell^2)F(0,\ell).
$$
Use the following reduced polynomials
$$
 P_0=\begin{cases}
       P/(4a),& t\ne0,\\
       P/(-4a\ell)=R,& t=0 ,
      \end{cases}
 \qquad
 T_0=\begin{cases}
       T,& (n,d)\ne(0,0),\\
       T/(4a),& n=d=0.
      \end{cases}
$$
Their finite complex lengths are

| Conditions | $n\ne0$ | $n=0,\ d\ne0$ | $n=d=0$ |
|---|---:|---:|---:|
| $t\ne0$ | 87 | 83 | 73 |
| $t=0$ | 79 | 75 | 66 |

Indeed $P_0$ has degree six in a with leading coefficient $56(\ell+2t)$
or $-56$. $T_0$ has degree eight or seven with constant leading coefficient.
The four nonzero angular directions persist.
On the other two branches put $\ell=\eta L^2,\ a=zL^{-5}$.
Before removing the factors, the limits are
$$
 \begin{aligned}
 P/L^3 &\longrightarrow -16z(21\eta z^2+h),\\
 T/L^{15}&\longrightarrow -32nz &&(n\ne0),\\
 T/L^{11}&\longrightarrow 8dz &&(n=0,\ d\ne0),\\
 T/L^5&\longrightarrow 8z(28z^2-\eta h) &&(n=d=0).
 \end{aligned}
$$
The two nonzero roots $z^2=-\eta h/21$ are simple and the relevant
T limits there are nonzero. At the positive end, the four outer powers
of $T_0$ sum to 64 or 56. The remaining two powers sum to 15, 11 or 10.
For $t\ne0$ add 8 or 7 from the leading coefficient of $P_0$.
This proves the lengths. The following are sufficient tests for a solution.

**Case $t=0,\ (n,d)\ne(0,0)$.** Require no common real root in either pair
$$
             (W(\ell), C(0,\ell)),\qquad (R(a,0), C(a,0)).
$$
The corresponding length is odd, so $P_0,T_0$ have a real common point.
Off $a\ell=0$ this gives a solution directly. On either axis the test gives
$C\ne0$, so $T=0$ forces $F=0$. Now R forces $G=0$ and s can be chosen
to remove J. This case permits simultaneous zeros of $A,B,C$ elsewhere.

**Case $t\ne0,\ (n,d)\ne(0,0)$.** Require $F(0,t)\ne0$ and no common
real zero of $(t-\ell)W(\ell)$ and $C(0,\ell)$.
Set $f(a)=F(a,t)$. If $f$ and $H(a,t)$ share a real root, use it directly.
Otherwise a sufficient test is
$$
      \mathcal I(H(a,t)/f(a))\ne
            \begin{cases}
                -4+\operatorname{sgn}n,&n\ne0,\\
                -4-\operatorname{sgn}d,&n=0.
            \end{cases}                                                 \tag{2}
$$
In fact the only extraneous intersections are now at $\ell=t$ and
$f=0$. On the axis $a=0$ the argument is the same as in the previous
case if $F=0$, while $F(0,t)\ne0$ excludes the corner.
At $\ell=t,\ a\ne0$ the matrix taking $(t-\ell,F)$ to $(P_0,T_0)$
has determinant $H=BJ-CG$. These local degrees sum to the left side of (2).
For the total degree, the two polynomial degrees in a are even, so
$-\mathcal I(P_0/T_0)=\mathcal I(T_0/P_0)$.
The four outer ends contribute $-4$ by §1.
At the inner pair $P_{0,a}\sim-168a\ell^9$.
For $n\ne0$ we have $T\sim-32na\ell^{10}$, and for $n=0$
we have $T\sim8da\ell^8$. Only one end has this pair real,
giving the remaining signed unit in (2).

**Case $t\ne0,\ n=d=0$.** Require no common real root of W and Q,
$F(0,t)\ne0$, and a nonzero Jacobian determinant of $(P_0,T_0)$ at $(0,t)$.
The length 73 is odd. The axis $a=0$ has just the one extraneous real
point $(0,t)$ of length one, because the two restricted polynomials are
$(t-\ell)W,(t-\ell)Q$. On $\ell=t$ the remaining extraneous points
come from f, of odd degree five. In the absence of a solution their local
lengths equal the multiplicities for f since the matrix determinant is
$H/(4a)$ there. This accounts for an even number modulo two, a contradiction.

**Case $t=n=d=0$.** Require no common real root of W and Q and let
$R(a,0)$ be squarefree and nonzero at $0,-c_2/14$.
Let I and O count the real roots of $R(a,0)$ strictly between
$0,-c_2/14$ and outside that interval, respectively.
A sufficient test is $I-O\ne2$.

Indeed $R_a(a,0)=-6F(a,0)$ by the vertical differential identity.
At $\ell=0$, $T_0=-a(7a+c_2/2)F(a,0)$.
Thus $\mathcal I(T_0/R)=O-I$ on this slice.
There is no common zero on the two axes under the hypotheses.
At the positive infinite end the same index is $-2$.
The four outer signs give $-2$ since division by $-4a\ell$ in the
first row and $4a$ in the second reverses the positive-end angular sum
from §1. At the inner pair the two contributions cancel.
The index must be constant if there is no real intersection between
the two slices, proving the test.

## 5. Exact examples

The base tuple $(c_2,\ldots,c_{13})$ in the [replay](audit-loss-seven32-replay.txt) is
$(3,-2,7,11,-5,2,13,2,-3,5,-7,17)$.
The first three numerical fields after each direction in rows 0–9 are the two norm
degrees and the number of distinct real roots of the quotient determinant
in $\ell$. That last number alone is not a count of real solutions.
The two slice pairs are twice the original signed sum and twice D at
$\ell=\pm2^{64}$. For $m=0,\ nr\ne0$ the script also checks the original
jumps at $\ell=t$ and $\ell=-2t$ using $\pm2^{-64}$ on either side.

* At $(m,n,r,d,t)=(0,-2,5,-7,0)$ the original end difference and L
  both vanish. The second index is 0 against a total degree of 4.
* At $(0,2,-12,-7,2)$ the original two numbers both equal $-2$.
  The second index is $-4$ against 2.
  Rows 7–9 repeat this direction with one change each.
  They respectively set $c_2=1232t^2$, force $F(1,t)=0$ by changing
  $c_{10}$, and set $c_{10}=-th$. These include a double reciprocal
  root, a turning point over $\ell=t$, and coincident axis marks.
* At $(0,2,-12,56,2)$ the only common real zero of $A,B,C$ is $(1,2)$
  with $\chi=-55279840$. Section 3 applies.
* The last six rows exercise all four cases of §4.

Run `python -B audit_loss_seven32.py`
with python-flint, SymPy, and the repository history used by
[audit_vertical32.py](audit_vertical32.py).
The calculations certify algebraic identities and examples.
The local degree and parity arguments are classical.
No full density claim is made.
