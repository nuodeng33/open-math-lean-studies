# A common real transition at degrees 32, 44 and 56

Use the original MF-25 model. A program begins with $1,X$. Linear
combinations over the reals are free. All equalities in this note are
identities of polynomials, including the rows above the required degree.
We write $r=12m-40$ for $m=6,7,8$.

**Theorem 1.** Fix every coefficient of a real degree-$r$ polynomial
except the coefficient of $X^3$. Both sufficiently large positive and
sufficiently large negative values of this coefficient are attainable
exactly with $m$ products. The programs can be chosen real analytic
on each tail. There are no genericity assumptions on the fixed coefficients.

**Theorem 2.** There are three square charts in dimensions $31,43,55$
for the centered monic targets at these budgets. They admit explicit
projections from eight to seven and from seven to six, each with
twelve free coordinates. The first retains the first six products
and the second retains the first five. For **each** choice of budget
as the starting one, the point $X^r+X^3$ has a lift to the three
linked charts at which **all three** coefficient differentials are
invertible. Thus on those local branches the induced maps of target
spaces are analytic submersions with local right inverses.

The other two outputs in Theorem 2 vary with the starting point.
They need not equal their own binomials. In particular this is a
local result on a selected branch. The theorems leave a bounded
middle range of the cubic coordinate to control on each fixed line.
They give neither global density nor a proof of either local convexity
inequality. At six, the individual cubic assertion is already in
[J15](../degree32/function-field-abc/J15/README.md), which treats
more directions. We use a fresh point in compatible coordinates.

## 1. The real programs

All the polynomials below are monic and centered when described by a
leading monomial and lower terms at least two degrees away. Put
$$
 S=X^2,\quad Q=X^4,\quad L=Q+z_0 S+z_1X,\qquad
 H=X^8+\sum_{i\in(6,5,4,3,2,1)} h_i X^i,\qquad T=HL.
$$
Use $z_2,\ldots,z_7$ for the six $h_i$ in the indicated order.
Four products suffice for $S,Q,H,T$. For $H$, multiply
$(Q+aS+bX)(Q+cS+dX)$, choosing $a+c=h_6$, $a-c=1$,
$b+d=h_5$ and $ad+bc=h_3$. Solve the last two equations linearly
and correct the remaining entries by $Q,S,X$. In particular the
notation $X^3$ in coefficient formulas is not a free input.

Use zero-based half-open slices, and write $[u]_W$ for a coefficient
list on an ordered basis. In formulas with a vector space in place of
a list, membership indicates arbitrary independent coordinates. Put
$$
 V=(H,Q,S,X),\qquad
 \mathcal U=(T,H,Q,S,X),\qquad \mathcal U_0=(\mathcal U,1).
$$
The next eleven parameters specify
$$
 M=T+[z_{8:12}]_V,\quad R=H+[z_{12:15}]_{(Q,S,X)},\quad
 N=[z_{15:19}]_V .
$$

**Six products.** To distinguish the two input choices write $M_6,N_6$
for $M,N$ in this chart. Use the C ending
$$
 Y_6=\big((M_6+N_6)(M_6-N_6)+u\big)(R+r_0)+w,                    \tag{1}
$$
where $r_0=z_{19}$, $u=[z_{20:25}]_{\mathcal U}$ and
$w=[z_{25:31}]_{\mathcal U_0}$. Its degree is 32.

**The common polar pair.** At seven or eight set
$K=[z_{19:23}]_V$, $\kappa=z_{23}>0$ and $t=\sqrt{\kappa}$.
Gates five and six are the products
$$
 P_\pm=(M+N\pm t(R+K))(M-N\pm t(R-K)).
$$
Their half sum and scaled difference are
$$
 A=(P_++P_-)/2=M^2-N^2+\kappa(R^2-K^2),\qquad
 B=(P_+-P_-)/(4t)=MR-NK .                                      \tag{2}
$$
They are monic of degrees 24 and 20 respectively, with zero next
coefficient. The equations hold identically, even away from the roots
used for certification. Both product directions have real linear factors
in the available space, with no test over the complex numbers needed.

**Seven products.** Write
$$
 F_0=A+bB+u,\quad G_0=B+v,\qquad
 Y_7=(F_0+f)(G_0+g)+w+w_0,                                     \tag{3}
$$
with $b=z_{24}$, $u,v,w$ in the span of $\mathcal U$, and $f,g,w_0$
scalars. The last 18 entries of $z$ are the three lists $(u,f),(v,g)$
and $(w,w_0)$ in $\mathcal U_0$ order. The degree is 44.

**Eight products.** Order $V_6^+=(X,S,Q,H,T,B,A)$.
Take $Z=F_0G_0$, where the entries of $z_{24:30}$ multiply the first
six vectors of $V_6^+$ in $F_0-A$ and $z_{30:35}$ multiply the first
five in $G_0-B$. Write
$$
 Y_8=(Z+P)(T+J)+D,\quad
 P=[z_{35:42}]_{V_6^+},\quad J=[z_{42:46}]_{(X,S,Q,H)},\quad
 D=[z_{46:55}]_{(V_6^+,Z,1)} .                                  \tag{4}
$$
The degree is 56. We use only this particular eight-product family.
These formulas give polynomial coefficient maps $\Phi_m$ on the
specified real parameter domains, with the leading and centered rows
fixed. All other coefficients are outputs.

## 2. The projections and their twelve free parameters

**Eight to seven.** Decompose $P=gA+(f+bg)B+p$ with
$p\in\langle\mathcal U\rangle$. Let $d$ be the coefficient of **the
basis vector** $T$ in $D$, in the order of (4). Set
$$
      w=p-fv-gu,\qquad w_0=d-fg .
$$
Then (3) gives exactly $Y_7=Z+P+d$, so that
$$
                 Y_8=Y_7(T+J)+D-d(T+J).                           \tag{5}
$$
The projection retains $b,u,v$ and all common data of (2). It is
triangular with polynomial inverse once $J$ and the eight entries
of $D-d(T+J)$ outside the $T$ position are supplied. Given (3), take
$d=w_0+fg$ and reconstruct $p,P,D$. The section with both extra lists
zero gives the target $T Y_7$. The product at gate seven can be changed
by a free readout of its two factors and a constant, since
$(F_0+f)(G_0+g)-Z=fG_0+gF_0+fg$. Thus the space through gate seven
is also the same.

**Seven to six.** In (1) use
$$
      M_6=M+tR,\quad N_6=N+tK,\quad
      r_0=f/\kappa^2,\quad u_6=u,\quad w_6=(w+w_0)/t^3.             \tag{6}
$$
Then its first new product is precisely $P_+$. The free variables are
$K$ (four), $\kappa$ (one positive), $b$ (one), $(v,g)$ (six).
The inverse follows by subtraction and multiplication in (6).
One section takes $\kappa=1$ and the other free entries zero.
Both projections are submersions of parameter spaces, with explicit
product decompositions. The powers in (6) ensure compatibility with
dilation. No division by an unknown polynomial is used.

**Regular transfers.** A seven-gate parameter with invertible
coefficient differential gives a local analytic inverse over its
target. Compose with (6) and the six-gate coefficient map. If that
map is regular at the projected parameter, the resulting map of
targets has rank 31. The same argument gives rank 43 for (5).
Where all three are regular, the two maps can be taken together,
and their composite has rank 31. The sections in product coordinates
through any such point give local analytic sections in the other
direction. This describes explicitly which maps are being inverted.

In particular the local Jacobian of an extension need not be inferred
from that of a shorter program. Section 4 checks all three differentials
at each of the three linked triples.

## 3. The cubic-line theorem and the remaining real question

Write a centered monic polynomial as
$$
 Y=X^r+\sum_{i=0}^{r-2} y_i X^i,\qquad
 I_r=\{3\}\cup\{5,\ldots,r-2\}.
$$
Coefficients outside $I_r$ below the leading one are free by
$1,X,S,Q$. Section 4 gives the following explicit **sufficient**
condition for exact representation:
$$
  y_3\ne0,\qquad
  |y_i|\le 2^{-31}|y_3|^{(r-i)/(r-3)}\quad (i\in I_r,\ i\ne3).
                                                                    \tag{7}
$$
Indeed choose the real $(r-3)$-rd root $s$ of $y_3$, allowed to be
negative. The polynomial $s^{-r}Y(sX)$, after discarding its four
free entries, differs from $X^r+X^3$ by at most $2^{-31}$ in
coefficient maximum norm. Use the regular inverse there. Restore
the free entries and undo the scalings. A fixed real analytic choice
on each tail follows by the contraction and local uniqueness on the
box. The smaller common radius $2^{-89}$ in place of $2^{-31}$
also allows the joint rank assertions of §2 before restoration of
arbitrary free entries. Here the center is varied in the full monic
centered slice, including the free entries if they are bounded after
normalization.

For a general degree-$r$ input divide by its leading coefficient
and translate to kill the next coefficient. The translation depends
only on those two coefficients. Varying the original cubic then
changes the centered cubic by an affine function with nonzero slope,
and only free lower entries also change. This proves Theorem 1.
In particular **every prescription of the other coefficients** is
attainable after leaving just the cubic free.

Here is an exact compact set on which the unanswered question can
be posed. Keep every entry
of the centered monic slice, to avoid assumptions on the availability
of free readouts for other histories. For $a=(y_i)_{0\le i\le r-2,i\ne3}$ put
$$
                  H(a)=\max_{i\ne3}|y_i|^{1/(r-i)} .
$$
When $H=0$ every nonzero cubic is covered by (7), and zero belongs
to the same-degree closure. Otherwise normalize $H=1$ by dilation.
Condition (7) covers both rays $|y_3|\ge 2^{31(r-3)/2}$ uniformly,
since the smallest index weight is two. Thus full same-degree
density is equivalent to containment of the compact set
$$
         H(a)=1,\qquad |y_3|\le 2^{31(r-3)/2}                      \tag{8}
$$
in the **joint** closed image of the corresponding budget. This is
a bound on targets only. It gives no bound on program coefficients.
For (8) one must take closure in the whole centered monic slice.
An individual unattained point or a failure on a line without
control of nearby lines is not an open hole. At six and seven
[SYNTHESIS](SYNTHESIS.md) reduces the density question to the three
histories and one history there. At eight all potentially dominant
histories must still be considered.

## 4. Integer and interval certificates

The forward scripts take the printed integer lists in units of
$10^{-17}$, rounded down to the $2^{-224}$ grid. They make three
Newton proposals and use [dyadic_chart.py](dyadic_chart.py) as in
[EIGHT-55](EIGHT-55.md). In the square verifier the fixed leading
unit is shifted back one array position **after** the missing centered
row has been checked. Neither the products nor any varying coefficient
are truncated.

| $m$ | Variables | Box radius | Inverse norm below | Squared spacing | Forward certificate |
| ---: | ---: | ---: | ---: | --- | --- |
| 6 | 31 | $2^{-23}$ | $2^7$ | — | [script](six_cubic.py) · [log](six-cubic-replay.txt) |
| 7 | 43 | $2^{-28}$ | $2^{10}$ | $>3$ | [script](seven_cubic.py) · [log](seven-cubic-replay.txt) |
| 8 | 55 | $2^{-32}$ | $2^9$ | $>1/8$ | [script](eight_cubic.py) · [log](eight-cubic-replay.txt) |

For the residual $D=\Phi_m-\operatorname{coeff}(X^r+X^3)$, the
checks use a fixed matrix $A_*$ and center $z_*$ and prove
$$
 \|A_*D(z_*)\|_\infty<2^{-150},\qquad
 \sup_{\rm box}\|I-A_* D'(z)\|_\infty<1/4 .
$$
If the radius is $2^{-a}$ and the inverse bound $2^b$, changing
the target by at most $2^{-a-b-1}$ leaves the fixed Newton map a
strict contraction into the box. Indeed its displacement at the
center is at most $2^{-150}+2^{-a-1}$ and its additional displacement
on the box is below $2^{-a-2}$. Invertibility follows from the
derivative test. This gives $2^{-31}$ at six.

At seven and eight an [independent verification](seven_cubic_reverse.py)
using python-flint at 256 bits computes the two actual products and
differentiates the polynomial output in reverse, including the square
root and division in (2). The check uses the original integer lists
without the initial grid rounding, four point proposals and the exact
center inverse enclosed in Arb balls. In a second norm
$\|z\|_w=\max_i|z_i|/w_i$ with positive upper bounds on the inverse
row sums as weights, it proves inverse norm at most one from the
ordinary target norm, derivative defect below $0.42$ and correction
below $2^{-150}$ on radius $2^{-30}$. This gives the common
$2^{-31}$ assertion since $2^{-150}+2^{-31}+0.42\cdot2^{-30}<2^{-30}$.
[Reverse replay](seven-cubic-reverse-replay.txt).

The [joint check](joint_cubic.py) uses the same refined integer
centers on smaller boxes of radius $2^{-78}$, checking the contraction
again with inverse bound $2^{10}$. It transports the entire boxes
by (5) and (6), with the indicated sections when moving upwards.
Square root bounds use integer square roots and all endpoints are
rounded outwards. At **each** of the three boxes all three square
differentials, evaluated on their respective transported boxes,
admit fixed left inverses to within row-sum defect $2^{-24}$.
This supplies the joint regularity at the true zeros and throughout
the claimed smaller target neighborhoods. It also checks
$N_8^2-\kappa K_8^2\ne0$ in the seven- and eight-gate data.
[Joint replay](joint-cubic-replay.txt).

Run each linked script with Python 3.10 or later and assertions
enabled, for example `python -B joint_cubic.py`. Only the
independent reverse check needs python-flint.

## 5. Local branches at infinity along an ordinary cubic line

There is an additional consequence at 7 and 8. Fix all the other
centered monic entries and let $y_3=\tau^{-(r-3)}$. On the certified
branch solve near $X^r+X^3$ for the coefficients
$\tau^{r-i}y_i$ with cubic fixed to one. This gives a convergent
analytic germ in $\tau$ at zero. Undo the dilation: a coefficient
at drop $j$ in a form of prescribed degree $d$ is multiplied by
$\tau^{-j}$. Assign $t$ weight four and $\kappa$ weight eight.
Thus $\kappa=\tau^{-8}(\kappa_*+O(\tau))$ with $\kappa_*>0$.
For real $\tau$ both signs give real programs. The order of
the cubic pole is $r-3$ and cannot be reduced by reparametrization
since $\gcd(8,r-3)=1$.

For completeness this yields a lower bound on the generic complex
degree of the indicated square charts. On a fixed complex branch of
$t$ there are four distinct transformations of $(N,K)$,
$$
       (N,K),\quad(-N,-K),\quad(tK,N/t),\quad(-tK,-N/t),
$$
leaving both $A,B$ unchanged. The checked guard separates them.
The $r-3$ choices of $\tau$ for the same large cubic separate
their groups by the leading term of $\kappa$. For a fixed large
finite cubic all these points are regular by the analytic inverse
and dilation. Thus a complex neighborhood has at least $4(r-3)$
inverse points, so the generic complex degrees are at least 164
and 212 respectively. This uses just local complexification of the
real points and generic finiteness of a dominant square polynomial
map. It does not assert that the remaining inverse points are real.
Joining the two real tails through the parameter value $\tau=0$
at infinity does not give a path of finite solutions across (8).

All arguments here are classical. The arithmetic replays are
certificates for the local differential claims, not Lean proofs.
