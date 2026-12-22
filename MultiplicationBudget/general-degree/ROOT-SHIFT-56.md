# Compensation along the entire fourth-root direction at 56

We use the common limiting spaces in [FREE-SEVEN-56](FREE-SEVEN-56.md).
The question here is how to treat its two possible exceptional
points. A fourth actual history, **47**, has the *same* first
derivative as 48. Its second derivative resolves a simultaneous
one-sided failure of three other local families over an open
set. The proof controls a full unbounded family of high blocks
and permits arbitrary low readouts. There is also an open set
where even these four local families miss together.

All closures are real and same-degree. Use the 49 coordinates
$z$ in FREE-SEVEN-56 (6), with $Z=Z(z)$ there. Define
$$
 \begin{aligned}
  R&=[Z^{1/4}]_+,\qquad h=(Z_6,\ldots,Z_{54}),\\
  Q&=X^4+tX^3,\qquad L=X^5+uX^3,\qquad H=X^7+aX^6+bX^3 .
 \end{aligned}
$$
The bracket is the monic Laurent polynomial part at infinity.
In particular $R$ is unchanged by every addition of degree
at most 41. The entries in $\Pi_2$ are always free. Consider
$$
            Z+\alpha Q+\beta L+sR+yX^3+\Pi_2 .                       \tag{1}
$$
For fixed $s$, the real coordinates $\alpha,\beta$ range over
the entire quartic and fifth readout plane at $y=0$. Varying
$y$ moves only the cubic. The addition $sR$ varies the high
block as well as the low coordinates.

**Theorem.** There is a nonempty ordinary open set of centers $z$
with nonsingular high map $z\mapsto h$ and **two distinct real
exceptions** in the first derivative test of FREE-SEVEN-56 (9)
on which the following statements hold.

1. For every real $s$ the entire plane at $y=0$ is in the
   interior of the joint real closure of the tilted histories.
   This holds locally at bounded $\alpha,\beta,s$ already with
   47, 48 and 49. At some points 47 repairs a simultaneous
   strict local miss of 48, 49 and 56.
2. More precisely, put $N=1+|\alpha|+|\beta|$, $D=1+|\beta|$.
   With constants $c>0,M>1$ that can be taken uniform in a
   smaller open neighborhood, (1) is covered whenever
   $$
             |y|< cN/D^2 .                                         \tag{2}
   $$
   For $|s|\ge MND^2$ it is also covered whenever
   $$
            |y|< c\min\{|s|/D^2,\sqrt{|s|}\}.                       \tag{3}
   $$
   These tests use only tilted histories. Off the central
   plane the constructed programs are exact. At $y=0$ we use
   closure. In particular one prescribed angular region of
   ordinary centers suffices along every translate, without
   a fresh high solve on each translated block.
3. In another nonempty open set of centers, also with two
   distinct real exceptions, at $s=0$ the four chosen local
   families miss the same side at both points. Hence no
   argument using just the four germs in this proof can give
   the unconditional interior assertion for all centers.

The negative conclusions concern local families, including
their local limits, **not** whole histories. Neither the
existence of a suitable center over every high block nor
the nonoverlap in [QUARTIC-COMPETITION](QUARTIC-COMPETITION.md)
has been proved. We use no regularity assumption on the rest
of the generating-line set.

## 1. A fourth passage, through a twelve in history 47

Keep the free fourteen $T$ and the coordinates $t,u,a,b$ of
FREE-SEVEN-56 (1), with $ta(2a-7t)\ne0$. We approach the
third and fourth spaces by an eight and a twelve. Put
$$
 C=X^8+2tX^7+mX^6+dL,\qquad
 P=[(T-\nu C)/(X^2-3tX+\ell)]_{>0}.
$$
Here $P_{12}=1,\ P_{11}=3t$ and $|\ell|$ will grow, with
both signs of $m$ allowed. The positive quotient leaves
remainder of degree at most two. Thus if $C$ and $P$ can be
made at products three and four then $T$ is available at
five. We may make $C$ by FREE-SEVEN-56 §3.

Set $i=P_{10}-m-2t^2,\ j=P_9-d-mt-2ti$ and $W=Q+iX^2+jX$.
Let $E=P-CW$. Its degree is at most eight. The condition at
row seven is $F=E_7-2t E_8=0$. To obtain $P$ using one
multiplication, add to $CW$ a combination of
$$
                    QW-C,\quad X^2W,\quad XW
$$
and old readouts. These three changes can be made simultaneously
in the first operand and by an old correction. They have no
effect on rows seven and above. Use them to match rows
$6,5,3-t\cdot4$ after subtracting $E_8C$, where the last
notation means the cubic entry minus $t$ times the quartic.
Their three-by-three determinant is nonzero on the passage
below.

For $p=P_7-2tP_5/d$, set
$$
 \begin{aligned}
 G&=dP_6-m P_5-adp,\\
 J&=d(P_3-tP_4-uP_5)-bdp .
 \end{aligned}
$$
We impose $F=G=J=0$. Subtract $(P_5/d)C$, eliminate the
quartic and $\Pi_2$ and divide by $p$. The new fourth element
is then $H$ plus terms in degrees 8 through 12.

Use the substitution
$$
 \ell=\xi m^2,\qquad d=-7t\ell+12tm+d_0,\qquad
 \nu=-\ell^3+(-m+n_2)\ell^2 .
$$
At $1/m=0$ the three equations, divided respectively by
$\xi m^2,-7t\xi^3m^6,7t\xi^4m^8$, become
$$
 \begin{aligned}
  0&=d_0+3ft-g-7t^3+7tu+21t/\xi ,\\
  0&=f-7at-n_2+54t^2-1/\xi ,\\
  0&=-d_0+11ft+g-14n_2t+420t^3-7tu-14t/\xi .
 \end{aligned}                                                       \tag{4}
$$
Here $f=T_{12},g=T_{11}$. The first equation minus $14t$
times the second plus the third has right side
$49t^2(2a-7t)+21t/\xi$. Thus
$\xi_*=3/[7t(7t-2a)]$ gives a simple solve for the three
variables. The analytic implicit function theorem applies
on both sides of zero, with all center coordinates allowed
to move. Direct division gives the following leading terms.
$$
 \begin{array}{c|ccccc}
    &\det &dp &dP_8-P_5 &P_{10}&P_9\\\hline
 \text{leading term}
   &14\xi^2tm^4 &-49\xi^3t^2m^6 &7\xi^2tm^5 &-\xi m^2&-6\xi tm^2
 \end{array}
$$
Here the determinant is in the stated row and column order.
The computations of (4) and the table are checked by
[root_shift_56.py](root_shift_56.py) using ordinary monic
division. In particular $dp$ and the determinant are nonzero.

Use the new local parameter $e=m/d$, with nonzero derivative
in $1/m$. Take $L_e=C/d$ and $H_e$ the reduced fourth element
above. Write $k_{47}=3/(2a-7t)$. We have
$$
 \begin{aligned}
 L_e&=L+eX^6+e^2 k_{47}(X^8+2tX^7)+O(e^3),\\
 H_e&=H+eX^8+e^2\{k_{47}(X^{10}+6tX^9)+b_*X^8\}+O(e^3).
 \end{aligned}                                                       \tag{5}
$$
The terms at 11 and 12 start at order four. The undetermined
analytic coefficient $b_*$ will drop out. As in FREE-SEVEN-56
we use the same two subsequent products of monic fourteens and
last product on this moving basis. This also shows, by closedness
and varying the data, that **every** first-five flag of that
note is approached by 47, even on the excluded parameter loci.

## 2. Why a shift by the fourth root changes the second order

For 49 use $e=1/s_{\rm old}$ from FREE-SEVEN-56 §1, for 48
take $e=m/d$ there, and for 56 take $e=V/p$ from its §2.
They are local parameters at the indicated ends, and the one
in 56 is restricted to $ae>0$. The reduced effective elements
have the following expansions in coefficient norm. The column
at order two of $H_e$ omits a possible multiple of $X^8$.
There are no changes below the displayed rows.
$$
\begin{array}{c|cc|cc}
 & [e]L_e &[e]H_e &[e^2] L_e &[e^2] H_e\bmod\langle X^8\rangle\\\hline
47&X^6& X^8&k_{47}(X^8+2tX^7)&k_{47}(X^{10}+6tX^9)\\
48&X^6& X^8&k_{48}(X^8+2tX^7)&k_{48}(X^{10}-tX^9)\\
49&X^6&-X^8&0&0\\
56&0  & X^8&0&k_{56}(X^{10}-tX^9)
\end{array}
\qquad
   k_{48}=\frac{3}{2a},\quad k_{49}=0,\quad k_{56}=-\frac1{2a}.
                                                                    \tag{6}
$$
Indeed in 48 one has $d/m^2\to 3/(2a)$ and $p\sim d$, and
in 56 one has $V\sim-r$, $p\sim-r^2/(2a)$. In 49 the exact
effective basis is linear in $e$. In all cases these formulas
hold also for moving center controls, with analytic remainders.

Write $Z(z,e)$ for (6) of FREE-SEVEN-56 in those moving bases.
In particular $Z(z,0)=Z(z)$ on all four passages. Write
its two monic final factors as
$$
             F_i=T^2+T s_i+w_i,\qquad i=1,2,
$$
where $s_i$ lies in the previous space through $H_e$, and $w_i$
is a linear combination of products of at most two members
there. The coefficient of $T$ in a final shift is included as
a constant in $s_i$. Let $p_i$ be the formal coefficient on
$H_e$ in $s_i$, and $q_i$ that on $H_e^2$ in $w_i$, as given
by the indicated product expansion. Put
$$
 \Delta=\frac{q_1+q_2}4-\frac3{32}(p_1^2+p_2^2)+\frac{p_1p_2}{16},
 \qquad
 V=[Z(z,e)^{1/4}]_+-T-\tfrac14(s_1+s_2)\pmod{\Pi_2}.
$$
Here $\Delta$ is a scalar of the program. Take $V$ with low
three coefficients zero. Then
$$
 \begin{aligned}
 V_3&=2\Delta k_j e^2+O(e^3),\qquad V_4=O(e^3),\\
 V_5&=O(e^4),\qquad V_{\ge6}=O(e^4).
 \end{aligned}                                                       \tag{7}
$$
In 49, $V$ vanishes identically.

To verify (7), the term quadratic in the lower factors of
the fourth-root expansion is the polynomial part of
$$
     \frac{(w_1+w_2)/4-3(s_1^2+s_2^2)/32+s_1s_2/16}{T}.
$$
At order zero and one the numerator has degree at most 15.
At order two its only possible contribution above degree 16
is $2\Delta k_j X^{17}$. At order three its degree is at most
18. For the latter bound the fourth element has degree at
most 10 through order three, and at most 8 through order one.
The varying third element has degree at most eight throughout.
A term with $r\ge3$ lower factors has denominator $T^{r-1}$
and numerator degree at most $7r+4$ through order three,
since at most three orders can be distributed among the factors.
This contributes nothing above two. Old readouts below the
last product have no effect on the fourth root since their
degree is at most 28. For 49 even the unrestricted lower
factor degree of eight gives $16-14=2$ at quadratic order
and less at higher orders.

Consider the equation for (1) with $s$ fixed. The available
readout $T+(s_1+s_2)/4$ need not equal the desired $R$.
After subtracting $sR$ from both sides the map to be used is
exactly
$$
                  Z(z',e)+\alpha' Q+\beta' L_e-s V(z',e)
                       \pmod{\Pi_2}.                                \tag{8}
$$
Indeed matching rows 42 through 54 makes the fourth root at
the moving output identical to $R$. All the shifts in (8)
are below these rows, and the inverse high equations include
those matches. Thus (8) is a way of solving the actual shifted
problem without introducing an unavailable readout.

Hold all rows at degrees six through 54 and rows four and five
fixed in (8) at the unshifted target. At $e=0$ the derivative
in $z',\alpha',\beta'$ is invertible by the high determinant
and the two unit low readouts. It remains so at **every fixed
real** $s$, since $V(\cdot,0)=0$. Denote by $g_j(e,s)$ the
resulting cubic displacement from the center at $\alpha,\beta$.
The original first-order velocities from FREE-SEVEN-56 (8)
are unchanged. In order $47,48,49,56$ they are
$$
             X_*+Y_*,\quad X_*+Y_*,\quad X_*-Y_*,\quad Y_* .
$$
If $X_*=Y_*=0$ we have, with real $c_j$,
$$
             g_j(e,s)=(c_j-2\Delta k_j s)e^2+O_s(e^3).               \tag{9}
$$
In fact (7) shows that the changed controls in the implicit
solve do not depend on $s$ to second order. The omitted
second-order terms on $X^8$ in (6) multiply $Y_*$ after
the solve, hence do not affect (9).

## 3. An interval obstruction on an entire line of high blocks

At any simultaneous zero, two strict opposite signs in (9)
give interior at the center by continuity, even if one of
them comes from the one-sided path. Indeed choose a small
nonzero parameter on each passage giving the two signs.
The same strict tests persist on nearby high data and nearby
$\alpha,\beta,s$. Continuity from $e=0$ on each passage
covers the intervening cubic interval, using genuine programs
at nonzero displacement. At zero displacement take closure.
When $X_*,Y_*$ are not both zero a two-sided passage already
suffices by its first derivative.

Assume $\Delta c_{49}\ne0$. Failure of this interior argument
at a simultaneous zero is confined to the intersection of
three closed half-lines, indexed by $j=47,48,56$.
$$
                   c_{49}(c_j-2\Delta k_j s)\ge0.                   \tag{10}
$$
It is a bounded closed interval or empty, since $k_{48}$ and
$k_{56}$ have opposite signs. At strict inequalities the four
small germs themselves miss the same side. This last assertion
is about a sufficiently small parameter neighborhood of each
chosen lift. At the specified high and low rows, the implicit
solves there are unique. Even if the target is allowed to move
before taking closure, further shrinking the neighborhoods to
compact subsets of the solves makes their effective images
closed. Their one-sided restrictions on this slice persist.
A sign equality alone leaves open higher-order tests.

For the two exact center choices use the integer convention
of FREE-SEVEN-56 with seeds 0 and 9. Here $t=a=1$,
$k_{47}=-3/5,\ k_{48}=3/2,\ k_{56}=-1/2$. In both examples
the quadratic (9) **of that note** has two different real
roots. Use $s_j=c_j/(2\Delta k_j)$, $j=47,48,56$.
The following intervals come from rational arithmetic.
In every row $c_{49}>0$ and $\Delta<0$.

| Seed | Root $\beta$ | $s_{47}$ | $s_{48}$ | $s_{56}$ |
|---:|---:|---:|---:|---:|
|0|$(-528,-527)$|$(148461,148475)$|$(-59667,-59661)$|$(78142,78297)$|
|0|$(430,431)$|$(161358,161372)$|$(-64300,-64294)$|$(226069,226225)$|
|9|$(-819,-818)$|$(-548848,-548175)$|$(191314,191543)$|$(395682,396149)$|
|9|$(-124,-123)$|$(-81968,-81295)$|$(32432,32661)$|$(71824,72291)$|

In these coordinates (10) requires
$s_{48}\le s\le\min(s_{47},s_{56})$. For seed 9,
$s_{47}<s_{48}<s_{56}$ at both exceptions. Take any
$s_{48}<s<s_{56}$. The three paths before adding 47
all have strictly positive second coefficients and 47 has
a strictly negative one. In fact (10) is impossible for
**any** $s$ at either exception. For seed 0 all four
coefficients are positive at $s=0$ at both exceptions.
All comparisons persist in open sets of the 49 parameters
by simplicity and continuity, hence over open sets of
unshifted high blocks by the inverse function theorem.
This proves parts 1 and 3 of the theorem. The assertion at
seed 9 for all $s$ used only 47, 48 and 49.

## 4. Uniformity over unbounded low data and shifts

Work on a small closed neighborhood of seed 9 throughout
the estimates. We may suppose $N\le C D^{52/51}$.
Otherwise **all** $y$ work with history 55 alone.
Indeed remove the shift $sR$ for the moment. The high
entries above degree five are bounded, and row five
is $O(D)$. For $N>C D^{52/51}$ the quartic entry alone
satisfies the exterior inequality of [QUARTIC-56](QUARTIC-56.md)
for sufficiently large $C$. On that genuine program
$R$ belongs to the fifth space by
[SCALAR-55 §1](SCALAR-55.md). Add $sR$ by readout.
The fourth root is independent of $y,\alpha,\beta$.
This step costs no change of polynomial degree.

In particular $N\le C' D^2$ in the remaining range.
The fixed high solve in (8) has a uniform analytic description
for
$$
                   |e|D\le c_0,\qquad |s|\,|e|^4\le c_0.            \tag{11}
$$
To see this set $h^0=\pi Z(z)$ where $\pi$ retains degrees
6 through 54, and write $Z'=Z(z',e)$. The free readouts
are uniquely
$$
 \alpha'=Z_4+\alpha-Z'_4+s V_4,\qquad
 \beta'=Z_5+\beta-Z'_5+s V_5.
$$
The high equation is
$$
         \pi Z'+(Z_5+\beta-Z'_5+s V_5)\pi L_e-s\pi V=h^0.
$$
It is analytic in $z'$ and the three **independent**
small variables $e,\beta e,se^4$ because $\pi L_e=O(e)$
and (7) holds analytically in all center data. The high
matrix is invertible at zero. This proves (11), without
bounding the two free readouts.

Write $v_j$ for the appropriate first derivative in §2.
With a uniform implied constant one obtains
$$
 g_j(e,s)=v_je-2s\Delta k_j e^2+
 O\!\left(ND^2e^2+N|s|e^4+
              |s|e^2(D|e|+|s|e^4)\right).                         \tag{12}
$$
Indeed the part from $Z',Q,L_e$ after restoring the two free
readouts is analytic in the three variables with coefficients
affine in $\alpha,\beta$. Keep the linear terms in the first
two variables and bound the third-variable change directly.
The remaining explicit shift is
$-s(V_3-t'V_4-u'V_5)$, with $t',u'$ at the solved controls.
Divide the parenthesis by $e^2$ and use (7) and the Lipschitz
bound from the implicit solve. This gives (12).

For $|s|\ge MND^2$, take in **both** 47 and 48
$$
              |e|=\delta\min\{1/D, |s|^{-1/4}\}.
$$
Here $\delta$ is a fixed sufficiently small constant.
The two $k_j$ have opposite signs throughout the chosen
neighborhood. On each of the two-sided passages choose the
sign of $e$ so that $v_je$ reinforces the quadratic shift
or is zero. The error divided by $|s|e^2$ is bounded by a
constant times
$$
          1/M+N e^2+D|e|+|s|e^4
                        \ \le\ 1/M+C'\delta^2+\delta+\delta^4 .
$$
Since $|\Delta k_j|$ is bounded away from zero, choose
$\delta$ small and $M$ large. This proves (3) by opposite
signs and continuity back to zero. In this range both
$|s|/D^2$ and $\sqrt{|s|}$ dominate $N/D^2$ up to constants,
so it also proves (2).

It remains to take $|s|\le MND^2$. For all sufficiently large
$N$ we have
$$
               \max(|X_*|,|Y_*|)\ \ge\ c_1 N.                      \tag{13}
$$
Indeed otherwise pass to limits of
$(\alpha/N,\beta/N)=(A',B')$ and of the center controls.
With the notation $(p,q,r)$ of FREE-SEVEN-56 (8),
$Y_*/N\to0$ requires $q A'+r B'=0$ and $B'\ne0$ since
$q\ne0$. But the limit of $X_*/N^2$ would then be
$(qw_0-r y_0)(B')^2/q\ne0$ by (9) of that note.
One of 48 and 49 therefore has $|v_j|\ge c_1 N$.
Use both signs of $e$ with $|e|=\epsilon/D^2$ there.
Equations (11) hold uniformly for sufficiently small
$\epsilon$ because $N\le C'D^2$. The quadratic shift and
error in (12) are together $O_M(\epsilon^2 N/D^2)$,
whereas the linear term has magnitude at least
$c_1\epsilon N/D^2$. This proves (2) for large $N$.

For bounded $N$ in this last range, $s$ is bounded as well.
The open crossing argument in §3 supplies the uniform
positive width on this compact set by a finite subcover.
For each nonzero displacement one only uses nonzero $e$ at
the final crossing. Nothing asserts uniform bounds on the
individual multipliers. This completes the proof.

## 5. Exact check of the quadratic coefficients

Use [root_shift_56.py](root_shift_56.py) with SymPy and
python-flint. See [the replay](root-shift-56-replay.txt).
At each of the two integer centers, eliminate $\alpha$ by
$Y_*=0$ and keep $\beta$ as indeterminate. In the notation
of FREE-SEVEN-56 let $M_0$ denote the high derivative matrix,
one row per input, and $S_0$ the three further columns. For
each path insert (6) to order two, setting its omitted multiple
of $X^8$ to zero. The resulting second coefficient at a root
is unaffected by this choice. At first hold the controls
constant. With row vector $u_1$ of high first derivatives,
the required first control changes are $-u_1 M_0^{-1}$.
Correct also both low readouts to first order. On the
resulting straight control motion let $P$ be the output
coefficient of $e^2$ and $u_2=\pi P$. The second cubic
coefficient after solving is
$$
          P_3-tP_4-uP_5-u_2 M_0^{-1} S_0(1,\alpha,\beta)^\top .
$$
The first control changes are affine in $\beta$. At order
two the moving output is at most quadratic in $\beta$,
since the original map before correcting low readouts is
affine in those readouts, with $Q$ and $L$ affine at
$e=0$. Equivalently, the high output at zero is independent
of both readouts and the term linear in $e$ has high
readout correction just $\beta [e]L_e$. The displayed result
has degree at most three. Interpolate at $0,1,2,3$, check
at 4 and reduce modulo the exact quadratic in $\beta$.
The resulting linear polynomial takes values between
its values at the endpoints of each rational bracket.
The check also verifies the two strict quadratic sign
changes, all required denominators and the signs in §3.
Substitution of $X^{64}$ for $e$ separates its coefficients
because all output degrees are at most 56.

This calculation checks the specified effective motions
and their regular high solves. Its role is to verify strict
open inequalities. It supplies no count of the other inverse
branches of any of the histories.
