# O8 — gate decreases in a cone after a large reversal

Use the single surviving training row of
[the record estimate](ONE-ROW-RECORDS.md), $L\ge4$ and
$0<\varepsilon\le1$. The points are $x=(1,p,c)$ with
$0\le p\le L$, $1\le c\le L$ and $p\ne c$, of label
$y=\operatorname{sgn}(c-p)$. The weights are
$w=\varepsilon/L^2$ below $c=L$, and
$w+(1-\varepsilon)/L$ on $c=L$. Write
\[
\begin{gathered}
 u=(b,r,v),\quad U_i=u\cdot x_i,\quad z_i=[U_i]_+,\qquad
 A=|a|,\quad s=\operatorname{sgn}a,\quad S=v-r,\\
 \beta_i=\omega_i/(1+\exp(y_i a z_i)),\quad
 h=\sum_{z_i>0}y_i\beta_i x_i,\quad g=u\cdot h,\qquad
 u'=u+\eta a h,\quad a'=a+\eta g,\\
 B=2L+1,\qquad \rho=w/2,\qquad
                    M=\log(64 B^2/w),\qquad K=4M/\rho .
\end{gathered}
\]
A state is live if some training height is positive.
On a nonzero readout call an active input correct if
$y_i=s$, wrong otherwise. A contact is correct and
$0<A z_i\le M$. Set $Z=\max_i z_i$ and
$W=\max_{y_i=-s}z_i$. An adverse step has $W>0$.

## 1. A test at a single state

**Theorem.** Suppose the state is live with $A>0$ and
\[
                     D=-s S>0,\qquad A D\ge K .
\]
The following are sufficient conditions for
\[
          U_i'-U_i\le-\eta A w/4
                               \qquad\text{for every input }i. \tag{1}
\]

* If $s=-1$, no further condition is needed.
* If $s=+1$, require
  \[
                      -1-\rho\le b/D\le1-\rho .                \tag{2}
  \]
  Require also that there is no contact on $c=L$, or
  that $\varepsilon=1$.

In both cases there is an active wrong input. In particular
if $Z\le\eta A w/4$ the step kills the row. All step sizes
are allowed in the test. It is applied below at the state
just reached by a reversal.

For the proof group points by $t=p+c$. Evaluations on
each such line are spaced by $D$ per unit of $p$ and
increase towards the wrong label. At most one correct
point per line is a contact. If there is one, all
wrong points on that line are active at height at least
$D$. Say a wrong point is high if $A z_i\ge M$.
We will assign a set $\mathcal H$ of high wrong points.
With $\mathcal C$ the contact set, it suffices for
\[
             P=\sum_{i\in\mathcal H}x_i-
                              \tfrac12\sum_{i\in\mathcal C}x_i
                                                                  \tag{3}
\]
to have first coordinate at least $1/2$ and both other
coordinates nonnegative. Indeed every contact here has
weight $w$ and residual at most $w/2$. The assigned
points have residual at least $w-\omega_i e^{-M}$.
The other active correct inputs cost at most
$\omega_i e^{-M}$ each. On testing $-s h$ against any
training input the total error is at most $B^2 e^{-M}$,
since the weights sum to one. Hence (1) follows. With
no contacts it suffices to find one active wrong input,
as its residual is at least $w/2$ even at a small gate.

### Negative readout

Here a correct point $(p,c)$ has $p>c$. Its reflection
$(c,p)$ is a wrong point of larger evaluation, so a live
row necessarily has a wrong input. For each occupied
correct side of a line take all its wrong points. Their
positions $q$ run from $\max(0,t-L)$ to
$m=\lfloor(t-1)/2\rfloor$. Their $c$-coordinates
individually exceed that of any correct point on the
line. The only possible deficit is in the position sum.
For $t\le L+1$ we have $2\sum q=m(m+1)\ge t-1$
except at $t=4$, since $t\ge3$. For $t\ge L+2$,
$2m\ge L$. Thus $2\sum q\ge p$ except possibly at
the contact $(3,1)$, with a deficit of one in the
doubled sum.

In this exception $v-r=D$. If $r\le-D/2$, the correct
point $(2,1)$ has height above $D/2$, so is not a
contact. The line $t=3$ supplies position one with
no subtraction. Otherwise $v>D/2$ and $(3,2)$ is
active. On $t=5$ the wrong positions include $1,2$,
while the contact position is at most four, giving at
least one spare unit in (3). This proves all three
coordinate bounds.

### Positive readout

Now $r-v=D$. Put $\lambda=b/D$ and $\alpha=r/D$, so
\[
                    U(p,c)/D=\lambda+(p+c)\alpha-c .
\]
For any active correct point, $\alpha>(c-\lambda)/(p+c)>0$.
When $p\ge1$ its reflection is wrong and active.
Activity at $(0,1)$ gives $\alpha>\rho$, so all
wrong points $(q,1)$ are high. For activity at
$(0,c)$ with $c\ge2$, or at $(1,3)$, **all** wrong
points are high. Indeed for $1\le k<L$,
\[
 (p+c)\,U(k+1,k)/D>
        c+k(c-p)+\lambda(p+c-2k-1).
\]
At $|\lambda|\le1$ the right side is at least three
in these cases. For $p=0$ use
$c+kc-|c-2k-1|\ge3$, and for $(1,3)$ use
$3+2k-|3-2k|\ge4$. Allowing $\lambda$ down to
$-1-\rho$ loses at most $2L\rho\le 1/L$. This proves
the claim by $p+c\le2L$ and $AD\ge K$. Increasing
the position only helps. In particular a live state
always has an active wrong point.

If one of these all-high cases occurs, assign every
wrong point. The sum of their vectors exceeds half
the sum of **all** correct vectors off the top in
each coordinate. For the last coordinate the surplus
is
\[
    \frac{L(L-1)(L+1)}6-\frac{L(L-1)(2L-1)}{12}
                          =\frac{L(L-1)}4 .
\]
The first-coordinate surplus is also $L(L-1)/4$.
For the position coordinate the surplus is
$L(L-1)(L+1)/3-L(L-1)(L-2)/12$.
These surpluses allow one additional top contact,
whose vector is subtracted with coefficient $1/2$.
There cannot be two top contacts, since any one
implies $\alpha>(L-1)/(2L-1)>1/3$ and the spacing
on the top row is $\alpha D$.

In the other cases the only possible contact with
$p=0$ is $(0,1)$, and none occurs at $t=2,4$.
For a contact with $p\ge1$ take all wrong points of
its line. Their $c$-coordinates run from
$\max(1,t-L)$ to $m=\lfloor(t-1)/2\rfloor$.
The preceding integer sum bound gives $2\sum c'\ge c$
for these coordinates since $t\ne4$. All their
positions exceed the contact position.
If $(0,1)$ is a contact, instead treat lines
$1$ through $4$ together. Take the high wrong
points $(2,1),(3,1)$ just once. They cover half
of $(0,1)$ and the only other possible contact on
those lines, $(1,2)$, coordinatewise with the
required first-coordinate slack. Points assigned
to lines $t\ge5$ are disjoint from this pair.
This finishes the proof of (1).

## 2. A height bound at a large adverse reversal

At the original step suppose $A>0$, $W>0$ and
\[
                    \|u\|\le\eta A w^2/64 .                  \tag{4}
\]
If the readout reverses with $A'>0$, put $D=s S'$,
using the old sign $s$. Then
\[
      D\ge\eta A w/4,\qquad -1-\rho\le b'/D\le1-\rho,
                  \qquad Z'\le 2B^2\eta A .                 \tag{5}
\]
Indeed write $R$ for total active residual mass,
$R_-$ for the mass of wrong inputs in the old
orientation, and $d=\sum_{z_i>0}|c_i-p_i|\beta_i$.
Then $d\ge R\ge R_-\ge w/2$, and
\[
          D=s S+\eta A d,\qquad
                  b'=b+\eta A(R-2R_-).
\]
For the upper ratio use $(1-\rho)d-R+2R_-\ge w-\rho$.
For the lower ratio use $(1+\rho)d+R-2R_-\ge\rho R$.
The old-coordinate errors in these comparisons are
at most $4\|u\|$, smaller than either allowance.
The upper height bound follows from the update.
In particular the lower intercept estimate need not
have a strict gap above $-1$.

**Consequence.** If the row is still live two updates
later, then at a step satisfying (4) with $W>0$,
\[
 W\le \frac{2}{w}
 \left(\frac{(1+8B^2/w)A}{\eta}+
                 \frac{1+4K/(\eta^2 w)}{A}\right),            \tag{6}
\]
unless the step reverses from negative to positive and
there is a top contact just after it with
$\varepsilon<1$.

In fact $s g\le 1/A-w W/2$, by the scalar bound
$x/(1+\exp x)\le1$ on the correct contributions.
Violation of (6) forces a reversal with
$A'>8B^2 A/w+4K/(\eta w A)$. If the next state is
live, (5) gives $A'D>K$ and $Z'<\eta A' w/4$.
Apply (1) to kill the row in that update.
Thus even a contact on the original step cannot
prevent this test. At fixed data and $\eta\ge1$ the
bound is $O(A/\eta+1/A)$.

## 3. A contact with the separator in the positive readout direction

There is a complementary restriction on an adverse step
with $a>0$ and $D=S>0$. Suppose
\[
    -1-\rho\le b/D\le1-\rho,\qquad
         0<W\le\epsilon_0 D,\qquad AD\ge1/\epsilon_0 ,        \tag{7}
\]
where $\epsilon_0>0$ is a sufficiently small data constant.
If (1) fails, the step has all three properties below.

* The only active wrong input is $(2,1)$.
* There is a contact and every contact has $c\ge6$.
* $v-b<0$, and
  \[
              (v'-b')-(v-b)\ge
                     \frac{5w}{1+\exp M}\,\eta A .           \tag{8}
  \]

In particular the second alternative is impossible
for $L=4,5$. More generally, consider a stretch with
positive pre-step readouts on which each adverse step
satisfies (7) and $Z\le\eta A w/4$, and where every
step ends live. On such a stretch $v-b$ is nondecreasing.
Once it becomes nonnegative there can be no more adverse
steps in the stretch. If at an adverse step
$5w\eta A/(1+\exp M)\ge B_0 D$, where $B_0$ is a
sufficiently large data constant, then (8) makes it
nonnegative immediately. These statements use only
the hypotheses at adverse steps. Correct-only increments
of $v-b$ are nonnegative by $c_i\ge1$.

Here is a proof of the uniform classification. With
no contact, a wrong input contributes at least $w/2$
against every test vector and all correct contributions
cost at most $B^2 e^{-M}$, proving (1). Otherwise set
$\theta=b/D$, $\lambda=-r/D$. We have
$U(p,c)/D=\theta+c-(p+c)\lambda$.
On any sequence with $\epsilon_0\downarrow0$ pass
to a subsequence fixing the nonempty contact set and
active wrong set. The contact equations and the
intercept bounds make $\lambda$ bounded. At a limit
of $\lambda,\theta$, the maximal normalized signed
evaluation on the wrong class is zero. Thus
\[
 \lambda=\max_{p>c}\frac{\theta+c}{p+c}
         =\max_{1\le c<L}\frac{\theta+c}{2c+1}>0 .
\]
The final positivity follows by taking $c=L-1$.
Every active wrong point in the sequence must be a
maximizer, and every contact obeys
\[
      \theta+(c-p)/2=(\lambda-1/2)(p+c).                    \tag{9}
\]
The maximum is at $c=L-1$ if $\theta<1/2$, and at
$c=1$ if $\theta>1/2$, unique in each case. At
$\theta=1/2$ one has $\lambda=1/2$, contradicting (9).

If $\theta<1/2$, the only possible active wrong
point is $(L,L-1)$, and
$1/2-\lambda=(1/2-\theta)/(2L-1)>0$.
In particular $\theta<-1/2$.
No contact can have $c-p\ge2$. Otherwise the negative
of the left side of (9) is at most $\rho$, while the
negative of the right side is larger than
$1/(2L-1)>\rho$. With $c-p=1$ equation (9) fixes
$p+c$, so there is only one contact. It cannot be
$(L-1,L)$, which would have strictly positive normalized
height by comparison with $(L,L-1)$. Hence this contact
has $p\le L-2$, $c\le L-1$, and weight $w$. The wrong
point contributes at least $w/2$ times its input vector
and the contact at most $w/2$ times its vector. The
position difference yields a strict decrease against
test inputs with positive position. To also cover test
inputs with position zero, exclude $c=L-1$ using (9).
That case would give
$-\theta-1/2=(1/2-\theta)(2L-3)/(2L-1)$, or
$\theta=1-L$, outside the allowed range. Thus the
coin-coordinate difference is at least one. As
$c_i\ge1$ on every test input, allowing the other
correct terms of total cost $B^2 e^{-M}$ gives (1).

If $\theta>1/2$, the wrong point is $(2,1)$ and
$\lambda=(1+\theta)/3$. For $d=c-p\ge1$ equation
(9) gives
\[
        p+c=3+\frac{3(d+1)}{2(\theta-1/2)}>3d+6
\]
since $\theta\le1-\rho$. This implies $c\ge6$.
Also $(v-b)/D=1-\lambda-\theta=(2-4\theta)/3<0$
at the limit. The correct contacts therefore have the
claimed coin coordinates on the sequence and $v-b$
is strictly negative there eventually. Every correct
increment in $v-b$ is nonnegative. The only active
wrong point has $c=1$ and contributes zero. One
contact suffices for (8). Boundedness of $\theta$
and the contact equations bound $|v-b|/D$ by a data
constant. This proves the classification by contradiction
and the stated assertion for $B_0$.

These are local necessary conditions for survival.
They do not exclude all macroscopic contacts. For
example a large readout can meet a correct-only mask,
or fail (4) at the next adverse step. The estimates
do not prove an almost-sure verdict at all large steps.

## 4. Verification

Run `python -B verify_o8_reversal_cone.py`.
For $4\le L\le36$ the exact replay checked 15,466
ordinary line comparisons, 132 grouped comparisons for
the negative readout, 66 bottom pairs, 660 assignments
covering all off-top contacts and a top contact, and
31,064 tests for all wrong points to be high. It also
checked the two limiting tie cases in §3, separating
the excluded intercept endpoint, and 792 cone inequalities
and 1,188 threshold substitutions. These finite checks
do not replace the argument for arbitrary length or the
compactness step in §3.
