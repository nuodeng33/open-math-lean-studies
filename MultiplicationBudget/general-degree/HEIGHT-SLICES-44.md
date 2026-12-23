# A slice check for the worst weight at degree 44

Use the flattened weight convention of
[WEIGHTED-LIFTS §3](WEIGHTED-LIFTS.md). Write $H_7(Y)$ for the
least cap, including 1, over all real programs with at most seven
slots. Use the Euclidean coefficient norm, set
$E=\langle1,X,X^2,X^4\rangle$, and let $\pi$ set the four entries
of $E$ to zero. For a monic centered target write
$$
 M(Y)=\max_{2\le i\le4}|Y_{44-i}|^{1/i},\qquad
 \delta(Y)=\|\pi Y-X^{44}\|,\qquad T_sY=s^{44}Y(X/s).
$$
When $M>0$ put $P(Y)=T_{1/M(Y)}\pi Y$.

Here is a version specifying the scope of the upper and lower
quantifiers. Fix a compact set $K$ in $M=1$ of monic centered
representatives with zero entries on $E$, each with a regular
seven-product split chart of formal degrees $2,4,8,12,24,24,48$
and first two gates $X^2,X^4$. Fix a positive bound on the four
**unscaled** entries of $E$. For $q=2,3,4$ use the region
$$
        P(Y)\in K,\qquad M(Y)^q/2<\delta(Y)<2M(Y)^q .             \tag{1}
$$
Then $H_7(Y)=O_K(\delta^{-4/(95q)})$ at small $\delta$, with the
constant also depending on the bound on $E$.

For a matching worst-case lower bound it suffices that $K$ contain
a relative neighborhood of either of the two points
$$
          P\big((X^4\pm X^{4-q})^{11}\big).
$$
More generally one can take a relative neighborhood of a normalized
direction with zero coefficients at drops $2,\ldots,q-1$, a nonzero
coefficient at drop $q$, and strict limiting inequalities in (1).
For each sufficiently small **prescribed** $\delta>0$ the supremum
of $H_7(Y)$ under these conditions and $\delta(Y)=\delta$ is then
of order $\delta^{-4/(95q)}$. All six model directions admit such
neighborhoods by §5. The proof works independently of a global
cover by chart neighborhoods.

## 1. Upper bound and choice of an algebraically general slice point

A finite cover by local sections gives bounded chart coefficients
on $K$. Apply [WEIGHTED-LIFTS §4](WEIGHTED-LIFTS.md) at
$s=M(Y)$, with $L=s^{-4/95}$. After rescaling, the first two
registers are $L^2 X^2,L^6 X^4$. Thus restoring bounded entries
in $E$ uses bounded coefficients in the final readout. The size
is $O(L)$, proving the upper half. Without a restriction on $E$
or a free-readout quotient no finite uniform bound is possible,
since the output of a fixed finite bounded weight box is bounded.

For the lower half take $p$ monic and centered on the indicated
slice, with **all** remaining $45-q$ coefficients algebraically
independent over $\mathbb Q$. Make this choice before fixing $M$.
It is possible in any relative open set on the slice because
there are only countably many nonzero rational polynomial tests.
The normalized shape can be taken in the relative interior of
$K$. At the model directions the coefficient at drop q
has absolute value 11. For $q=2$, the coefficient at drop 4 is 55 and
$55<11^2$. Thus near each model direction on its slice one has
$M(p)^q=|p_{44-q}|$. In general it suffices that
$1/2<|p_{44-q}|/M(p)^q<2$.

We have $M(T_s p)=sM(p)$ and
$$
       \delta(T_s p)\sim |p_{44-q}|s^q.
$$
This distance is strictly increasing for positive s, by the
sum of squares formula. Hence for every small prescribed distance
there is such an s. The boundedness constraint on $E$ is strict
for sufficiently small s.

## 2. Limits at a fixed positive scale

Call a target general if every program for it has the unique
history of [SEVEN-FLAG §1](SEVEN-FLAG.md). This property is
invariant under affine changes of the input with nonzero slope
and nonzero scaling of the output. Such changes are invertible
on programs and preserve the actual factor degrees and prefix
pivot degrees. The property holds densely on the monic centered
slice by approximating in the full coefficient space and then
centering and making monic.

Fix s first. Approximate $T_s p$ by these general centered monic
targets. A further rescaling by $T_r$ with $r\to1$ can enforce
their distance to be exactly $\delta(T_s p)$, by the strict
monotonicity above and continuity. This preserves generality and
the strict constraints for sufficiently close approximants.

If programs along a sequence of these approximants have a common
cap, take a convergent subsequence of their flattened weights.
Choose the same order of the two last factors along the subsequence.
The resulting program is for $T_s p$. The final factors have
degrees at most 24 and 20 respectively, and all preceding products
have degree at most 24. Both factor degrees must remain exactly
24 and 20 and the final readout coefficient must stay nonzero.

The two preceding products use only the first four gates. In
particular, the sixth gate has zero coefficient on the fifth in
both inputs before passage to the limit, since the two inputs have
degree 12 and that register is the only one of degree 24.
Producing degree 24 forces degree 12 at gate four. The first four
product degrees therefore stay $2,4,8,12$, by their upper bounds
and the input degrees at gate four. A second register outside
the fourth prefix must either

* have degree 24, with a monic difference of degree 20, or
* have degree 20, with input degrees 12 and 8.

Indeed if only one is of degree 24 its coefficient in the
degree-20 input is zero. The other must then be of degree 20.
The only available degrees through the fourth gate are
$0,1,2,4,8,12$. The two products can be exchanged in the second
case because neither uses the other. This argument concerns
limits of general histories at a fixed s. It does not classify
all possible histories on a special slice.

## 3. Two counts after imposing the slice equations

Pull back the limit program by $X\mapsto sX$ and output scaling
$s^{-44}$, so the normalized target is the **fixed** p. Use
$Q,R,T,H,W$ of SEVEN-FLAG §2. In particular
$$
     H=(R+U)(Q+V),\qquad V=hX^2+h'X,\qquad
     R=X^8+2tX^7+aX^6+bX^5+cX^3 .
$$
The first degree-24 register is represented modulo $W$ by
$B_1=(H+U_1)(H+V_1)$ with $U_1,V_1\in T$. In the two cases use
$$
 \begin{array}{c|c|c}
 &D&\lambda=[X^{20}]D\\ \hline
 \mathrm I&(H+U_2)(H+V_2)-B_1,\quad U_2,V_2\in T&\ne0\\
 \mathrm {II}&(H+U_2)(R+V_2),\quad U_2\in T,\ V_2\in\langle X,X^2,Q\rangle&1
 \end{array}
$$
The output in both cases is
$$
        \alpha(B_1+\rho D+G)(D+J)+L_0,\qquad G,J,L_0\in W .
$$
Removing constants from inputs changes these register products
only by old vectors and scaling. The residual readout on $B_1,D$
is absorbed by the constants in $G,J$ exactly as in SEVEN-FLAG §2.
The scalar counts before restriction are
$4+5+8+8+2+18=45$ and $4+5+8+7+2+18=44$.

Monicity gives $\alpha=1/\lambda$. The next coefficient is $11t$
in both cases, so set $t=0$. Now
$$
      p_{42}=4a+3h,\qquad p_{41}=4b+3h'.
$$
Indeed modulo degrees at most 16, $D$ equals $\lambda HR$
in either case, while $B_1$ equals $H^2$ modulo degrees at most
20. Thus slots 44 through 41 use only $H^3R$. The $q-2$ slice
constraints allow successive elimination of the indicated
entries of V. Case II has only $44-q$ parameters left, fewer than
the $45-q$ independent coefficients of p, and is excluded.

Case I has $45-q$ parameters left. Its remaining coefficient
functions and $\lambda$ are rational in those parameters over
$\mathbb Q$. There is therefore a nonzero polynomial relation
$A(p,\lambda)=0$ among these $45-q+1$ functions. Independence
of the fixed target coefficients makes the specialized polynomial
nonzero. If there are preimages, its degree in $\lambda$ is
positive. Thus every possible $\lambda$ is bounded by the same
constant $C_p$, which can be enlarged to at least 1. This proof
needs only a relation for $\lambda$ and is independent of s.

## 4. Returning to the capped program

In the fixed-scale limit program write $H_*$ for its cap.
The absolute leading coefficients through gate six are bounded
successively by
$$
     H_*^2,\ H_*^6,\ H_*^{14},\ H_*^{22},\ H_*^{46},\ H_*^{46}.
$$
At the last gate the degree-24 factor has leading coefficient
at most $2H_*^{47}$. Write $b_5,b_6$ for the two raw degree-24
coefficients and $u_5,u_6$ for their weights in the degree-20
input. Then $u_5b_5+u_6b_6=0$. The degree-20 leading coefficient
is $u_6 b_6 s^4\lambda$ by comparing the normalized products
after pullback. Their representatives differ from the actual
monic products only at degrees at most 12. The final readout gives
$$
                  1\le 2H_*^{95}s^4 C_p .
$$
This proves the lower bound for every such limit program.

If general approximants arbitrarily near $T_s p$ had programs
below half that required cap, compactness at this **fixed** s
would contradict the inequality. Thus nearby general targets
on the prescribed-distance sphere supply the claimed lower bound
on the minimum over all programs. Since $C_p$ is independent of s,
this works for every sufficiently small prescribed distance.
No limit of normalized parameters as $s\to0$ is required.

## 5. Both signs of the three model directions by rational arithmetic

Consider the actual quartic $Z=X^4+\sigma X^{4-q}$ for
$q=2,3,4$ and $\sigma=\pm1$. Reflection $X\mapsto-X$ interchanges
the two signs for $q=3$, so five checks suffice.
Use [the seven-product chart](QUARTIC-POWERS-67.md) with
$U=X,\ \mu=1$ and $U^4=Z-\sigma U^{4-q}$, setting $x_5=0$. Put
$D_2=D_3=D_5=0$, so
$$
 \begin{aligned}
  H&=Z^2+(hX^2+vX)Z+\tfrac73 hvX^3,\\
  T&=Z^3-\tfrac13(hX^2+vX)Z^2+
         (b_1X^2+j_1X-\tfrac13hvX^3)Z+k_0X^3 .
 \end{aligned}
$$
Take the 36 residuals $f(x)$ of the last output in slots 40
down to 3, omitting 39 and 4. Slots $4i+j$ mean $Z^i X^j$
for $0\le j<4$. The leading slot 44 is one and the other
prescribed upper slots 43, 42, 41, 39 are zero. As in that chart
the fourth-product guard is $77h v/9$ and the real split requires
$x_{21}>0$. The four other coefficients are free readouts.

[The checker](height_axes44.py) uses ordinary univariate rational
polynomials and repeated division by $Z$. Each separate variable
has degree at most four in the residuals, by inspection of the
two last factors. Thus the four centered samples at offsets
$-2,-1,1,2$ with multipliers $(1,-8,8,-1)/12$ give the exact
Jacobian $J$ at the proposed center. Intermediate evaluation
at a sample only tests the polynomial formulas. No sign condition
on that sample is needed. Each line of
[the data](height-axes44.txt) gives $\sigma q$ followed by the 37 entries
of the center x in units of $2^{-160}$, with entry 5 zero.
A proposal for an inverse is rounded down to a dyadic matrix
$B$ in units of $2^{-96}$. All subsequent checks are rational.
In maximum vector norm and maximum absolute row-sum norm the
three positive-sign rows give
$$
 \|x\|<2,\quad \min(|h|,|v|,x_{21})>1/128,\quad
 \|f(x)\|<2^{-150},\qquad
 \|B\|<2^{16},\quad \|I-BJ\|<2^{-40}.
$$

For the two negative-sign rows use $1/256$ in place of $1/128$
and $2^{23}$ in place of $2^{16}$. The other bounds are unchanged.

Here is a common bound for the nonlinear terms. Expand in formal
increment variables $w_i$ around x, taking the sum of absolute
coefficients in these variables and in $X$ together. Each variable
$x_i+w_i$ has mass at most 3 and $Z$ has mass 2. The displayed
$H,T$ each have mass at most 40. Consequently $M,N,R,K$ in
the split chart have masses at most $172,132,52,132$, respectively.
For example $M$ costs at most $40+3(40+2+1+1)$. Each of the
three expressions $M^2-N^2,R^2-K^2,MR-NK$ of that chart has
mass at most $2^{17}$. The six old registers used in the last
two factors have total mass at most 85. Thus the factors $F,G$
have mass at most $2^{20},2^{18}$ respectively, and the final
output including the two old readouts has mass at most $2^{39}$.
Reduction of $X^4$ to $Z-\sigma X^{4-q}$ branches into at most two terms,
each decreasing the remaining exponent of $X$ by at least two.
The initial degree in $X$ is at most 44. The reduction tree
therefore increases total mass by at most $2^{22}$. The resulting
residuals have total mass at most $2^{61}$ and total degree at most
13 in the increments, since the two factors have respective
increment degrees at most 7 and 6.

Take $r=2^{-96}$ in the positive-sign checks and $r=2^{-104}$
in the two negative-sign checks. The map $w\mapsto w-Bf(x+w)$ has value of
norm less than $r/2$ at zero. On the cube $\|w\|\le r$ its
derivative norm is at most
$$
              \|I-BJ\|+13\cdot2^{61}r\|B\|<2^{-15}.
$$
Indeed a monomial of degree at least two contributes at most
13 times its absolute coefficient times r to the row sum.
Thus this is a strict contraction of the cube into itself.
At the fixed point $B\,Df$ is invertible and the guards remain
strict. We obtain a real zero with invertible derivative.

Varying $D_2,D_3,D_5$ supplies the three upper rows with
identity derivative in the prefix construction. The four free
rows complete the monic centered coefficient map. Hence each
$Z^{11}$ has a regular analytic section on an open neighborhood.
Adjusting the free readout and applying a single fixed rescaling
gives such a section at the normalized model direction. The first
two products can stay $X^2,X^4$ and the formal degree pattern is
unchanged. Taking a small closed neighborhood in this section
produces the required compact set in (1).

Run `python -B height_axes44.py` with python-flint and assertions
enabled. See the [replay](height-axes44-replay.txt). No floating-point
enclosure of the chart is needed for these examples.
