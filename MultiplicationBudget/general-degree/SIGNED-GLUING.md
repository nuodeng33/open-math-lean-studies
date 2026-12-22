# One common sign gives a sharp square-root comparison

The two tests in [FIVE-JOINT](FIVE-JOINT.md) let the programs choose
their first four products independently. A single binary compatibility
condition removes the loss of uniform control across the exceptional
prefix. It can be read from the requested octic alone, without
inspecting the program. We give a bound through the exceptional
set and an example proving that the exponent cannot be enlarged,
even if the final two marked positions can be changed.

Use ordinary full coefficient norms, the prefix $V$ and $u,v,h,\eta$
of that note, with $h\ne0$. Then
$$
             \eta=h-uv/2
                 = H_3-H_6 H_5/2
                 = 2\operatorname{res}\sqrt H .                    \tag{1}
$$
Here the monic formal square root is taken at infinity and the
residue is the coefficient of $X^{-1}$. Equation (1) follows by
squaring the series. It is independent of the quartic and of
the choice in $H+E$, since a shift in $E=\langle1,X,X^2,X^4\rangle$
does not change these three rows. Translation preserves the residue
of a Laurent series with finitely many nonnegative powers.

## 1. What is selected in common

For $\sigma=\pm1$ let $\rho_5^\sigma(P,D)$ be the infimum of
$\max(\|P-P'\|,\|D-D'\|)$ over two readouts of the **same**
real five-product program. Require degrees 24 and 8, respectively,
and impose just one further test on the octic readout:
$$
              2\sigma\operatorname{res}\sqrt{D'/D'_8}\ge0 .
$$
The square root means the expansion above, also for negative $D'_8$.
A sign test on the supplied target $D$ instead of the approximation
would give no information at (1) equal to zero. The weak inequality
permits either choice there. These costs permit all intermediate
degrees. Their minimum is the unsigned cost when it is sufficiently
small, since near the given pair the leading coefficients are nonzero.

Let $P_1,\ldots,P_l\in V^2$ be monic of degree 24, with
$D_i\in H+E$. Define
$$
              \epsilon=\min_{\sigma=\pm1}
                               \max_{1\le i\le l}
                                  \rho_5^\sigma(P_i,D_i).           \tag{2}
$$
Let $b$ be the infimum of the maximum pair error when all $l$
computations must use the *same* four-product prefix of the
standard type. For each use a possibly different product of
two monic twelves, an arbitrary old readout and an octic from
the prefix. The common prefix may move. We can take these
approximants monic and centered. Then
$$
 \boxed{\quad
 \epsilon\le b\le C
    \min\{\sqrt\epsilon,\ \epsilon/\sqrt{|\eta|}\}.\quad}           \tag{3}
$$
Omit the second term at zero $\eta$. The constant is uniform
when the individual data stay in a compact part of the stated
domain. It does not depend on $l$.

In particular, for two distinct finite positions $t_i$ take
$P_i=F+t_iG$, with $F,G\in V^2$ monic of degrees 24 and 20.
Using the two products together and taking linear combinations gives
$$
 \rho_{24}(F,G)
 \le C\left(1+\frac{2(1+|t_1|)}{|t_2-t_1|}\right)
          \min\{\sqrt\epsilon,\ \epsilon/\sqrt{|\eta|}\},            \tag{4}
$$
where the left side permits **every** six-product program with both
readouts in $\Pi_{24}$, as in [PAIR-OBSTRUCTION](PAIR-OBSTRUCTION.md).
Indeed subtract the two readouts and divide by $t_2-t_1$ for
the twenty, then subtract $t_1$ times this result from the first.
The same argument supplies the required shifted old readouts.
We need no hypothesis on how the two five-product programs
are related except for (2). The dictionary of weak data $V,F,G$
in the *test* does have to be consistent.

## 2. Proof of the uniform estimate

The lower bound of (3) follows from (1). For the upper bound take
$e>\epsilon$ small, choose the winning sign, and take any
approximants in (2) within $e$ at that sign. By FIVE-JOINT §1
each close pair comes from the standard history and its monic
centered prefix, denoted by hats, differs from $V$ in the named
coordinates by $O(e)$. In particular
$\sigma\widehat\eta\ge0$ and $|\widehat\eta-\eta|\le C_0e$.
Non-small $e$ need not be considered since the error in (3)
is bounded above by choosing the given prefix and the trivial
product $T^2$ for all entries.

Choose the common new prefix by keeping $L$ and changing only
$H_3$ by $\eta_*-\eta$, with
$$
                     \eta_*=\sigma\max(\sigma\eta,e).
$$
This change is $O(e)$ since each signed approximation is close.
It preserves $h\ne0$ for sufficiently small $e$. We compare
the quotient squares from FIVE-JOINT §2, with the four numerical
input coordinates written $a,B,c,d'$ and the last three square
entries written $C_1,D_1,E_1$. All six entries are bounded.
The only coefficients of the square map which vary multiply $B^2$.
Consequently keeping the same four entries costs $O(\sqrt e)$
if $B^2\le 1/\sqrt e$.

Otherwise write $s=B^{-2}$ and $A=aB$. The six entries are
$$
 \left(
 A^2s,\ A(\widehat u+C_1s),\ A(\widehat v+D_1s),\
 C_1,\ D_1,\
 (\widehat v C_1+\widehat u D_1)/2-\widehat\eta/s+C_1D_1s/2
 \right).                                                          \tag{5}
$$
Now $s<\sqrt e$ and $A$ is uniformly bounded. Indeed the last
entry forces $\widehat\eta=O(s)$, so $\widehat u\widehat v$
is bounded away from zero by the guard on $\widehat h$.
Use the second entry. At the new prefix keep $A,C_1,D_1$
and choose $s_*>0$ by
$$
      \frac{|\eta_*|}{s_*}
              =\max\!\left(\frac{|\widehat\eta|}{s},
                           \frac{|\eta_*|}{\sqrt e}\right).
$$
Then $0<s_*\le\sqrt e$. The change of the signed ratio costs
at most $|\eta_*-\widehat\eta|/\sqrt e=O(\sqrt e)$ since both
signs agree and $s<\sqrt e$. All other changes in (5) are
$O(\sqrt e)$ as well.

For the second rate suppose $e<c_0|\eta|$ with $c_0$ sufficiently
small. Both signs then equal the sign of $\eta$ and we may keep
the original prefix. Use the unaltered input if
$B^2\le1/\sqrt{|\eta|}$. For $s<\sqrt{|\eta|}$ instead take
$s_*=s\eta/\widehat\eta$, so the ratio in (5) is unchanged and
$|s_*-s|\le 2C_0 e/\sqrt{|\eta|}$. Here $A$ is bounded by the
same argument for small $s$, and otherwise by the first entry.
This proves the second rate. For $e\ge c_0|\eta|$ the square-root
bound already implies it up to a constant.

The substituted entries in (5) are actual squares in the quotient.
Take $B_*=1/\sqrt{s_*}$, $a_*=A/B_*$ and recover $c_*,d'_*$ by
(2) of FIVE-JOINT. At the common prefix keep the numerical
coordinates of the cross vector and of the six old readouts of
the approximating polynomial. Replace the square and recover the
remaining six product coordinates by subtraction and division by
four. This is the construction in FIVE-JOINT §2. Bounded changes
of the coordinate matrices cost $O(e)$ on these bounded vectors.
Use octics in the common prefix with the prescribed old shifts.
Taking $e\downarrow\epsilon$ proves (3), including $\epsilon=0$.
Nothing bounds the size of the two operands producing a square.

## 3. Sharpness against all alternative positions and programs

The estimate is simultaneously sharp at both scales. Prescribe
any small $\eta$ of either sign or zero, and a small $\epsilon_0>0$.
Set
$$
 r=\sqrt{|\eta|+\epsilon_0},\quad \theta=\epsilon_0/r^2,\quad
 \sigma=\begin{cases}1&\eta\ge0,\\-1&\eta<0,\end{cases}
 \qquad a_{-1}=\eta/r^2,\quad a_1=\sigma .
$$
Thus $|a_1-a_{-1}|=\theta$, with $0<\theta\le1$.
Use
$$
 L=X^4,\quad H=X^8+X^6+X^5+(1/2+\eta)X^3,\quad T=HL,\quad
 R=H+X^2-X .
$$
Thus $u=v=1$. Use $D_1=D_2=H$ and $t_i=-1,1$.
Define $F=T^2+M,\ G=TR+N$ using the six quotient representatives
$\mathcal B$ in FIVE-JOINT §2. Determine $M,N$ by linear interpolation
at $t=-1,1$ as follows, with no extra old terms. Use $C_t=1+t/2$ and $D_t'=-1+t/2$. Prescribe
$$
 \begin{aligned}
 K_r(t)&=q(tR)-4(M+tN)\\
       &=(r,\ 1+C_t r,\ 1+D_t' r,\ C_t,\ D_t',\
                         t/2-(3/8+a_t)r),\qquad t=\pm1 .             \tag{6}
 \end{aligned}
$$
Each individual test with sign $\sigma$ costs $O(\epsilon_0)$. Indeed use
$\widehat\eta=a_t r^2$ by moving $H_3$ and use (5) with
$s=r,A=1,C_1=C_t,D_1=D_t'$. Since $C_tD_t'=-3/4$ this gives
exactly the required six entries. The remaining coefficient
change is $O(\epsilon_0)$ as in §2, with no large product left in
the coefficient readouts.

We claim that nevertheless $\rho_{24}(F,G)\ge c\theta r$ for some
$c>0$ uniformly as $r\downarrow0$. Suppose there were
joint readouts at error $o(\theta r)$ along a sequence. At $r=0$ the
limiting data have
$$
 \begin{gathered}
   K_0(t)=(p,\,1+2p,\,1-2p,\,1+t/2,\,-1+t/2,\,t/2-2p),\\
      p=t^2-1,\qquad
   R_1=-4p+8tp^2,\qquad R_2=-2p+2tp^2 .
 \end{gathered}
$$
These are the two cubic tests of [PENCIL-44](PENCIL-44.md) evaluated as polynomials
in the pencil position.

The competing-history guards of PAIR-OBSTRUCTION hold at the limit.
In that notation $2H_3+h-H_6H_5=1/2$ and
$$
   (A,B,C,D,I,J)=(-1,1,5/4,0,-2,-1/2),\quad
   \alpha=\beta=k=0,\quad m=-1/4,\qquad \det(6)=-3/8
$$
where the determinant here refers to the earlier note.
By its §§1–4 both readouts may be normalized to a centered
monic pair in the standard history, with either two product
positions or a product at the infinite position. The pair and
its recovered prefix are $o(\theta r)$ from the displayed moving data,
by smooth recovery and the nonzero normalizing pivots.
Their two cubic tests therefore differ by $o(\theta r)$ coefficientwise
from those of (6).

A pure twenty or an escaping position is excluded by the nonzero
quintic coefficient of $R_2$, as in FIVE-JOINT §4. The only common
limiting positions are $\pm1$, both simple in $R_1$. There must
be one position near each. The first cubic of (6) is exactly
$-4p+8tp^2+4rtp$. It vanishes at the two fixed positions for
all $r$. The mean value theorem on each small interval puts
the actual positions at $t+o(\theta r)$, $t=\pm1$.
At these moving positions their square entries agree with (6)
up to $o(\theta r)$.

At either position the first square entry tends to zero and the
second and third tend to one. Thus $a\to0$ and $|c|,|d'|\to\infty$.
Bounded $B$ would contradict the bounded last entry. In (5) this
forces $s\to0,A\to1$. In fact $s=r+o(\theta r)$. Divide the first
entry by the square of the second. The result is
$s/(\widehat u+C_1 s)^2$, with derivative in $s$ uniformly
bounded away from zero near the limit. The target ratio is
$r/(1+C_t r)^2$ and $\widehat u=1+o(\theta r)$,
$C_1=C_t+o(\theta r)$. This sharper estimate matters for
$\theta\to0$. Now the last entry requires
$$
                  \eta_{\rm common}/r^2=a_t+o(\theta).
$$
Indeed its linear part is $t/2+o(\theta r)$ and the product term
is $-3r/8+o(\theta r)$. A single prefix cannot satisfy both
conditions, since $|a_1-a_{-1}|=\theta$. This proves the claimed
lower bound. Together with (3)–(4) we get
$$
             \epsilon\asymp\epsilon_0,\qquad
 \rho_{24}(F,G)\asymp b\asymp \frac{\epsilon_0}{\sqrt{|\eta|+\epsilon_0}} .
$$
For the first comparison, if $|\eta|\le\epsilon_0$ use the
square-root bound in (4) in reverse. Otherwise use its linear term.
In particular neither exponent in (3)–(4) can be improved uniformly.

The [symbolic check](signed_gluing.py) verifies the interpolation,
the head guards and both quintics at the limit. See the
[exact replay](five-joint-replay.txt) for both comparisons.

## 4. Transfer to the scalar problem and its missing implication

Let $K_7^*$ denote the closed seven-product dominant cone at 44.
Allow arbitrary weak data as above, $w\in V$, distinct finite
$t_1,t_2$, and set $D_1=D_2=H$. Let $B$ denote any output change
$f(X)\mapsto\lambda f(X+\tau)$, $\lambda\ne0$. There is a
positive weight $C_*$, locally bounded on the data with
$h\ne0,\ t_1\ne t_2$, such that for **all** $Y\in\Pi_{44}$
$$
 \operatorname{dist}(Y,K_7^*)=
 \inf \left[
     \|Y-B(FG+w)\|+
       \|B\| C_* \min\{\sqrt\epsilon,\epsilon/\sqrt{|\eta|}\}
       \right] .                                                    \tag{7}
$$
The infimum runs over all the indicated data. In particular
there is no need for the competing-history guards on $F,G$
of PAIR-OBSTRUCTION here. The approximants in this construction
use two distinct positions directly.

To specify weights without any unknown upper error, exhaust the
weak data by compact sets bounding their norms and both
$|1/h|$ and $1/|t_1-t_2|$ by successive integers.
On each set use the estimates in §2 for small errors. The shared
prefix differs by $O(e)$ in the named coordinates, so transport
$w$ in its original basis at cost $O(e)$ too. The recovered
monic twenty and twenty-four differ by at most (4), by its
explicit linear construction. The two old readouts are free,
and the degree-20 leading entry of the difference divided by the
separation stays nonzero.

One more product gives a genuine degree-44 output in the dominant
history. Polynomial multiplication is Lipschitz on bounded sets,
so the resulting distance is bounded by the displayed penalty
up to a constant. All constants used can be chosen from prefix
recovery, the scalar inequalities in §2, the two-position linear
solve and coefficient multiplication. For errors above the small
threshold use the bound $\|FG+w\|$ since the closed cone contains
zero. Use the constant for the first compact set containing the data,
enlarged to cover the preceding levels. Send $e\downarrow\epsilon$.
This proves one direction by the triangle inequality. For the
reverse direction, a dense subset of the actual dominant outputs
has both genuine positions with $h\ne0$. For such outputs both
tests at the common sign of (1) have zero loss exactly.
Take limits. This argument needs no compactness in $\tau$, the
scaling factor, the prefix, or the positions over varying weak data.

Maximizing (7) on the ordinary unit sphere gives a number between
$E_7$ and $C E_7$ by [polynomial avoidance](SEVEN-COMPETITION.md#1-the-full-error-controls-the-regular-charts-up-to-a-fixed-constant).
Hence one may study the competition via two **independently optimized**
five-product pairs conditioned on just one common sign.
The test is not a comparison to $E_6$ yet. A receiving weak
factorization with both small pair errors at some separated
positions must still be obtained from the sending scalar information.
No direction of the local convexity conjecture is assumed here.
