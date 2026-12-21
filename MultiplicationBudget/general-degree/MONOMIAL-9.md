# Nine equations for a common five-product prefix at a monomial head

This independent calculation treats $Y=X^{44}$. Its
[interval proof](monomial_9.py) uses actual polynomial squares and a
Laurent recurrence for the seventh product. It needs no formula for
the low correction to the degree-20 direction.

**Result.** There are a monic eight $S$, a true four-product space
$V=\langle 1,X,X^2,X^4,H,T\rangle$ and a true fifth product $A_0$
such that all three constructions below keep this prefix.

* A real degree-32 C output $Z$ satisfies $Z^3/S=Y^2$ through
  drop 26, meaning through degree 62 inclusive.
* A genuine real seven-product program agrees with $Y$ through
  degree 18 inclusive.
* A genuine real history-35 eight-product program agrees with
  $Z^2/S$ through degree 27 inclusive.

The nine reduced equations are regular. The statement concerns
heads. In particular the seven-product output constructed here
has a **nonzero** coefficient at degree 17. The degree-56 head is
$Z^2/S$ and is not required to be the monomial $X^{56}$.

## 1. Seven variables fixing the first mark

The nine variables are in the order
$$
                 e,b_4,b_2,b_1,b_0,t,q,x,y .
$$
Fix $d=-1$ and put
$$
\begin{split}
 u=-3d/4,\quad v=-3e/4,\quad w=21de/16,\quad
 h=w-ue-vd+2de,\quad U_0=u-2d,\quad V_0=v-2e,\\
 L=X^4+dX^2+eX,\quad
 S=X^8+uX^6+vX^5+b_4X^4+wX^3+b_2X^2+b_1X+b_0,\\
 J=(Y/S)^{2/3}=\sum_{i\ge0}j_iX^{24-i},\qquad P=[J]_+ .
\end{split}
$$
Compute $j_i$ through drop 27 by the binomial expansion of
$(S/X^8)^{-2/3}$ through the thirteenth power of its perturbation.
The first omitted power starts at drop 28.

We construct $H=S-rL-s_1X^2-s_2X-b_0$ and $T=HL$. The space $V$
is available in four products as in [CUBIC-LINE](CUBIC-LINE.md).
First set
$$
 a=(P-(SL)^2)_{20}/2,\quad W=P-(SL+aS)^2,\quad
 A=W_{18}/2,\quad B=W_{17}/2,
$$
$$
 r=\big(W_{15}/2-(u+d)B-(v+e)A-eA-dB\big)/h,\qquad
 s_1=rU_0-A,\quad s_2=rV_0-B .
$$
Here and below polynomial subscripts are ordinary coefficient
indices. The values $u,v,w$ ensure that $P$ and $(SL)^2$ have
identical logarithmic drops 2, 3, 5. The polynomial
$M_0=T+(a+r)H$ differs from $SL+aS$ by a polynomial of degree
at most six with coefficients $A,B,rh+eA+dB$ at $6,5,3$.
Consequently $(P-M_0^2)_{20,18,17,15}=0$, with all higher
unlisted rows above 16 zero as well.

Set $W=P-M_0^2$ afresh and put
$$
 \begin{split}
 x_0&=W_{14}/2-uW_{16},\quad y_0=W_{13}/2-vW_{16},\\
 \beta&=\big((v+e)x_0+(u+d)y_0+(w+uv)W_{16}-W_{11}/2\big)/h,\\
 K&=2\beta-W_{16},\\
 M&=M_0+\beta L+(x_0+U_0\beta)X^2+(y_0+V_0\beta)X.
 \end{split}
$$
These formulas match the four coefficients at $16,14,13,11$
in $P-M^2+K(H+tL)^2$. For example the linear dependence of
the eleventh row on $\beta$ after the other three rows have
been solved has coefficient of magnitude $2|h|$.

Subtract the twelfth coefficient times $T$ from
$M^2-P-K(H+tL)^2$. Call the resulting coefficients at $10,9$
respectively $2c,2f$. Define
$$
 D_n=K(H+tL)+cX^2+fX,\qquad A_0=M^2-D_n^2/K .
$$
Remove the $T,H$ pivots in descending order from $A_0-P$.
The first four equations set the remaining rows $7,6,5,3$ to
zero. The fifth and sixth equations are $j_{25}=0,\ K-q^2=0$.
Thus $A_0$ is the actual fifth product with operands $M\pm D_n/q$
and $P-A_0\in V$.

## 2. Three more equations for the second position

Take $b=q/2$. Let $C$ be the monic formal series of degree 20
satisfying $C(P+bC)=Y$. The script computes its coefficients
directly, by setting each coefficient of the product after the
leading one to zero. Let $C_+=[C]_+$. Put
$$
 p=1+x+x^2,\quad
 D'_n=Kp H+K(t+xy)L+(c+Kx(1+x)s_1)X^2+(f+Kx(1+x)s_2)X,
$$
$$
 A_1=(M+qxS)^2-(D'_n)^2/(Kp).
$$
Remove $T,H$ from $A_1-A_0-2qxC_+$. The last three equations
set the remaining rows $6,5,3$ to zero.

To check sufficiency on the first six equations, one only needs
$$
                   C_+=SM-bS^2+V+\Pi_6 .                          \tag{1}
$$
Indeed $P=J+O(X^{-2})$. Replacing $P$ by $J$ in the quadratic
series for $C$ does not affect the polynomial part. Expanding
the first four terms and collecting contributions above degree
eight gives
$$
 C=SM-bS^2+\frac{S}{2M}(P-M^2+q^2S^2)-5b^3 S^4/J+O(X^4).
$$
Indeed the four terms are
$S\sqrt J-bS^2+2b^2S^3/\sqrt J-5b^3S^4/J$.
Here $J-M^2$ has degree at most 16, so the next corrections
to the square-root expansions have degree at most four.
Both $S^4/J$ and the fraction with
$P-M^2+q^2S^2$ have order at most eight with zero row seven.
For the latter, the numerator in parentheses is an element of
$V$ plus $q^2S^2-D_n^2/K$, of degree at most twelve and with
zero row eleven. This proves (1).

Using (1), the terms requiring reduction in the second position
above degree six are those of
$$
                 Kx(1+x)S^2+D_n^2/K-(D'_n)^2/(Kp).
$$
The $H^2,HX^2,HX$ terms cancel by construction. The $HL,H$
terms are old and the remaining products of quartics have no
seventh coefficient. This proves $A_1-A_0-2qxC_+\in V$.
As $qx\ne0$ and $Kp>0$, two real products give both $P,C_+$
in their span with $V$.

## 3. Completing the three heads

Put $R=C/(P+2bC)$. The six by six matrix
$$
       \big([X^{-i}]\,R W\big)_{i=1,\ldots,6},\qquad
       W=T,H,L,X^2,X,1
$$
is invertible by §4. Solve for $U\in V$ with
$[X^{-i}]RU=[X^{-i}]C$ for those six entries. Define
$$
 G=C_+-[RU]_+,\qquad F=P+bG+U+U_{12}^2 .
$$
The formal inverse of $R$ is $L+\text{constant}+O(X^{-2})$
by its three logarithmic drops. In fact $[P]=2[H]+2[L]$ and
$[C]=2[H]+[L]$ in that notation. Thus $[RU]_+\in V$, by
dividing $T,H,L$ separately and using the centered quotient $H/L$.
Now $D=C-G=RU+O(X^{-7})=U_{12}H+O(X^4)$. Therefore
$$
 Y-FG=(D-RU)(P+2bC)-bD^2+UD-U_{12}^2C+U_{12}^2D
$$
has degree at most 17, since $C=TH+O(X^{16})$.
This proves the seven-product statement.

The six-product correction uses
$$
 R_6=SL-T-rH,\qquad (R_6)_6=-A,\quad (R_6)_5=-B,\qquad
 Z=SP-(j_{26}/A)R_6 .
$$
One multiplication by $S$ and an old readout suffice. Now
$Z-SJ=O(X^5)$, which gives $Z^3/S-Y^2=O(X^{61})$.
The leading error in $Z-SJ$ is $B j_{26}/A-j_{27}$,
nonzero in this construction. The correction to $SP$ is
necessary for agreement at drop 26. The degree-12 coefficient of
the old readout $Q$ in $Z=S(A_0+P_0)+Q$ is $j_{26}/A\ne0$.
Hence [SQUARE-35 §3](SQUARE-35.md) supplies the asserted
eight-product program.

## 4. Independent arithmetic

Run [monomial_9.py](monomial_9.py) with python-flint and assertions
enabled. The script uses 320-bit balls and nine first-order series
for the derivative. Starting from the displayed decimal inputs of
the script, five midpoint Newton updates determine a dyadic center.
On the closed box of radius $2^{-90}$ there, with the inverse center
derivative as preconditioner, the center displacement is below
$4\cdot10^{-88}$ and the maximum absolute row sum of the defect is
below $9\cdot10^{-16}$. The script uses the sufficient tests
$2^{-90}/4$ and $1/4$ respectively. This proves a unique regular
zero in that box by contraction.

The checks give $A<-1,\ B>0,\ K>1/500,\ h<-1,\ q>0,\ x<0$.
The absolute tail determinant and $B j_{26}-A j_{27}$ both
exceed $1/400$. Direct interval substitution then gives
$-0.00248<(FG)_{17}<-0.00247$. The higher zero rows follow
from the identities above, independently of the consistency
checks using interval substitution.
See [the replay](geometric-joint-replay.txt).
