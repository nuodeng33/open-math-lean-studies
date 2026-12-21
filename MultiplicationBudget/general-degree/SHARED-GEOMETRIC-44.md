# A shared fourth space for two real targets at degree 44

For the separate theorem retaining a **fifth** common product,
see [the joint geometric construction](GEOMETRIC-JOINT.md).

Use [HIGH-PAIR-44](HIGH-PAIR-44.md) and [OCTIC-RECOVERY-35](OCTIC-RECOVERY-35.md). Here the degree-44
target $Y$ is an arbitrary real centered monic polynomial. Use
$$
 E=\langle1,X,X^2,X^4\rangle,\quad
 L=X^4+dX^2+eX,\quad
 H=X^8+uX^6+vX^5+H_4X^4+wX^3+H_2X^2+H_1X,\qquad
 V=E+\langle H,T\rangle,\qquad T=HL.
$$
Write $U=u-2d$, $D=v-2e$, $h=w-ue-vd+2de$,
$\psi=L+UX^2+DX$ and $\mathrm{res}$ for Laurent coefficient
$-1$ at infinity. Take all fractional powers with monic leading
term.

**Theorem.** For every sufficiently negative $d$, there exist
a common real four-product space $V$, a real six-product C output
$Z$ with octic operand $S$, and a genuine real seven-product output
$Y'$ such that
$$
   \sqrt{Z^3/S}=Y+O(X^{15}),\qquad
              Y'=Y+O(X^{16}).                                    \tag{1}
$$
Thus the geometric comparison works through degree 16 and the
actual seven-product program works through 17, with all four
initial spaces in common. It can use the same distinguished octic
in its cross coefficient, up to a constant. The two genuine
seven-product positions can be prescribed as any fixed distinct
real numbers by increasing the threshold for $|d|$ if necessary.
At each sufficiently negative $d$ the symmetric positions
$-\ell,\ell$ work for every $\ell\ne0$.

At the same time there is a history-35 output agreeing with
$Z^2/S$ through degree five, sharing the five-product data of $Z$.
The polynomial part $[Z^2/S]_+$ itself has an eight-product
program if a change of history is allowed. These last assertions
use OCTIC-RECOVERY-35 (4).

The fourth-space comparison does not require the two realizations
at degree 44 to agree below the stated cutoffs. We make no claim
that the same fifth product can be retained by the seven-product
program. The missing row 15 in the geometric comparison is the
last nontrivial coordinate of the full weight-$1/3$ projection.
Section 4 improves the true seven-product cutoff to row 10 for
independent upper data, without prescribing the two positions.
Section 5 fills both tails of the missing fifteenth entry,
including simultaneous motion of the same entry on the two sides.
Section 6 gives an exact comparison through degree twelve for
all targets using a different eighth history in the geometric mean.

## 1. From aligned seven-product heads to a cubic-root factor

Use the top relations $[Y]=4[H]+3[L]$ at logarithmic drops
$2,3,5$. Suppose $h\ne0$. At a fixed $H,L$ use the six-head
notation of HIGH-PAIR-44 (17)–(20). In particular $r,A,B$
are determined by $H,L,Y$ alone and $a_0$ is free. The symbols
$a,m,n$ denote the coefficients of $TH$ in $F$, $H^2$ in $F$,
and $H^2$ in $G$, in the pencil basis of that note. Put
$$
 R_*=H+r\psi-AX^2-BX,\quad S=R_*+\tau,\quad
 M=[(Y/S)^{2/3}]_+,\qquad
       \delta=4(an-m-n^2),\quad a_0=a-2n.
$$
One can do the following calculation with a weak factorization,
or with just the aligned high data $F=[Y/G]_+$ of that note:
$$
 F=T^2+T(aH+\dots)+mH^2+\dots,\qquad
 G=TR_*+nH^2+\dots .
$$
The untested degree-seven entry of $F$ does not enter the high
calculation. Put $f=F/T^2-1$, $g=G/(TS)-1$. Through the
required high slots $M$ is the polynomial part of
$T^2(1+f)^{2/3}(1+g)^{2/3}$. The error from $Y-FG$ of
degree at most 19 has negative order here.
We have $f=a/L+O(X^{-8})$, $g=n/L+O(X^{-8})$, with both
errors missing $-9$ after keeping the indicated rational parts.
Indeed the lower terms in $F-T^2-aTH$ and $G-TS-nH^2$
are of degree at most 16 and 12, respectively, missing
the next coefficient. In $g$ one also uses $H/S=1+O(X^{-4})$
with missing drop five.

The three missing rows $18,17,15$ of $M$ are automatically
aligned for $V^2$. The term $T^2 f$ has the required upper
shape. For $T^2 g$ use
$TH^2/S=TH-T(S-H)+O(X^{12})$,
and the remaining product with $G-TS-nH^2$ reaches at most
16 with zero fifteenth coefficient. Quadratic terms also
start in degree sixteen and miss fifteen. The $TH$ coefficient
of $M$ is $2(a+n)/3$. Its $H^2$ coefficient modulo the
other pencil directions is
$$
 m_M=\frac{\mathrm{res}(M/T)}{h}
             =\frac23m+\frac{4an-a^2-n^2}{9}.                     \tag{2}
$$
For the linear terms, $\mathrm{res}(Tf)=mh$ and
$\mathrm{res}(Tg)=0$. The latter follows from
$\mathrm{res}(H^2/S)=0$ and the zero residue over $S$
of each of $T,HX^2,HX,H,\Pi_6$. For the quadratic terms
use $\mathrm{res}(T/L^2)=h$ and the two missing $-9$
entries just noted. Cubic terms reach degree zero in the
residue calculation and miss the next slot.

Hence if $M$ is a single product modulo $V$ its squared half
difference on $H$ has to be
$$
 K=\frac{(a+n)^2}{9}-m_M
       =\frac29\left(a_0^2+\frac34\delta\right).                  \tag{3}
$$
It is independent of $a_0$. In particular $a_0=0$ gives
$\delta=6K$.

At fixed $Y,H,L$ the remaining row-seven defect is
$\mathrm{res}(M/H)$. Its derivative in $\tau$ is
$$
          -\frac23\mathrm{res}(M/(HS))
           =-\frac23\chi,\qquad
 \chi=\mathrm{res}(T^2/(HS))=rh-AD-BU.                             \tag{4}
$$
Indeed $M-T^2$ has leading term proportional to $TH$ whose
contribution after division is $\mathrm{res}(T/S)=0$.
The lower centered terms contribute zero. For the last
identity use
$\mathrm{res}(HL^2/S)=-\mathrm{res}(L^2(S-H)/H)$,
then the three residues for $\psi,X^2,X$.
Thus the equation is affine and determines $\tau$ when
$\chi\ne0$. The sign $K>0$ alone does not assert this pivot.

At $\chi\ne0$ and $K>0$ the first three square conditions
can be solved, so $M$ can be matched through row seven by
a true product modulo $V$. More precisely write its desired
form as
$$
 (T+\mu)^2-(zH+bL+cX^2+c'X)^2\bmod V,\qquad
 \mu=\tfrac{a+n}{3}H+\beta L+pX^2+p'X,\quad z^2=K .
$$
The four mean coordinates are fixed by the cross terms.
The $HX^2,HX$ entries determine $c,c'$ since $z\ne0$.
The free quartic difference $b$ is still unused.
The coefficient of $Y_{27}$ in $\tau$ is $1/\chi$ and
that in $c$ is $A/(3z\chi)$ at fixed higher data.
For this use the identity
$$
 M/S=T(L+2(a+n)/3-r)+H(AX^2+BX)+O(X^8),
$$
obtained by expanding $T^2/S$ through degree nine.
The degree-twelve old term and the displayed $TL$ change
do not change $p,p'$ or the octic component of the mean.
The row-six equation contains the terms $2bc-Ub^2$ in
the square projection, so $U=0$, $A\ne0$ gives the extra
row for general $Y_{27}$. The theorem below does not impose
$U=0$ and uses a different construction for the lower rows.

Conversely suppose the first relation of (1) holds with
$Z=S(P_5+P)+Q$ and $P_5$ a product of monic twelves,
$P,Q\in V$. Then $M=[Z/S]_+\equiv P_5\bmod V$.
If $S$ has not been defined using $R_*$ it must nevertheless
equal $R_*$ up to a constant. In fact the calculation of
the three aligned high rows applies to $R_*$.
Writing $\Delta=S-R_*\in E$, the change in $M$ has upper part
$-\tfrac23 H L^2\Delta$ up to a centered error of degree
at most sixteen. Both upper shapes are $T^2$ plus a multiple
of $TH$ up to the same error space. Division by $T$ therefore
gives $L\Delta\in\langle H,E\rangle$, forcing $\Delta$
constant by the invertible projected multiplication by $L$
on the three nonconstant entries of $E$. In this converse
the logarithmic top equations follow from (1) itself.
This proves that (3) applies to the actual half-difference
of the six-product C realization.

## 2. A direct certificate at the monomial

Take $d=-1$ and 27 variables in this order:
$$
 \begin{array}{ll}
 e,H_6,H_5,H_4,H_3,H_2,H_1,& S-H\text{ on }X^4,X^2,X,1,\\
 V_1,V_2\text{ on }H,L,X^2,X,& P\text{ on }T,H,L,X^2,X,\\
 Q\text{ on }T,H,X^4.&
 \end{array}
$$
Here the two monic twelves are $T+V_i$, and
$Z=S((T+V_1)(T+V_2)+P)+Q$. Use the **polynomial** system
$$
        [X^i]\,(Z^3-X^{88} S)=0,\qquad 68\le i\le94 .               \tag{5}
$$
The two higher entries vanish identically. The system is
equivalent to $\sqrt{Z^3/S}=X^{44}+O(X^{15})$ by dividing
the difference of squares by $S$ times the sum of the roots.

Run [mon44_shared.py](mon44_shared.py) with Python and assertions
enabled. It uses only the standard library. The input center
is the displayed integer seed divided by $2^{320}$.
The script evaluates (5) and its 27 derivative columns as
exact fractions. A decimal matrix inverse is used only to
propose a dyadic preconditioner $B_*$ at denominator $2^{128}$.
For $f$ the map (5) and $x_*$ the center, the rational checks give
$$
 \|B_*\|_\infty<2^{40},\quad
 \|I-B_*Df(x_*)\|_\infty<1/4,\quad
 \|B_* f(x_*)\|_\infty<2^{-140}/4 .
$$
The entire cube of radius $2^{-140}$ lies in the unit cube.
For a uniform Hessian bound take the sum of absolute coefficients
in both $X$ and the parameter monomials. $L,H,T$ have bounds
$3,7,21$; each monic twelve has bound $21+7+3+2$.
For $P,Q$ the bounds are $21+7+3+2$ and $21+7+1$.
Thus $Z$ has bound
$11((21+7+3+2)^2+21+7+3+2)+21+7+1$ and degree in the
parameters at most five. Cubing this bound and adding 11,
then multiplying by $15\cdot14$, gives a bound below $2^{52}$
for the summed absolute second derivatives of each row on
the unit cube. In particular the preconditioned derivative
variation is below $1/4$ on the small cube. The fixed point
map $x-B_* f(x)$ is therefore a strict contraction into the
cube. Both $B_*$ and the root differential are invertible.

The guards checked at the center are
$e,h,A,B,\chi,(V_1-V_2)_H,Q_{12}$ with
$$
 r=S_4-H_4,\quad A=(u-d)r-(S_2-H_2),\quad
 B=(v-e)r-(S_1-H_1).
$$
Their absolute values exceed $1/64$. Each has derivative
norm below 256 on the unit cube by the displayed expressions,
so all remain nonzero on the root box. See the
[replay](mon44-shared-replay.txt).

## 3. Every real target and the simultaneous true seven products

Replace $X^{88}$ in (5) by $Y^2$. The implicit function theorem
gives the geometric comparison for all $Y$ near $X^{44}$.
An arbitrary monic centered real $Y$ is sent to that neighborhood
by $Y_q=q^{44}Y(X/q)$ for every sufficiently small $q>0$.
Undo this dilation on each degree-$j$ polynomial by
$q^{-j}P(qX)$. This leaves a true four-product prefix and a
true C output, now with $d=-q^{-2}$. It gives (1) on the
geometric side exactly. All guards persist under the dilation.
Also $K$ grows as a positive constant times $|d|^4$ and
$r=O(|d|^2)$ by their weights.

By §1 the resulting $H,L,S$ have the precise high data of
HIGH-PAIR-44. Take $a_0=0$. Then $\delta=6K>0$ and the
other two head pivots are nonzero since $AB\ne0$:
$L_2=3A,\ L_3=3B,\ AL_3+BL_2=6AB$. Thus the real cubic
construction of HIGH-PAIR-44 §§4,5 gives a genuine seventh
output through row 17 at this **same** $V$.

For prescribed positions $\ell_1,\ell_2$ take opposite signs
of the square roots $A_i^2=\ell_i^2+\delta$ and
$\sigma=-3(\ell_2-\ell_1)/(A_2-A_1)$.
With $z_*=\sigma A_1+3\ell_1$ and
$D_\sigma=(3+\sigma^2)/2$, the additional cubic guard of
HIGH-PAIR-44 §6 is
$$
     \frac{(2z_*+rD_\sigma)z_*}{2j}-D_\sigma/h,\qquad
                         j=-h\delta/4 .
$$
For symmetric positions $z_*=0$, so this is always nonzero.
For any fixed distinct pair, $z_*,D_\sigma$ stay bounded as
$d\to-\infty$, and after multiplication by $h$ the first
term tends to zero whereas $D_\sigma\ge3/2$.
This justifies both quantifiers on the positions.

In (5) the octic and the fifth product were actual registers
up to allowed old terms. The assertion about degree 56 now
follows from (4) of OCTIC-RECOVERY-35 since $Q_{12}\ne0$.

## 4. A stronger simultaneous projection with two independently prescribed targets

There is a stronger alternative to (1), if no advance choice of
positions is required. Let $Y_{\rm geo},Y_{\rm true}$ be any
two centered monic real degree-44 targets with equal entries at
$42,41,39$. Apart from those three equalities the targets are
independent. Then for all sufficiently negative $d$ one can
realize on the same $V$
$$
 \sqrt{Z^3/S}=Y_{\rm geo}+O(X^{15}),\qquad
            Y'=Y_{\rm true}+O(X^9).                               \tag{6}
$$
The true output can independently match $8,4,2,1,0$.
Thus its only unprescribed rows are $9,7,6,5,3$.
Both positions are genuine and distinct. At fixed $d$ the
combined map has independent differentials in all
$27+30=57$ upper coordinates of (6). The degree-56 conclusion
of the theorem still holds. If the two targets agree through
degree 35, in particular for a single target, the octic cross
coefficient of the twenty agrees with $S$ up to a constant
as before. For independent targets the latter assertion is
not required.

Use the certified root of §2 at $d=-1$. For the seven-product
calculation write
$$
 \begin{gathered}
  E_8=(H,L,X^2,X),\quad E_4=(L,X^2,X),\quad
  \mathcal V=(T,H,L,X^2,X,1),\\
  M\in T+\langle E_8\rangle,\quad N\in\langle E_8\rangle,\quad
  R\in H+\langle E_4\rangle,\quad K'\in\langle E_8\rangle,\\
  G=MR-NK'+v_*,\qquad
  F=M^2-N^2+\kappa(R^2-(K')^2)+bG+u_*,\\
  Y'=FG+y_T T,\qquad
          u_*,v_*\in\langle\mathcal V\rangle,\quad \kappa>0 .
 \end{gathered}
$$
The thirty variables are the four successive coefficient
lists on $M,N,R,K'$, the scalars $\kappa,b$,
the lists on $u_*,v_*$ and $y_T$. The products in gates
five and six are $(M\pm\sqrt\kappa R)^2-(N\pm\sqrt\kappa K')^2$.
They differ by $4\sqrt\kappa(G-v_*)$, so they have different
positions. At fixed $H,L$ the three logarithmic drops of
$Y'$ equal $4[H]+3[L]$ identically. The remaining thirty
upper rows are
$$
                          10,\ldots,38,\quad 40.                   \tag{7}
$$

Run [mon44_seven.py](mon44_seven.py) with the first script
beside it, using Python with assertions enabled. See the
[replay](mon44-seven-replay.txt).
The second center is a list of integers divided by $2^{256}$.
Let $g$ be the vector of (7), evaluated with the prefix
variables in the first center $x_*$ and the thirty new
variables at the second center $y_*$. The code checks the
derivatives in $y$ by direct polynomial products, with the
coefficient of $dG$ in $dY'$ equal to $F+bG$ after separating
the other terms of $dF$. In particular the $b$ column uses
$G^2$. The arithmetic for the checks is again rational.
The decimal step proposes a preconditioner $D_*$.

Here are the bounds that account also for variation of the
prefix in the entire cube from §2. The polynomial degrees
in both lists together are at most $4,5,9$ for $G,F,Y'$
respectively. In the absolute coefficient sum use bounds
$33,12,12,12$ for $M,N,R,K'$ and $34$ for either old
combination. Thus with
$$
   g_*=33\cdot12+12^2+34,\quad
   f_*=33^2+12^2+2\cdot12^2+g_*+34,\quad B=f_*g_*+21
$$
we have the bound $B$ for $Y'$. On the cube of norm three
the first and second derivative bounds are
$C_1=9B\,3^8$, $C_2=9\cdot8B\,3^7$.
With $\varepsilon=2^{-140}$ and $\rho=2^{-72}$,
the script verifies
$$
 \begin{aligned}
 \|I-D_*D_y g(x_*,y_*)\|+\|D_*\|C_2\rho &< 1/2,\\
 \|D_*g(x_*,y_*)\|+\|D_*\|C_1\varepsilon &<\rho/4 .
 \end{aligned}
$$
These are maximum norms and induced norms. Both cubes together
fit in the norm-three box and $\kappa>1/16$ throughout the second
cube. Consequently at the **exact** prefix from §2 the map
$y\mapsto y-D_*g(x,y)$ contracts the second cube into itself.
It has a root with invertible differential. This proves the
claim at the monomial comparison without substituting a
rounded approximation to the first root for the prefix.

The combined differential is block triangular. In the top
component the polynomial equations (5) and the comparison
coefficients through 16 differ by an invertible triangular
change by the same difference-of-squares identity. Hence the
inverse function theorem supplies all nearby compatible pairs
of upper targets. Dilate both with the same positive scale
and undo the dilation as in §3. The remaining five old readouts
are freely adjustable. This proves (6). For identical targets
the cross coefficient follows from §1 and HIGH-PAIR-44 (17)–(20),
since those head quantities use only the entries through 35.

## 5. Filling the geometric fifteenth row on both tails

The geometric entries $14,13,12$ in (6) are always free.
Indeed the three low readouts of $Z$ change these entries
by a triangular map with diagonal $3/2$ and have no effect
above. This follows from the derivative
$\tfrac32\sqrt{Z/S}$ in the $Z$ argument, of order twelve.
Terms quadratic in the low changes have negative order.

**Tail theorem.** Fix all the prescribed data of the two
targets in §4 except the two fifteenth entries. Keep the
equalities at $42,41,39$. There are open intervals about
zero and one such that for every sufficiently large positive
or negative $b=(Y_{\rm geo})_{15}$ one can match
$$
 \sqrt{Z^3/S}=Y_{\rm geo}+O(X^{11}),\qquad
                Y'=Y_{\rm true}+O(X^9)                            \tag{8}
$$
whenever $(Y_{\rm true})_{15}/b$ is in either interval.
The five extra true readouts of §4 are again free.
This includes a **single target**, varying its fifteenth
entry while keeping every other entry fixed. It also includes
any fixed compatible second target as $|b|\to\infty$.
Here $d$ is allowed to vary.

At the first monomial root put
$$
            c_*=\tfrac12[X^{67}]\,(Z^3-X^{88}S).
$$
This equals the actual coefficient at 15 in $\sqrt{Z^3/S}$
by the already matched higher entries. The first script
checks $-12/1000<c_*<-11/1000$ including the possible change
from center to root, using the same bound $2^{52}$ for the
first derivative. The second script uses **two** separate
centers with the same prefix box. The first solves §4 and
the second matches $X^{44}+c_*X^{15}$ through degree ten.
For the latter the second center uses the first center's
value of $c_*$ on the right. Its error due to replacing
that value by the actual root value is bounded by
$2^{52}\varepsilon$, or more precisely by the smaller
Hessian majorant from §2 times $\varepsilon$.
The second script includes this error in the center residual
test in both cases. Thus both roots are certified at the
same actual prefix.

In either case restore $d$ as a variable and take the joint
differential from §4 with the geometric fifteenth row added.
Under simultaneous dilation $P(X)\mapsto q^jP(X/q)$ on each
assigned degree $j$, the geometric upper entries through 16
stay zero and its fifteenth entry becomes $q^{29}c_*$.
The derivative at $q=1$ is nonzero. At the second center
the true fifteenth entry also changes, but its change can
be canceled using the thirty independent variations in the
true seven-product block, which have no effect on the
geometric entries. This proves that the combined differential
on the 58 independent upper coordinates is invertible.
The three free geometric readouts can be prescribed afterwards.

For fixed higher data use the real root
$q=(c_*/b)^{1/29}$, of either sign. In the normalized targets
the geometric fifteenth entry is then $c_*$, and the true
fifteenth entry is the prescribed ratio times $c_*$. Every
other fixed nonleading entry tends to zero. Choose the two
ratio intervals small enough that these normalized targets
are in the two inverse neighborhoods supplied by the inverse
function theorem. Undoing the common dilation proves (8).

This argument does not cover an arbitrary bounded middle
range of the fifteenth coefficient with all other data fixed.
It does not prove that all degree-44 targets have a true
seven-product inverse.

## 6. An unconditional geometric mean with a different eighth history

If the comparison on the geometric side is allowed to use a
second actual output in place of the formal $Z^2/S$, the
fifteenth entry can be filled **everywhere**.
For every pair of real targets as in §4, and all sufficiently
negative $d$, there exist true outputs $Z,Y',N$ of costs at
most six, seven and eight with
$$
       \sqrt{ZN}=Y_{\rm geo}+O(X^{11}),\qquad
         Y'=Y_{\rm true}+O(X^9),\qquad
                  N=Z^2/S+O(X^{27}).
$$
The first four spaces are common to all three programs.
The degree-32 and degree-56 outputs also have the same first
five spaces. In particular this applies with both targets
identical. The five additional true readouts of §4 are free.

Start with §4 and write $Z=SB_1+Q$, where $B_1$ is the fifth
product plus an old term. Put $W=[Q/S]_+\in E$,
$R_Q=Q-SW$, so $\deg R_Q\le6$.
For a real scalar $\eta$ take
$$
       N=(B_1+W)\big(S(B_1-W)+2(Q+\eta X^3)\big).
$$
After the fifth gate, use gate six for $X^2 X$, gate seven
for $S(B_1-W)$, and gate eight for the displayed final product.
These are the pivots $2,4,8,12,24,3,32,56$.
This is a different history from 35. Directly,
$$
        N=Z^2/S-R_Q^2/S+2\eta X^3(B_1+W).
$$
The difference between $\sqrt{ZN}$ and $\sqrt{Z^3/S}$
therefore has order at most fifteen with fifteenth coefficient
$\eta$, by multiplication by the sum of the monic roots.
Choose $\eta$ to match the missing entry.

Finally add any $E_2\in\Pi_2$ to $Q$ in both formulas.
The polynomial $W$ is unchanged. The changes in $Z,N$ are
$E_2$ and $2(B_1+W)E_2$, respectively. The first variation
of the square root is
$$
            \frac{N+2Z(B_1+W)}{2\sqrt{ZN}}\,E_2 .
$$
Its multiplier has degree twelve and leading coefficient $3/2$;
all terms of higher variation have degree below twelve.
Thus the three coefficients of $E_2$ fill rows $14,13,12$
triangularly without changing any higher row. The construction
preserves the true seven-product output. This comparison does
not assert that $\sqrt{ZN}$ itself is a polynomial or that the
history-35 program can perform the same fifteenth-row adjustment.
