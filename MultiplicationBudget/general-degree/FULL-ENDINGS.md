# All seven continuations of the degree-44 space at 56

Use the real centered monic model. Fix the space $W$ after the
first six products of the dominant degree-44 history. It must be
supplied by actual real products. We are allowed to change every
representative in $W$. We want **all coefficients** of a prescribed
degree-56 polynomial $Y$, with just two more products.

**Theorem.** Off a proper algebraic exceptional set of targets, for
every such prefix, all seven possible continuations have an exact
conditional inverse using linear algebra and real quadratic tests.
There is no remaining continuous search in the last two gates. A
successful reconstruction works even on an exceptional target.
Failure of a required rank guard without a genericity assumption
gives no conclusion for that choice.

| History in [EIGHT-FLAGS](EIGHT-FLAGS.md) | Possible nonlinear choice | Subsequent reconstruction |
|---|---|---|
| 38 | an unordered pair of roots | one ten-column solve |
| 41 | the same roots, in either order | two projections and four linear unknowns |
| 39, 40, 42 | one of two roots | two projections and a linear membership test |
| 43, 44 | sign of one square coefficient | two projections of the mean, then linear recovery up to exchange |

The roots and signs must be taken over the reals. The two tests at
the top of the table have the common discriminant of
[SEVEN-ENDINGS](SEVEN-ENDINGS.md). Its formula (5) relates this
discriminant to the one for 39, 40 and 42 by the minimum of the
degree-44 pencil's first square coordinate. The tests here keep
that distinction all the way to the constant term.

In each history at most **21 real parameters** need to vary at a
fixed general target. At 39, 40 and 42 the bound improves to
**18 parameters**, shared with the seven-gate problem by
[the residue recovery theorem](HEAD-RECOVERY.md).
This does not show that such a prefix exists. The other 25 dominant
histories at 56 need not have this prefix. The result neither proves
$d(8)=56$ nor assumes $d(7)=44$.

## 1. Spaces and a linear recovery principle

We keep the notation of [SEVEN-ENDINGS](SEVEN-ENDINGS.md):
$$
 E=\langle1,X,X^2,X^4\rangle,\quad L=X^4+dX^2+eX,\quad T=HL,
 \quad V=E+\langle H,T\rangle,\quad W=V+\langle P,G\rangle,
$$
where $H,P,G$ are monic of degrees 8, 24, 20 with missing next
coefficients, and $h=\mathrm{res}(H/L)\ne0$.
The data can be recovered from the actual $W$. Take monic
representatives $H_0,T_0$ at degrees 8 and 12. Then
$L=[T_0/H_0]_{>0}$, unchanged by the lower representatives.
Starting with $H_0(0)=0$, correct $H_0$ by an element of $E^+$
to get $HL\in W\cap\Pi_{12}$. The linear map on the three
low rows is the one in SEVEN-ENDINGS §1 with determinant $-h$.
The constant of $H$ can always be removed this way by a free
readout, and $h$ depends only on the unchanged rows of the octic.
Use $U=V\cap X\mathbb R[X]$. Multiplying two spaces means taking
the linear span of the products. Write $\Pi_k$ for polynomials of
degree at most $k$. In particular $W\subset V^2$. We have
$$
 \begin{split}
 V^2&=\Pi_6+H\Pi_6+\langle H^2,HT,T^2\rangle,\\
 V^3&=\Pi_{26}+\langle H^2T,HT^2,T^3\rangle,\\
 V^4&=\Pi_{38}+\langle H^2T^2,HT^3,T^4\rangle.                    \tag{1}
 \end{split}
$$
All sums on each line are direct. The first is
[PENCIL-44 §1](PENCIL-44.md). For the second, products with $E$
give $\Pi_{10}$ and $H\Pi_{10}$. Products with $H,T$ also give
$H^2(\Pi_6+L\Pi_6)=H^2\Pi_{10}$. These span $\Pi_{26}$ by
their leading degrees. Above degree 26 the only possible heads
are the displayed three, with $X^4T^2-H^2T$ of degree at most
26. For the third, $\Pi_{26}+T\Pi_{26}=\Pi_{38}$, and the
same calculation applies, using $X^4T^3-H^2T^2\in\Pi_{38}$.
These arguments also give
$$
 V^k=\Pi_{12k-10}+
       \langle H^2T^{k-2},HT^{k-1},T^k\rangle\qquad(k\ge3).
$$

The following principle is useful beyond these budgets. For a
quadratic expression $F$ on an affine space $x+S$, write
$F(x+s)=F(x)+D_xs+B(s,s)$. To match $Y$ modulo a known space
$J$, solve the **linear** equation
$$
       D_xs\equiv Y-F(x)\pmod{J+\langle B(S,S)\rangle}.           \tag{2}
$$
Retain its entire affine solution space and repeat at any point
of it. Every exact solution survives. In finding the next kernel
the choice of that point does not matter: changing it by $v$ in
the remaining linear space changes the derivative there by
$2B(v,\cdot)$, which the next projection discards. The same is
true if a fixed larger space containing the discarded terms is
used. Stop when the residual data are linearly recoverable, then
test the **original** equation. Projection by itself proves no
sufficiency.

We give the ranks used below with their upper bounds. Their
attainment and generic quantifiers are justified in §6.

## 2. Three orders of degrees 24, 20 and 12

First take the second mixed group in SEVEN-ENDINGS. For each
permitted root $\alpha$ in its equation (3) set $A=P+\alpha G$,
$B=G$. Interchange $A,B$ at row 42, so $B$ denotes the last
old factor there. We will use an actual monic degree-12 operand
$D=T+J$, $J\in E+\langle H\rangle$.

All required outputs have one of the following forms:
$$
\begin{array}{ll}
39& D\big((A+u)(B+v)+w_1\big)+w_0,\\
40,42&(B+v)\big(D(A+u)+\kappa B+w\big)+w_0 .
\end{array}                                                        \tag{3}
$$
Here $u,w\in U$, $v\in U$ at 39 and $v\in V$ at 40 and 42,
$w_0,w_1\in W$. For 39 absorb the two inner constants into
$w_1$ and the readout on the new product into the constant of
$D$. At 40 and 42 the inner correction is in $W$. Its coefficient
along $A$ can be absorbed in the constant of $D$, adjusting the
part in $V$ accordingly. A constant in that correction is absorbed
by $w_0$, as is the change caused by removing the constant of $w$
after removing that of $u$. The readout on the new product
shifts the constant of $v$. These changes are reversible as
statements about the possible outputs.

The upper test (4) of SEVEN-ENDINGS determines $D$ modulo
$\langle L,1\rangle$: solve
$$
          [S-D(1+\alpha K)]_+\in\langle L,1\rangle,
          \qquad S=Y/(PG),\quad K=G/P .
$$
The coefficient of $H$ in $J$ is fixed at row 8, and varying
the part of $J$ in $E$ changes the left side by that variation
up to a constant. Write $D=D_*+l L+c$. In (3) all terms other
than $DAB$ belong to $V^4$. Thus
$$
           Y-D_*AB\equiv l LAB\pmod{V^4}
$$
determines $l$ by a nonzero column. Put $D'=D_*+lL$ and let
$v^+$ denote $v$ without its constant. Modulo $V^3$ we obtain
$$
    Y-D'AB\equiv cAB+\kappa B^2+D'(Av^++Bu).                     \tag{4}
$$
Omit the $\kappa$ term at 39. The columns have full rank
11 or 12 respectively, so all displayed unknowns are recovered.

At 39 the remaining test is
$Y-D(A+u)(B+v)\in W+DW$. At 40 and 42 put $Z=D(A+u)+\kappa B$.
The remaining test is
$$
       Y-(B+v^+) Z\in W+\langle Z\rangle+(B+v^+)U .
$$
Indeed the coefficient on $Z$ supplies the missing constant of
$v$ and the term from its product with $w$ belongs to $W$.
These are exact linear tests.

## 3. The orders 38 and 41

Use (2) of SEVEN-ENDINGS to find $D_0\in H+E^+$, $t,u_0$ and
$\lambda,\mu$. Take the two real roots $\alpha,\beta$ with
sum $t$ and product $u_0$. Put
$$
         A=P+\alpha G,\qquad B=P+\beta G,\qquad D=D_0+\lambda .
$$
Assume distinct roots and try both orders at 41.
The complete forms are (3) again, using its first line at 38
and its second at 41 **with $\kappa G$ in place of $\kappa B$**.
For the latter change, the inner correction along $P$ is absorbed
into the constant of $D$ and the remaining degree-20 term is free.
In either form the scalar $\lambda$ is exactly that constant:
after division by $PG$ it contributes $\lambda R$ up to a
constant and terms below the window, where $R=P/G$. All other
correction terms contribute only a constant or lower terms.
These observations also give the converse implementations.

At 38, projecting $Y-DAB$ modulo $W+D V^2$ leaves just the
ten columns $D(Av+Bu)$, with $u,v\in U$. The modulus has
dimension at most 24, since $D$ is in both summands. It has
dimension 24 and the ten columns are independent generically.
Use the final test of 39.

At 41 we use two more spaces,
$$
  I=\Pi_{34}+\langle T^3,DHT^2,DT^3\rangle,\qquad
  J=\Pi_{22}+\langle T^2,DHT,DT^2\rangle.
$$
By (1), $I$ contains $V^3+D V^3$, and $J$ contains $V^2+D V^2$.
In the first inclusion $DH^2T$ and $T^3$ agree above row 34.
In the second $DH^2$ and $T^2$ agree above row 22.
Modulo $I$ only $\kappa BG$ remains in $Y-DAB$, with nonzero
column. Then solve
$$
   Y-DAB-\kappa BG\equiv
       (DA+\kappa G)v+DBu+Bw\pmod J .                             \tag{5}
$$
These 16 columns with $v\in V$, $u,w\in U$ belong to $I$,
so the rank is at most $38-26=12$. It reaches 12.

Write the solution as any base point plus four unknown variations
$(\dot v,\dot u,\dot w)$. The only quadratic residual is
$\dot v(D\dot u+\dot w)$. Modulo $W+DV$ its span has dimension
at most three. Indeed the kernel in (5) contains two independent
directions, a constant change of $v$ and the change of $w$ by
$D-D(0)$. The polarized terms with either direction belong to
$W+DV$. For the second direction this uses $\dot v\in V$.
Only a quadratic on two variables remains. The space $W+DV$
has dimension at most $8+6-1=13$. Generically the bounds 13 and
three are attained, and projecting away both spaces leaves
four independent linear columns by (2). Solve and test the
original residual modulo $W$. This recovers all candidates.

## 4. Recovering the degree-28 product type at 43 and 44

At these two indices (the **history numbers**, both with output
degree 56), write
$$
        Y=M^2-N^2+w,\quad M\in AD+S_D,\quad
        S_D=W+DV,\quad N\in W\cap X\mathbb R[X],\quad w\in W.       \tag{6}
$$
At 43 take $A=P+aG$ and $D=\phi\in X^4+\langle X^2,X\rangle$.
At 44 take $A=G$ and $D=H+f$ with $f\in E^+$. Constants of $D$
can be removed by a readout. The mean and half-difference of the
last factors and the absorption of the readout on the degree-28
product give (6). In particular removing the constant from $N$
only changes $w$. Conversely $M=(A+u)D+v$ with $u\in V,v\in W$,
so one product supplies the mean and one more gives $(M+N)(M-N)$.

We need $A,D$ first. Use the linear upper test of
[SEVEN-ENDINGS §3](SEVEN-ENDINGS.md) with
$Z=\sqrt{Y}/P,\ K=G/P$. At 43, $\phi=[Z]_{>0}$. The slots
$-2,-3$ of $Z$ give $a$ from those of $\phi K$, namely
$\phi_2-d,\phi_1-e$, generically not both zero.

At 44 the upper test uses $C=a_0+(H+f)K$ allowing a constant
in $f$ at this step. The positive slots are checked first.
Write $R_0=[P/G]_+=L+c$. Rows $-2,-3$ and the constant in $C$
determine its parameters up to addition to $C$ of
$$
                  bK+j(R_0K-1).
$$
Indeed $K$ has leading exponent $-4$ with next entry zero,
$R_0K-1$ has degree at most $-6$, and $X^2K,XK$ give
unit pivots. Put $C_*$ equal to any particular solution.
Use rows $-2,-3,-5$ of $Y/P^2-C^2$, which must vanish by the
same upper test. These equations are linear in $b,j$ because
the changes have degree at most $-4$. Their two columns are
independent generically. They give $f$, whose constant can now
be dropped, giving $D$ in (6).

## 5. Recovering the complete mean and the real square

Apply (2) to the mean in (6), with nuisance space $W^2$.
Start with $M_0=AD$ and the 13-dimensional space $S_0=S_D$.
The first projection discards $W^2+S_0^2=S_0^2$. The second
uses $W^2+S_1^2$, with $S_1$ the first remaining kernel and
$M_1$ any first solution. The ranks are
$$
\begin{array}{c|c|c|c|c}
  &\dim S_0^2&\dim S_1&\dim(W^2+S_1^2)&\dim S_2\\ \hline
 43&38&7&32&1\\
 44&40&7&32&1
\end{array}
$$
Here are the bounds justifying the generic use of the table.

* At 43 write $B=D-L\in\langle X^2,X\rangle$. Then
  $S_0\subset\Pi_6+\langle H,HB,T,DT,G,P\rangle$ with equality
  at dimension 13. There are then consecutive intervals of
  leading degrees through 30 in its square, from multiplying
  $\Pi_6$ by $\Pi_6,H,T,DT,G,P$. In its square all products above 30 lie
  modulo $\Pi_{30}$ in the span of
  $P^2,PG,G^2,PDT,PT,PHB,PH$.
  In fact all centered degree-32 products agree there after
  normalization, and
  $GDT-PT-PHB=D(GT-PH)$ has degree at most 32 and zero row
  31. This gives $31+7=38$. When attained, the square contains
  $\Pi_{30}$, as well as pivots at 32 and $32+\deg B$ from $PH,PHB$. These are distinct,
  since dimension 13 requires $B\ne0$.
* At 44, $S_0$ is spanned by $P,G,DH,DT-G$ and elements of
  degree at most 12 with no row 11. The first two have degrees
  24 and 20. Both $DH,DT-G$ have degree at most 16 and zero
  row 15. Modulo $\Pi_{34}$ the square lies in the span of
  $P^2,PG,G^2,P(DT-G),PT$. All products of degree at most 36
  have zero row 35 in this comparison, and $G^2-PDH$ also
  has degree at most 36 with zero row 35. The latter follows
  from $G=TH+O(X^{16})$, $P=T^2+O(X^{20})$, with the next
  slots of both corrections missing. This proves $35+5=40$.
  At equality the square contains $\Pi_{34}$.
* Always $V\subset S_1$, since $AD v\in W(DV)$ for $v\in V$.
  At 43, $AD\Pi_6$ lies in $\Pi_{34}$, with at most two rows
  left after reduction by $S_0^2$. This gives at least five
  dimensions of $S_1$ inside $\Pi_6$, including its four
  dimensions of $E$. At 44, $DL-T-f_4 H=fL-f_4H$ is in
  $S_0\cap\Pi_6$ and generically outside $E$.
  Its product with $AD$ belongs to $\Pi_{34}$.
  Thus in both cases $\dim S_1\ge7$, and at equality
  $S_1=V+\langle v_*\rangle$ with $\deg v_*\le6$.
* $W^2$ has dimension at most $17+10+3=30$ by (1), using
  $PU,GU,P^2,PG,G^2$. Products $v_*E,v_*^2$ in $\Pi_{14}$
  add at most one dimension because $V^2$ contains
  $\Pi_6+H\Pi_6$. Also $v_*H\in V^2$, leaving just $v_*T$.
  This gives the bound 32. A constant change always remains,
  since $M_1\in W^2$. The six independent columns after
  the second projection leave exactly this change.

Write $M=M_*+c$ with $M_*$ now known. To finish, write
$N=aP+bG+v$ using representatives $P,G$ of zero constant
and $v\in U$. Project
$$
                M_*^2-Y\equiv a^2 P^2+2ab PG+b^2G^2
                 \pmod{V^2+PU+GU}.
$$
The ten columns $PU,GU$ modulo $V^2$ and the three further
columns are independent by the rank 30. Require a real
rank-one positive square with $a\ne0$ and take either global
sign. Put $N_*=aP+bG$. Now
$$
                Y-M_*^2+N_*^2\equiv 2cM_*-2N_*v\pmod{V^2}.       \tag{7}
$$
The six columns are independent generically. Indeed $M_*$
is $AD$ modulo $W+V^2$, and the $P,G$ coefficients of $A$
and $N_*$ are generically nonproportional. Solve and check
the residual in (6) modulo $W$. Reversing the choice of sign
simply negates $v$ and $N$ together, with the same product.

## 6. Checkable ranks and quantifiers

[full_endings.py](full_endings.py) obtains $H,L,T$ and two
representatives from [inverse_jet.py](inverse_jet.py) at
`newpoint(43)`, then reduces $G$ by $V$, and $P$ by $G,V$.
It checks the ranks modulo 1009 by ordinary column elimination.
The result certifies nonzero minors in characteristic zero.
All matrices with columns in polynomial spaces have just 57
coefficient rows. Bases for successive kernels are computed on
nonzero pivot minors. The bounds above imply that the displayed
kernel dimensions, and the rational calculations on such minors,
persist on a dense open set. At each step a rank tested at an
actual solution can be used at any particular intermediate
solution by (2). [Exact replay](full-endings-replay.txt).

In the samples take $A=P+3G,B=P+9G$ for the first group and
$D=H+X^4+X^2+X+1$. At 41 use $\kappa=17$ and the three lists
in the order $v,u,w$ given by `newpoint(16,seed=6)`.
For the second group take the higher operand $P+3G$ and
$D=T+H+X^2+X+33L$. At the square steps take $D=X^4+X^2+X$
or $D=H+X^4+X^2+X$. The two columns of the second head test
have rank two in the example with mean $DG+23P+11G$.
The projected columns do not depend on those two lower
coefficients. The $11G$ term changes $C$ by $11K$ of degree
$-4$. The $23P$ term adds a constant, and $K$ has zero entries
at $-2,-3,-5$ while $R_0K-1$ starts at $-6$. The mean rank checks use `newpoint(13,seed=4)`
on the list $W,D U$. All choices are allowed by the real
charts. Each open condition may use a different witness within
one irreducible chart.

For clarity, the six-product prefix has 24 ordered parameters
before a finite exchange ambiguity. There are eight for $H,L$
and eight for each product. The nonzero difference at degree 20
and $h\ne0$ are open conditions. Use reduced monic $P,G$ to
avoid any further freedom there. At 38 and 39 the two products
use $D$ (four or five coordinates), the higher shifts by $G$
(two or one coordinates), and two lists of five, plus old
readouts $w_0,w_1$ with one overlapping line $\langle D\rangle$
in $W\cap DW$ at least. The resulting parameter bound is
$6+10+15=31$. At 40, 41 and 42 the corresponding bound is
$6+1+5+6+5+8=31$. At 43 and 44 it is $3+13+7+8=31$.
All normalized sources are rational on open sets. The free
constants and the single overlap in the first case can be
removed by choosing a fixed complement to the constant in
$w_1$. The 55 parameters match the centered target dimension.
Each of the seven histories is dominant by
[EIGHT-FLAGS](EIGHT-FLAGS.md), so deleting any proper
algebraic subset of any source loses at most a proper algebraic
subset of targets. This includes rank failures and exceptional
discriminants. All reconstructions end in an explicit polynomial
identity with real inputs.

For the parameter counts in the theorem see
[HEAD-RECOVERY](HEAD-RECOVERY.md). These use the raw product
representatives first. Once the prefix is obtained, reduce its
representatives as above and start the tests with those fixed
representatives. The rank assertions concern these latter tests.
For general $Y$ every actual inverse passes the guards. Other trial
roots need not pass. Discard a failed guard only for that trial
and try every admissible order and root. No continuous selection
of an inverse over the target space is needed.
