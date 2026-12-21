# Recovering the six-product C flag and history 35 from the same octic

Use the centered monic model, with
$$
 E=\langle1,X,X^2,X^4\rangle,\qquad V=E+\langle H,T\rangle,
 \quad L=X^4+dX^2+eX,\quad T=HL,\quad S\in H+E.
$$
Here $H,S$ are centered monic octics. The fifth product $A$ is
a product of two monic twelves in $V$, with fifth space
$V_5=V+\mathbb R A$. The continuation at degree 32 has the form
$$
            Z=S(A+P)+Q,\qquad P,Q\in V.                            \tag{1}
$$
At degree 56 use history 35 of [EIGHT-FLAGS](EIGHT-FLAGS.md) and the definition
of the actual last octic $S$ in [SQUARE-35](SQUARE-35.md), including the absorbed
readout. Write $[\,]_+$ for polynomial part at infinity and
$[\,]_{\ge j}$ for all entries of degree at least $j$.

**Results.**

* From either full output and the actual $S$, all five spaces
  are recovered by polynomial operations, even before any local
  inverse branch has been chosen. Only $Z_{\ge11}$ or $N_{\ge35}$
  is needed for this recovery. An explicit test on $S$ specifies
  exactly the C image or the upper history-35 image, respectively.
  It has six free real parameters and includes exceptional
  real product tests.
* Given $Z_{\ge4}$ and $N_{\ge28}$, ask whether both completions
  can use the **same five spaces and same octic**. The octic is
  unique. The two inputs need not satisfy the upper square relation.
  On an explicit guard each missing entry $Z_3,N_{27}$ is unique
  as well. If square matching is required, it is one more equality
  test and the two missing entries obey an affine relation of
  slope two. These are tests of complete C and of projected 35,
  with no presumption that the low 27 rows of a full 35 target
  are attainable. We give the exact further test below.
* The two upper images identified in SQUARE-35 agree **pointwise**
  including the zero difference-readout case. More strongly the
  polynomial part of $Z^2/S$ always costs at most eight products.
  A specific shift of its cubic alone makes the cost at most seven.
  On the usual nonzero difference guard this shifted target also
  admits a history-35 program with the same prefix.

## 1. Forward square and reverse square

The upper formulas need only that $V$ is an actual fourth
space. This includes a normalized twelve made by a quartic
times an octic plus arbitrary old readouts. The normal form
(1) of SQUARE-35 shows that
$$
                  N=SA^2+2A B+\mathcal E,\qquad
       B\in SV+V,\quad \mathcal E\in V^2+SV^2.                    \tag{2}
$$
The same expression holds for proportional final weights by
direct expansion: the two 48s have coefficient sum $S$ and
their operand means lie in $A+V$.
Above degree 26 the space of $\mathcal E$ is spanned by the
images of $AS,AX^4$. These are exactly the two high errors in
SQUARE-35 §2, using only the centered tops. They can be
absorbed in $B$ for the purpose of (2) through degree 27.

For a C output, write $B=SP+Q$. Then
$$
      Z^2/S=SA^2+2AB+B^2/S .
$$
Through row 27 the last term is $SP^2$. Hence for any (2)
we may choose $Z$ at the same $V,V_5,S$ with
$$
                N=Z^2/S+O(X^{26}).                               \tag{3}
$$
Indeed start with $B=SP+Q$ in (2). A change of $B$ by
$\alpha S+\beta X^4$ is allowed and changes $B^2/S$ only
in degrees at most 20. The two coefficients in $2A$ times
this change cancel both errors above 26. In particular the
forced entries $Z_{\ge3}$ are $[\sqrt{NS}]_{\ge3}$ using the
monic Laurent square root. Conversely we construct an exact
upper lift for **every** (1).

If $Q_{12}\ne0$, put
$$
        B_1=A+P,\qquad W=[Q/S]_+\in E,\qquad R_Q=Q-SW .
$$
Then $\deg R_Q\le6$. The two monic products
$$
              (B_1+W)(B_1-W+2Q),\qquad (B_1+W)(B_1-W-2Q)
$$
have difference of degree 36. Multiply their mean by $S$
and add their half-difference to obtain precisely
$$
  N_*=(B_1+W)\big(S(B_1-W)+2Q\big)=Z^2/S-R_Q^2/S.                 \tag{4}
$$
This gives the same first five spaces and actual $S$ in history
35. It agrees through degree five. The same formula can be
computed directly with just two products after the fifth gate,
first $S(B_1-W)$ and then the displayed product. This direct
calculation does not require $Q_{12}\ne0$.

If $Q_{12}=0$, write $Q=q S+vX^4\bmod\Pi_2$ and replace
$B_1$ by $A+P+q$. The required upper output is
$SB_1^2+2vAX^4\bmod\Pi_{26}$. Take the two monic products
$$
            (B_1+T)^2-(T-vS)^2,\qquad
            (B_1-T)^2-(T-vS)^2 .
$$
Each difference of squares is one multiplication. Their
difference $4B_1 T$ has degree 36. Their mean multiplied by
$S$ equals $S B_1^2+2v S^2 T-v^2 S^3$, with precisely the
required upper output by monicity and centering.
This is the proportional-weight case.

These constructions give equality of the projected images with
fixed $V,V_5,S$. For a statement about full degree 56, note
that $[R_Q^2/S]_+$ has degree at most four. Modulo $E$ it is
exactly $2(R_Q)_6(R_Q)_5 X^3$, by centering of $S$.
Equation (4) therefore gives
$$
    [Z^2/S]_+-2(R_Q)_6(R_Q)_5X^3
                    \quad\text{with at most seven products}.
$$
The eighth may compute $X^2 X$, so the unshifted output and
all its translates by $\Pi_4$ cost at most eight. This last
statement allows a different history from 35.

## 2. An octic determines both spaces of interest

For given $S$ use either of the formulas
$$
          J=[Z/S]_+,\qquad\text{or}\qquad J=[\sqrt{N/S}]_+.       \tag{5}
$$
At fixed prefix the corresponding formula always has
$J\equiv A\bmod V$. Indeed in (1), $[Q/S]_+\in E$.
In (3) dividing $\sqrt{NS}-Z=O(X^2)$ by $S$ gives the same
polynomial part. Even the $J$ taken from $N_{\ge28}$ is
unambiguous.

Normalize the twelve modulo $\langle E,S\rangle$ to
$$
          T'=SL+R,\qquad R=r_6 X^6+r_5 X^5+r_3X^3 .              \tag{6}
$$
This is possible since $T-SL=(H-S)L$ has degree at most eight
with no seventh slot. In particular $T'$ generates the same
fourth space. For a product representing $J\bmod V$ we have
$$
       J=S^2(L^2+aL)+2SLR+\text{terms of degree at most 16
                                  with no slot 15}.                \tag{7}
$$
In fact write its two factors as $T'+U_1,T'+U_2$ with
$U_i\in\langle E,S\rangle$. The coefficient on $S$ in
$U_1+U_2$ is $a$. The remaining terms of degree at most 16
are either centered at that degree or have degree at most 14.

The inversion is triangular:
$$
 \begin{aligned}
 d&=J_{22}/2-S_6,\qquad e=J_{21}/2-S_5,\\
 a&=[X^{20}]\,(J-S^2 L^2),\qquad D=J-S^2(L^2+aL),\\
 r_6&=D_{18}/2,\qquad r_5=D_{17}/2,\\
 r_3&=D_{15}/2-(S_6+d)r_5-(S_5+e)r_6 .
 \end{aligned}                                                     \tag{8}
$$
Here $J_j$ means ordinary coefficient. Consequently the third,
fourth and fifth spaces are precisely
$$
       \langle E,S\rangle,\quad
       V=\langle E,S,T'\rangle,\quad V_5=V+\langle J\rangle.
$$
The two earlier spaces are already fixed by centering. Thus
$V$ uses $J$ only through row 15, and $V_5$ only through row
3, since $\Pi_2\subset V$. The target cutoffs for $V$ are
$Z_{\ge23}$ or $N_{\ge47}$ and those for $V_5$ are
$Z_{\ge11}$ or $N_{\ge35}$.

In particular $S$ separates the different five-space-and-octic
candidates on either side, including over the complex numbers.
This is the primitive tuple statement for **spaces and the octic**.
It does not separate all later histories, all ordered input
labels or all coefficient representations. On the C side,
$S=[Z/A]_+$ for any monic representative as in FIFTH-MARK,
since the correction to $AS$ has degree at most twenty.
On the 35 side $S=[N/A^2]_+$ by (2).
Thus the octic and the sequence of spaces through the fifth
gate recover each other at fixed output. Whenever these candidate
sets are finite a general real linear form on the coefficients
of $S$ separates them as well.

## 3. Exact one-sided and joint tests

For one side take the corresponding $J$ in (5) and perform
(8). Check that (6) is a true fourth space, then that $J$
is a true fifth product modulo $V$. For clarity the first
test is the linear image test
$$
 \begin{pmatrix}r_6\\r_5\\r_3\end{pmatrix}
 \in\operatorname{image}
 \begin{pmatrix}
 d-S_6&1&0\\ e-S_5&0&1\\-S_3&e&d
 \end{pmatrix}.                                                   \tag{9}
$$
This is just projected multiplication by $L$ on $X^4,X^2,X$
modulo $S,E$. Indeed any octic $S$ here is available at cost
three up to $E$ by the two-quartic construction of [CUBIC-LINE](CUBIC-LINE.md).
The fourth gate can use $S$ plus these three terms and a
constant, which is immaterial. Equation (9) also works at
$\mathrm{res}(S/L)=0$.

The fifth test can always be used as the real equation
$$
     J-(T'+U_1)(T'+U_2)\in V,\qquad U_i\in\langle S,X^4,X^2,X\rangle .
                                                                    \tag{10}
$$
Dropping constants of the inputs has no effect. On
$\mathrm{res}(S/L)\ne0$ one may recover $H$ by (9) and
use the real square test of [MARKED-CURVE](MARKED-CURVE.md) (2), in the original
$HL,H,L,X^2,X$ basis. Thus on the general locus (10) uses
only linear reduction and a real square check. The equation
itself avoids any assumptions on uniqueness of the labels.

For the final test let $Z^\circ$ be the given $Z$ on the C
side, and $[\sqrt{NS}]_{\ge3}$ on the 35 side. Check
$$
        Z^\circ-SJ\in E+\langle R\rangle .                         \tag{11}
$$
The left side has degree at most seven by construction.
For (1), the possible remainders on division by $S$ are exactly
$E+\langle R\rangle$ by (6), proving necessity. Conversely
if the remainder is $\gamma R+u$, $u\in E$, use
$$
    Z^\circ=S(J-\gamma L)+(\gamma T'+u).
$$
This is (1) since $J\equiv A\bmod V$. It realizes any three
unprescribed low rows as well. The forward constructions of
§1 give precisely the upper image through 27 of history 35.
In particular no failure of a selected general sign formula
is needed to reject all labels at a singular prefix.

Only six free real parameters are needed to search for $S$.
Use $d,e,S_4,S_2,S_1,S_0$, recovering $S_6,S_5,S_3$ from
$$
 [Z]=3[S]+2[L]\quad\text{or}\quad [N]=5[S]+4[L].
$$
These are the three logarithmic drops $2,3,5$ used in
FIFTH-MARK. For instance $[L]=(d,e,-de)$ and
$[S]=(S_6,S_5,S_3-S_6 S_5)$. Equations (1),(2) give the
identities by the centered corrections. All upper data
required above are retained. This is a six-parameter existence
test on the ordinary open set; at exceptional points (9)–(11)
remain exact with (10) interpreted literally.

When only $Z_{\ge4}$ or $N_{\ge28}$ is specified, still use
the same $J$. Test (11) first in rows $7,6,5$:
$$
  (Z^\circ-SJ)_7=0,\qquad
  ((Z^\circ-SJ)_6,(Z^\circ-SJ)_5)=\gamma(r_6,r_5).
$$
On the 35 side $Z^\circ$ here uses the available rows $32$
down to 4 of the square root. The remaining row is
$$
                 Z^\circ_3=(SJ)_3+\gamma r_3.                     \tag{12}
$$
Thus if $(r_6,r_5)\ne(0,0)$ the missing entry is unique,
on the 35 side using that the dependence of
$[\sqrt{NS}]_3$ on $N_{27}$ has slope $1/2$.
If $r_6=r_5=0$ the two tested entries must vanish.
Then (12) fixes the entry when $r_3=0$ and permits all
real values when $r_3\ne0$. These statements include the
zero difference-readout construction.

For the **joint** test with the same first five spaces and
the same $S$, even without requiring (3), first put
$$
                       S=[Z^2/N]_+ .                              \tag{13}
$$
This is necessary since (1),(2) give
$\deg(Z^2-NS)\le52<56$, allowing different choices of
the corrections in the two equations. Formula (13) uses
only $Z_{\ge24},N_{\ge48}$.
Perform the two one-sided tests at this $S$ and require that
the resulting fourth and fifth spaces coincide. This is also
sufficient by the preceding constructions. The fifth product
can be chosen literally the same by absorbing a difference in
$V$ in the later operands. This determines all admissible
pairs $(Z_3,N_{27})$, with at most one pair whenever the
guard above holds. In particular the compatible pairs can be
tested without a root search over the octics. If the stronger
square matching (3) is wanted, check agreement through 28 first
and then impose
$$
             N_{27}=[X^{27}]\big((Z_{\ge4})^2/S\big)+2Z_3 .
$$
Equivalently require $Z^\circ_3=Z_3$ with the same upper square
root. The two one-sided tests then agree.

For a **full** $N$ at a recovered candidate, the real residual
test of SQUARE-35 (8),(9), equivalently the three choices of
[THREE-35](THREE-35.md) on the ordinary guards, is still required. If the
lower rows are exceptional one can instead use the following
direct exact equation with no division by the difference
readout. Write $P_i=(A+p_i)^2-d_i^2$ with $p_i,d_i\in V$.
Require
$$
 N-S(\eta P_1+(1-\eta)P_2)-\zeta(P_1-P_2)
                   \in V+SV+\langle A,SA\rangle,\qquad
        (p_1-p_2)_{12}\ne0                                      \tag{14}
$$
for real $\eta,\zeta,p_i,d_i$. The 36 condition is exactly
the displayed nonzero entry. This is necessary and sufficient
by inserting the old terms in the last input and readout,
including $\zeta=0$. No assertion about all 32 histories is
implicit in this single-history criterion.

## 4. Even the fourth space separates the regular candidates

There is a converse to (8) requiring only the fourth space.
Use either $(Y,r)=(Z,2)$ or $(Y,r)=(N,4)$, with $Z_{\ge4}$
or $N_{\ge28}$ given. Recover the centered $L$ and the
constant-free representative $H$ with $T=HL\in V$.
Indeed the upper degrees of a monic twelve in $V$ determine
$d,e$ after the reduced octic is known, and the omitted three
low entries of $H$ are determined by (9) if $h=\mathrm{res}(H/L)$
is nonzero. Use $a$ of (7); changing a twelve by an octic may
change this scalar, and in the present section $a$ always refers
to the representative **$T=HL$** and the coefficient on $TH$.
Then
$$
            \frac{Y}{T^r}=S+\frac r2 a\,\frac S L+
                 \text{a constant}+O(X^{-2}).                     \tag{15}
$$
In fact $A=T^2+aTH+$ a term of degree at most sixteen with
missing fifteenth slot. In (1) and (2) the corrections
$SP+Q$ or $2AB+\mathcal E$ enter only at order $-4$
after division by $T^r$. The additional degree-zero terms
in (15) are centered. Thus
$$
 a=\frac{2\mathrm{res}(Y/T^r)}{rh},\qquad
 S^\circ=S-S_0=[Y/T^r]_{>0}-\tfrac r2 a\psi,\qquad
                   \psi=X^4+(H_6-d)X^2+(H_5-e)X .                 \tag{16}
$$
Here $[S/L]_{>0}=\psi$ and $\mathrm{res}(S/L)=h$.

For the constant let $J(b)$ be (5) with $S=S^\circ+b$.
An actual candidate satisfies
$\mathrm{res}(J(b)/H)=0$ by $J\equiv A\bmod V$ and $T=HL$.
The left side is affine in $b$, since its second derivative
uses a centered Laurent series of order zero. Its slope is
$$
        -\frac2r\,\mathrm{res}\big(T^2/(HS)\big)
                      =-\frac2r\,\mathrm{res}(LR/S).               \tag{17}
$$
Indeed differentiation gives $-2\mathrm{res}(J(b)/(HS))/r$
and through degree 15 one has $J(b)=T^2+aTH$ with a possible
centered degree-sixteen correction. For actual candidates
this follows at once from the fifth product. For every trial
constant compatible with (16) it follows by varying $b$,
which changes $J(b)$ only by a centered polynomial of degree
at most sixteen. Equivalently the derivative is evaluated
directly before testing the fifth product. The $aTH$ term
has zero contribution since $\mathrm{res}(T/S)=0$.
For the last equality in (17) use $T/H=L$ and (6).
The slope does not depend on $b$.

These are genuine open guards. For instance $H=X^8+X^6+X^3$,
$L=X^4$, $S=H+X$ give $h=1$, $R=-X^5$ and
$\mathrm{res}(LR/S)=1$. Together with the general pivot
$(r_6,r_5)\ne(0,0)$, the argument proves the following:

* At a fixed regular $V$ and fixed $Z_{\ge4}$, every
  continuation in C has the **same cubic**, same last octic
  and same fifth space.
* At a fixed regular $V$ and fixed $N_{\ge28}$, every
  continuation in history 35 has the **same row 27**, same
  last octic and same fifth space. Only the possible lower
  continuation still varies.

The guards constrain the candidate. They hold simultaneously
for every candidate over a general $Z_{\ge3}$ or general
$N_{\ge27}$ by the square-dimensional parameter counts for C
and SQUARE-35. Dropping an additional output row before imposing
the guards would not give that dimension argument.

## 5. Comparison with the other dominant histories

See also [the all-history projection theorem](PREFIX-56.md).

Use the full 32 dominant histories of EIGHT-FLAGS.
For general $N_{\ge4}$ and any prescribed finite list of
fourth spaces, a history different from 35 can hit a member
of this list for only finitely many cubic coefficients.
The list may depend on these fixed coefficients. It can for
instance be the list at any fixed general C target, or at
finitely many such targets. The other three old readouts in
$\Pi_2$ may be prescribed independently.

Here is the differential justification using [prefix_56.py](prefix_56.py).
Its matrix of prefix derivatives uses ambient generator
derivatives reduced modulo the current space. It detects the
differential of the Grassmannian point because the normalized
generators give a basis and the pivot block is invertible.
At full output rank this derivative factors generically through
the output differential, by generic finiteness of the flags
over the output. Thus one nonzero value of the derivative in
the $X^3$ direction suffices for generic nonvanishing on each
irreducible ordered chart. The script finds such values for
every other dominant history. In particular it is the positive
**rank** in its cubic column collection that is needed here,
not a claim that a single tangent vector has that many
independent entries. Full rank and a nonzero entry are certified
by nonzero minors modulo 1009. Translation to the centered slice
is harmless, since a translated cubic differs from a cubic by
$\Pi_2$, and those three directions are pure readouts.
The same applies to a nonzero output rescaling.

For the quantifier on all candidates, take the closure of the
joint incidence of output and fourth space in the relevant
chart. It is irreducible, has generic relative dimension zero,
and after excluding a proper target locus all its branches are
regular and have the cubic nonvanishing. This follows by
generic smoothness and by discarding the projection of the
proper closed bad subset of this equal-dimensional incidence.
The generic line in the cubic direction meets the exception
in only finitely many points. An infinite set of hits on the
fixed list would give a real interval and a locally constant
prefix branch there, impossible by the derivative.
The nondominant histories can contribute only at finitely
many points of the same general line as well.

History 35 has only finitely many candidates over a general
$N_{\ge27}$, independently of all lower coefficients, and the
whole five-space flag is constant on each regular local inverse
as the cubic varies. Hence whenever an eight-gate continuation
hits one of the prescribed fourth spaces for infinitely many
cubic values, one such history-35 flag works on an open interval.
There is no assertion that one real branch covers the entire line.
For that flag the reconstructed C output modulo $\Pi_2$ is
fixed, and agrees with a prescribed C target in the stronger
sense of (3) exactly by the preceding tests. Equality of fourth
spaces alone does not imply the square relation.
