# One residue recovers four entries at three product budgets

At degrees 32, 44 and 56 the first four products can supply
$$
 E=\langle 1,X,X^2,X^4\rangle,\quad L=X^4+dX^2+eX,\quad
 H=X^8+AX^6+BX^5+H_4X^4+\chi X^3+H_2X^2+H_1X,\quad T=HL,
$$
with $V=E+\langle H,T\rangle$ and $V_8=E+\langle H\rangle$.
A superscript $+$ on a space removes the constant. Use
$h=\mathrm{res}(H/L)=\chi-Ae-Bd+2de$, the coefficient of
$X^{-1}$ at infinity. All targets in this note are centered
monic. The guard $h\ne0$ is legitimate on general inverses by
[PENCIL-44](PENCIL-44.md) and the dimension counts below.

**Theorem.** The following counts bound the number of real scalars
which have to be selected before applying explicit arithmetic, linear
algebra and real quadratic tests. All coefficients of the prescribed
target are tested. We only count branches of the indicated types.

| Target | Endings | Real choices in the test here |
|---|---|---:|
| 32 | B and C together | 12, identical leading calculation |
| 44 | unique dominant history | 18 |
| 56 | 39, 40, 42 | the same 18 as at 44 |
| 56 | 38, 41, 43, 44 | at most 21 |

A general target is attainable in the specified histories exactly
when some choices pass. No universal existence of passing choices
is assumed. At exceptional targets the final tests give sufficient
conditions. The six- and seven-product counts here are deliberately
for a **shared computation** with small matrices. The
[five-choice](CONDITIONED-TAIL.md) and [six-choice](SIX-CHOICES.md)
tests already give fewer scalars for these two individual budgets.

## 1. The triangular calculation

Let $[C]$ denote the three logarithmic drops $2,3,5$ of a monic
centered polynomial $C$ as in [SEVEN-ENDINGS](SEVEN-ENDINGS.md).
They add under products. In particular
$$
              [H]=(A,B,\chi-AB),\qquad [L]=(d,e,-de).
$$
A centered correction starting at drop four and missing drop
five leaves these entries unchanged. Once $L$ is prescribed, a
known triple $[H]$ therefore fixes the octic outside
$\langle X^4,X^2,X\rangle$.

Here is the additional rule. For an expression of degree $r$ with
main term $H^p L^q$, suppose the dependence on the three remaining
octic coefficients and a scalar $b$ in the four ordinary drops
$$
                            4,\ 6,\ 7,\ 9                         \tag{1}
$$
is given by
$$
           p H^{p-1} L^q\,\delta H + b H^p L^{q-1},\qquad
               \delta H=H_4X^4+H_2X^2+H_1X.                       \tag{2}
$$
The $H$ on the right can use zero for these three entries.
Other contributions to these rows must be subtracted first.
In row order (1) take the coefficient of the expression divided
by $H^{p-1}L^q$ at exponents $4,2,1,-1$. This change of rows is
unit triangular: the missing drop five is zero for the variation,
and there is no drop one in the reciprocal. In particular the
unobserved drop eight cannot enter the last equation. The resulting
coefficient matrix is that of
$$
                         p\,\delta H+b H/L .
$$
The last row gives $bh$, after which the other three entries
are immediate. Thus the absolute determinant is $p^3|h|$.

The identities in (2) will be used only at the four stated drops.
For example, varying a product of leading powers to second order
in a missing octic coefficient costs at least eight drops and
cannot contribute at drop nine because all factors are centered.
The same is true of a variation of a term that already starts
four drops below the leading term, when its coefficients are
fixed. More explicitly, after stripping off the leading monomial
use $z=1/X$. The shifts of $H$ start at $z^4$ with no $z^5$.
A product of two such shifts, or of either with any series of
order at least four with no fifth entry, has zero entries in
(1). Lower terms of the multiplier $H^{p-1}L^q$ at drops two,
three and five are fixed. These observations apply to the
specified normalizations, not to arbitrary parameters depending
on the unknown coefficients.

## 2. A common 18-dimensional calculation at 44 and 56

Choose $d,e$ and sixteen coefficients for two products
$$
  P=(T+U_1)(T+U_2),\qquad P'=(T+U_3)(T+U_4),\qquad
  G=(P'-P)/\delta ,
$$
where each $U_i$ uses the four entries $H,X^4,X^2,X$.
The nonzero $\delta=[X^{20}]\,(P'-P)$ is just the difference
of sums of coefficients on $H$ and is already known.
The products are genuine for every real octic. These are the
raw representatives prior to any row reduction. Put
$W=V+\langle P,G\rangle$.

At 44 write the actual output as
$$
            Y=(P+bG+u)(G+v)+w,\qquad u,v,w\in V .                \tag{3}
$$
At 56 take the three orders 39, 40 and 42 of
[FULL-ENDINGS](FULL-ENDINGS.md). The three main operands are
$P+\alpha G+u$, $G+v$ and $T+jH+f$, with $u,v\in V$,
$f\in E$, along with the possible lower readouts described there.
Use $b=\alpha+j$ at this step. The three logarithmic drops are
respectively
$$
                [Y]=4[H]+3[L],\qquad [Y]=5[H]+4[L].
$$
They give $A,B,\chi$ directly in both cases.

In (1) the expression at 44 is $PG+bG^2$; the corrections in
(3) have degree at most 36 with zero row 35. At 56 it is
$$
               PGT+\alpha G^2T+jPGH .
$$
All omitted terms have degree at most 48 with zero row 47.
This includes a correction from the intermediate product and
any allowed readout. The two shifted terms have the same leading
rows at their own drops $0,2,3,5$. In fact
$$
           P=T^2+O(X^{20}),\qquad G=TH+O(X^{16})
$$
and the corrections miss rows 19 and 15. Their coefficients,
when expanded as sums of products of $H,L$ and elements of $E$,
are fixed by the sixteen choices and $\delta$. Hence the three
unknown octic entries contribute only through the main term at
(1), exactly as in §1. This proves (2) with $(p,q)=(4,3)$ or
$(5,4)$, respectively. In practice evaluate the prescribed
expressions with the three entries and $b$ zero, subtract from
the four target rows and solve the four linear equations.

At 44 write $u^+,v^+$ for the nonconstant parts. Modulo $V^2$,
$$
           Y-PG-bG^2\equiv P v^++G(u^++b v^+).
$$
The ten columns have full rank by §5 of FULL-ENDINGS. Rank is
unchanged by the triangular basis changes from the raw representatives
to reduced ones. Recover the two lists. If
$F_1=P+bG+u^+$ and $G_1=G+v^+$, the final test is exactly
$$
                    Y-F_1G_1\in V+\langle F_1,G_1\rangle.
$$
The two extra columns give the two missing constants and their
product can be subtracted in $V$. At 56 the whole prefix is
known, so reduce its representatives and apply FULL-ENDINGS
to each of the three orders. Its tests work without being given
an individual value of $\alpha$. The quantity $b$ was used only
to recover the common prefix.

## 3. Other degree-56 continuations

At 38, 41 and 44 the three logarithmic drops of $Y$ are
$5[H]+4[L]$, $5[H]+4[L]$ and $6[H]+2[L]$, respectively.
Thus select just $H_4,H_2,H_1$ in addition to the 18 entries,
and use the complete conditional test. This argument is about
the **history** 44 in the degree-56 table.

At history 43 use $[Y]=4[H]+4[L]+2[\phi]$ and
choose $\phi=X^4+rX^2+tX$ and the scalar $\alpha$ in the
degree-28 product $(P+\alpha G+u)\phi$ in addition to the 18.
Compute $[H]$ from the triple. The last output is
$Y=M^2-N^2+w$ with
$$
 M=(P+\alpha G+u)\phi+cP+jG+v,\qquad u,v\in V,\quad N,w\in W.
$$
The formal square root of $Y$ agrees with $M$ above degree 20
and at row 19. Indeed $(w-N^2)/(\sqrt Y+M)$ has degree at most
20 with zero row 19. Thus (1) applied to the degree-28 mean
is known. In those rows $M$ agrees with
$(P+\alpha G)\phi+cP$. After subtracting known terms, its
dependence on the missing entries and $c$ is
$$
                    2H L^2\phi\,\delta H+c H^2L^2 .
$$
Divide by $H L^2\phi$ as in §1. The determinant in absolute value
is $8|\mathrm{res}(H/\phi)|$, generically nonzero since $\chi$
is free on the original program chart. This gives the prefix
and justifies the count 21 also for this case.

## 4. The two orders at 32

Use the common B and C form, with $U_i=u_i H+e_i$,
$e_i,f\in E^+$:
$$
                  (T+U_1)(T+U_2)(H+f).
$$
Choose $L$, $u_1$, and $e_1,e_2,f$, a total of twelve
coefficients. In B the first new product is
$P=(T+U_1)(H+f)$ and the other operand is $D=T+U_2$.
In C the first is $P=(T+U_1)(T+U_2)$ and $D=H+f$.
The exact output is
$$
            Y=(P+u)(D+c)+w,\qquad u\in V^+,\quad c\in\mathbb R,
                    \quad w\in V .
$$
The terms beyond $PD$ have degree at most 24 and miss row 23
in both orders. Hence $[Y]=3[H]+2[L]$. At drops (1) choose
$b=u_2$ and apply §1 with $(p,q)=(3,2)$, since the contribution
of $u_2$ there is that of $u_2 H^3 L$. The solution is identical
for both orders. Finally test
$$
                   Y-PD\in V+\langle P\rangle+D V .
$$
This is sufficient because the product of the two added
corrections is in $V$. This ordering test uses only linear algebra.

## 5. Quantifiers

All determinant exclusions in the initial calculation are nonzero
on a dense open subset of the actual irreducible normalized sources.
They concern the independent prefix data, and at 43 also the
independent quartic of the seventh product. For the remaining
tests use [SEVEN-FLAG](SEVEN-FLAG.md),
[the centered six-product charts](POLAR-LIFT.md) and §6 of
FULL-ENDINGS. The dimension of each normalized source is exactly
that of its target. Thus the images of the discarded sets have
proper algebraic closure. All choices over a general target may
be tested with the guards in force. Exact success is still
certified by substitution. No argument restricts the sizes of
the input weights.

[Direct expansion](head_recovery.py) checks the four rows and
their determinants by changing the unknown entries in the actual
programs, including all three orders of the 56 mixed factors.
[Local replay](head-recovery-replay.txt).
