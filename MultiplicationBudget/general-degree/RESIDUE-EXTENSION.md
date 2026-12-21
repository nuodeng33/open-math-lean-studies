# Extending a regular monomial evaluation across budgets

A submersion at $X^r$ can be reused without a new inversion problem at
each larger budget. The extra information needed is the span of old
registers **modulo a low power of $X$** and a small part of the derivative
of the available multiplier. For example the [degree-42 certificate](SEVEN-42.md)
gives
$$
                  d_{\rm ex}(m)\ge 6m\qquad(m\ge7).
$$
Here $d_{\rm ex}$ is the maximum degree at which every real target of
**that exact degree** is evaluable. The examples $m=8,9$ give 48 and
54 respectively. The result is a finite-budget tool. The
[asymptotic construction](GENERAL-TAPERED.md) grows faster.

## 1. Extension lemma

Let a smooth family of programs have output $Y\in P_r=\mathbb R[X]_{\le r}$.
At a base point let $Y=X^r$ and let the coefficient differential be
onto $P_r$. Choose a linear right inverse $J$ of this differential
into parameter tangent vectors. In the same programs allow a finite list
of multiplier readouts $A_j\in P_{a_j}$ with $A_j=X^{a_j}$ at the base.
Here $a_j\ge1$. When $a_j>r$, require that the image of $\mathrm d A_j\,J$ is contained in $X^{a_j-r}P_r$, so division by $X^{a_j-r}$ in (1) is exact. Each comes with a list $W_j$ of smooth readouts
of degree at most $r+a_j$ whose values at the base span
$\mathbb R[X]/(X^{a_j})$ after reduction. None of the readouts requires
an additional product. They need not be distinct or monomials.

Take any word $j_1,\ldots,j_k$ with multiplicities $k_j$ and
$b=\sum_j k_j a_j$. If the operator
$$
              I+\sum_j k_j X^{r-a_j}\,\mathrm d A_j\,J
                       \quad\hbox{on }P_r                              \tag{1}
$$
is invertible, then $k$ further products give a regular preimage of
$X^{r+b}$, hence exact evaluation of **every** real polynomial of degree
$r+b$.

Indeed start with $Y_0=Y$ and compute
$$
           Y_i=A_{j_i}Y_{i-1}+\sum_{w\in W_{j_i}} c_{i,w}w.
$$
Use new coefficients initialized to zero in each sum. The output degree
is bounded by $r+b$ for every choice of parameters. The derivative from
the old variables in directions $J$ is $X^b$ times (1). It spans
$X^b P_r$. The new variables at step i contribute
$X^{\sum_{h>i}a_{j_h}}W_{j_i}$. Starting at the last step, these
fill consecutive blocks of sizes $a_{j_k},a_{j_{k-1}},\ldots,a_{j_1}$
modulo $X^b$. Higher coefficients in a block are harmless because
later blocks in this elimination order remove them. Thus the full
differential is onto. Apply [the monomial criterion](WEIGHTED-LIFTS.md#1-the-precise-boundaries).

For one multiplier the determinant in (1) is a polynomial in k of degree
at most $a+1$, with value 1 at zero (at most a when the multiplier is
monic). Even without an eigenvalue calculation, it can rule out this
certificate for only finitely many positive integers. For a monic
multiplier with $a\le r$ it suffices to check the restriction of (1)
to the coordinates at degrees $r-a,\ldots,r-1$, since the added operator
has image in those coordinates.

## 2. The top coefficients for the seven-product seed

Use $a,b,c,C,T,D,P,Q,F,G,Y$ and the parameters in
[SEVEN-42](SEVEN-42.md). Here $a,b,c$ refer to the first three
parameters there. Let
$$
 \eta=p_{20}-p_{12},\quad \zeta=p_{19}-p_{11},
 \quad l=2p_{26}\eta,\qquad \beta=6p_5+\zeta/\eta .
$$
Near the certified preimage the coefficient $l=[X^{42}]Y$ is nonzero.
Only the top four coefficients of $Y$ are needed:
$$
                 Y/l=T^7+\beta C T^6\pmod {P_{38}},                \tag{2}
$$
where the notation means that the difference has degree at most 38.
Indeed $D=T^2+2p_5 TC$ up to degree eight,
$F=D^2$ up to degree 18, and
$G=2p_{26} D(\eta T+\zeta C)$ up to degree 14.
Thus $Y/l$ agrees through the required terms with
$D^3(T+(\zeta/\eta)C)$, giving (2).

Since $T=X^6+bX^5+cX^3$ and $C=X^4+aX^3$, the next coefficients
after the leading one in (2) are
$$
                 7b,\quad 21b^2+\beta,\quad
                 35b^3+7c+(6b+a)\beta .
$$
At **any** preimage of $X^{42}$ in this chart one has $b=\beta=c=0$.
In particular $T=X^6$ exactly. For arbitrary coefficient variations
$v=\mathrm dY$, at the certified point
$$
          \mathrm d b=v_{41}/7,\qquad
          \mathrm d c=(v_{39}-a v_{40})/7.                           \tag{3}
$$
These formulas are independent of the choice of right inverse.

## 3. One residue check for the whole family

At the preimage the lists below span the indicated residue spaces.
The constant, $X,X^2$ give the first three pivots. Take the rows
of degrees 3 through $h-1$ of the remaining displayed columns and
form their determinant in this order.

| $h$ | Additional readouts | Determinant times $10^9$, enclosed between |
|---:|---|---:|
| 6 | $C,D,P$ | 24846834 and 24846835 |
| 7 | $C,T,D,P$ | 24846834 and 24846835 |
| 8 | $C,T,D,P,Q$ | −3894466 and −3894465 |

[residue_extension.py](residue_extension.py) uses the
[reverse interval computation](seven_reverse.py) and expands these small
determinants by permutations in the same integer ball arithmetic. The
[log](residue-replay.txt) gives bounds on the whole certified box.
No rounding to a numerical root is needed.

For $A=T$, equation (3) makes (1) triangular with determinant
$(1+k/7)^2$. Thus appending k gates to the original seven evaluates
every degree $42+6k$ polynomial. The same holds with arbitrary
additional increments 1 and 2, which use the multipliers $X,X^2$
and give no differential term. As an example **all degree 44 targets
are evaluable with eight products**, independently of the open
seven-product question.

One extra product before beginning the recurrence can store $XT$
or $X^2T$ for the step 7 or 8. Use the corresponding row above.
In either case $X^{42-h}\mathrm d(X^{h-6}T)=X^{36}\mathrm dT$,
so the determinant stays $(1+k/7)^2$. In particular
$$
                       d_{\rm ex}(m)\ge42+8(m-8)
                       \qquad(m\ge8).
$$
More generally, for $8\le h<42$, first compute $X^2T$ and then
multiply it successively by $X$ up to $X^{h-6}T$. This uses
$h-7$ additional products. The earlier members at the base supply
exactly the missing powers 8 through $h-1$. Consequently one has
regular exact degree $42+hk$ at cost $h+k$. At $h=42$ the
multiplier is already available as $Y$. Prepare only the additional
powers 8 through 41, so the cost is $41+k$ and (1) is
$(1+k)I$. For $h>42$ prepare the same 34 additional registers,
then multiply $Y$ successively by $X$ up to $X^{h-42}Y$. The intermediate
values at the center supply powers 42 through $h-1$, the extra divisibility
condition holds and (1) is again $(1+k)I$. Thus $42+hk$ is achieved with
$h-1+k$ gates for every $h\ge42$. These examples illustrate the same extension test and do
not assert optimality at any budget.
