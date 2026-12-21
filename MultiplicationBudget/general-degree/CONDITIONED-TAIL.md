# A target-conditioned real transition with a rational generic inverse

This note treats the three two-product endings together. In the degree-32
problem they exhaust the generic possibilities. They must be allowed
to use **different** values of every prefix coordinate. At a larger
degree scale the theorem describes the specified endings whenever the
incoming space is available.

The [translation obstruction](SUFFIX-TRANSLATIONS.md) prevents
merging general four-product spaces in advance. Here the order of
the computation is reversed. Insert the high target rows first. For
each surviving prefix the last nonlinear choice generically becomes
**rational over the high target and prefix coordinates**, including the
order in B. Signs are tested *after* this elimination. A real inverse
of a quotient need not give real factors.

The common octic and the five-parameter count at degree 32 are from
[J44F](../degree32/function-field-abc/J44F/README.md). The A cubic
after cutting at degree 11, the two B curves and the C planes are
in [J44G](../degree32/function-field-abc/J44G/README.md).
[J44AY](../degree32/function-field-abc/J44AY/README.md) uses a
different base with the first degree-12 input distinguished.
The points here are a free rational choice of the *incoming*
space avoiding the preliminary quartic-factor cubic, an explicit cutoff
for recovering the suffix, and the uniform proof in the scale d.
No claim of density is made.

## 1. State, dimensions and output rows

Use the notation of [SHARED-PREFIX](SHARED-PREFIX.md). Fix $d\ge4$,
let $E=\langle 1,X,\ldots,X^{d-2},X^d\rangle$,
$E_+=E\cap X\mathbb R[X]$, $L\in E_+$ monic of degree d,
and H monic of degree $2d$ without constant or next-to-leading term.
Put
$$
     T=HL,\qquad \mathcal V=E+\langle H,T\rangle,\qquad
     h=\operatorname{res}(H/L)\ne0 .
$$
The residue is the coefficient of $X^{-1}$ at infinity. Use $[\,]_+$
for polynomial part and $[\,]_{>0}$ for its positive powers. All
products take place *before* reducing by a linear space.
Y is monic centered of degree $8d$, taken modulo the free E readout.
All claims about generic points allow deleting a proper algebraic
set of the relevant parameter space. The formulas below include
their specific open conditions.

The three first operand pairs are $(3d,d),(3d,2d),(3d,3d)$, and
the corresponding last pairs are $(4d,4d),(5d,3d),(6d,2d)$.
A proposed state uses $2d-3$ reals. Its first $d-1$ entries are
the coefficients $H_{2d-2},\ldots,H_d$. Its remaining $d-2$ entries
are $L_{d-2},\ldots,L_1$ for A, and $H_{d-2},\ldots,H_1$ for B
and C. Thus B and C really do use the same intermediate calculation.
In A the last entries carry different information.

| Ending | First scalar | Further high test | Lowest row needed for generic scalar recovery | Real requirement |
| --- | --- | --- | ---: | --- |
| A | cubic in $K$ | one linear compatibility after solving for c, with coefficients rational in K | $3d-3$ | $K>0$ |
| B | $q^2=K$ | compatibility of two quadratics in n | $3d-3$ | real q |
| C | quadratic in n | a second quadratic with the same n | $4d-3$ | real n and $K>0$ |

The scalar choice and this additional test can be performed with
one univariate gcd over the field of the indicated input data. On
a general successful transition this gcd has degree one. In particular
in B, the opposite order is not another solution at those data.
A zero-dimensional test at **all** candidate prefixes is not supplied.

At $d=4$ the true uncentered losses in the first four gates are
$0,1,1,1$. Gates five and six lose respectively $(2,0),(1,1),(0,2)$
in A, B, C. Including eight readouts the total price is
$9+16+8=33=r+1$ in all three cases. Every bound is attained by
dominance and [zero slack](SATURATED-HISTORIES.md). In particular
the prefix dimension is exactly nine before centering. The five
parameters below are all free after fixing the high rows through
degree 11 in A and B or through degree 15 in C, on the algebraic
generic locus. Equations and real signs enter at lower rows as
specified below. The five final tests used by
[the implementation](conditioned_tail.py) at degree 32 are

| Ending | Scalar equation | Remaining rows tested |
| --- | --- | --- |
| A | residue at 11 | $9,7,6,5,3$ |
| B | signed square at 19 | $10,7,6,5,3$ (10 uses 9 as well) |
| C | quadratic at 14 | $13,11,7,5,3$ |

For B the square at 19 sets a parameter, not a constraint on the
input by itself. For A and C the equation in the first column
also sets a parameter. The remaining tests have $2d-3$ rows
in each case including the extra high compatibility in the first
table. A candidate passes only when all its tests pass together.

## 2. A without choosing roots of a preliminary factorization

Put $S=[\sqrt Y]_+$. Start with the specified terms of H, called
$H_0$, and the specified L. The high equations require
$$
       J=(L+\omega)(e+\gamma),\qquad
       G=HJ,\qquad \deg(S-G)\le2d,\qquad (S-G)_{2d-1}=0 .          \tag{1}
$$
Here e is monic in $E_+$. These equations follow from the
[normalized A representation](SHARED-PREFIX.md#6-a-generic-separating-label-across-the-three-endings).
Solve in the following order.
$$
 e=[S/(H_0L)]_{>0},\qquad
 s=([S/H_0]_+-Le)_d,\qquad
 \gamma=s-\omega,\qquad H=[S/J]_{>0}.
$$
The first expression is monic with the required gap. The last
expression reproduces $H_0$ in degrees at least d by the first two
equations. Only $\omega$ is not yet fixed.

In fact $H_1,\ldots,H_{d-1}$ depend affinely on $\omega$.
In descending division the terms of J at and above d are fixed.
The variation of J has degree at most $d-2$, apart from a possibly
quadratic constant. It can multiply only the already fixed high
coefficients of H when matching degrees strictly above $2d$.
At $2d-1$ this remains true and the quadratic constant has
multiplier $H_{2d-1}=0$. Thus (1) is completed by **one linear
equation**. Require its slope to be nonzero. To see that this is
generic, vary the coefficient $H_{d+1}$ in an actual representation
keeping the factor shapes fixed. The derivatives of the recovered
lower H entries with respect to the trial $\omega$ do not see this
coefficient, since $(d+1)+(d-2)=2d-1$. In the last equation the
slope therefore changes by $(e-L)_{d-2}$ per unit. This is
generically nonzero.

### The scale and its sign

Write the mean of the final factors as $G+V+c$, with V of degree at
most $2d$ missing the constant and degree $2d-1$. Their half-difference
is $qT+jH+U$ with $U\in E_+$. Use
$$
 K=q^2,\quad \mu=-2qj,\quad \delta=-\mu/(2K),\quad
 h_e=\operatorname{res}(H/e)\ne0 .
$$
The division in [SHARED-PREFIX (14)](SHARED-PREFIX.md) gives
$$
 \mu=\frac{\operatorname{res}(Y/G)+K\operatorname{res}(T^2/G)}{h_e},
 \qquad V=\frac12[(Y-G^2+KT^2-\mu HT)/G]_{>0}.
$$
Define
$$
 F=Y-(G+V)^2+KT^2-\mu HT+\frac{\mu^2}{4K}H^2 .
$$
Then $\deg F\le4d$ with degree $4d-1$ absent. Put $M=-2qU$.
The remaining equation is
$$
 F=2c(G+V)+H(L+\delta)M-M^2/(4K)+\rho T+\rho'H\bmod E .             \tag{2}
$$
In particular
$$
              P(K)=4K\operatorname{res}(F/T)=0 .                  \tag{3}
$$
The right side of (2) has zero residue upon division by T.
The left side of (3) is a polynomial of degree at most three after clearing K,
using target coefficients from $3d-1$ upwards.

There is a useful sufficient sign condition for this step. Set
$j_*=\operatorname{res}(HL/e^2)$. Then
$$
                 P(0)=h\mu(0)^2,\qquad [K^3]P=-j_* .
$$
Indeed write $V=V_0+KV_1$. We have
$2V_1=[(T^2-\mu_1 HT)/G]_{>0}$ with $\mu_1$ the slope of $\mu$.
For this residue computation the **untruncated** expression differs from $HL/e$ by a series
of degree at most d with its degree $d-1$ absent, because the first
relative corrections have orders d and then at least $d+2$.
In computing the residue of $4V_1^2/T$, terms of degree zero or
below in $2V_1$ have no effect, and the same corrections give order
zero with the next coefficient absent in the square quotient.
Thus $\operatorname{res}(4V_1^2/T)=j_*$.
If $\mu(0)\ne0$ and $h j_*>0$, (3) has a positive real root by
the intermediate value theorem. This settles the scale equation
only. In particular when e approaches L with $h\ne0$, $j_*$
approaches h as long as the upper coefficients remain bounded.
The residues here are independent of the entries of H below $d-1$.

### Solving the remaining A rows

Let $D=[F/H]_+$, $M_0=[D/L]_{>0}$, and define
$\psi_i(C)=C_i-L_i C_d$ for $1\le i\le d-2$.
Condition (3) precisely removes the $d-1$ remainder of D upon
division by L. Comparing (2) in the quotient by H gives
$$
 \begin{aligned}
 M&=M_0-2ce,\\
 \psi_i\big(D-(L+\delta)M_0\big)
                &=2c(\omega-\delta)\psi_i(e).
 \end{aligned}                                                     \tag{4}
$$
Require $\omega\ne\delta$ and $\psi_{d-2}(e)\ne0$.
The row $i=d-2$ solves for c. Test the next row $i=d-3$ to select
the scale. After forming the raw difference
$Y-(G+V+c)^2+K(T+\delta H-M/(2K))^2$, remove T and H by leading
coefficients. Only degrees at most $3d-3$ outside E and different
from $2d$ need testing, including the scale-selection row.
This is exactly $2d-3$ tests. Success with $K>0$ gives an actual
factor pair and the preceding product by (1) and $h_e\ne0$.

**Why the scale is rational generically.** The finite list from
(3) does not change when varying the true M in (2) with the
other coordinates fixed. In particular the changes have no effect
on $\mu,V$ at *any* trial K, and division by T gives zero residue.
At each alternative K, the corresponding $\delta$ is different
since $\mu(0)\ne0$. Variation by $\Delta M$ changes the left side
of (4) at that candidate by
$(\delta_{\rm true}-\delta)\psi_i(\Delta M)$. Its two tested
coordinates vary independently. They cannot generally lie in the
required line spanned by the two $\psi_i(e)$. Thus no other K
passes generically, even over the complex numbers. This proves
rational recovery by the square-free gcd. The guard $\mu(0)\ne0$ is simply
$\tau=Y_{4d-1}-(S^2)_{4d-1}\ne0$, since
$\mu(0)=\tau/h_e$ by division of $(S-G)^2$ by G.
Even if the implementation checks $\omega-\delta$ at **all**
scalar roots, this does not remove a generic successful state.
At most one nonzero trial scale violates that guard. It differs
generically from the true scale. Holding the other data fixed, vary
the true V by $sX^{d-1}$. This keeps the trial scale, H, J and
$\mu$ fixed, translating V at every scale by the same amount.
At a trial K the slope of (3) is
$-8K(K-K_{\rm true})\operatorname{res}(V_1 X^{d-1}/T)
=-4K(K-K_{\rm true})$. Thus the exceptional trial does not
generically solve (3). The variation argument
also works before division by $\omega-\delta$ by requiring
collinearity. On a singular division one must apply the underlying
equations rather than infer a failure of coverage.

## 3. A single transition for B and C until the last readout

Use the specified H with its $d-1$ coefficient initially zero.
Take $L=[\sqrt{Y/H^3}]_{>0}$ by descending comparison, then set
$H_{d-1}=(Y-H^3L^2)_{7d-1}/3$ using the initial H on the right.
Indeed the corrections to $H^3L^2$ have degree at most $7d$ with
the next slot absent, so these steps are forced. Put $T=HL$ with
the completed H.

Use [SHARED-PREFIX (6)](SHARED-PREFIX.md#3-a-shared-real-sign-and-a-unique-c-solution-at-fixed-h)
to obtain $a,W,K,v,\lambda,N_0$. In particular
$R=H+W,\ D=R+\lambda,\ P=T+aH+v$ and
$N=N_0+nL,\ \gamma=2n-2a\lambda$. We require $h\sigma K\ne0$
and the indicated gap conditions. For real factors $K>0$.
All these data except n use Y only down through $4d-1$.
Write
$$
 \begin{aligned}
 F(n)&=Y-D(P^2-KH^2-2HN-N^2/K)-\gamma RP,\\
 D_n&=[F(n)/H]_+,\qquad \xi_0=\operatorname{res}(F(0)/T)/h .
 \end{aligned}
$$
This F is the cleared expression in SHARED-PREFIX divided by K.
It has degree at most $4d$ with slot $4d-1$ absent.
Expanding in n gives the useful identity
$$
 F(n)-F(0)=2n(\lambda T-R(aH+v))+D(2nN_0L+n^2L^2)/K .               \tag{5}
$$

### B. Eliminate the order and the residual parameter

Use $q^2=K$, retaining both signs. The necessary and sufficient
remaining equation is
$$
 F(n)=\xi_q R(H+N/K)+(P+qH+N/q)w+\rho T+\rho'H\bmod E ,
               \qquad w\in E_+ .                                    \tag{6}
$$
Here $\xi_q$ includes the factor q in the notation of SHARED-PREFIX.
Division by T and H respectively gives
$$
 \begin{aligned}
 \xi_q(n)&=\xi_0-2an ,\\
 w_0&=[(D_0-\xi_0(R+N_0/K))/L]_{>0},\\
 w(n)&=w_0+(2nN_0+n^2 L)/K .
 \end{aligned}                                                     \tag{7}
$$
For the first line the last term of (5) contributes zero residue
after division by T. For the other two lines the positive quotient
of (6) by H equals
$\xi_q(R+N/K)+(L+a+q)w+\rho L$ modulo constants. On further
division by L only w contributes positive powers after removing
the $\xi_q$ term. In (5), the terms
$[(W+\lambda)(2nN_0L+n^2L^2)/H]_+$ lie in E, so they do not
affect (7). **They must be kept in the lower equations.**

Put
$$
 b_i(n)=\psi_i\big(D_n-\xi_q(n)(R+N/K)-(L+a+q)w(n)\big).
$$
There is no remaining coefficient at $d-1$ in the expression
inside $\psi_i$, by the choice of $\xi_q$. For $i=d-2,d-3$ the
two equations $b_i(n)=0$ use only rows at or above $3d-3$.
Each has degree at most two. Their quadratic coefficients are
$$
          K^{-1}\psi_i([WL^2/H]_+) .
$$
This follows from (5) and (7) after terms proportional to L
are removed. In particular the first is
$$
   \frac{\tau}{K},\qquad
   \tau=(WL)_{2d-2}-H_{2d-2}W_d .
$$
The same $\tau$ is a pivot on the C side below. Require $\tau\ne0$.
Subtract a multiple of the first equation from the second to
cancel $n^2$. The resulting slope is generically nonzero. For
example the linear coefficient vector contains $-2\psi_i(v)$
and all its other terms are independent of v at a true source
with $N_0$ fixed. Here $N_0=N-nL$ and $n=\gamma/2+a\lambda$,
so v can vary freely. Solve linearly and test the remaining
quadratic. Remove the T and H readout by leading coefficients.
All remaining rows below $3d-3$ outside E and different from
$2d$ are tested, giving $2d-3$ tests together with that quadratic.

**Why only one signed q survives generically.** Keep the true
parameters except w fixed. Changing w by $w'$ changes $D_n$ by
$(L+a+q_{\rm true})w'$ modulo constants at every trial n. The
high data are unchanged, $\xi_q$ is unchanged and $w(n)$ increases
by $w'$. Thus the two equations for the other order acquire an
arbitrary translation
$(q_{\rm true}-q)(\psi_{d-2}(w'),\psi_{d-3}(w'))$.
A one-parameter polynomial curve cannot fill that plane, even
over the complex numbers. The other order therefore fails for a
general w. For the true order the nonzero slope gives unique n.
Here the nonzero slope can also be imposed for both by
the free variation of v. Equivalently eliminate n as above and
take a gcd of $q^2-K$ with the remaining numerator. Its unique
root over the high data is rational on the successful open.

### C. The same two rows determine n one level earlier

Now the remaining equation is
$$
                  F(n)=\xi RH+Rw+\rho T+\rho'H\bmod E.              \tag{8}
$$
It requires $\xi=F(n)_{4d}$. Compare the next two available rows
$$
                 (F(n)-F(n)_{4d}RH)_i=0,\quad i=4d-2,4d-3 .
$$
These are quadratics in n. Their leading coefficients are
$(2L_{d-j}-H_{2d-j})/K$ for $j=2,3$, respectively.
Indeed (5) removes the term proportional to RH, and only the
leading factors of D and $L^2$ contribute at these heights.
Require the first coefficient nonzero. After eliminating $n^2$
the new linear coefficient is generically nonzero since the two
entries of $N_0$ at $d-2,d-3$ vary independently. This gives a
rational n and a single high compatibility test, or equivalently
a linear gcd of the two quadratics on the successful open.

After removing $\xi RH$ the readout space modulo E has echelon basis
$$
 T,\quad RX^{d-2},\ldots,RX,\quad H,\quad WL-W_d H .
$$
Indeed $RL=T+WL$, and the last vector has degree $2d-2$ by
$\tau\ne0$. Remove these columns by descending division. Test
all slots at most $4d-3$ outside E and the displayed pivots.
There are $2d-3$ of them, including the second quadratic test.
A successful transition with $K>0$ gives the two real factors
with differences $\pm(qH+N/q)$. The two choices of sign correspond
to the same C space.

## 4. The real recursion and its quantifiers

For any target, two normalized histories may be merged after a row
test only when they give the same remaining real possibilities,
including all signs. Here is a concrete realization on the open
strata above. Condition on the highest rows, pass the stated
$2d-3$ free coordinates and the coefficients of the scalar equation
to the next test. Specialize the next row and replace the equation
by the square-free gcd with its numerator. This preserves exactly
the simultaneous distinct roots, provided denominators have been
checked. Intersect with the required real sign set. When this gives
one simple root it can be substituted directly by solving a linear
equation. Subsequent rows use only the recovered quantities.
Multiple branches of a union are combined by **union of their
root sets with the corresponding residual data**, not by intersecting
their constraints or replacing their spaces by a linear span.

In degree 32 the previously computed dimensions also show why
five coordinates remain at the intermediate cut. In A the first
test of the scale at row 11 is generically finite. For a fixed
prefix and high data through 11 the free c and H readout
independently change the next rows, one because
$(\omega-\delta)\psi_2(e)\ne0$, the other by its degree eight.
In B the free n has nonconstant quadratic effect on row 10 by
$\tau\ne0$, and the H readout is again free. In C with rows 15 and up fixed, the coefficient
$\xi$ is fixed and the remaining independent readout columns are T,
$RX^2,RX,H,WL-W_4H$. Together with n, whose effect on row 14 is
nonconstant, these give six independent remaining coordinates.
There are **eleven** untested coefficients through degree 14
modulo E. With seven untested slots in A and B, [the conditional dimension formula](SUFFIX-TRANSLATIONS.md#3-what-changes-after-some-target-coefficients-are-fixed) gives $7-2=11-6=5$.

All necessary exclusions used here concern proper algebraic
subsets on a normalized source. The nonvanishings at $d=4$ are
also checked by exact round trips below. The normalized source
dimension is 27 for each six-product family with E readout,
leading coefficient and centering removed. Each excluded source
therefore maps into a proper algebraic subset of the target.
The $h=0$ prefix is covered by the separate
[linear consistency condition](SHARED-PREFIX.md#exact-four-product-spaces-including-the-singular-prefix)
and need not be counted as a regular state. Its dimension drops
on the genuine four-gate source. Other six-gate histories are
discarded only by [the full history theorem](SYNTHESIS.md).

Consequently **the union of the successful transitions over all
real prefix choices at general degree-32 targets is dense if and
only if the original exact-degree image is dense**. In fact the
two sets agree off a proper algebraic set. Since the admissible
image is semialgebraic, density is equivalent to containing all
targets off some proper algebraic set. The proof does not restrict
prefix sizes, and a failure at one prefix gives no negative
answer at the target. A failure at a point of an unspecified
exceptional set need not be an open gap. Neither can one insert
a singular flag into a limiting computation and commute closure
with intersection with the fixed target. The union must be
formed before taking closure.

### Exact checks

Run `python -B check_conditioned.py` with SymPy 1.14.
[The implementation](conditioned_tail.py) operates on ascending
rational coefficients and rational choices of the free coordinates.
It forms a field in one scalar indeterminate, performs monic
divisions in X over it, then uses rational polynomial gcd and
real root counts. A pole or a failed chart guard is reported
as exceptional. One failed trial has no implication about other
prefixes. [The checks](check_conditioned.py) form direct products
at $d=4,\ldots,8$, recover the entire H and L, and test the hidden
scalar against the exact rational gcd in all three endings. In the
$d=4$ tests changing every coefficient below the cutoff preserves
the recovered scalar but fails the low tests at the same prefix.
The [replay](conditioned-replay.txt) is computational evidence for
the stated formulas. The generic arguments are classical proofs.
At $d>4$ no cost for producing the proposed prefix has been assumed.
