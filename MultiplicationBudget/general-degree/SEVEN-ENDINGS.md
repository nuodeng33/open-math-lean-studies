# One upper window for all seven endings of the degree-44 prefix

Suppose six real products give the prefix space $W$ of a general
degree-44 program. Which coefficients of a degree-56 target can already
be prescribed with the same $W$? We give the exact test for the block
of rows **56 through 43**, including the leading and centered entries.
This test allows changing the representatives of all existing registers
and both of the final products. It covers all seven possible endings
over this prefix at once. [FULL-ENDINGS](FULL-ENDINGS.md) adds a recovery theorem for **all**
remaining rows on a common generic open set. The present tests do
not prescribe the lower rows.

In this window the endings numbered 38 and 41 have identical real
images. So do 39, 40 and 42. Each of the two groups has one real
quadratic test after linear equations. Where the linear parts are
both feasible, the **difference of discriminants** is the negative
minimum of the square coordinate $p$ of the original seven-product
pencil, with no choice of factor order. In particular the signs that
control the two degree-56 tests are not arbitrary independent signs.
The other two endings are mutually exclusive and have linear
feasibility tests including a one-sided inequality.

## 1. Setup and formulas for the five mixed endings

Use [PENCIL-44](PENCIL-44.md) with
$$
\begin{aligned}
 E&=\langle1,X,X^2,X^4\rangle,\qquad E^+=\langle X,X^2,X^4\rangle,\\
 L&=X^4+dX^2+eX,\qquad T=HL,\qquad
 V=E+\langle H,T\rangle,\qquad W=V+\langle P,G\rangle ,
\end{aligned}
$$
where $H$ is the centered monic octic,
$h=\operatorname{res}(H/L)\ne0$ and $P,G$ are monic of degrees
24 and 20, respectively. The true six-product space contains the
two independent real products of the pencil. Thus $PG+w$ is a
true seven-product output for every $w\in V$. Replacing $P,G$
by other monic representatives of their degrees is allowed.
Use $\operatorname{res}$ for the coefficient of $X^{-1}$ at infinity.
Let $Y$ be a centered monic degree-56 target. Write
$$
 R=P/G,\quad K=G/P,\quad S=Y/(PG),\qquad
 U\simeq U'\ \Longleftrightarrow\ \deg(U-U')\le-2 .
$$
All quotients are Laurent series. The relation $\simeq$ keeps
precisely the desired window when the denominator is $PG$. Replacing $PG$ by $PG+w$ in $S$ leaves this entire window
unchanged for $w\in V$.

The remaining two products have the following possible heads,
numbered as in [EIGHT-FLAGS](EIGHT-FLAGS.md):
$$
\begin{array}{c|c|c}
   &\text{first}&\text{last}\\ \hline
 38&24+24&48+8\\
 39&24+20&44+12\\
 40&24+12&36+20\\
 41&24+8 &32+24\\
 42&20+12&32+24\\
 43&24+4 &28+28\\
 44&20+8 &28+28
\end{array}
$$
Indeed the first new degree above 24 must be a sum of two old
pivots. The output 56 requires another product using the new
degree once or twice. If the new degree is at most 24 then even
doubling is insufficient. The old and new head coefficients can
all be normalized by real scalars.

For a centered monic series $F$, brackets $[F]$ are the coefficients
at drops $2,3,5$ of the logarithm of its normalized reversal. They
are additive under products and the fifth entry is ordinary drop
five minus the product of drops two and three. We have
$$
          [P]=2[T],\qquad [G]=[T]+[H],\qquad
          R=L+c+O(X^{-2}),\qquad TH/G=1+O(X^{-4})                \tag{1}
$$
for some scalar $c$. In fact $P$ is $T^2$ up to centered terms of
degree at most 20 and $G$ is $TH$ up to centered terms of degree at
most 16, by subtracting the two true products. In particular
$\operatorname{res}(HK)=h$. The five mixed endings all require
$[S]=[T]$. Assume that equality in this section.

**First group, 38 and 41.** The exact feasibility test is
$$
     S\simeq D(R+t+uK)+\lambda R+\mu,\qquad
     D\in H+E^+,\qquad t^2-4u\ge0 .                              \tag{2}
$$
Here $\lambda,\mu,t,u$ are real. To see it, write the two degree-24
factors as $P+\alpha G+v_1,P+\beta G+v_2$ with $v_i\in V$.
Their product times $D$ divided by $PG$ gives the term involving
$D$ with $t=\alpha+\beta,u=\alpha\beta$, plus an arbitrary constant
in the retained window. Indeed the extra product $v_iPD$ has
degree at most 44 and misses 43, and varying $v_i$ by $T$ freely
varies its leading slot. At 38 the free readout on the degree-48
gate, or equivalently the constant of the octic, adds any multiple
of $R+t$ to this window. This gives independent $\lambda,\mu$.
At 41 the correction to the degree-32 factor may contain arbitrary
multiples of $P,G$, giving the same two freedoms. All other
readouts and corrections are below the window. These expansions
give both necessity and sufficiency: solve the real quadratic for
$\alpha,\beta$ and implement the indicated readouts.

To perform (2), first use the linear map on degree at most eight
which takes slots $6,5,3$ after reducing by $H$ at 8. Call it
$\pi$, ignoring negative powers. Apply it to $S-HR$. This
difference has degree at most eight and no seventh slot by (1)
and $[S]=[T]$. Write $D=H+f$. The only surviving term on the
right after subtraction is $\pi(fL)$, since $R-L$ is a constant
plus terms of degree at most $-2$. On the basis $L,X^2,X$
the matrix of $f\mapsto\pi(fL)$ is
$$
 \begin{pmatrix}
     2d-H_6&1&0\\ 2e-H_5&0&1\\ 2de-H_3&e&d
 \end{pmatrix},
$$
with determinant $-h$. Thus $D$ is unique. Next
$$
          t=(S-DR)_8,\qquad u=\operatorname{res}(S-DR)/h .
$$
Only the remaining linear membership in $\langle R,1\rangle$
modulo $\simeq$ and the real quadratic sign need to be tested.

**Second group, 39, 40 and 42.** Define
$$
 w=(S-T)_8,\qquad r=\operatorname{res}S,\qquad
 q=\operatorname{res}(TK).
$$
The exact test is
$$
 [S]_+\in V,\qquad
             \Delta_2=(w+q/h)^2-4r/h\ge0 .                       \tag{3}
$$
Here $[\,]_+$ means polynomial part, unlike the bracket of three
logarithmic entries. Indeed, the operands of degrees 24, 20 and
12 are $P+\alpha G+u_0,G+v_0,T+J$, with $u_0,v_0\in V$,
$J\in E+\langle H\rangle$. Division of their product by $PG$
gives precisely
$$
                S\simeq (T+J)(1+\alpha K)+\lambda L+\mu .         \tag{4}
$$
The two scalar coefficients here are free. In the terms involving
$v_0$, $T^2/G\simeq L+\mathrm{constant}$ and $TH/G\simeq1$,
so varying the $T,H$ components of $v_0$ already supplies both.
All extra contributions involving $u_0$ or both $v_0,\alpha$ have
degree at most zero with zero residue. A correction from $W$ to
the seventh product, multiplied by the outer factor, adds at most
a multiple of $R$ and a constant, also allowed in (4).
If the seventh product itself is read out at the end, its degree
is at most 44 and it has no slot 43. These computations apply in
all three orders.

Now $TK$ has polynomial part in $H+E$ by (1), and
$[HK]_+\in E$. The only possible positive slots of (4) outside
$E$ match $T+bH+\alpha H$ modulo $E$, with $J=bH+f$ and
$f\in E$. Thus $b=w-\alpha$. Residues give
$r=\alpha(q+bh)$, the quadratic with discriminant (3) after making
it monic. Conversely choose $\alpha,b$ accordingly. The remaining
$E$ slots can always be matched, since multiplication of $f$ by
$K$ contributes at most a constant and no residue. This proves
the equivalence.

## 2. Comparing the two discriminants

Write the pencil exactly in the basis of PENCIL-44:
$$
\begin{aligned}
 P&=T^2+T L_0+M_0+w_0,\qquad
 G=T L_1+M_1+w_1,\qquad w_i\in V,\\
 L_0&=aH+e_0,\qquad L_1=H+e_1,\qquad e_i\in E^+ .
\end{aligned}
$$
The $M_i$ use $(H^2,HX^2,HX,LX^2,LX,X^3)$.
Write $m,n$ for their respective first coordinates. For the real
product test on $P+\ell G$ the first square coordinate is
$$
                     p(\ell)=(a+\ell)^2-4(m+n\ell).
$$
On the intersection $[S]_+\in V$ the linear part of (2) actually
has a residual **two-row test**, given below. Use its $D,t,u$
before that test. The two discriminants satisfy
$$
                   \boxed{\quad
   \Delta_1=t^2-4u=\Delta_2-\min_{\ell\in\mathbb R}p(\ell).
                       \quad}                                    \tag{5}
$$
The minimum is $-4(m-na+n^2)$. In particular if (2) is linearly
feasible and $[S]_+\in V$, the union of the five endings succeeds
in this window exactly when
$\Delta_2\ge\min(0,\min p)$.

We give the residue details. Expand
$$
 TK=L_1+\frac{M_1+w_1-L_0L_1}{T}
               +\text{terms of degree at most zero with no residue}.
$$
The further terms of highest degree zero have no next coefficient,
since they use only the leading slots of the centered factors at
these orders. Hence
$$
 q=(n-a)h,\qquad
        [TK-(n-a)HK]_+=L_1+\text{constant}.
$$
Indeed $(M_1-L_0 L_1)/T$ has the positive part and residue of
$(n-a)H/L$ up to its constant: the lower cross terms have degree
at most 12 and miss degree 11. Also $HK-H/L$ has degree at most
zero with no residue by (1).

Choose $D_*= [TK-(n-a)HK]_+$. Its constant may be removed freely
in (2) by changing $\lambda,\mu$. The difference
$(T-(n-a)H)K-D_*$ has degree at most $-2$, and therefore
$$
                 D_* R=T-(n-a)H+O(X^2).
$$
It follows that $D_*$ modulo constants is exactly the unique $D$
of (2) when $[S]_+\in V$. This gives $t=w+n-a=w+q/h$.
For the residue use
$$
 \operatorname{res}(D_*R)
     =\operatorname{res}(P/T)-\operatorname{res}\big(R(M_1+w_1)/T\big)
     =m h-n\operatorname{res}(RH/L).
$$
In the second equality all lower terms vanish: $R=L+c+O(X^{-2})$,
and the terms $HX^2,HX$ divided by $T$ are $X^2/L,X/L$.
The old terms in $w_1$ also have zero contribution.
Finally, writing $RH/L=PH^2/(TG)$,
$$
 \frac{PH}{T^2}=H+\frac{L_0}{L}
                         +\frac{M_0+w_0}{HL^2},\qquad
 \frac{G}{TH}=1+\frac{e_1}{H}+\frac{M_1+w_1}{TH}.
$$
In their quotient the residue is $(a-n)h$. Indeed the first
expression has residue $ah$, the linear denominator correction
times $H$ has residue $nh$, and the other terms have degree at
most zero with missing next entry at the top order. Thus
$\operatorname{res}(D_*R)=(m-na+n^2)h$. Substitution in (2)
proves (5).

For clarity the remaining two-row check is membership of
$S-D(R+t+uK)$ in $\langle R,1\rangle$ modulo $\simeq$.
Its residue and slot 8 were already removed, and membership
of the polynomial part in $E$ was ensured by $\pi$.
Thus the two residual slots may be taken at 2 and 1 after
removing $R$ at 4 and the constant. This check matters even
where the discriminant comparison is favorable.

## 3. The two square endings

For these two rows put
$$
               \Xi=Y/P^2,\qquad Z=\sqrt Y/P
$$
with the monic formal root. The exact common test is the existence
of a Laurent expression $C$ in the indicated list such that
$$
   \big[\Xi-C^2\big]_{\ge-5}\in
                  -\mathbb R_{\ge0}+\mathbb R X^{-4},             \tag{6}
$$
where truncation retains every exponent at least $-5$.
All scalar choices below are real.
$$
\begin{array}{c|l}
 43 & C=\phi+m_0+(a_0\phi+n_0)K,\quad
             \phi\in X^4+\langle X^2,X\rangle\\
 44 & C=a_0+(H+f)K,\quad f\in E .
\end{array}
$$
To prove this, write the last product as a mean squared minus
a half-difference squared, absorbing any readout on the degree-28
register by shifting the mean by a constant. The mean is a monic
degree-28 product plus an arbitrary member of $W$.
At 43 the product can be taken as $(P+a_0G+u_0)\phi$,
$u_0\in V$, since a constant in the quartic can be absorbed in
the old correction. Divide the mean by $P$. Modulo terms of degree
at most $-10$ the result is $C+\lambda X^{-8}$, with $\lambda$
free from the $T$ coefficient of $u_0$. There is no slot $-9$
from $u_0\phi/P$ since the leading inputs are centered.
At 44 the product can be taken as $(G+u_0)(H+f)$ with $u_0\in V$.
The extra term from the $T$ component of $u_0$ can be absorbed
in $K$ and a multiple of $X^{-8}$: $TH/P$ and $K$ agree through
degree $-7$ and also at $-9$ by (1). The $H$ component of $u_0$
supplies an arbitrary slot $-8$. The mean again has the claimed
form after division. In either case the free slot at $-8$ becomes
a free slot at $-4$ in the square, with no slot $-5$.

The half-difference is in $W$, so after division by $P$ its
square through $-5$ is a nonnegative constant plus a multiple
of $X^{-4}$. All lower readouts can be omitted in this window.
Conversely every allowed negative constant in (6) is obtained
by a real half-difference proportional to $P$, and the mean
supplies the remaining slot $-4$. This proves both directions,
including the sign in (6).

Here is a linear way to test (6). In either case $\Xi-C^2$ has
degree at most zero only if $Z-C$ has degree at most $-4$,
by the degree-four sum $Z+C$. At 43 put $\phi=[Z]_{>0}$.
Match the constant of $C$ by $m_0$, so
$$
                C=[Z]_++a_0(\phi K-1)+n_0K .
$$
At 44 the strictly positive part of $Z$ must equal that of $HK$.
Set the constant by $a_0$ and vary the other four parameters in
$C$ by $fK$ with its constant removed. In each chart solve the
linear equations through degree $-3$ for $C$. For a particular
solution $C_0$, all remaining variations $B$ have degree at most
$-4$. Therefore $B^2$ does not contribute through $-5$. Test
(6) by replacing $C^2$ with $C_0^2+2C_0 B$. Only linear equations
and a weak linear inequality remain.

The square endings cannot both pass even the first part of the
test: $\operatorname{res} Z=0$ at 43 but
$\operatorname{res} Z=h\ne0$ at 44. At 44 the positive-part and
residue conditions also imply $[Y]=6[H]+2[L]$. Thus coincidence
with a mixed ending would require $[H]=2[L]$, which gives
$h=0$. At 43 coincidence with a mixed ending requires
$[Z]=[H]/2$ and $\operatorname{res} Z=0$, hence
$2H_3=H_6 H_5$. This is the square-octic exception.

The tests in this note concern only the stated upper window and only
the seven endings over a given six-product space. They leave
the lower coefficients and the other dominant degree-56 histories
untested. In particular no surjectivity of the full upper map is
deduced from surjectivity at degree 44.
