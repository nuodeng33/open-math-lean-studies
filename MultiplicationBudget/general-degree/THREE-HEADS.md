# A sharp joint coverage threshold for three product budgets

For the boundary histories at degrees 32, 44 and 56 there is a
distinction between **matching every pair** of projections and
**matching all three** with the same products. We give an explicit
open failure of this implication and determine exactly which
logarithmic heads permit such a failure in the joint closure.

We prescribe the following blocks of real, monic, centered targets.
The ranges include both endpoints.

| Target | Budget | Prescribed powers | Sharing |
|---|---:|---|---|
| $Z$ | 6 | $32,\ldots,19$ | C with the first degree-24 product |
| $Y$ | 7 | $44,\ldots,18$ | the two genuine degree-24 products |
| $N$ | 8 | $56,\ldots,43$ | any two further products over that same six-product space |

In detail, take the first four products and notation of
[SHARED-INTERVAL](SHARED-INTERVAL.md). They supply
$$
 \begin{gathered}
 L=X^4+dX^2+eX,\quad H=X^8+uX^6+vX^5+b_4X^4+wX^3+b_2X^2+b_1X,\\
 T=HL,\qquad E=\langle 1,X,X^2,X^4\rangle,\qquad
 V=E+\langle H,T\rangle .
 \end{gathered}
$$
Over $V$ take two real products of monic twelves, adding pivots
24 and 20. The first one is also used in the C ending at 32.
Write $\mathcal W$ for the resulting space after both products.
The last multiplication at 44 has monic operands $F,G$ of degrees
24 and 20 from $\mathcal W$. After absorbing two readouts it gives
$FG$ modulo $V$. The two marks are $F+\ell_iG$ modulo $V$.
At 56 we allow changing the seventh product altogether. The
[seven choices](SEVEN-ENDINGS.md) are 38 through 44 in the
[eight-product table](EIGHT-FLAGS.md). We impose no size restriction
on any coefficient, including in a sequence used to take closure.

For a centered monic polynomial use $[P]$ for the logarithmic
drops $2,3,5$ defined in SHARED-INTERVAL. Consider the **compatible
data space** $\mathcal D$ given by
$$
 [Z]=3[H]+2[L],\qquad [Y]=4[H]+3[L],\qquad [N]=5[H]+4[L],
 \qquad h=w-ue-vd+2de\ne0.                                       \tag{1}
$$
The first two triples determine $[H],[L]$ uniquely and
$[L]=(d,e,-de)$. We require that last form. The third relation
is the natural mixed-product compatibility. Square continuations
are also allowed whenever they can meet it. Let $\mathcal I$
be the attainable subset under the stated sharing. Define
$$
                    U=u-2d,\qquad D=v-2e,\qquad z=UD/h .
$$

**Theorem.** Fix any logarithmic type in (1). Its whole slice in
$\mathcal D$ is contained in the relative Euclidean closure of
$\mathcal I$ **if and only if**
$$
                         -\tfrac14\le z\le 2 .                   \tag{2}
$$

* For $-1/4<z<2$ the closure may even be taken at fixed type.
  If also $U\ne0$, every compatible prescription is met exactly.
  Orders 38 and 41 each suffice.
* For each fixed type with $z<-1/4$ or $z>2$ there is a nonempty
  relatively open set of prescriptions missed jointly, even in
  closure. On a common such set, **each of the three pairs can
  nevertheless be matched exactly** with the stated products
  shared within that pair. The choices can depend on the pair.
* At the endpoints the assertion in (2) allows nearby compatible
  types. It is not a statement of exact simultaneous solvability
  throughout either endpoint slice.

For example take $d=e=0,u=3,v=w=1$. Then $z=3$, and §2 gives
a counterexample using only rational coefficients. The explicit
formula there works in both exterior ranges and for either sign
of $h$.

The theorem is about compatibility of projections. In MF-25 the
three entire targets do not have to use a common set of real
registers. The result excludes a proposed way of gluing separate
inverses. It neither implies failure of real density at any individual
degree nor settles the numerical inequalities for $d(6),d(7),d(8)$.

## 1. The central range

The [two-order construction](SHARED-ESCAPE.md) proves the exact
claim on the open interval when $U\ne0$. If $U=0$, the only
untreated case there has $A_c=R'_2=0$. Add $\epsilon Y X^2 L$
to $N$. This does not affect its logarithmic head. In the notation
of that construction it adds $\epsilon X^2 L$ to $S$. The linear
octic recovery changes $H_c$ by $-\epsilon X^2$, since in the
four comparison slots the change in $S-K/H_c$ is then zero.
Equation (13) of that note gives a change of $2\epsilon$ in $A_c$.
Thus these data too belong to the closure at fixed type.

At either endpoint vary $w$ slightly, adding respectively three,
four and five times its change to $Z_{27},Y_{39},N_{51}$.
The logarithmic equalities remain true. Since $UD\ne0$ at each
endpoint, one may move $z$ into the open interval and take limits.
The same operation together with the preceding paragraph also
works if a different representative of the lower coefficients is
chosen, since only the prescribed blocks are used.

## 2. A common obstruction to all seven continuations

Take any centered monic octic $H_0$ of the fixed type with zero
constant, and set
$$
 \begin{gathered}
 E_0=X^2+hX,\qquad Y=H_0^4 L^3,\qquad Z=(H_0+E_0)^3 L^2,\\
 K=Z^2/Y,\qquad H_c=H_0+3E_0,\qquad
           N=[Y(K/H_c-hX^{-1})]_+ .                              \tag{3}
 \end{gathered}
$$
Only polynomial part at infinity is taken in the last operation.
The data are compatible. The canonical $\bar H$ of SHARED-INTERVAL
is $H_0$ and $\tau=\xi=\theta=0$. In particular taking $Y$ as in
(3) does not fix the actual third representative to $H_0$.

For any proposed joint inverse put
$$
     \psi=X^4+(u-d)X^2+(v-e)X,\qquad
     H=H_0+(AX^2+BX-r\psi)/4 .
$$
By [the interval condition](SHARED-INTERVAL.md#4-the-interval-and-the-free-fourth-coordinate)
one must have
$$
 M_{\min}\ \le\ M_Z\ \le\ 0,\qquad
 M_{\min}=\frac{3AB}{4h}-\frac{3r^2}8,\qquad
 M_Z=6-\frac{3(hA+B)}{2h}+\frac{3AB}{8h}-\frac{3r^2}{16}.        \tag{4}
$$
Indeed $M_Z$ at $H_0$ is 6 since
$\mathrm{res}(L E_0^2/H_0)=2h$. Its linear term follows from
$[X^3]\,E_0(AX^2+BX)=hA+B$ and
$\mathrm{res}(L\psi E_0/H_0)=0$. For the quadratic term use
(15) of SHARED-ESCAPE, keeping the $AB$ term. The weak inequalities
apply even at a repeated marking root, without dividing by $A$
or by the first square coordinate.

**Square endings 43 and 44.** At 43 matching (1) requires
$[H]=2[\phi]$ for a centered monic quartic $\phi$. This would
give $2w=uv$, but $2w-uv=h(2-z)\ne0$. At 44 one would need
$[H]=2[L]$, which implies $h=0$. The obstructions persist under
small compatible perturbations.

**Orders 39, 40 and 42.** For any of these three orders the
necessary test $[N/Y]_+\in V$ of SEVEN-ENDINGS still holds
when the seventh product can change. Indeed replacing $Y$ by
$FG$ has no effect in this quotient through the residue. We have
$$
           N/Y=H_0L+3E_0L+O(1).
$$
Hence (7) of SHARED-INTERVAL forces $A=12,B=12h,r=0$.
This gives $M_{\min}=108>0$. Again the strict exclusion persists
by continuity.

**Orders 38 and 41.** In (8)–(13) of SHARED-ESCAPE the recovered
octic is exactly $H_c$: the residual through the relevant slots
is $-hX^{-1}$. Also $K/H_c^2=L+O(X^{-8})$. Thus $A_c=B_c=r_c=0$,
$t_0=R'_2=R'_1=0$ and $l_0=-1$. The equations become
$$
 UC=2pq,\qquad DC=2ps,\qquad C=-2p^2-1+2qs/h,
 \qquad A=-2q,\quad B=-2s,\quad r=2p .
$$
In particular
$$
                        M_{\min}=3(C+p^2+1)/2 .
$$
At $p=0$ we have $C=0$ since $UD\ne0$. At $p\ne0$ we need
$$
                 f(C)=z C^2-2p^2 C-4p^4-2p^2=0 .
$$
If $z<-1/4$, its discriminant divided by four is
$(1+4z)p^4+2zp^2<0$. If $z>2$ then $f(0)<0$ and
$$
            f(-p^2-1)=(z-2)p^4+2zp^2+z>0 .
$$
Thus both real roots are strictly greater than $-p^2-1$.
In every remaining case $M_{\min}>0$, contradicting (4).

## 3. Why the example is outside the closure

Suppose a sequence of attained prescriptions converges to (3).
Pass to one of the seven orders. By §2 only 38 or 41 can still
occur. In those orders the recovered $H_c$, the three coordinates
of (13) before adding the varying $p,q,s$, and the other input
coefficients of (12) all converge by rational recovery at $h\ne0$.
In particular the three linear coefficients in the general
expression (15) for $M_Z$ converge to those in (4).

If $|p|\to\infty$ on a subsequence, the normalized quadratic for
$C/p^2$ has limiting leading coefficient $z\ne0$. A subsequence
of these roots converges to a real root of
$z c^2-2c-4=0$. For $z<-1/4$ this is impossible. For $z>2$
both roots have $c>-1$. The calculation of SHARED-ESCAPE §3
still gives
$(M_Z-M_{\min})/p^2\to-3(c+1)/4<0$, which is impossible.
All the leading coefficients used in this calculation have limits,
so allowing the prescriptions to vary does not affect it.

Consequently $p$ stays bounded. The quadratic obtained by eliminating
$q,s$ from (12) is necessary even at $b=t_0-p=0$ by multiplication.
Its leading coefficient stays away from zero, so $C$ stays bounded.
The last equation of (12) now bounds $qs$.

If $|q|\to\infty$ on a subsequence, then $s\to0$,
$A/q\to-2$, $B\to0$. Here $AB/q\to0$, although there is no
reason to assume $AB$ bounded. In the necessary interval
$M_{\min}\le M_Z\le\theta^2/4$ both bounds divided by $|q|$
tend to zero, whereas $M_Z/q\to3$ by (15). If instead $|s|$
tends to infinity use $M_Z/s\to3/h$ in exactly the same
inequalities. Both alternatives fail. Thus $p,q,s,C$ are all
bounded and a finite subsequence gives the impossible limiting
equations of §2. The argument used no compactness of the full
circuit fibers.

## 4. Why each pair can still be matched

The two-budget statement for $Z,Y$ is already in SHARED-INTERVAL.
For $Y,N$, use orders 39, 40 or 42 with a new seventh product
allowed over $\mathcal W$. The same solution of the three linear
rows determines $A,B,r$, with $A\ne0$ near (3). Let $a_0$
vary. The upper sign test of SEVEN-ENDINGS (3) is
$$
             \big(w_*+n_1-a\big)^2\ge4\,\mathrm{res}(N/Y)/h,
        \qquad w_*=(N/Y-T)_8 .
$$
Here $n_1-a=-(\tau+2a_0)/3$. The inequality thus holds strictly
for $|a_0|$ large. Also $\delta\ne0$ by (2) of SHARED-INTERVAL.
Take two distinct positions with $p(\ell_i)>0$ and apply §2 of
that note. This realizes $Y$ through 18 over a true pencil, then
the upper sign test supplies $N$ through 43.

Here is a direct construction for the pair $Z,N$ that works
at **all** compatible heads with $h\ne0$. No 44 target is
prescribed. The two triples of these targets determine the type
in (1). For any $H$ with the indicated octic head, put
$$
    \theta=\mathrm{res}(Z/T^2)/h,\quad
    m=\mathrm{res}(Z/(HT))/h,\quad W_*=N/(T^3H)-T .
$$
Solve for $R=H+r\psi-AX^2-BX$ by
$$
 W_*-L(R-H)-c_0 H=0\quad\text{in rows }8,6,5,3 .
$$
The solution in $(r,A,B,c_0)$ exists uniquely by the three-row
determinant $-h$ after removing the octic, since multiplication
by $L$ on $\langle\psi,X^2,X\rangle$ is invertible in these
three reduced rows. When $H$ changes by $sX^2+t\psi$, the change
of $W_*$ in these four rows is $-5L(sX^2+t\psi)$. In fact
$N/(T^3H)$ has the logarithmic head of $T$, the first variation
of its denominator has factor four, and the higher changes start
at degree four with a missing cubic. Hence $A$ changes by $5s$,
$r$ changes by $-5t$, and $B,c_0$ are fixed. Choose $s$ to
give $A\ne0$, then vary $t$.

Put
$$
 \begin{aligned}
 P&=T^2+\theta TH+mH^2,\qquad G_*=TR+nH^2,\\
 D_*&=T+bH+f,\quad f\in E,\qquad q=\theta+\gamma .
 \end{aligned}
$$
We want to match $N$ through 43 by
$D_*(P+\gamma G_*)G_*$. Dividing by $T^3H$ gives exactly
the two remaining scalar conditions
$$
 \begin{aligned}
      b+q+n&=c_0,\\
      \mathrm{res}(N/(T^3H))/h
        &=m+\gamma n+bq+(b+q)n\\
        &=m+c_0q-q^2+(c_0-\theta)n-n^2 .                         \tag{5}
 \end{aligned}
$$
To verify them put $x=1/L,\ y=(R-H)/H$. The divided trial
product is
$$
      (T+bH+f)\big(1+qx+(m+\gamma n)x^2+\gamma xy\big)(1+y+nx).
$$
The four upper slots are those already solved after setting
$b+q+n=c_0$. In the residue, $Tx^2=H/L$ contributes $h$,
$Txy=R-H$ contributes zero, and the degree-zero terms coming
from the third relative order have no residue. The terms linear
in $f$ have no residue either. This gives (5). The four remaining
coefficients $4,2,1,0$ can always be set using $f$, with unit
triangular pivots.

As $|t|\to\infty$ the left side of (5) is $-10t^2+O(|t|+1)$
and $m=-3t^2+O(|t|+1)$. Indeed the binomial coefficients in
the two inverse powers of $H$ are 10 and 3. In either quadratic
term the leading residue is
$\mathrm{res}(L\psi^2/H)=-h$. Higher powers start at degree
zero with missing residue. As before, $\theta$ is constant.
Thus (5) is a circle in $(q,n)$ with squared radius
$7t^2+O(|t|+1)$. Fix $n=\theta/2$ and take either real root
for $q$ at sufficiently large $|t|$.

To implement this with actual products, use auxiliary middle
target $Y_*=PG_*$. Its two factors belong to $V^2$.
Their head data in HIGH-PAIR-44 are precisely the chosen $H,L,R$,
with $a=\theta,\ m_1=m,\ n_1=n$, by direct decomposition.
Here $a_0=0,\ \delta=\theta^2-4m>0$ and the C position is zero.
Use positions 0 and 1. Apply SHARED-INTERVAL §§2–3 to match
$Z$ through 19 and $Y_*$ through 18. In doing so set the free
coefficient of $T$ in $G$ in HIGH-PAIR-44 (1) to zero. The
resulting actual factors $F',G'$ then satisfy
$$
         \deg(G'-G_*)\le10,\qquad \deg(F'G'-PG_*)\le17 .
$$
Replacing $(P+\gamma G_*)G_*$ by $(F'+\gamma G')G'$ in the upper
product preserves every row through 43 since the change before
multiplication by $D_*$ has degree at most 30. This proves the
pair assertion in order 39 with both real markings present.

For the particular data (3) the construction can use $s=0,t=3$
starting at $H_0$, giving $A=-3,B=-3h,r=-15,c_0=0$,
$m=-21,\theta=0$. The circle becomes $q^2+n^2=58$.
For instance $q=7,n=3$ gives $\delta=48$.
For the other pairs one can use $A=12,B=12h,r=0,a_0=18$ for
$Y,N$ (upper discriminant 100), and
$A=14/3,B=0,r=4,a_0=3$ for $Z,Y$ (first position $-1$ with
first square coordinate 16).

The three pairwise constructions apply throughout a neighborhood
of (3) in the compatible data space. The simultaneous exclusion
in §3 also persists on a neighborhood. Their intersection proves
the asserted open failure of pairwise gluing.

## Verification and scope

Run the following from this directory with SymPy and assertions enabled.

```text
python -B shared_escape.py
python -B shared_hole.py
python -B head_circle.py
python -B triple_pair_audit.py
```

[Laurent identities](shared_escape.py), [the two exterior ranges](shared_hole.py),
[the circle and independent variations](head_circle.py), and
[explicit pair choices](triple_pair_audit.py) are checked in
[the local replay](shared-heads-replay.txt). The calculations with
indeterminates use reversed coefficients through drop 13. This is
enough for all the indicated residues. The interval and compactness
arguments are classical. No claim of a complete Lean proof is made.
