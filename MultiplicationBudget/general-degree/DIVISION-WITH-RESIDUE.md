# Real divisions with a true divisor, a true residue and independently cheap quotients

Use the ordinary centered monic same-degree models of [TYPICAL-COST](TYPICAL-COST.md),
with $(r,n)=(32,44)$ or $(44,56)$. Write $k=3$ or $4$ respectively.
All constructions use real finite polynomials. Write $\pi_D$ for
monic polynomial quotient and $\rho_D$ for remainder, and
$\operatorname{res}=[X^{-1}]$ at infinity.
The symbols $[P]$ for a monic centered polynomial mean its
logarithmic drops $2,3,5$ after stripping the leading monomial.
These three numbers add under multiplication.

**Results.** Fix any monic centered degree-$n$ polynomial $N$.

1. For **every** true four-product space $V$ of the form in §1
   with $h\ne0$, there exist monic twelves $D\in V$ whose
   coefficients can be arbitrarily large, with
   $$
                    \rho_D N\in\Pi_6+H\Pi_2 .
   $$
   Just one further product of any prescribed type A, B or C
   suffices to represent this residue modulo $D$. The same $D$
   works for all three. These are full residue statements,
   without dropping any low coefficient.
2. At each such $D$, types B and C permit a representative $w$
   in their five-product space for which
   $$
                      N=D Y+w
   $$
   has an actual **regular** lower-budget program for its factor
   $Y$. This holds in all three charts at degree 32, or in the
   dominant chart at 44. At the second step the C product can be
   accompanied by an arbitrary second true mark with the required
   distinct position, giving the whole degree-44 six-product
   prefix and history-39 residue architecture.
3. Suppose $([N]_3,[N]_5)\ne(0,0)$, subscripts here indicating
   drops. One may choose $V$ satisfying the simultaneous head
   identities
   $$
     [N]=(k+1)[H]+k[L],\qquad
     [\pi_D N]=k[H]+(k-1)[L].
   $$
   With that **same** $V,D$ the unmodified quotient $\pi_D N$
   and the three actual factors $Y$ in the different identities
   $N=DY+w$ can **all** be taken regular at the lower budget.
   The assertions hold locally on full-dimensional sets of targets.
   The exclusion on the two head numbers may be dropped if the
   simultaneous head identities are not required.
4. For every general target these choices can simultaneously exclude
   **all** lower programs supplying the proposed divisor, even after
   independent affine changes of variable. The exceptional set has
   codimension at least five in each general eight-dimensional fiber
   of the construction. See §4. At $[N]_3\ne0$ the lower inverses
   used for part 3 can even have
   an octic coefficient bounded away from the required one. In
   particular the simultaneous relations can all hold with a
   mismatch visible at drop three.

5. At $n=56,\ N_{53}\ne0$ a single second divisor works
   simultaneously at all four resulting degree-44 polynomials.
   The four degree-32 quotients agree modulo constants and all
   have the real lower inverses and genuine residue choices.
   All three divisor exclusions hold simultaneously. See §5.

The four products delivering the divisor and the one or two
products delivering the residue are real. The new point compared
with [COMMON-FIBER](COMMON-FIBER.md) is that **the actual residue of the given input**
is represented on the divisor side. That note places the divisor
inside a program for the unmodified quotient but can change the
residue. Here the regular programs for the lower factors may need
entirely different registers. The existence of both separate
programs does not establish membership at the upper budget.
The same limitation applies if the lower budget is assumed dense.

## 1. The two tests on the remainder

Use
$$
 \begin{gathered}
 E=\langle1,X,X^2,X^4\rangle,\quad
 L=X^4+dX^2+eX,\quad
 H=X^8+uX^6+vX^5+b_4 X^4+w_3 X^3+b_2 X^2+b_1X,\\
 h=\operatorname{res}(H/L)=w_3-ue-vd+2de\ne0,\quad
 T=HL,\qquad V=E+\langle H,T\rangle .
 \end{gathered}
$$
These are genuine four-product spaces. The quartic uses the
square of $X^2$. Multiply two quartics with lower coefficients
on $X^2,X$, with the two $X^2$ coefficients distinct and summing
to $u$. The $X$ coefficients then solve a nonsingular two-by-two
system for $v,w_3$. Correct in $E$, then multiply $H,L$.
The coefficient at $X^7$ is zero throughout.

Write
$$
                  D=H(L+\ell)+q,\qquad q\in E .
$$
This varies over all monic twelves in $V$. Put $R=\rho_D N$.
The two exact equations
$$
              \operatorname{res}(N/D)=0,\qquad
              \operatorname{res}(LN/D)=0                            \tag{1}
$$
are equivalent to $R\in\Pi_6+H\Pi_2$. Indeed the first is
$R_{11}=0$, and
$$
    \operatorname{res}\frac{(L+\ell)N}{D}
          =\operatorname{res}\frac{(L+\ell)R}{D}
          =\operatorname{res}\frac{R}{H} ,
$$
because $\deg(Rq/(DH))\le-5$. Once the first equation is imposed,
the second says that the remainder on division of $R$ by $H$
has degree at most six. The quotient there has degree at most two.
No roots of $D$ or $H$ enter the test.

We now solve (1) on a tail for **all** $N,V$. Set
$$
       D=T+A s^4 H+B s^8 X^4+s^{10}X^2+s^{11}X+F s^{12},
                 \qquad s>0 .
$$
Use $A=1$ for 44 and $A=0$ for 56. Divide the two equations by
$s^{n-11},s^{n-7}$ respectively. After $X\mapsto sX$ these are
analytic in $1/s$ through zero, since Laurent coefficients of
the inverse of a monic polynomial at infinity are polynomials.
Their limiting equations are coefficients $n-11,n-7$ of
$$
         \big(1+A z^4+B z^8+z^{10}+z^{11}+F z^{12}\big)^{-1}.
$$
Only the leading rows of $N,H,L$ occur.

* At 44 the two functions are
  $$
        -21+24B-6F,\qquad 2(17-30B+12F+6B^2).
  $$
  Set $F=4B-7/2$ and take either real simple root of
  $6B^2+18B-25=0$. This is a regular zero.
* At 56 they are
  $$
        2(-10B^3+6F^2+2F),\qquad -10B(6BF+B+2).
  $$
  The origin is a zero with determinant 80 in the order $B,F$.

For instance these identities follow from $r_0=1$ and
$r_i=-A r_{i-4}-B r_{i-8}-r_{i-10}-r_{i-11}-F r_{i-12}$ for
$i>0$ with negative indices zero. The implicit function theorem
supplies real $B,F$ for every sufficiently large $s$, jointly
analytic with the data. The assertion is locally uniform in those
data. The first and fourth powers of $X$ have their indicated
coefficients regardless of the lower terms of $H,T$ in the limit.

## 2. One actual product of each type covers the residue

Suppose (1) holds and write $R=R_0+H(aX^2+bX)$ modulo $V$,
where $R_0\in\Pi_6$. Choose a sufficiently large real $\lambda$
and put
$$
     \phi=L+(aX^2+bX)/\lambda .
$$
We claim that with $J=\lambda H+U$ for a suitable
$U\in\langle X^4,X^2,X\rangle$,
$$
                         R=J\phi+w_0,\qquad w_0\in V .              \tag{2}
$$
In fact $\lambda H\phi=\lambda T+H(aX^2+bX)$.
Multiplication by $\phi=X^4+d'X^2+e'X$ on
$\langle X^4,X^2,X\rangle$ modulo $E+\mathbb R H$ in rows
$6,5,3$ has matrix
$$
       \begin{pmatrix}
           d'-u&1&0\\ e'-v&0&1\\ -w_3&e'&d'
       \end{pmatrix}.
$$
Its determinant is $-w_3+ue'+vd'-2d'e'$, tending to $-h$.
This proves (2) by solving for $U$. It gives analytic choices
locally after $\lambda$ is fixed large enough. In particular
the representative in (2) is an exact equality, before taking
any remainder.

Use the following individual fifth products with $t\ne0$. Write
$Z=\pi_D N$, and let the corresponding representative $w$
and actual factor $Y$ be
$$
\begin{array}{c|c|l|l}
 \text{type}&\text{fifth product }P & w & Y\\\hline
 A&(D+J)\phi&P+w_0&Z-\phi\\
 B&(D+t^{-1}\phi)J&tP+w_0&Z-tJ\\
 C&(D+tJ)(D+t^{-1}\phi)&P+w_0&Z-D-tJ-t^{-1}\phi.
\end{array}                                                       \tag{3}
$$
In every case $N=DY+w$ exactly. The heads of the products are
$12+4,12+8,12+12$. For type C the coefficient on degree twenty
in the difference from $D^2$ is $t\lambda$. Thus, for instance,
$D^2$ can be made as the second mark, or use any other product
of two monic twelves with a different degree-twenty coefficient.
These two real products span the required pencil modulo $V$.
No assumption about a splitting field or complex marks is used.

For B and C the actual $Y$ tends along the direction $-J$ of
degree eight when $t\to+\infty$ or $-\infty$. The small correction
at C lies in $E$. By [ALL-LINES](ALL-LINES.md) the full lines have regular
lower programs on both tails, with the four entries on $E$
freely assignable. This uses no assumption about regularity
of $Z$. It proves the first two results.

## 3. Regular unmodified quotient and matching the three high identities

Write
$$
             (\xi,\beta,\zeta)=[N],\qquad
                   \beta=N_{n-3},\quad \zeta=N_{n-5}-\xi\beta .
$$
Take a small real parameter $\tau$ and require
$$
 (k+1)u+kd=\xi,\quad
 (k+1)v+ke=\beta,\quad
 (k+1)(w_3-uv)-kde=\zeta,\qquad
                  v+e=\beta-\tau .
$$
Explicitly
$$
 u=\frac{\xi-kd}{k+1},\quad
 v=-(k-1)\beta+k\tau,\quad e=k\beta-(k+1)\tau,\qquad
 w_3=uv+\frac{\zeta+kde}{k+1}.
$$
The three lower coefficients $b_4,b_2,b_1$ of $H$ are arbitrary.
All these choices use finite coefficients. We have
$$
           [D]=[H]+[L],\quad [Z]=[N]-[D]=k[H]+(k-1)[L].
$$
Every actual $Y$ of (3) has this same triple, since the
corrections have degree at most twelve. In particular the third
drop of all four lower polynomials is $\tau$.
At $\tau=0$ their ordinary fifth drop is
$$
                       \gamma=\frac{k\zeta+de}{k+1} .
$$
When $\beta\ne0$ choose $d$ so that $\gamma h\ne0$ at zero.
Indeed the displayed $\gamma$ is affine with nonzero slope.
For $h=uv+(\zeta+kde)/(k+1)-ue-vd+2de$, the coefficient of
$d$ is also nonzero at zero. Direct substitution gives
$(3k-1)(2k+1)\beta/(k+1)$. When $\beta=0$ but $\zeta\ne0$, both tests already
hold at zero. Fix the remaining constants, then a sufficiently
large finite $s$ in §1 and a sufficiently large finite $\lambda$
in §2 so both solutions persist analytically near zero.
Keep $t$ fixed and nonzero. All lower coefficients stay bounded.

The real construction of [THIRD-DROP](THIRD-DROP.md) now applies to $Z$ and the
three actual $Y$ for all sufficiently small $0<|\tau|$, at
**all** of its lower charts. The full active radii stay bounded,
the third drops tend to zero and the fifth drops stay bounded
away from zero. The same argument works for $t$ in any prescribed
compact subset of the nonzero real line. All strict tests and the
regular inverses persist on neighborhoods. The type A **factor** can therefore use a six-product B or C
inverse. This need not supply our type A fifth product.

If the head identities are not imposed, the same argument for
arbitrary $N$ uses $e=0$, $v=\beta-\tau$, $d=0,u=0$, and
any $w_3$ avoiding $0,\zeta$. Then $h=w_3\ne0$ and the fifth
coefficient of $Z$ at zero is $\zeta-w_3\ne0$. The entire
construction therefore applies even when $\beta=\zeta=0$.

Finally at $\beta\ne0$, the chosen octic has
$v\to-(k-1)\beta\ne0$. In each of the lower inverses of
THIRD-DROP the actual octic fifth coefficient tends to zero.
Indeed for the bounded normalized inverse the fifth
coefficient of the octic has weight three. Undoing the change
of scale multiplies that input by $t_0/s_0^3=s_0^2\gamma$
with $s_0^2=\tau/(a\gamma)$ in the notation of the scale equation
in THIRD-DROP §1. All octics are centered and a change modulo
$E$ cannot alter this coefficient. This proves the separation
for the **selected** lower inverses.

## 4. Excluding every possible lower register space

Here we impose the head identities of §3 and work throughout the
algebraic incidence, with leading and next coefficients normalized.
The construction of §3 will provide real open pieces. Use the
following free coordinates:

* a centered monic lower polynomial $Z$,
* $d,e,b_4,b_2,b_1$, recovering $u,v,w_3$ from
  $[Z]=k[H]+(k-1)[L]$,
* $\ell,q\in\mathbb R\times E$ for $D=H(L+\ell)+q$,
* the ten coordinates of $R$ in $\Pi_6+H\Pi_2$.

Set $N=DZ+R$. Thus $[N]=(k+1)[H]+k[L]$ automatically. Restrict
to $h\ne0$ and open guards required below. The fixed scalars
$\lambda,t$ in (2)–(3) can be chosen from a countable list, or
as follows to stay within a single open chart. Use $t=1$ and,
for $\lambda$, choose a positive rational function large enough
to ensure the determinant in §2 does not vanish. For example,
at $d'=d+a/\lambda,\ e'=e+b/\lambda$ write
$w_3-ue'-vd'+2d'e'=h+c_1/\lambda+c_2/\lambda^2$.
Take $\lambda=4(1+(c_1/h)^2+(c_2/h)^2)$. Then $\lambda\ge4$
and $|c_i/h|/\lambda\le1/8$ for $i=1,2$. These choices are
analytic on the real chart. They depend on $Z$ only through
its three logarithmic head numbers once the other coordinates
are fixed. They stay finite near the data at $\tau=0$ in §3.

This incidence has dimension $r-1+5+5+10=n+7$. Its projection
to $N$ is dominant, since §3 gives a real local section near
every point with the stated nonvanishing head condition. In
particular the general fiber dimension is eight. The regular
real programs of §3 give a relatively open nonempty subset of
such a fiber for every general real $N$. Indeed a smooth real
section has surjective differential to the target and the
lower regular image is open.

At fixed $Z$ the map to $D$ has rank **ten** and is rationally
invertible onto its image. In fact
$$
              [L]=k[D]-[Z],\qquad [H]=[Z]-(k-1)[D] .
$$
The only equation on the centered monic $D$ is
$$
 (k[D]_5-[Z]_5)+(k[D]_2-[Z]_2)(k[D]_3-[Z]_3)=0,                  \tag{4}
$$
with $h\ne0$ understood. Once the two entries $d,e$ and the
three $u,v,w_3$ are known, the affine linear system at rows
$8,6,5,3$ of $D$ for $b_4,b_2,b_1,\ell$ has matrix
$$
 \begin{pmatrix}
 1&0&0&1\\ d&1&0&u\\ e&0&1&v\\ 0&e&d&w_3
 \end{pmatrix},\qquad \det=h .
$$
The remaining entries recover $q$. This proves the assertion.

By saturation and the history classification in [SYNTHESIS](SYNTHESIS.md),
a general centered monic $Z$ has finitely many possible final
lower spaces, even over the complexes. Each has a subspace of
degree at most twelve with basis $1,X,X^2,X^4,H',T'$ in centered
coordinates. Any monic twelve $D'$ therein has a fixed triple
$[D']$ and five free coefficients. This includes A, where no
assumption on its extra quartic is necessary. For independent
affine changes mapping a normalized $D'$ to a normalized $D$,
the translation is determined by centering. The remaining
factor $s\ne0$ scales each entry of the triple by $s^i$ for
$i=2,3,5$. Substitution in (4) gives a polynomial in $s$ with
constant term $[Z]_2[Z]_3-[Z]_5\ne0$ at general $Z$. Thus only
finitely many scales can work. All the matching $D$ together
have dimension at most five out of ten.

For each of the three polynomials $Y$ in (3) one can replace
$Z$ by $Y$ in this coordinate argument. They have the same
triple and differ by a correction of degree at most twelve
depending only on the triple and the other free coordinates.
This is an invertible triangular change, including with the
rational choice of $\lambda$ made above. The matching
incidences for any of the four lower polynomials therefore
have dimension at most $n+2$ over their general lower locus.
Remove the proper lower exceptions from the full incidence.
They cannot contain the nonempty eight-dimensional real
open subsets supplied by §3 over a general upper target, by
the fiber dimension bound. Over a general $N$ the matching
incidences themselves have dimension at most three. The
exceptional algebraic tests may be taken over the complexes.
The dimension bounds use the algebraic closures of the
incidences before discarding proper parameter conditions.

The same exclusions at general lower data apply to limits
of actual final spaces. For each ordinary history take the
closure of the incidence of its outputs with its register
flag in the product with the projective flag variety.
Nondominant output sets are excluded at general targets.
The general fiber of the closure is finite, and any new
boundary of the ordinary pivot chart has smaller dimension,
so it too is absent over general targets. The surviving
spaces retain the same pivots. Moreover, a converging sequence
of monic twelves after additional independent affine changes
cannot evade the finite scale argument. For converging lower
spaces with these pivots, their normalized triples converge.
Choose the general lower data also so that each $[D']$ has
nonzero second entry. This is open and holds generically on
each dominant family by varying the ordinary octic and
twelve. Diverging dilation factors then contradict bounded
second entries of $[D]$, and dilation tending to zero
contradicts (4) at $s=0$. At finite nonzero scale the claimed
containment passes to the limit.

Thus on the real open subsets above one can select data for
which no realization of any of the four lower polynomials,
nor any limiting lower space, can supply this divisor,
even up to independent invertible affine input changes.
An upper attainment through a different divisor is not
excluded. The estimates are dimension estimates on the
chosen incidence, independent of the number of competing
real lower inverse sheets.

## 5. Two successive divisions with one second divisor for all four first factors

Fix $N$ of degree 56 with $\beta=N_{53}\ne0$. The two steps
can be made simultaneously. Apply §3 with $k=4$ and take
$\tau$ sufficiently small and nonzero. We have $[Z]=(a,b,c)$
with $b=\tau$ and $c$ bounded away from zero as $\tau\to0$.
Write $[D]=(p,q_*,r_*)$. Thus $q_*=\beta-b$.
The four degree-44 polynomials
$$
                       Z,\quad Y_A,\quad Y_B,\quad Y_C
$$
are regular genuine lower outputs, differ by elements of $V$
and have the same three head numbers.

Use a second four-product space $V'$ as in §1 with primed
coefficients. Impose
$$
            [Z]=4[H']+3[L'],\qquad e'=3b-4\tau_2 .
$$
This makes the third drop at degree 32 equal to $\tau_2$.
Set $d'=d$. The reason for this single shared coordinate is the
identity
$$
     [D]-[H']=\frac{[L]+3[L']}{4},\qquad
     \operatorname{res}(D/H')=-\frac3{16}(d-d')(e-e').              \tag{5}
$$
Indeed the first follows by subtracting the head formulas.
The monic centered Laurent series $D/H'$ has degree four,
so its residue is the fifth logarithmic drop plus the product
of the second and third drops. Substitution gives the second
identity. Keep the three low coefficients of $H'$ arbitrary
and bounded. At $b=\tau_2=0$ the residue $h'$ of the second
prefix equals $c/4$ and the ordinary fifth coefficient of the
second quotient is $3c/4$. Both are nonzero. The choice of
the first $\tau$ may therefore be made so these two tests
hold at $\tau_2=0$ before taking $\tau_2$ small and nonzero.

Use §1 to solve the pair (1) at $Z$ for a common $D'\in V'$.
The same equations then hold for all four degree-44 inputs.
In fact they hold on all of $V$ as homogeneous conditions
on the input. The space $V$ is spanned by $E,H,D$. For $E,H$
the first residue vanishes by degree and the second by degree
or centering. For $D$ the first residue vanishes by centering,
and the second follows from (5) by the identity in §1 applied
to its remainder $D-D'$.

In particular all four unmodified quotients on division by
$D'$ agree modulo constants, since the input differences
have degree at most twelve. Two examples agree exactly with
$\pi_{D'}Z$, namely the quotients of $Y_A,Y_B$. The fourth
is $\pi_{D'}Z-1$. Moreover
$$
                              \pi_{D'}Z=\pi_{DD'}N
$$
by ordinary long division. Apply (2)–(3) to all four remainders.
This uses the one common $V',D'$ with separately chosen fifth
products. Hold all the finite scales fixed near $\tau_2=0$
after the implicit inversions. Taking $\tau_2$ sufficiently
small and nonzero makes **all** unmodified quotients and the
three corrected factors of **each** degree-44 input regular
six-product outputs in A, B and C separately, by the same
estimate of §3. The second divisors and products can also be
taken locally analytic in the upper target. No single program
is required to output several different degree-32 inputs.

### Simultaneous exclusion in the two steps

Use $t=1$ and the rational choices of $\lambda$ from §4 for
each step and each residue, to specify a single chart. Retain
the nonzero two-by-two residue Jacobians of §1 at both stages.
The dimension of the joint incidence is $70$, and its general
fiber over the degree-56 target has dimension **fifteen**.
For every general $N$ one can simultaneously achieve all the
real choices above and exclude all three of the following
events, allowing independent affine coordinate changes and
limiting lower spaces in each event.

| Event | Maximum dimension on the general fiber after removing nongeneral lower targets |
|---|---:|
| $D$ supplied by any of the four degree-44 factors | 10 |
| $D'$ supplied by any unmodified or corrected degree-32 factor | 10 |
| $DD'$ supplied by any unmodified or corrected degree-32 factor | 3 |

For the proof start at the bottom, with a free monic centered
degree-32 polynomial $Z'$. Use the twenty primed parameters of §4
to form $Z=D'Z'+R'$ of degree 44. Then use the twenty unprimed
parameters there to form $N=DZ+R$, with just $d=d'$ imposed.
The dimension is $31+20+20-1=70$. For fixed first-level data,
the additional choices use $e',b_4',b_2',b_1',\ell',q'$ with
the two independent equations (1), giving seven degrees of
freedom. This proves the first row by §4. The local constructions
give a smooth section to the upper targets on the indicated
open sets, so the general fiber has dimension $70-55=15$,
and the regularity conditions hold on a relatively open real
subset of that dimension.

For fixed $Z'$ the primed divisor has rank ten by §4. Given
$D'$ the primed prefix and the three upper numbers of $Z$ are
already known by the same recovery. Thus the unprimed divisor
has rank nine in the remaining coordinates since $d=d'$.
The ordered pair has rank nineteen. Multiplication into $DD'$
also has image dimension nineteen, since a monic polynomial has
only finitely many decompositions into two monic factors over
$\mathbb C$. For the second row use the same five-dimensional
bound on a matching $D'$ as in §4. For the third row only a
type C final space can contain a polynomial of degree 24.
Its monic choices have dimension six, and independent affine
changes with centering give dimension at most seven. The
dimension loss is therefore at least $19-7=12$. As in §4
the possible limiting spaces at a general target have the
ordinary pivots. The centered coefficient at drop two of the
monic 24 is generically nonzero by variation of $T$. Thus
an unbounded dilation cannot approach a finite normalized
product. A zero dilation would require $DD'=X^{24}$, which
may be included in the same dimension bound.

For all the other bottom factors the proof is unchanged.
The four first-level factors differ from $Z$ by shifts
depending only on the free parameters and the upper numbers
of $Z'$, since the upper numbers of $Z$ depend only on those
data. Their primed remainders are $R'$ plus the remainders
of these shifts. All resulting second-level choices again
depend only on the free parameters and the three upper numbers
of $Z'$. Hence each unmodified or corrected bottom factor can
replace $Z'$ by an invertible triangular coordinate change.
The same dimension bounds hold for every one of this finite
list. Proper algebraic exceptions on any of the lower targets
can be removed as in §4, and their projections do not exhaust
the open fifteen-dimensional fibers over a general $N$.

## 6. Consequence and exact limitation for the full closures

These statements separate three independent requirements. The
degree-twelve factor must be available, the residue must be freely
representable, and the lower input must itself admit the lower
budget. They all hold at every target when the programs for the
individual requirements may be chosen separately as above.
At the general targets the three head equations can also be
imposed before making the choices. Thus even allowing the actual
divisor and full true residue architecture to vary with the
input, failure of **this separated test** cannot witness an open
gap of any of the three original budgets.

For a genuine ascent, the very same lower program would have to
produce $Y$ while supplying $D$ and the appropriate $w$ or its
correctable representative. Nothing here assigns to its last
gates the product used for the residue in (3). At degree 44 the
extra requirement for ascent to 56 involves the actual unordered
pair of positions in the same six-product space. At 32 the naive
single-product extensions also have the codimension loss in
COMMON-FIBER. No implication between the three positive worst
errors is proved by separate real feasibility.

## 7. Audit

The two leading systems in §1, the determinant and the two-step
compatibility are checked in [this script](division_with_residue.py).
See [the local replay](shared-division-replay.txt). The general-fiber
argument uses the proper algebraic exclusions as stated, including
when the lower polynomials are changed by the triangular corrections.
A result at a prescribed general target does not exclude a special
choice in its exceptional locus. [ONE-CHANGE](ONE-CHANGE.md) allows
actual sharing of the first five products in the second transition.
