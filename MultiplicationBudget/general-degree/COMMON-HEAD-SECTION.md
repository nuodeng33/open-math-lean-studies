# One common head section meets every translation orbit on both sides

Use the [real same-degree costs](TYPICAL-COST.md) and
[division notation](AFFINE-GAPS.md).
This note works on the full monic spaces $\mathcal P_d$ of degree $d$,
with no centering assumed unless stated. Scaling the output restores
the full nonmonic formulation.

Let $i<j$ be any two indices from $3,4,5$. Write
$$
 r=12i-4,\qquad n=12j-4,\qquad s=j-i,\qquad k=n-r=12s .
$$
The corresponding budgets are $i+3,j+3$. Take a fixed monic real
polynomial $D$ of degree $k$. Any nonmonic divisor reduces to this
case by scaling the quotient. Write
$$
                       Y=DP+R,\qquad R\in\Pi_{k-1}.
$$
For monic $W$ of degree $d$ let $[W]$ mean the three logarithmic
drops $2,3,5$ **after centering $W$ itself**. In formulas, take
the coefficients of $z^2,z^3,z^5$ in
$$
       \log\left(z^d W(1/z-W_{d-1}/d)\right).
$$
This triple is invariant under input translation, and under
$W(X)\mapsto b^{-d} W(bX)$ its respective entries scale by
$b^{-2},b^{-3},b^{-5}$. The formal logarithm is only used on
series with constant term one.

## 1. A common graph for the full open-gap decisions

Define the triples and scalar
$$
 \Lambda=\frac{i[Y]-j[P]}s,\qquad
 \Omega=\frac{(j-1)[P]-(i-1)[Y]}s,\qquad
            G_D(P)=\Lambda_5+\Lambda_2\Lambda_3 .            \tag{1}
$$
The high entries of $Y$ used here do not depend on $R$.
Let $\Sigma_D=\{P:G_D(P)=0\}$.

**Theorem.**

1. The single equation in (1) is necessary and sufficient for a
   common pair of **formal heads**
   $$
   [P]=i[H]+(i-1)[L],\qquad [Y]=j[H]+(j-1)[L],
   $$
   where $H$ is a monic centered octic and
   $L=X^4+d_2X^2+d_1X$. The three octic head entries and $L$
   are then unique. They give genuine real four-product prefix
   data, with $h=\operatorname{res}(H/L)\ne0$ at general points
   of the graph. The compatibility is a necessary condition
   for using the same high head in the indicated histories.
   There is no assertion that either full polynomial uses this
   prescribed prefix.
2. $\Sigma_D$ is a smooth irreducible global polynomial graph
   over the coefficients of $P$ except $P_{r-5}$. Its lift to
   the upper space is exactly $\Sigma_D\times\Pi_{k-1}$ in the
   coordinates $(P,R)$.
3. Every lower input-translation orbit meets $\Sigma_D$, and
   every upper input-translation orbit meets its lift. In each
   case the number of meeting parameters is between one and
   five. A general orbit has only transverse meetings. The
   two orbit parameters are independent. No simultaneous
   translation of the two members of a fixed pair is required.
4. With gaps for the **union of all programs**, not just for
   the histories in part 1,
   $$
   \begin{aligned}
    H_{i+3,r}\ne\varnothing
      &\iff H_{i+3,r}\cap\Sigma_D
                      \text{ contains a nonempty relatively open set},\\
    H_{j+3,n}\ne\varnothing
      &\iff \{(P,R)\in\Sigma_D\times\Pi_{k-1}:DP+R\in H_{j+3,n}\}
                      \text{ contains a nonempty relatively open set}.
   \end{aligned}                                                 \tag{2}
   $$
   Every nonempty gap component in the monic space contributes
   such a relatively open set. In both lines one may further
   require $h\ne0$ and transversality to **both** translation
   actions on the base. Every generic target statement invariant
   under input translation and scaling remains true relatively
   generically on the corresponding section.

Here the histories giving the heads are B and C at 32, the unique
dominant history at 44, and the mixed $5[H]+4[L]$ histories at 56.
For instance nothing requires an A inverse at 32 or a different
56 history to have that form. The section is a test set for
complete gaps by orbit invariance alone.

**Proof of the graph statement.** The two linear equations on
triples give $[L]=\Lambda,[H]=\Omega$. For the centered quartic
$[L]=(d_2,d_1,-d_2d_1)$, giving exactly (1). For
$H=X^8+uX^6+vX^5+\cdots+wX^3+\cdots$ take
$u=\Omega_2,v=\Omega_3,w=\Omega_5+uv$.
The other three nonconstant coefficients can be chosen arbitrarily.
These shapes always admit the four-product construction of CUBIC-LINE.
The scalar $G_D$ has slope $-1$ in $P_{r-5}$: both logarithmic
fifth entries have slope one there while centering and the
second and third entries are independent of it.

To see the general guard, set $P_{r-1}=0$ and vary
$x=P_{r-2},y=P_{r-3}$, fixing row $r-4$ and solving (1).
For $[Y]$ minus $[P]$, the second entry is constant, the
third is affine in $x$ and the fifth contains no mixed term
$xy$ and no $P_{r-5}$. For the last assertion let
$b=-D_{k-1}/n$. Writing $\widehat P(z)=z^rP(1/z)$, the part
from $P$ in the centered upper logarithm is
$\log\widehat P(z/(1+bz))$ plus a term independent of $P$.
Subtracting $\log\widehat P(z)$ cancels the fifth logarithmic
coefficient and leaves only combinations of the earlier
coefficients, none having $xy$. Hence $d_2=-x+c_2$, $d_1=-y+\ell_1(x)$, $u=x+c_3$ and
$v=y+\ell_2(x)$ with fixed constants and affine $\ell_1,\ell_2$. In
$\Lambda_5=-d_2d_1$ and
$\Omega_5=([P]_5-(i-1)\Lambda_5)/i$ the $xy$ coefficients are
$-1$ and $1$ respectively. Thus in
$h=w-u d_1-v d_2+2d_2d_1$ that coefficient is 6.

## 2. Two exact quintics

For the upper translation let $P_b=\pi_D(Y(X+b))$ and consider
$G_D(P_b)$. For fixed $Y$ the centered upper logarithmic triple
does not change. The polynomial in $b$ has degree at most five,
by the triangular quotient and centering equations, or directly
by weights. As $|b|\to\infty$,
$$
 b^{-r}P_b(bX)\longrightarrow
 B_{r,n}=\pi_{X^k}((X+1)^n)
$$
by ordinary division. The reversal of $B_{r,n}$ agrees with
$(1+z)^n$ through degree $r$. Its center shift is $-n/r$.
After centering its reversal therefore agrees through that order
with $(1-nz/r)^{-k}(1-kz/r)^n$. The logarithmic entries are
$$
              C_\nu=\frac{kn(n^{\nu-1}-k^{\nu-1})}{\nu r^\nu},
                        \qquad \nu=2,3,5 .
$$
Consequently the coefficient of $b^5$ in $G_D(P_b)$, with
$c=j/s$, is
$$
 c(cC_2C_3-C_5)
  =\frac{c kn(n+k)}{r^4}
      \left(\frac{c knr}6-\frac{n^2+k^2}5\right).                 \tag{3}
$$

For lower translation put $P_a=P(X+a)$ and use
$Y_a=DP_a+R$. The lower logarithmic triple does not change.
The upper limit after dilation is
$a^{-n}Y_a(aX)\to X^k(X+1)^r$.
Its centered reversal is
$(1-rz/n)^k(1+kz/n)^r$.
The three entries are
$$
 -\frac{kr}{2n},\qquad
 -\frac{kr(r-k)}{3n^2},\qquad
 -\frac{kr(r-k)(r^2+k^2)}{5n^4}.
$$
Thus the coefficient of $a^5$ in $G_D(P_a)$, with $c'=i/s$, is
$$
 \frac{c' kr(r-k)}{n^4}
     \left(\frac{c' krn}6-\frac{r^2+k^2}5\right).                 \tag{4}
$$
Neither leading coefficient depends on the target, divisor or
remainder. Here are the two parenthetical factors.

| $(r,n)$ | (3) | (4) |
| --- | ---: | ---: |
| $(32,44)$ | $10848$ | $41072/5$ |
| $(44,56)$ | $23984$ | $19296$ |
| $(32,56)$ | $85888/5$ | $10432$ |

In all three cases $r>k$. Each polynomial has opposite signs
at the two infinities, which proves the meeting statement.

For transversality the induced upper base action is
$P\mapsto\pi_D((DP)(X+b))$, a group because translating a
remainder preserves its degree bound. Write $X$ for either this
infinitesimal field or ordinary lower translation. If $XG_D$
vanished everywhere on the graph, divisibility by $G_D$ would
follow from its slope $-1$. The derivative of $G_D$ on each
orbit would be a multiple of $G_D$ itself and the orbit starting
on the graph would stay there. This contradicts the nonzero
leading coefficient. Thus the nontransverse locus is a proper
algebraic subset of the graph, of dimension at most $r-2$.
Its sweep by one translation parameter has dimension at most
$r-1$. This proves generic transversality, including after
excluding any prescribed proper algebraic subset of the graph.
The argument upstairs is identical with the free remainder
parameters adjoined. The oriented sum of the signs of the
derivatives at the simple real roots of either quintic is $+1$
by (3)–(4).
[An exact check](common_head.py) recomputes both coefficients from
ordinary polynomials. [Replay](common-head-replay.txt).

The monic gaps and the exact cost strata are invariant under
their own translations, and the paths stay in the original
components. This proves (2). For the generic statement an
invariant lower-dimensional exceptional set cannot contain a
relatively open patch in the graph because a transverse patch sweeps
an ambient open set. The semialgebraic dimension bound gives
the claimed relative genericity.

## 3. Simultaneous matching of all three formal heads

Write $\mathcal P^0_r$ for the centered monic slice. Fix
$L=X^4+d_2X^2+d_1X$ and the three coefficients $H_4,H_2,H_1$.
Also fix two real scalars $\beta_1,\beta_2$ and two members
$f_1,f_2$ of $E=\langle1,X,X^2,X^4\rangle$.
At any one of the three levels, of index $i$, recover
$$
 [H]=\frac{[W_i]-(i-1)[L]}i,\qquad
 T=HL,\qquad D_j=T+\beta_j H+f_j\quad(j=1,2).
$$
All these choices are polynomial in the three head entries.
Then
$$
 \begin{aligned}
 W_4&=D_1 W_3+R_1,\qquad W_5=D_2 W_4+R_2,\qquad R_1,R_2\in\Pi_{11}
 \end{aligned}
$$
give a global polynomial isomorphism
$$
 \mathcal P^0_{32}\times\Pi_{11}\times\Pi_{11}
                       \ \simeq\ \mathcal P^0_{56}.            \tag{5}
$$
Indeed $[D_j]=[T]=[H]+[L]$. The products stay centered and
$[W_i]=i[H]+(i-1)[L]$ propagates in either direction by
addition of the triples. Reading $H$ back from the top target
therefore gives exactly the same two divisors. Two ordinary
monic divisions invert the map polynomially, with all remainders
retained. The dimensions are $31+12+12=55$.

In particular any lower, middle or upper target, including one
inside an open gap, belongs to an aligned triple. Its projection
from these coordinates is open and surjective. For any one fixed
target one can choose $L$ with $h\ne0$. Indeed in
$h=H_3-u d_1-v d_2+2d_2d_1$ the coefficient of $d_2d_1$ at
fixed target is
$$
 \frac{i-1}{i}+\left(\frac{i-1}{i}\right)^2
            +2\frac{i-1}{i}+2>0 .
$$
One may also start with any pair in §1 at one adjacent step,
center its two members separately, and complete by the missing
adaptive division or multiplication with a divisor as above.

The use of adaptive divisors for a global alignment has content.
For two fixed divisors both equal to $X^{12}$ and the raw
chain of quotients, all three members have the same uncentered
coefficients at drops one and two, say $t,u_0$. Their centered
second drops are $u_0-t^2/2+t^2/(2r)$ for $r=32,44,56$.
Three aligned triples have to be in arithmetic progression.
Strict convexity of $1/r$ on these degrees forces $t=0$.
Then all three logarithmic triples coincide. The additional
constraint is $[W]_5=[W]_2[W]_3$ for that common triple.
Thus translating just one member and re-forming the raw
chain with both divisors fixed cannot generically force the
two matches simultaneously.

The actual transfer of open gaps is a separate question. Even
in the aligned family (5), changing $W_3$ by $aX$ does not
change $H$ or either divisor. The affine lift theorem of
AFFINE-GAPS therefore makes the other two targets regular for
all large $|a|$ with fixed remainders. Similarly changing $W_4$
by $aX$ leaves the lower quotient unchanged and makes the
upper target regular. Thus common heads alone cannot force
pointwise propagation even within (5).

## 4. A distinction between a formal head and the program head

At the seven-product level of degree 44 the distinction holds
for every general target on either fixed-divisor common section
of §1. No genuine inverse there has the prescribed octic pair
$(H_6,H_5)$. Even its sixth coefficient cannot generally agree.

To see this, project the relevant common graph at this level to
the centered monic target by undoing its input translation.
The projection is dominant and generically finite by the quintic
test. The translation parameter is algebraic over the top five
centered entries of the degree-44 member: those entries suffice
to form (1) and the applicable quintic. All divisor coefficients
are fixed. Thus the two prescribed octic entries are algebraic
over the same high coefficient field. In contrast the rank-two
inverse derivative on the directions $3,5,6$ in SEVEN-HEAD-JETS
implies that the octic pair of each genuine seven-product
inverse is algebraically independent even over the field of
all centered coefficients except those three. In particular
it cannot equal a prescribed algebraic pair of the preceding
kind. The normalized degree-44 history is unique at a general
target. The conclusion on the geometric generic point persists
outside a proper algebraic subset of the common section by
dimension of the incidence after removing nondominant images.

The same reasoning applies on the degree-32 side to B and C
using the two low derivative ranks in [the cross-history rank](BC-HEAD-INDEPENDENCE.md)
and [the C calculation](SEVEN-HEAD-JETS.md). It does not concern an A inverse with
a different head law. This is one reason why (2) is a reduction
for the actual **union** of all programs and is not a proof by
selecting a common inverse. No assertion about a compatible
formally prescribed head should be used to discard other
inverses in a density test.

## 5. Two independently prescribed targets, using only free input changes

No division condition is imposed in this section. Keep the same
indices $i,j$. Take any two monic targets with triples $p=[P]$ and
$y=[Y]$. Write $\alpha=i/s,\ \beta=j/s$.
If
$$
              y_5+\alpha y_2 y_3\ne0,\qquad
              p_5-\beta p_2 p_3\ne0,                         \tag{6}
$$
then one can achieve a common formal head for these two
independently chosen targets by a single signed monic dilation
at the lower degree. In fact use $P_t=t^r P(X/t)$.
The condition on $L$ is exactly
$$
 F(t)=\alpha y_5-\beta t^5p_5+
       (\alpha y_2-\beta t^2p_2)(\alpha y_3-\beta t^3p_3)=0.   \tag{7}
$$
This real quintic has nonzero constant and leading coefficients
by (6), hence a nonzero real root. Both minimum costs and both
open-gap statuses are unchanged. Negative $t$ can reflect a
connected component.

The assertion is generic even when either admissible anchor is
fixed. For example fix $y$ with the first condition in (6).
The incidence of $t\ne0$ solving (7) is parametrized invertibly
by $(d_2,d_1,t)$, where
$$
 [L]=(d_2,d_1,-d_2d_1),\qquad
 [H]=(y-(j-1)[L])/j,\qquad
 [P_t]=i[H]+(i-1)[L].
$$
Here $h$ is not identically zero by the mixed coefficient
calculation of §3. In the same parameters
$$
        tF'(t)=-\frac{i}{s}(5y_5+2d_1 y_2+3d_2 y_3)
$$
on the incidence, with $p,y$ held constant in differentiating.
This is not identically zero by (6). Thus the bad sets have
dimension at most two in the three-dimensional incidence,
and the same holds for the Zariski closures of their projections
to $p$. At a fixed $p$ satisfying (6), use the reciprocal dilation
of $Y$ instead. The equation is
$$
       \alpha t^5y_5-\beta p_5+
          (\alpha t^2y_2-\beta p_2)(\alpha t^3y_3-\beta p_3)=0 ,
$$
and its logarithmic derivative on the incidence is
$(j/s)(5p_5+2d_1 p_2+3d_2 p_3)$.
This proves the analogous conclusion.

For a fixed anchor the other degree can therefore be tested
on its compatible-head hypersurface **without fixing any of its
lower coefficients**. Indeed if a full open gap occurs there
at that degree, take a general point of it and dilate as above.
One obtains a gap on the compatible-head surface at $h\ne0$,
transverse to dilation. Conversely such a gap is an actual one.
Equivalently density on this surface, in the relative sense of
the cheap image, suffices for ambient density. Necessity of
relative density follows using transversality and the invariant
exception argument of §2. This is an exact reduction for each
anchor satisfying its nonvanishing in (6).

For instance an upper anchor with triple $(0,0,1)$ puts the lower
test on the explicit surface $p_5-\beta p_2p_3=i/j$.
A lower anchor with that triple puts the upper test on
$y_5+\alpha y_2y_3=j/i$. These reductions use real signed fifth
roots. The entire lower-order remainder at the tested degree
still matters.

## 6. Simultaneous gaps with a true regular program on the other level

For any specified **two** of the three degrees, both open gaps
exist if and only if there are three aligned triples, realized by
one polynomial at each degree, such that the two specified
polynomials are in their full open gaps and the third has a
regular inverse in CUBIC-LINE using the common $H,L$. One may
start with arbitrary open patches of the two gaps, up to the
free input changes of §5. The matching is of the logarithmic
heads and does not require an actual common inverse on a gap.

Indeed, letting the two targets vary independently, the incidence
of their triples with $t\ne0$ is parametrized by the five head
entries of $H,L$ together with $t$. For each choice of degree
in CUBIC-LINE the determinant of the centered square map is
a nonzero polynomial on its source. For a general real choice
of the five entries it therefore remains a nonzero polynomial
in the other source coordinates, by testing its coefficients.
Choose those real coordinates in the open domain (positive
squared spacing when needed) with nonzero determinant.
The bad subset of the five head entries has dimension at most
four. Its product with the one scaling parameter projects to
a set of dimension at most five in the six-dimensional space
of the two target triples. The two open patches contain a pair
outside this projected set and the exceptions of §5, because
taking the three head entries is an open projection in triangular
coordinates. Therefore the signed dilation produces heads
admitting the required regular program at the third level.
The converse just reads the two prescribed gaps.

Three independently prescribed general targets cannot be
simultaneously matched by input affine changes alone.
Modulo the common dilation, the possible triples of logarithmic
heads are parametrized by the five free entries of $H,L$ and
two nonzero relative scales. This gives dimension at most seven
in the nine-dimensional space of three independent triples.
This limitation differs from the global polynomial isomorphism
(5), where the other targets are constructed from one of them.

The two-sided sections and the simultaneous existence statements
above do not infer the nonemptiness of any one gap from the
nonemptiness of another.

## 7. An invertible real comparison on arbitrarily large bounded sets

There is a way to make **both** translation choices single valued
without giving up any of the remainder coordinates. Take
$$
                  D_\lambda=X^k+\lambda X^{k-4},\qquad\lambda>0 .
$$
Use centered monic lower targets and centered monic upper targets
modulo $\Pi_{k-1}$. These two spaces have the same dimension $r-1$.
Write $p_\nu,y_\nu$ for the coefficients of the formal logarithms
of their reversals, now including drop four. All drops in use
are specified by the upper class.

**Theorem.** For every pair of compact subsets in these two spaces,
there is $\lambda_0$ such that for **each** $\lambda>\lambda_0$
the common section of §1 induces mutually inverse real analytic
maps between open domains containing the respective compact subsets.
One may instead bound just the two sets of logarithmic entries at
drops $2,3,4,5$ and leave every other coefficient arbitrary.
Every orbit used in these maps meets the section exactly once,
transversely. The induced map between complete upper polynomials
and lower polynomials with $k$ remainder coordinates is a real
analytic diffeomorphism on the corresponding domains. This is
a statement about the full real target spaces. The programs on the
two sides need not have the same reachability status.

**Proof.** For centered $P$ translate by $a$, multiply by
$D_\lambda$, then center the product by translation $-ra/n$.
For centered $Y$ translate by $b$, divide by $D_\lambda$, then
center the quotient by translation $-nb/r$. The two scalar tests
from (1) have forms
$$
 \begin{aligned}
 G_-(a)&=A_-a^5+B_-p_2a^3+C_-p_3a^2+
      \left(E_-p_2^2+\frac{4i}{s n}(r\lambda-kp_4)\right)a
       +F_-(p_2,p_3,p_5),\\
 G_+(b)&=A_+b^5+B_+y_2b^3+C_+y_3b^2+
      \left(E_+y_2^2+\frac{4j}{s r}(n\lambda-ky_4)\right)b
       +F_+(y_2,y_3,y_5).
 \end{aligned}                                                    \tag{8}
$$
Here $A_-,A_+$ are the **positive** coefficients in (4),(3)
respectively. All the lettered coefficients are fixed by $i,j$.
To check the forms, translation by $u$ of a monic degree-$m$
polynomial adds $m\log(1+uz)$ and substitutes $z/(1+uz)$ in
the old logarithmic reversal. Thus drop four contributes $-4u$
times itself to drop five. In the first case the translations
inside the product are $ka/n$ on $P$ and $-ra/n$ on the divisor.
In the second they are $-kb/r$ on $Y$ and $-nb/r$ on the
subtracted divisor logarithm. Taking a polynomial quotient changes
none of the required drops because $r>5$. The rest of (8) follows
by weight five with no weight-one coefficient in the original
centered data. In particular there is no fourth power of the
translation parameter.

For bounded input drops the derivatives in (8) are everywhere
strictly positive for large $\lambda$. Indeed the positive
quartic term dominates both possibly negative lower powers
uniformly outside a bounded interval, and the large positive
constant handles that interval. Each unique root is $O(1/\lambda)$
by the bounded constant term and the uniform lower bound on the
derivative. One must also check the opposite test at the resulting
point, whose fourth drop need not stay bounded. Starting below,
the new drops two, three and five are bounded and
$y_4=p_4+\lambda+O(1)$, so $n\lambda-ky_4=r\lambda+O(1)$.
Starting above, $p_4=y_4-\lambda+O(1)$, so
$r\lambda-kp_4=n\lambda+O(1)$. Both opposite derivatives
are therefore everywhere positive as well.

Take as domains the points with strictly positive derivative on
the entire translating line in each test, including the test
at the image. This is open by the fixed positive leading term
and local uniformity at infinity. If the matching lower shift
is $a$, the upper inverse shift is $b=ra/n$. The centered
classes thus recover each other by uniqueness. The implicit
function theorem proves real analyticity in both directions.
In full coordinates record the remainder **before** the final
centering in the forward map. Translation preserves degrees below
$k$ and acts invertibly on that space, proving the last assertion.
$\square$

The domain on either side is determined by the four head entries.
In particular the comparison can include an entire cubic line on
each side. The identity $b=ra/n$ refers to the individually
centered starting forms and does not impose equal translations.
This construction avoids choosing among competing roots over
bounded head data. It does not give a real program inverse.

## 8. Even one-to-one real comparisons can separate both open-gap tests

Use
$$
 D_t=X^k+t^4 X^{k-4}+t^7 X^{k-7},\qquad t>0 .
$$
All the tests in §7 are unchanged with $\lambda=t^4$ because
the new term first appears at drop seven. Consider the full
diffeomorphism of §7, using the uncentered remainder before the
final centering as the extra $k$ coordinates. For any two compact
sets of input data on opposite sides, the **same** map, for
every sufficiently large $t$, has both of the following properties.

* Every point of the lower compact set, with any prescribed
  remainders in a fixed bounded set, gives a regular upper target.
* Every point of the upper compact set gives a regular lower target
  under the inverse map, regardless of its upper cost.

The lower compact set is in the full centered monic space.
For the upper compact set one may bound only the high block,
since the first quotient ignores the remainder. The assertions
also hold on neighborhoods of the compact sets. Here regular means
interior via a real analytic program with invertible centered
coefficient differential.

**Proof.** In the forward map the translation is $O(t^{-4})$,
so input dilation by $t$ and division by $t^n$ give the uniform
limit
$$
              C_n=X^n+X^{n-4}+X^{n-7} .
$$
In the other direction divide by $D_t$ after the upper translation,
also $O(t^{-4})$. The corresponding normalized quotient has limit
$$
             B_r=\left[\frac{X^r}{1+X^{-4}+X^{-7}}\right]_+ .
$$
This follows by continuity of monic division after dilation.
Final centering leaves both limits unchanged. The limits depend
on just one of the two degrees in each direction. It therefore
suffices to exhibit four regular points for all three comparisons.

[Forward integer check](shared_orbits.py) ·
[dyadic seeds](shared_orbits.json) · [replay](shared-orbits-replay.txt).
Use the actual C, seven-product and row-39 eight-product charts of
[CUBIC-LINE](CUBIC-LINE.md). The program checks the signs and
ordinary centered rows by full polynomial multiplication. For the
two quotients the recurrence $v_i=-v_{i+4}-v_{i+7}$ starts below
the monic term, taking entries above it as zero. On closed source
boxes of radius $2^{-76}$ about the refined points the fixed
preconditioners have maximum row-sum norm below $2^{34}$,
center correction below $2^{-130}$ and derivative defect below
$1/16$. The polar squared spacings exceed $1/8192$ on their boxes.
The strict contraction gives regular actual inverses on a
coefficient neighborhood, for example of radius $2^{-112}$ in
the centered rows. Undoing the free operations proves both
claims. $\square$

An [independent real-ball verification](orbits_qcheck.py)
uses python-flint at 640 bits with the two explicit products and
their positive spacing. It verifies the same four regularities
on boxes of radius $2^{-220}$. [Replay](orbits-qcheck-replay.txt).

There is a precise consequence for a comparison that selects just
one root of the **same** alignment test. If either budget has an
open gap, take any relatively compact open patch inside it. The
unique comparison above takes the patch into the regular region
at the other budget for all sufficiently large $t$. This works
in both directions, including when there are patches at both
budgets. One can require $h\ne0$ by shrinking the patch for a
fixed such $t$, by §2. Thus neither charging all $k$ remainder
coordinates nor making the comparison invertible and matching
the formal heads suffices for pointwise transfer. These are
conditional counterexamples to a proof method, not counterexamples
to either cost inequality. The actual lower and upper inverses
are allowed to have different prefixes.
