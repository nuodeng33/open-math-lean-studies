# A scalar residue and three full divisor branches at degree 56

Work with the adjacent degrees of [CUBIC-LINE](CUBIC-LINE.md). The condition here is
weaker than the two residue conditions in [DIVISION-WITH-RESIDUE](DIVISION-WITH-RESIDUE.md) §1.
Leaving the eleventh row available is essential for the full-dimensional
comparison with history 39. In §§1–3 the prefix is arbitrary subject
to a logarithmic head constraint. Section 4 imposes its recovery on a
true seven-product inverse without choosing a branch in advance.

## 1. Two constraints before solving for a lower program

Fix a real centered monic $N$ of degree $n=12k+8$, $k=3$ or 4. Use
$$
 \begin{gathered}
  E=\langle1,X,X^2,X^4\rangle,\qquad
  H=X^8+uX^6+vX^5+H_4X^4+wX^3+H_2X^2+H_1X,\\
  L=X^4+dX^2+eX,\quad V=E+\langle H,HL\rangle,\qquad
  h=w-ue-vd+2de\ne0,\\
  D=H(L+j)+f+t,\qquad f\in\langle X^4,X^2,X\rangle,\quad
  j,t\in\mathbb R,\qquad
  Z=\pi_D N,\quad R=\rho_D N.
 \end{gathered}
$$
Brackets denote logarithmic drops $2,3,5$. For a centered monic of degree $a$ and ordinary descending coefficients $c_i$ at degree $a-i$, this means $(c_2,c_3,c_5-c_2 c_3)$. Require
$$
       [N]=(k+1)[H]+k[L],\qquad [Z]=k[H]+(k-1)[L].               \tag{1}
$$
Prescribe $d,e$, solve the first equality for $u,v,w$ and prescribe
$H_4,H_2,H_1$ freely. Then $[D]=[H]+[L]$ and the second equality is
automatic. The ten parameters including $j,f,t$ are independent.
They reproduce all centered monic twelves satisfying the single
constraint that $(k+1)[D]-[N]$ be a quartic head, on $h\ne0$.
Indeed $[L]=(k+1)[D]-[N]$ and $[H]=[N]-k[D]$. For clarity the entire expansion of $D$ below the monic and
centered terms is
$$
\begin{aligned}
 D_{10}&=u+d,&D_9&=v+e,\\
 D_8&=H_4+ud+j,&D_7&=w+ue+vd,\\
 D_6&=H_2+dH_4+ve+ju,&D_5&=H_1+dw+eH_4+jv,\\
 D_4&=dH_2+ew+jH_4+f_4,&D_3&=dH_1+eH_2+jw,\\
 D_2&=eH_1+jH_2+f_2,&D_1&=jH_1+f_1,\qquad D_0=t.
\end{aligned}
$$
Put $a_8=D_8-ud$, $a_6=D_6-ve$, $a_5=D_5-dw$. Recover
$$
 H_4=\frac{d a_5+e a_6+a_8(w-dv-eu)-D_3}{h},\quad j=a_8-H_4 ,
$$
then $H_2=a_6-dH_4-ju$, $H_1=a_5-eH_4-jv$ and the free entries.
Indeed the numerator is exactly $hH_4$ by the displayed expansion.
Thus (1) is a smooth divisor constraint. In ordinary divisorial
coordinates it fixes $D_7$ with nonzero constant pivot.

For $k=4$ these relations are necessary at a general true contact of
history 39 with this prefix, including when $Z$ incorporates the
quotient of a final readout. The second necessary condition is
$$
 \boxed{\quad \Phi(N,D)=\operatorname{res}\frac{R}{H}
          =\operatorname{res}\frac{N(L+j)}{D}
          =R_7-uR_9-vR_{10}-(H_4-u^2)R_{11}=0 .\quad}            \tag{2}
$$
Indeed write $N=DZ^0+w'$ with $w'\in W$, the span of $V$ and the
two parallel products. By [COMMON-FIBER](COMMON-FIBER.md) §2 one has $\pi_D W\subset V$,
so $R=w'-D\pi_Dw'\in V^2$. Every member of $V^2$ has zero residue
on division by $H$. Modulo $H$ it is a sum of products of elements of
$E$, which have degree at most eight and no seventh entry.
This proves necessity. The two expressions with Laurent residues
agree by DIVISION-WITH-RESIDUE §1, or by observing that
$(L+j)R/D-R/H$ has degree at most $-5$ at infinity.
The last equality follows by expanding $1/H$.
At $k=3$ the same conclusions hold for the extensions using the
head pattern (1), such as the B and C extensions. They are not asserted
for all seven-product programs.

Equations (1) and (2) are intrinsic tests of $D$ alone at fixed $N$.
For example, fix all coefficients except $N_7$. At every genuine
contact with $h\ne0$ one must have
$$
       N_7=[DZ]_7+uR_9+vR_{10}+(H_4-u^2)R_{11}.                 \tag{3}
$$
The right side depends only on $N_{\ge8}$ and $D$, and its only
possible denominator in a finite divisor chart is $h$. In particular
no pole in the seven-product inverse, in its primitive polynomial or
in the residue solve can by itself send $N_7$ to infinity while $D$
is bounded and $h$ stays away from zero. This applies to the full
contact, with the other ten discrepancy conditions retained.

Moreover (2) is exactly the membership test for $R\in\rho_D(V^2)$.
Indeed $V^2$ contains $\Pi_6$ and $H\Pi_2$ and $H^2$. The last
polynomial reduced modulo $D$ has eleventh coefficient $h$.
To see this write $H=(L+j)Q+J$ with $Q$ centered monic quartic,
$\deg J\le3$, $J_3=h$. Then $\rho_D H^2=HJ-Q(f+t)$. These eleven
directions have distinct leading degrees $0,\ldots,6,8,9,10,11$.
This also proves directly that no such finite direction can have
degree seven.

## 2. The constant of the divisor solves one equation globally

Write
$$
        p=w-uv+ue+vd-2de,\qquad q=(u-2d)(v-2e),\qquad
        r_i=i(p+iq).
$$
Then $r_1=h$. If $C=[N]_5$, $A=[N]_2$, $B=[N]_3$, one has
$$
  p=\frac{C+Ae+Bd-(3k+2)de}{k+1},\qquad
  q=\frac{(A-(3k+2)d)(B-(3k+2)e)}{(k+1)^2}.
$$
In particular $h r_{k-1}\ne0$ is available on an open dense set
of $(d,e)$ at **every** $N$. Indeed the coefficient of $de$ in $r_i$
is $i(3k+2)(i(3k+2)-(k+1))/(k+1)^2$, which is nonzero for $i\ge1$.

**Theorem.** At $k=4$, fix any $N,H,L,f$ as above with (1) and
$h\ne0$. For every real $j$ except at most two values there is a
real $t$ satisfying (2). The signed degree of $t\mapsto\Phi$ for
either sufficiently large sign of $j$ is $-\operatorname{sgn}h$.
If also $r_3\ne0$, for every sufficiently large $|j|$ the solutions
are three different simple real roots. The two roots with nonzero
limiting $t/j^3$ have opposite signs of $R_{11}/h$. Even at
$r_3=0$ at least one simple real root persists for large $|j|$.

At $k=3$, when $hr_2\ne0$, for both sufficiently large signs of
$j$ there are two different simple real roots, and on the one
with nonzero limiting $t/j^3$ the quantity $R_{11}/(h j^7)$ is
strictly positive. These are open nine-parameter branches in the
constrained divisor space for every $N$.

**Degree and leading coefficient.** Put $\bar D=D-t$. Write the
base-$\bar D$ expansion $N=\sum_{i=0}^k Q_i\bar D^i$,
$\deg Q_i<12$. Then $R=\sum_i(-t)^i Q_i$ identically. Since
$Q_k=[N/\bar D^k]_+$ is a centered monic eight with the three
logarithmic drops of $H$, one has $Q_k-H\in E$. In particular
$\operatorname{res}(Q_k/H)=0$ and $\deg_t\Phi\le k-1$.
At $k=4$ the coefficient of $t^3$ is
$$
       g_3=-\operatorname{res}\frac{N}{H\bar D^3}.
$$
In fact $Q_3=[N/\bar D^3]_+-\bar D Q_4$ and
$\operatorname{res}(fQ_4/H)=0$ by $Q_4-H\in E$ and the missing
seventh row in $E^2$. The same relation gives
$\mathrm d_f g_3(\delta f)=3\operatorname{res}(Q_4\,\delta f/H)=0$.
Also
$$
     \partial_j^2 g_3=-12\operatorname{res}\frac{NH}{\bar D^5}
                         =-12h .
$$
The series on the right has degree four and logarithmic drops
$[H]-[L]$, hence its residue is $h$. Therefore $g_3$ is a genuine
quadratic in $j$ with leading coefficient $-6h$. This proves the
global odd-degree assertion, including possible multiple roots.

## 3. Real asymptotes and both eleventh signs

Take $t=j^3 T$ and send $j$ to either infinity, keeping the entire
head, $f$, and $N$ fixed. Then
$$
 \begin{array}{c|c|c}
 k & \displaystyle\lim \Phi/j^{3k-1}
      &\displaystyle\lim R_{11}/j^{3k-2}\\ \hline
 3 & T(r_2+3hT) & -(r_3+5r_2T+3hT^2)\\
 4 & -T(r_3+6r_2T+6hT^2) & r_4+8r_3T+15r_2T^2+4hT^3 .
 \end{array}                                                     \tag{4}
$$
The limits hold coefficientwise as polynomials in $T$ and extend
analytically in $1/j$ near zero.

For the first column expand
$$
  \Phi=\operatorname{res}\frac NH
            \left(1+\frac{f+t}{H(L+j)}\right)^{-1}
$$
with the residue taken on the entire product. A term containing $m$
factors of $t$, $l$ of $f$, and $j^s$ from expanding $(L+j)^{-m-l}$
has Laurent degree at most $12k-12m-8l-4s$. At degree bound zero the
residue still vanishes, since no factor has the coefficient just below
its designated leading degree. Hence $s\le3k-3m-2l-1$ for nonzero
terms, and the power of $j$ after substitution is at most $3k-1-2l$.
Only $l=0,\ m\ge1,\ s=3k-3m-1$ contribute in the limit. The remaining
degree-four series $N/(H^{m+1}L^{m+s})$ has logarithmic drops
$(k-m)[H]-(2(k-m)-1)[L]$. Its fifth ordinary drop, and thus its
residue, equals $r_{k-m}$ directly by multiplication. The multiplier
is $(-1)^{m+s}\binom{m+s-1}{s}$.

For $R_{11}=\operatorname{res}(N/D)$ the extra $(L+j)^{-1}$ changes
the degree bound by $-4$, so $l=0$, $m\ge0$, $s=3k-3m-2$ are the
contributing indices. The remaining logarithmic drops are unchanged
and the multiplier is $(-1)^{m+s}\binom{m+s}{s}$. This gives (4)
without restrictions on any of the unused low coefficients.

Put $a=q/h$. For $k=4$ the quadratic
$F(T)=(r_3+6r_2T+6hT^2)/h$ has value $-3/2$ at $-1/2$. It is
strictly convex with two simple real roots, one on each side.
They are both nonzero if $r_3\ne0$. At either such root one has
$$
 a=-\frac{1+4T+2T^2}{2+4T},\qquad
 \frac{r_4+8r_3T+15r_2T^2+4hT^3}{h}
   =-\frac{22T^4+44T^3+45T^2+16T+2}{2T+1}.
$$
The numerator is positive. With $x=T+1/4$ its product by 128 is
$2816 x^2(x+1/2)^2+1888 x^2+48x+27$. This proves the opposite
signs. When $r_3=0$ the left root remains nonzero and simple.
For $k=3$ substitution of $T=-r_2/(3h)$ into the last column
divided by $h$ gives $(16a^2+14a+7)/3>0$. All simple roots lift
by the implicit function theorem with analytic dependence on
the parameters, locally uniformly on compact subsets of the
indicated open conditions.

## 4. An eight-component common response

Consider degree 56. Apply the primitive-coordinate open conditions
of [SEVEN-COMPETITION](SEVEN-COMPETITION.md) §6. The divisor belongs to the nine-parameter
locus (1)–(2) with $h\ne0$, and $\Phi$ is evaluated at the **actual**
target $N$. One may use the smooth part of that locus, allowing
any finite roots in addition to the branches of §3. Prescribing
$N_7$ by (3) gives a smooth equation in the full data with a constant
nonzero pivot. Even if the locus at fixed $N$ is singular somewhere,
the following test is valid there when the lower open conditions hold.

On each unlabelled lower sheet at $Z$ use its octic
$H'=X^8+u'X^6+v'X^5+\cdots$ and quartic $L'$ in the original
four-product representation. Recovering this basis from $V'$ is
unique on the ordinary open set by the nonzero residue guard.
The logarithmic head is $[Z]=4[H']+3[L']$. Given $u',v'$ recover
$L'$ and $H'_3$ from that identity. Form $\widehat D$ using that
basis by matching rows $8,4,2,1,0$ as in SEVEN-COMPETITION §2.
Let $b_i$ denote the residuals in rows $9,7,6,5,3$ after solving
on $0,1,2,4,8,10,11$ with divisor $\widehat D$.

The scalar crossing is at $u'=u=N_{54}-4D_{10}$. Retain only
the following eight numbers on each sheet.
$$
  \big(v'-v,\ H'_4-H_4,\ H'_2-H_2,\ H'_1-H_1,\
                                    b_9,b_6,b_5,b_3\big).         \tag{5}
$$
At a crossing, if the first four entries vanish then $L'=L$,
$H'=H$ and $\widehat D=D$. The residue of the representative
has zero residue functional in (2) for this same prefix, so
$b_7=u b_9$ by the two pivot rows 10 and 11. Thus the other four
entries suffice. A crossing on a true sheet at zero (5) gives an
actual history-39 output at the **entire** $N$. Conversely at a
true contact with the displayed guards every entry vanishes.

Interpolate (5) at the distinct primitive nodes as in
SEVEN-COMPETITION §6, with unrestricted parameters $(Z,D,\rho_DN)$,
then specialize to (1)–(2) at fixed $N$. Equivalently, wherever all
nodes are simple and all chart and residue guards hold on the sheets,
first specialize and use the symmetric interpolation formula.
This gives a common eight-vector $\mathcal R_8(U)$ evaluated at $U=u$.
The last four entries depend on the actual remainder as well as $Z$.
On any crossing its value agrees with (5), without choosing one
inverse to represent the other sheets.

Here are details of a weighted version valid with unbounded divisors.
Use the first four interpolated entries at $U=u$ to recover surrogate
values $\widetilde v,\widetilde H_4,\widetilde H_2,\widetilde H_1$ by
adding the prescribed entries. Set $\widetilde u=u$ and complete
$\widetilde H,\widetilde L$ using $[Z]=4[\widetilde H]+3[\widetilde L]$.
Form $\widetilde D$ by the same five-row match. Write $b_9,b_6,b_5,b_3$
for the last four interpolated values. Complete them by
$$
        b_7=\operatorname{res}\frac{\rho_{\widetilde D}N}{\widetilde H}
                     +u b_9,\qquad
        b=\sum_{i=9,7,6,5,3} b_i X^i .
$$
Define
$$
       \mathcal E_8(N,D)=
          \left\|\widetilde D\pi_{\widetilde D}
                          \big((D-\widetilde D)Z\big)+b\right\| .   \tag{6}
$$
All these expressions are defined even at a trial $u$ which is not
a primitive node. At a crossing on a true sheet the actual five-row
residual has precisely this $b_7$, by (2) applied to its representative
with the recovered octic and divisor. The same identity as
SEVEN-COMPETITION (9a) proves that (6) is the full error of the actual
program so constructed. There is no requirement that
$\widetilde D=D$ at an approximate crossing.

The zero set of (6) equals $\mathcal R_8(u)=0$. Indeed if (6)
vanishes, the remainder $b$ vanishes and $D=\widetilde D$ by degrees.
The uniqueness in §1 then gives equality of all the head and octic
entries. To see this last implication even at a trial value, note
$[D]=[\widetilde H]+[\widetilde L]$, since $\widetilde D=D$, and
$[N]=[Z]+[D]$. Thus (1) holds and its recovered residue guard is
the same $h\ne0$. Conversely, if $\mathcal R_8(u)=0$ then all data
agree and $b_7=0$ by the imposed equation (2).

Consequently the quantitative and qualitative path implications of
SEVEN-COMPETITION §§6–7 can be applied using just these eight
responses on the explicitly constrained locus. In the qualitative
argument take components of the semialgebraic subset of that locus
where the open conditions hold and (6) is small. Openness in the full
divisor space is unnecessary for path connectivity or Hardt triviality.
All endpoint cuts and the lower-margin test stay unchanged.

At a general true upper contact there is also a local transverse arc
for this system. In the original eleven responses from
SEVEN-COMPETITION §8, the three logarithmic defects are invertibly
triangular in the three high divisor errors at 10,9,7. Imposing the
quartic head relation removes the third of these, with nonzero pivot
at 7. With the two remaining head errors zero, the low divisor errors
at 6,5,3 are an invertible linear change of the three octic differences
in (5), by $h\ne0$ and the five-row match. Once all five vanish, (2)
is precisely $b_7-u b_9=0$. Thus invertibility of the eleven-response
derivative at the true contact shows first that the two constraints
(1)–(2) have independent divisor derivatives there, and next that
the scalar mismatch and (5) give coordinates on their common level.
Interpolating at $u$ instead of at the actual node $u'$ changes each
response by an analytic multiple of the scalar mismatch. This preserves
the local rank.

## 5. What the three branches decide

For any fixed general upper target there are now honest nine-dimensional
real divisor regions where two necessary tests already hold identically.
There are open real pieces of both signs of the eleventh row relative
to $h$. This is stronger in parameter dimension than the specialization
$R_{11}=0$ in DIVISION-WITH-RESIDUE. The remaining incidence has a
scalar and eight common responses. The existence of large real roots
of (2) by itself does not force a lower inverse on the prescribed
prefix, a crossing of the primitive scalar, or the other eight zeros.
No global equality of the two budget errors is claimed.

## 6. Independent symbolic checks

Run `python -B residue_scalar.py` with SymPy. The first test multiplies
the actual divisor with independent symbolic entries and checks every
row and the inverse in §1. For (4) the second test uses ordinary long
division twice. Set $j=s^{-4}$, $t=T s^{-12}$ and replace a polynomial
$P$ of degree $a$ by $s^aP(X/s)$. Compute first the remainder modulo
the scaled twelve and then its remainder modulo the scaled eight,
working over the polynomial ring on all head variables modulo $s^6$.
The two queried entries scale by $s^{n-11}$ and $s^{n-7}$ respectively.
In both cases all terms before $s^5$ vanish, and the fifth coefficient
is exactly the claimed limit. These polynomial identities also check
the negative-$j$ limit since the original expressions after substitution
of $t$ are polynomials in $j$. No division in a singular normalization
is used. The last symbolic test checks the signs and the two positive
quadratics in §3. A separate [series calculation](residue_scalar_series.py) expands in $1/X$ and $j/X^4$ and verifies the leading terms and signs, the second derivative of the highest possible $t$ coefficient and its independence of $f$. See the [two runs](residue-scalar-replay.txt).

**Audit correction.** The inverse in §1 needs $a_8,a_6,a_5$ with all three subtractions. Taking $H=X^8+X^3$, $L=X^4+X^2$, $j=0$, $f=t=0$ and $N=H^5L^4$ gives $h=1,D_5=1$. Direct substitution of the raw divisor rows in place of the adjusted ones would give $H_4=1$ in this example, whereas $H_4=0$. The leading powers and their signs were checked directly from $D=H(L+j)+f+t$ in both replays.

## 7. One prescribed real mark at every zero of the scalar

At $k=4$ fix any $N,V,D$ with $h\ne0$ and (2). Prescribe any
first real mark $P_1=(D+A_1)(D+B_1)$ with $A_1,B_1\in E+\mathbb RH$,
and any two real readout coefficients $\lambda,\mu$, $\mu\ne0$.
Then one can find a second true mark $P_2$ with a different
twentieth coefficient such that
$$
       N=D Y+\lambda P_1+\mu P_2+w_0,\qquad w_0\in V.
$$
The prescribed readout can thus be kept even away from $R_{11}=0$.
The twentieth coefficient of $P_2$ ranges over both sufficiently
distant tails, and on those tails the factor $Y$ has an independent
regular true seven-product program.

Here is a direct check of the product argument from [DOUBLE-POLE-44](DOUBLE-POLE-44.md) §6.
By §1, $(R-\lambda\rho_D P_1)/\mu$ is the residue of a member of
$V^2$. As $D\in V$ is monic twelve, modulo $\rho_D V$ it suffices to
consider products in $V_8=E+\mathbb RH$. In $V_8^2$ modulo $V$ the
six basis vectors are
$$
           H^2,\quad HX^2,\quad HX,\quad LX^2,\quad LX,\quad X^3 .
$$
Indeed $V_8^2$ has the direct basis $\Pi_6,HE,H^2$, and $HL\in V$.
Use $L^2=(2d-u)LX^2+(2e-v)LX-hX^3\bmod V$.

Given arbitrary six coordinates $(a,b,c,r,s,g)$, write
$$
   A=H+\ell L+iX^2+lX,\qquad B=aH+b_0 L+mX^2+nX.
$$
Set $m=b-ai,n=c-al$ and
$$
 i=\frac{r-\ell b-(2d-u)\ell b_0}{b_0-a\ell},\qquad
 l=\frac{s-\ell c-(2e-v)\ell b_0}{b_0-a\ell}.
$$
These give the first five coordinates of $AB$.
For $\ell=k_0/b_0$ the last coordinate
$ci+bl-2ail-h\ell b_0$ tends analytically to $-h k_0$ at $1/b_0=0$.
The derivative in $k_0$ is nonzero there. Thus the last entry can
be prescribed as well, with actual real coefficients.

Apply this to the desired six-vector, and take
$P_2=(D+\sigma A)(D+\sigma^{-1}B)$ with $\sigma\ne0$.
Its residue is independent of $\sigma$, so $w_0$ is fixed.
Its twentieth coefficient is $[D^2]_{20}+\sigma+a/\sigma$.
The actual quotient $Y$ therefore varies from a fixed polynomial
by $-\mu(\sigma A+\sigma^{-1}B)$. Its eighth coefficient tends
to infinity in modulus on either tail. Dilation to the ordinary
eighth-degree axis suppresses all lower varying entries and the
higher fixed ones, so [ALL-LINES](ALL-LINES.md) supplies regular true lower programs.
This leaves the central issue intact. The independent program
for $Y$ need not use the prescribed prefix, and even its use of
the same first mark would not imply use of the new second mark.
