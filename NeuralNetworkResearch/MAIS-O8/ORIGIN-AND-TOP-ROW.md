# O8 — a backward cone eliminates the origin as a switching endpoint

Use the simultaneous logistic update of
[MAIS-O8](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O8.md).
Write $x_{pc}=(1,p,c)$, $y_{pc}=\operatorname{sgn}(c-p)$ for $0\le p\le L$,
$1\le c\le L$, $p\ne c$, $L\ge4$. Put $\varepsilon>0$ and set
\[
 T=L-(L-1)\varepsilon,\quad X=x_{L-1,L},\quad
 R_L=\frac{\sum_{p>c} X\cdot x_{pc}}{\|X\|^2},\qquad
 D_L=\max\{R_L,2(L+1)/3\}.
\]
Weights on the top row $c=L$ are $T/L^2$, all others
$\varepsilon/L^2$. For one neuron let
$g=\sum_{u\cdot x_i>0}\beta_i y_i x_i$ with the actual
$\beta_i=\omega_i/(1+\exp(y_i f_i))$. The updates are
$a'=a+\eta u\cdot g$, $u'=u+\eta a g$.

**Theorem.** Suppose training logits tend to zero, a neuron stays
train-live, $u_k\to0$, and its readout has a fixed strict sign $s$ on
a tail. If
\[
 0<\varepsilon<\frac{L}{L-1+D_L},                         \tag{1}
\]
then $s=-1$ and all its training gates are eventually active. This
holds at any finite width and every fixed $\eta>0$. The positive sign
is excluded just by $T>\varepsilon R_L$ and the negative-sign conclusion
uses only $T>2\varepsilon(L+1)/3$.

**Backward cone.** Write $v=(0,-1,1)$ and $u=(b,r,z)$. Since
$v\cdot g=\sum_{\rm active}\beta_i |p_i-c_i|>0$ and
$|g_0|\le v\cdot g$, summing the hidden update to its zero limit gives
\[
 d=-s\,v\cdot u>0,\qquad |b|\le d.
\]
Indeed $d=\sum_{\ell\ge k}\eta |a_\ell|v\cdot g_\ell$ on the sign
tail. The series for every coordinate converges absolutely by
$\|g\|\le(2L+1)v\cdot g$. Below we check strict inequalities on
$2L^2g$ with $\beta_i$ replaced by $\omega_i/2$. They hold for the
true $g$ on a common late tail since there are only finitely many
masks and all training logits tend to zero.

**Positive readout.** Now $z=r-d$. Liveness forces $r>0$, since
otherwise $b+pr+cz\le d-cd\le0$. Hence if any top gate is active,
$X$ is active. In that case
\[
 2L^2 g\cdot X\ \ge\ T\|X\|^2-\varepsilon\sum_{p>c}X\cdot x_{pc}>0
\]
at the limiting weights. Once active late enough this gate would
increase strictly and stay active forever, contrary to $u\to0$.
Thus all top gates are off on a tail.

Pair every remaining positive $(p,c)$ with the negative $(c+1,p+1)$.
This is a bijection. Putting $j=c-p\ge1$, the latter preactivation
exceeds the former by $2r+(j-1)d>0$. Consequently all active positives
have active partners. Moreover
\[
 X\cdot(x_{c+1,p+1}-x_{pc})=2L-1-j>0 .
\]
Every pair of active partners therefore contributes strictly negatively
to $g\cdot X$ at limiting weights, as does each unpaired active negative.
At least one contribution is present. This would make $u\cdot X$
strictly decreasing on a tail, although it is off and tends to
zero. This contradiction excludes the positive sign.

**Negative readout.** Now $z=r+d$. With only positive gates active,
$g$ has positive inner product with every training input. Otherwise let
$P$ be the largest position $p$ among active negative examples.
Then $2\le P\le L$. If $r\ge0$, $z\ge d$ implies all top gates are
active. For $r<0$, liveness of a negative gate gives $z>0$ (else
$r\le-d$). Comparing with the active gate at $p=P$ gives activation
of every $x_{qL}$ for $0\le q<P$ also in this case.
The sum of those top inputs and the sum over all possible negative
inputs up to $P$ are respectively
\[
 U=(P,P(P-1)/2,PL),\quad
 V=(P(P-1)/2,P(P-1)(P+1)/3,P(P-1)(P+1)/6).
\]
Componentwise $V\le[2(L+1)/3]U$. The limiting $2L^2g$ dominates
$TU-\varepsilon V>0$ componentwise. Thus in both cases every
training preactivation strictly decreases on a tail. Each tends to
zero, so all must be positive there. This proves the theorem.

## Consequences for the fixed-time probability

For a bounded network with eventually fixed strict output signs, all
surviving units have readout tending to zero, hidden weights converging
and training logits tending to zero. Indeed the signed separator
projection is bounded monotone, while $v\cdot g$ is uniformly bounded
below for every survivor. This gives $\sum_k|a_k|<\infty$ for each
such unit. Train-dead units freeze. Thus (1) removes every origin
endpoint as a source of recurrent masks in this class.

At $L=4$, $R_L=53/13$ and (1) is $\varepsilon<13/23$.
In particular for $0<\varepsilon<28/55$ outside the 19 exceptional
values in [the exact ray enumeration](BOUNDED-OFFSETS-AND-DIAGONAL.md),
almost every bounded, eventually sign-stable, nonfreezing network
has a surviving unit with negative readout and hidden limit a positive
multiple of $(33,-3,-11)$, switching the positive gate $(0,3)$ infinitely
often. Indeed all other possible limits have eventually constant
masks by that enumeration and the theorem. An eventual nonempty fixed
mask for the entire convergent network has a null basin by the
fixed-mask saddle argument. The exceptional-value restriction here
only concerns the enumeration.

At width one this yields a probe verdict. On the event of eventual
strict readout sign, for these $L=4,\varepsilon$ and
$0<\eta\le 1/(512(2L+1)^3)$, almost surely
\[
 {\bf1}\{f_k(x_*)>0\}\longrightarrow
 {\bf1}\{\text{finite training death with strictly positive frozen probe}\}.
\]
For a bounded survivor the preceding negative readout suffices.
An unbounded survivor has either negative readout or an eventually
inactive probe by [the tilted probe theorem](TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md).
Dominated convergence gives the corresponding restricted probability
limit. This argument does not exclude infinitely changing readout
signs, compute their mass, or resolve cancellations between distinct
bounded survivors at larger widths. The full positive-diversity
question remains open.

Running `python verify_o8_origin.py` gives 43,676 matched pairs
and 2,013 prefix comparisons over $4\le L\le64$, with exact cutoff
$13/23$ at $L=4$. The earlier `verify_o8_bounded_offsets.py` also
passed again, including the 58 parameter checks. These are finite
arithmetic checks. The convergence argument is classical.
