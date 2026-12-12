# O8 — mixed ties on a vertical line or a sloping line at lengths five and six

Use the simultaneous logistic step with one train-live unit. All measure statements are under absolutely continuous initialization, with the data fixed before choosing a sufficiently small positive step. The step need not depend on the initialization. The conclusion also applies after a finite reset to one train-live unit by taking its marginal law at each possible reset time.

**Proposition.** At each of the following six endpoints, the event of infinitely many strict readout reversals and convergence to the indicated positive hidden ray has measure zero.

| Case | $L$ | $\varepsilon$ | Ray | Coin coordinates of tied points | Weight multiplier at $c=L$ |
|---|---:|---:|---|---|---:|
| V5 | 5 | $15/31$ | $(-2,1,0)$ | $1,3,4,5$ | $19/3$ |
| V6 | 6 | $6/11$ | $(-2,1,0)$ | $1,3,4,5,6$ | $6$ |
| P5 | 5 | $1/3$ | $(-3,1,0)$ | $1,2,4,5$ | $11$ |
| P6 | 6 | $9/20$ | $(-3,1,0)$ | $1,2,4,5,6$ | $25/3$ |
| S5 | 5 | $100/119$ | $(-5,2,1)$ | $1,3,5$ | $39/20$ |
| S6 | 6 | $72/83$ | $(-5,2,1)$ | $1,3,5$ | $23/12$ |

These rows concern individual limiting directions. In particular they do not exclude other endpoints at the displayed diversities. The position is $2$ in V, $3$ in P and $(5-c)/2$ in S. In V and S only the first tied label is negative. In P the first two are negative and the others positive.

## 1. Notation and finite data

By [alternation](ALTERNATION-AND-NULL-FAST-LIMITS.md) and [convergence](REVERSAL-ENDPOINTS.md) we may assume convergence to $(0,u_*)$, $H(u_*)=0$, and eventual strict alternation, discarding all finite gate ties, zero readouts and the earlier null events. Write $q=Q_\infty-1$, $\kappa=1-q$, $B=2L+1$, so $1/(256L^2)<q<1$. We need only countably many tail resets. Constants in late-time estimates may depend on the individual trajectory.

Put $s=\varepsilon/(2L^2)$. In units of $s$ the zero-logit gradient at a tied mask $m$ is
\[
 h_m=\sum_{j\ \mathrm{strictly\ active}} w_j y_j x_j+
       \sum_{j\ \mathrm{in}\ m} w_j y_j x_j,
 \qquad w_j=1+(L/\varepsilon-L)\mathbf1_{\{c_j=L\}}.
\]
The strict active set uses the limiting ray. Throughout the tail $H(u)=s h_m\cdot u$. The actual hidden increment is
\[
 \Delta u=\eta s a h_m-\eta a^2(v+o(1)),\qquad
 v=\tfrac14\sum_j\omega_j[u_*\cdot x_j]_+ x_j
\]
by the sigmoid derivative at zero. The vector $v$ is common to all tail masks.

Write $x_c$ for the tied input with coin coordinate $c$. Let $Z=x_1\cdot u$ be the first tied preactivation, $W=u_2$ in V and P, and $W=u_2-u_1/2$ in S, with $u=(u_0,u_1,u_2)$. Write $Z_c=Z+(c-1)W$, $c_{\max}$ for the largest tied coin coordinate and $T=Z_{c_{\max}}$. In S6 this uses $c_{\max}=5$ although $L=6$. Throughout the proof "top" refers to this highest tied gate. The weight multiplier still applies only at $c=L$. The mask bits in increasing order of coin coordinate have weights $1,2,4,\ldots$. Thus only prefixes and suffixes can occur. Write $F$ for the full mask, $\mathcal D$ for masks with $T<0$ and $\mathcal U$ for those with $T>0$. A proper nonempty prefix has $W<0$, $Z>0$ and $H<0$. A proper nonempty suffix has $W>0$, $Z<0$ and $H>0$.

Here are the data to reproduce the comparisons below. Set $P_m=Z(h_m)$ and $R_m=W(h_m)$, so $T_m=T(h_m)=P_m+(c_{\max}-1)R_m$. In each cell the entries follow the mask order. All are rational.

| Case | Masks | $P_m$ | $R_m$ |
|---|---|---|---|
| V5 | $0,1,3,7$ | $(215,197,221,248)/3$ | $(145,142,151,163)/3$ |
| | $8,12,14,15$ | $135,144,152,146$ | $80,84,87,86$ |
| V6 | $0,1,3,7,15$ | $123,117,125,134,144$ | $88,87,90,94,99$ |
| | $16,24,28,30,31$ | $189,199,208,216,210$ | $124,129,133,136,135$ |
| P5 | $0,1,3,7$ | $79,68,56,70$ | $39,38,36,40$ |
| | $8,12,14,15$ | $244,258,246,235$ | $94,98,96,95$ |
| P6 | $0,1,3,7,15$ | $(392,359,323,365,410)/3$ | $74,73,71,75,80$ |
| | $16,24,28,30,31$ | $264,279,293,281,270$ | $124,129,133,131,130$ |
| S5 | $0,1,3$ | $(84,54,84)/5$ | $(161,161,171)/4$ |
| | $4,6,7$ | $(57,69,57)/2$ | $(100,105,105)/2$ |
| S6 | $0,1,3$ | $33,27,33$ | $(645,645,665)/8$ |
| | $4,6,7$ | $39,45,39$ | $(685,705,705)/8$ |

Indeed the initial $h_0$ in order V5,V6,P5,P6,S5,S6 is
\[
 (14,28,145)/3,\quad(7,14,88),\quad(4,12,39),\quad(17,51,222)/3,\quad(28,-105,350)/10,\quad(22,-85,280)/4 .
\]
Add the indicated signed weighted inputs. The vectors are perpendicular to the ray. In V and P, $h_m\cdot u=fZ+(R_m-f)W$ where $f=(P_m-R_m)/(1+p^2)$ for the tied position $p$. In S, $h_m\cdot u=P_m Z/6+4R_m W/5$. In either formula both coefficients are positive and the second exceeds $L-1$ times the first, proving the mask sign statements. In particular $H$ increases strictly if both $Z,W$ increase, including across chamber boundaries. All tied gates increase at positive steps and decrease at negative steps.

Use pairs starting with $a=A>0$, followed by $a'=-C<0$. Denote the start and middle masks by $m,n$ and write $+$ for the next pair, $r=C/A$, $t=A_+/C$. Then $m\subseteq n$, $m_+\subseteq n$ in the bit-set order. Between starts the increments in any tied linear coordinate $G$ in units of $\eta s A$ are
\[
 G(h_m)-rG(h_n)+o(1).
\]
Between middles in units of $\eta s C$ they are $-G(h_n)+tG(h_{m_+})+o(1)$. We use the [exact ratio identities](MIXED-FOUR-ELEVENTHS.md#1-setup), which follow from the same scalar recurrence in any length. In particular
\[
\begin{split}
 r&=q-\eta H(u)/A+o(1),\qquad
 t=q+\eta H(u')/C+o(1),\\
 D=A_+/A&=q+\delta_i-\kappa r+o(1),\\
 D(r_+-r)&=r(\delta_{i+1}-\delta_i)-\kappa(D-r^2)+o(1),
 \qquad |\delta_j|\le\eta^2B^2 .
\end{split}
\]
Here $i$ denotes the start step, $\delta_j=\eta(H(u_{j+1})-H(u_j))/a_j$. All successive ratios and their reciprocals are bounded on a fixed late tail. All late-time error terms may depend on the fixed step and the individual trajectory. In particular, strict bounds using $\kappa>0$ do not assert a uniform tail start as $\kappa\to0$. When $\kappa\ge 10^{-9}$, by taking $\eta$ sufficiently small we have $|r-q|,|t-q|<10^{-6}$ and $r,t<1$ on that tail. Indeed the spread of the upper and lower ratio limits is at most $2\eta^2 B^2/\kappa$ by the recurrence, and comparison with $q(\kappa+q)=q$ gives the claim. We require the error to be below $10^{-10}$ and can make it smaller than any further fixed positive data constant in this range. Call this the ordinary range and $\kappa<10^{-9}$ the near-two range. In both require $\eta B<10^{-6}$.

One useful additional estimate holds if two distinct tied gates turn on in the same positive step. Their starting values are $O(\eta A)$ with a data constant, by the bounded velocity. They are independent coordinates on the plane perpendicular to the ray. Thus $|H(u)|=O(\eta A)$ and $r=q+O(\eta^2)+o(1)$ with data constants. On the preceding middle step the ratio to this start is at most $1.001$ eventually. Indeed $|\eta\Delta H|\le\eta^2 B^2 C_{\rm prev}$, so $A/C_{\rm prev}\le q+O(\eta^2)(1+A/C_{\rm prev})+o(1)$. The same bounds hold with arbitrarily smaller fixed tolerances by taking $\eta$ small. No such estimate is assumed for single-gate changes.

## 2. The top status at starts stabilizes

In the ordinary range compare
\[
 a=\max_{\mathcal D} T_m/\min_{\mathcal U} T_m,\qquad
 b=\min_{\mathcal U} T_m/\max_{\mathcal U} T_m .
\]
In all six tables $a+0.001<b$. If $q\le (a+b)/2$, a start in $\mathcal U$ gives a strict increase of $T$ across the pair, which would persist forever while $T$ tends to zero. Otherwise no transition from $\mathcal D$ to $\mathcal U$ at starts is possible late, as such a transition requires a middle in $\mathcal U$ and $r\le a+o(1)$.

For the near-two range we detail a finite propagation estimate. Whenever $r\le0.97$,
\[
 D>0.999999,\qquad r_+\le r+10^{-8}
\]
eventually by the ratio identities. If $m=n=m_+$ then $r_+\le r$ eventually throughout this region, since $\delta_{i+1}-\delta_i=o(1)$ by linearity on the common mask and $D-r^2$ stays strictly positive. Here $\kappa$ is strictly positive and fixed before taking the tail.

Entry from $\mathcal D$ to $\mathcal U$ cannot occur from a nonempty prefix. It has $H<0$ and hence $r>0.999$, whereas entry requires $r\le a+o(1)$. From mask zero the bound sharpens to $r\le T_0/\min_{\mathcal U}T_m+o(1)$. Thus at the new start the ratio is at least $0.001$ below the respective ceilings
\[
      0.80\ \text{in V and P},\qquad 0.90\ \text{in S5},\qquad 0.94\ \text{in S6}.
\]
For any start and middle in $\mathcal U$, and $r$ at or below that ceiling, every positive-label tie has pair increment greater than $\eta s A$. Indeed the minimum projection minus the ceiling times the maximum projection exceeds two for every such input by the table, testing the lowest positive coin coordinate ($4$ in P and $3$ otherwise) and $c_{\max}$, then using affinity. Thus positive gates can only be added at starts.

Here and below, a start with all positive-label gates on and $H\ge0$ is impossible on a late tail. Then $A-C\ge\kappa A/2$, and its middle can only add negative ties, each subtracting its input vector from the gradient. Both $Z,W$ increase strictly across the pair since $Z(x_j)>0$ and $W(x_j)\ge0$ for every negative tie. This keeps all positive gates on and increases $H$ strictly, a contradiction by iteration. In particular any proper suffix including all positive ties is impossible. A full start with $r$ below the displayed ceilings has $H>0$ and is also impossible.

For precision, to maintain the ratio ceiling until this contradiction, consider the first pair with a strict enlargement $m\subsetneq n$ while the start is a proper suffix missing a positive gate. At least one new positive input is activated and has starting deficit at most $1000\eta s A$ by the table. Within 2000 pairs it must become active at a start, since every pair gains at least $\eta s$ times its starting magnitude, and during those 2000 pairs the magnitudes are at least $(0.999999)^{2000} A>0.99 A$. The ratio can increase by at most $2000\cdot10^{-8}$ in this period. Stop this count as soon as any new positive is active at a start. Before each such period unchanged pairs have nonincreasing ratio, because no negative tie can turn on while a positive is missing in a suffix. At most five periods fit before all positives are active, with total ratio increase below $0.001$. These estimates also justify the ceiling inductively up to a hypothetical first failure. If an unchanged interval never ends, the positive top value increases forever. This excludes entry into $\mathcal U$ and proves stabilization.

## 3. Starts in the upper class

Suppose all late starts are in $\mathcal U$. A full start forces a fixed mask if it persists. In the ordinary range any such start increases every tied gate across the pair and would persist impossibly. In the near-two range we exclude entry to it below. Every proper suffix containing all positives was already excluded. Every other proper upper mask misses at least both lowest inputs and also the lowest positive-label input.

### Ordinary range

If a middle is a proper suffix, the next start is a subset and $P_n\ge P_{m_+}, R_n\ge R_{m_+}$ by the table. This also covers a middle including the second negative in P, since the next start must omit $c=4$. Thus $t<1$ and the middle-to-middle change decreases every gate strictly, using $h_{m_+}$ no larger than $h_n$ in all projections. The missing lowest gate would remain negative with decreasing values. Hence every middle is full.

We record a finite potential used also below. Whenever the middle is always full and changes of start masks involve only positive labels, $m$ stabilizes in the ordinary range. For a change put $D_h=h_{m_+}-h_m$. Every changed input contributes strictly positively to $D_h\cdot(u_+-u)$, so $D_h\ne0$. Therefore
\[
 D_h\cdot(h_m-qh_F)\ge-\|D_h\|(\|h_F\||r-q|+o(1)).
\]
Choose the ratio tolerance smaller than a quarter of the minimum nonzero gradient difference divided by $\|h_F\|$, a data constant. By expanding squares, the finite potential $\|h_m-qh_F\|^2$ strictly increases on any change. This proves stabilization and applies here since every start omits all negative inputs.

### Near-two range

A positive-start enlargement from a proper upper mask is impossible late. First, if the middle newly activates two or more inputs, $r>0.999$ by Section 1. For every proper upper start missing the lowest positive input, except the two transitions noted just below, the table gives
\[
 Z_j(h_m)<0.999 Z_j(h_n)
\]
at each newly added **positive** input $j$ for any such middle. Thus these inputs cannot be added at the next start. This also rules out entry to the full mask since it would require adding the lowest positive tie.

The exceptions are P5 with $(m,n)=(8,15)$ and P6 with $(m,n)=(24,31)$. Here $h_m-h_F=(1,3,-1)$ and every upper gradient has strictly positive product with this vector, namely $10 f-R_j>0$ for upper mask $j$ with $f=(P_j-R_j)/10$. The product with $h_m$ is positive as well. Thus $H$ strictly increases between the starts by the displacement formula, since $A-C\ge\kappa A/2$ and the joining segment has $T>0$ throughout. In particular a new full start has positive $H$, impossible. Every strict start enlargement in these two cases would activate all positives, also impossible in a proper suffix.

The only remaining possible strict start enlargements are by a single positive input. In S this would already activate all positives. In V and P an enlargement to a proper suffix still missing a positive input has one of just four forms, with the indicated bounds from testing the newly added gate and applying the ratio identity.

| Case | $m\to m_+$ | bound on $r$ up to $o(1)$ | ceiling for subsequent ratios |
|---|---|---:|---:|
| V5 | $8\to12$ | $375/396$ | $0.95$ |
| V6 | $16\to24$ | $685/715$ | $0.96$ |
| V6 | $24\to28$ | $586/607$ | $0.967$ |
| P6 | $16\to24$ | $760/795$ | $0.958$ |

Each ceiling leaves slack exceeding $0.001$ at the next start. As long as it holds, activation of multiple new inputs at the middle is impossible since it requires $r>0.999$. At the new or any larger proper start still missing the lowest positive tie, a middle adding at most one input gives gains greater than $\eta s A$ at every positive-label gate. For V5 test $12\to14$ with ceiling $0.95$. For V6 test $24\to28$ at $0.96$ and $28\to30$ at either $0.96$ or $0.967$. For P6 test $24\to28$ at $0.958$. The differences at both ends of the positive-label coin range exceed $1.9$ (the value at $c=3$ for $24\to28$ in V6 is $457-0.96\cdot474=1.96$), and an unchanged mask gives still larger gains. Thus the same 2000-pair argument from Section 2 applies with these ceilings, forcing a contradiction. This excludes all strict start enlargements. Since suffixes are nested, the start mask is eventually fixed.

Suppose that fixed mask $m$ is proper and misses the lowest positive input. A full middle cannot be entered late from a proper middle. In fact, a full next middle gives $t<1.001$ by the two-activation estimate applied at the next start. If $m\subsetneq n\ne F$ then $P_n>1.001P_m$ by the table, so $Z$ would decrease between middles. If $n=m$, then $W'\ge(R_m-o(1))\eta s A$, $Z'<-2W'$ since the first positive tie ($c=3$ or $4$) is off, and the increase of $Z$ to the next middle is at most $(0.001P_m+o(1))\eta s C$. Here $C<A$ since $H(u)>0$. Neither case permits activating the lowest input.

If full middles are eventually absent in P, the only proper middle with the second negative on is mask 14 or 30, respectively. Entry to that middle also requires $t<1.001$, since it would add at least two inputs to $m$ in the next positive step. If the old middle strictly contains $m$ but omits the second negative, the table gives $P_n+R_n>1.001(P_m+R_m)$ and $Z_2$ decreases. If $n=m$, use $Z'_2<-2W'$ and the same deficit argument with $P_m+R_m$ in place of $P_m$. This precludes late entry. So that one middle status either persists or is eventually absent. Persistence gives a fixed pair word. In P5 the only possible start paired with 14 is 8. In P6 the start paired with 30 must be 16 or 24. Their two gradients are independent by cross multiplication of $P,R$ in each case.

If all remaining middles omit every negative, use $G=W-(R_m/P_m)Z$, positive at the starts. It annihilates $h_m$ and is strictly negative on any strictly larger proper suffix gradient omitting all negatives and on $v$. For the former claim, each added positive input has $W(x_j)/Z(x_j)<R_m/P_m$, checked using the table and the missing indices. For the latter, every strict active input satisfies that same strict inequality. In V use $p\ge3,\ c\le L$ and $W(x)/Z(x)=c/(1+2p+c)$. In P use $p\ge4$ and $c/(1+3p+c)$. In S use $p\ge0,\ c\le L$ and $(c-p/2)/(1+2p+c)<1<R_m/P_m$. Thus $G$ increases strictly at each step by the hidden expansion, contradicting its zero limit. This proves that the middle is eventually fixed.

In either range, a fixed start with full middle gives an eventually fixed mask or a two-periodic mask. In fact $P_m R_F-P_F R_m\ne0$ for every $m\ne F$ in all six tables. The [two-step derivative argument](PERIOD-TWO-EXCLUSION.md#4-null-basin-for-two-alternating-masks) and fixed-mask exclusion make these basins null.

## 4. Starts in the lower class

Assume $m\in\mathcal D$ on a tail. A middle of type zero must have $H>0$, hence $W>0$. Otherwise $t\le1-\kappa/2$ eventually, its next start is also zero and $Z,W,H$ and all tied gates decrease strictly between middles. This would persist. The implication $H>0\Rightarrow W>0$ here uses $Z<0$ and the positive slopes in Section 1.

### Eliminating proper nonempty prefix middles

At such a middle $W<0$, $Z>0$, $H<0$, $t\le1-\kappa/2$, and the next start is a subset. If $n$ is nonempty and proper, entry to zero would require $t\le P_n/P_{m_+}+o(1)$ by $Z$. But $W$ decreases strictly. Indeed either $R_n\ge R_{m_+}$ or the table gives $P_n/P_{m_+}<R_n/R_{m_+}$ whenever $R_n<R_{m_+}$. Thus a new zero middle would contradict $W>0$ there.

Suppose instead that the new middle is upper. Between middles, in units of $\eta s C$, the changes in $W,Z,T$ are
\[
 t R_{m_+}-R_n,\qquad tP_{m_+}-P_n,\qquad tT_{m_+}-T_n
\]
up to $o(1)$. Since $m_+$ is a subset of $n$ and $t\le1-\kappa/2$, this is possible late only if $T_n<T_{m_+}$. The candidates and the largest possible gain in $T$, up to $o(1)$, follow from the table.

| Family | $(n,m_+)$ | Maximum gain | Lower bound on $T_n/T_{m_+}$ |
|---|---|---:|---:|
| V | $(1,0)$ | $11$ | $0.96$ |
| S | $(1,0)$ | $6$ | $0.96$ |
| P | $(1,0),(3,0),(3,1),(7,0)$ | $38$ | $0.85$ |

Thus $t\ge0.85-o(1)$, so $q\ge0.85$ for arbitrarily late such entries. At the original middle $T$ is at least $-38-o(1)$ in those units, and $W<0$. All three coordinates are bounded in absolute value in the same units. Indeed some non-top input is off and gives $T<W$, except in P5 with $n=7$. In that case $m_+=0$, so $Z\le P_7+o(1)$ since the negative step switches off $Z$, and $Z+3W>0$ gives the missing bound.

The new middle has $T\le38+o(1)$ and $W\le3+o(1)$. The corresponding upper bounds are $11+o(1),1+o(1)$ for V and $6+o(1),1+o(1)$ for S. Also $C_+/C=q+\delta_{i+1}-\kappa t+o(1)>0.69$ eventually. Thus $\eta |H(u'_+)|/C_+=O(\eta^2)$ with a data constant, which gives $t_+<1.001$ for small steps. At the middle after this one the upper bounds for $W,T$ in units of $\eta s C$ are
\[
 \begin{split}
 b_W-0.69(\min_{\mathcal U}R_n-1.001\max_{\mathcal D} R_m)+o(1)&<0,\\
 b_T-0.69(\min_{\mathcal U}T_n-1.001\max_{\mathcal D} T_m)+o(1)&<0 .
 \end{split}
\]
Here $(b_W,b_T)$ equals $(3,38)$ for P, $(1,11)$ for V and $(1,6)$ for S, and both strict inequalities follow from the table. Thus the subsequent middle is again a proper nonempty prefix.

The return argument uses $J=Z-bW$, with $b=4$ for P and $b=3$ otherwise. This is positive on every nonempty proper prefix. Write $J_m=P_m-bR_m$. On $\mathcal D$ these numbers are negative and decrease strictly with each enlargement. From any proper nonempty prefix middle to the next middle $J$ increases strictly, since $m_+\subseteq n$ and $t\le1-\kappa/2$. On the intervening upper middle just considered it again increases strictly, since
\[
 \max_{\mathcal U}J_n<1.001\min_{\mathcal D}J_m
\]
in each table and $t_+<1.001$. Thus even allowing these excursions one late proper nonempty prefix middle would perpetuate a positive increasing quantity converging to zero. This excludes all of them.

### Ordinary range

A zero middle cannot occur late since $t<1$ bounded away from one would force all tied gates to decrease perpetually between middles of type zero. For a proper upper middle, the subsequent start must be zero by containment and the lower class of starts. All projections of $h_n$ on the tied inputs exceed those of $h_0$ by the table. Thus every tied gate decreases between middles. The next middle cannot be full or a proper nonempty prefix or zero, so the missing lowest gate would keep decreasing forever. Hence all late middles are full.

For $q\le0.60$ count at most five possible pair types. Since $5(0.60)^4<1$ the volume argument below suffices. For the other cases except S6 take $q>0.60$. A transition of positive starts from zero to any nonempty prefix requires $r\le P_0/P_F+o(1)<0.60-0.001$ by the lowest gate, impossible. Thus the lowest tie stabilizes at positive starts. In P entry on the second negative tie likewise requires $r\le(P_m+R_m)/(P_F+R_F)+o(1)$, at most $0.55+o(1)$ even maximizing over all lower masks. So all remaining changes involve only positive labels and the finite potential from Section 3 applies.

For S6 the same argument applies at $q\ge0.86$, since $P_0/P_F=33/39$. At $0.60<q<0.86$ the start cannot have mask 3 on a late tail. Its $c=3$ projection is $199.25$ versus $215.25$ for the full mask. Thus this gate would increase permanently, retaining mask 3. This leaves just two pair types, so for $q\le0.83$ use $2(0.83)^4<1$.

In the remaining S6 interval $0.83<q<0.86$, let $x=Z/(\eta s A)$ at a start. Then
\[
 x_+=\frac{x+P_m-39r+o(1)}{rt},\qquad P_0=33,\quad P_1=27.
\]
A change from zero to 1 gives $0<x_+<1$ since $r,t>0.8299$. The next value is below $-5$ by $r,t<0.8601$. Once below $-5$ it stays there because $(-5+33-39\cdot0.8299)/0.8601^2<-5$. Thus the mask stabilizes. All fixed pair types have null basin by the independence check in Section 3.

Here is the volume argument used twice above. Let $M$ be the number of pair types, $q_{\max}$ the upper endpoint and choose $\delta>0$ so $M(1+\delta)^6 q_{\max}^4/(1-\delta)^2<1$. As $q>1/(256L^2)$, taking the step sufficiently small in the ordinary range gives $|r-q|,|t-q|<\delta q/2$ on a tail. Choose rational $0<b<q<d<1$ with $M d^6<b^2$ and all late ratios at most $d$. At the limit the block derivative of the readout and hidden updates gives absolute determinant $q+\eta^2s^2\|h_m\|^2>b$ in every branch. Use a small bounded common ball of injectivity of the finitely many extensions with these determinant lower bounds. After $2k$ steps the scalar size is $O(d^{2k})$ and the distance of the hidden variables to their limiting line is $O(d^{2k})$ by summation. Thus the image volume is $O(d^{6k})$. Each prescribed word costs at most $b^{-2k}$ in inverse volume for points remaining in the ball, and there are at most $M^k$ words. Use countably many balls, rational choices and starting times and finite-time absolute continuity as in [the mixed length-four proof](MIXED-FOUR-ELEVENTHS.md#2-volume-for-qle044).

### Near-two range

If the lowest gate enters at a positive start, the preceding start must be zero and the intervening middle full by the middle exclusion. The two-activation estimate gives $r>0.999$, but $P_0/P_F<0.85$. Thus either all starts are nonempty or all are zero eventually. In the former case $H<0$ at the starts, so $r>0.999$, and every middle must be full. The start values of $T$ would decrease strictly since $\max_{\mathcal D}T_m<0.999 T_F$, contradicting their negative sign and zero limit.

Finally suppose all starts are zero. Use $G=W-(R_0/P_0)Z$. It annihilates $h_0$ and is strictly negative on all upper gradients by the table. It is strictly negative on $v$ by the same input comparison as in Section 3, now using $R_0/P_0$. Hence it strictly increases at each step. Since $G$ tends to zero it must be negative, so at starts $Z<0$ implies $W<0$ and $H<0$. All middles are upper since at a zero middle $G<0$ would force $W<0$ in contradiction to $W>0$. Again $r>0.999$ gives strict decrease of the negative top value between starts. This completes the six exclusions.

## 5. Eventually fixed readout signs and arithmetic checks

None of these six rays contributes to the bounded recurrent-mask event $\mathcal B$ of the [selection reduction](L56-SELECTION-REDUCTION.md). Indeed on such a tail the readout tends to zero. The gradient projections on **every** tied input are strictly positive on every mask by the table. The actual preactivations thus move strictly upwards on a positive-readout tail and strictly downwards on a negative-readout tail. Their signs stabilize, contradicting the required recurrence. This argument only excludes $\mathcal B$ on the indicated rays. In particular a different single-tie endpoint at the same diversity needs its own test.

Run `python -B verify_o8_mixed_fans.py` with assertions enabled. It generates the mixed rays with at least three ties, recomputes the gradient table, and checks the finite projection, threshold and volume comparisons by rational arithmetic. It does not simulate trajectories.
