# Continuity at the second planar packing cap at intermediate sparsity

Write $q=1-S$ and $v_0=q/3-q^2/4$. There is a common open interval of caps containing $1/\sqrt2$ on which, for every $q\in[0.72,0.785]$, the exact five-feature frontier is $q-3A(q)+2v_0$, the loss of the optimized equilateral model plus two dropped features. In particular there is no downward jump at the second packing cap throughout this activation interval.

At $c_4=1/\sqrt2$, a model with four nonzero planar columns has equally spaced projective lines. Each row sees two adjacent columns and is orthogonal to the opposite column. The [three-feature all-cap theorem](ROW-EFFICIENCY-FRONTIER.md) and the row comparisons cover the same closed activation interval. Compactness extends the four-column exclusion to a common interval of caps around $c_4$.

Use the notation of that theorem and write $T(u,v)=A+K(p-2/3)$, where $p=(1+u^2+v^2)^{-1}$ is the row efficiency, and $K>v_0=q/3-q^2/4$. Here $u,v$ are normalized ratios and $v_0$ is the input variance. On $[0.72999,0.754]$ the certificate also gives $A-2K/3>\mu^2$, where $\mu=q/2$.

On $[0.72999,0.754]$ the certificate establishes $F\le T$ on every four-feature row. For $q\in[0.73499,0.754]$, it also gives $F<\mu^2+Kp$ on a row of minimum squared length. On the lower activation interval, it gives $F<\mu^2+Kp+\epsilon$ on that row, with $\epsilon=1/10000$, and $F\le T-\epsilon$ on any row with at least one normalized off magnitude at least $1/\sqrt2$. Remove the minimum-length vertex from the four-line cycle and choose an edge of the remaining path. Its shorter column sees a ratio of at least $1/\sqrt2$ toward its longer neighbor. That row is distinct from the minimum-length vertex and supplies the slack. Either way, summing gives
$$
\sum_{i=1}^4 F_i<3A+\mu^2+K\left(\sum_i p_i-2\right)\le3A+\mu^2 .
$$
The last inequality is the [rank bound on summed row efficiencies](../Formal/MAISO4RowEfficiency.lean), where the paired-slack summation is also checked. Thus the four nonzero columns cost strictly more than $q-3A+v_0$, the loss of the equilateral model plus one dropped feature. The five-feature value at $c_4$ equals its left limit, $q-3A+2v_0$. For the minimum-length row the two off magnitudes satisfy $u,v\ge1/\sqrt2$, since the ratios equal $1/\sqrt2$ times the neighboring norms divided by the smallest norm. Consequently the strengthened comparison only needs that ratio domain.

## Paying the slack with the efficiency deficit

For $q\in[0.72,0.72999]$ the shortest row allows slack $\epsilon=7/20000$. Write $a,b,c,d$ for the squared lengths in cyclic order, with $a$ shortest. At the cap, the opposite rows with lengths $a,c$ have total efficiency $a/(a+(b+d)/2)+c/(c+(b+d)/2)$. Their deficit from $2(a+c)/(a+b+c+d)$ is
$$
\frac{(b+d)(a-c)^2}{2(a+(b+d)/2)(c+(b+d)/2)(a+b+c+d)} .
$$
The two opposite-pair deficits sum to $D=2-\sum_i p_i$. The identity is [checked in Lean](../Formal/MAISO4RowEfficiency.lean).

For the row with squared length $c$, let its ratios be $u\ge v$, so its neighbors have lengths squared $2u^2c,2v^2c$. Put $x=a/c$, $\kappa=u^2+v^2$, and $m=\min(1,2v^2)$. Then $0<x\le m$. Bounding the first deficit at $x=m$ and the second using $x=0$ in its numerator and $x=m$ in its denominator gives
$$
D\ge \underline D=
\frac{\kappa(1-m)^2}{(m+\kappa)(1+\kappa)(1+m+2\kappa)}
+\frac{2(u^2-v^2)^2}{(2u^2+(1+m)/2)(2v^2+(1+m)/2)(1+m+2\kappa)} .
$$
The verifier checks $F\le T-\epsilon+K\underline D$ on the opposite row and uses the ordinary tangent directly when $K\underline D\ge\epsilon$. Adding all four bounds gives the strict total gain comparison, since the additional correction $K\underline D$ is at most $KD$. On each rescaled ratio box the verifier inserts an outward lower bound on $K\underline D$ as a constant credit. When $u\le1/3$, use $m\le\kappa\le2/9$ to bound the first term below by $(1-2/9)^2/[2(1+2/9)(1+2/3)]$. The large-ratio estimate below handles $u\ge500$.

## Compensating the large ratios on the upper interval

For $q\in[0.754,0.76]$ the shortest row satisfies $F<\mu^2+Kp$. Apply the [compensating row comparison](ROW-EFFICIENCY-FRONTIER.md#a-compensating-gain-bound-for-tied-rows) to the other three, with $R=18/5$ and slack $1/10000$. A ratio exceeding $R$ cannot point to the shortest row. One large-ratio row has a partner that sees a ratio at most $1/R$. If there are two large-ratio rows, the middle-length column among these three must point to the largest. The middle squared length is less than $1/R^2$ times that of the largest. Both partners of the largest meet this bound, including the excluded shortest column if adjacent. Thus the other three gains sum to at most their ordinary tangent sum. Adding the strict shortest-row bound again gives $\sum_i F_i<3A+\mu^2$. The [Lean summation lemma](../Formal/MAISO4RowEfficiency.lean) handles these row-dependent corrections.

## Four-line deficit compensation on $[0.76,0.77]$

Keep the strict shortest-row comparison $F<\mu^2+Kp$. Among the other three rows call a ratio large above $R=11/5$. The ordinary tangent holds up to $R$ and the allowance for larger ratios is $\epsilon=3/10000$. A shortest row has both ratios at least $1/\sqrt2$, so its efficiency is at most $1/2$. If two other rows have a large ratio, their efficiencies are at most $p_R=(1+R^2)^{-1}$ and $D\ge1/2-2p_R$. The checker verifies $KD>2\epsilon$ in that case.

Suppose only one row among the three has a large ratio. Normalize its squared length $a$ and the opposite squared length $x$ by the larger of its neighbors' squared lengths. The two normalized neighbor lengths sum to $y\in[1,2]$ and $a\le A_R=1/(2R^2)$ because the larger normalized interference ratio exceeds $R$ at correlation $1/\sqrt2$. If $x\ge C=1/5$, the opposite-pair deficit satisfies
$$
D\ge\frac{y(x-a)^2}{(2a+y)(x+y/2)(a+x+y)}
\ge \frac{(C-A_R)^2}{(1+2A_R)(C+1)(C+A_R+2)}.
$$
The last bound uses the monotonicity of $(x-A_R)/(x+1)$ and $(x-A_R)/(x+A_R+2)$ for $x\ge C>A_R$. Its product with $K$ exceeds $\epsilon$ on the certified slab. Therefore either $KD\ge\epsilon$ or both ratios on the longer neighbor are at most $\sqrt{C/2}$. This neighbor is distinct from the excluded shortest row because it is longer than the row drawing slack. Its gain deficit is at least $\epsilon$ by the `--four-line-donor` comparison. Summing proves the same strict four-row gain bound.

The three-feature verifier checks the ordinary, shifted, and donor comparisons through ratio seven. The second-cap verifier extends the large-ratio comparison from seven through 500 and checks the strict shortest-row bound. The paired proof uses the following replays.

```text
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.76 0.76999 --cross-hinge --row-efficiency --nonnegative-offset --tied-ratio-cap 7 --rank-deficit-donors --four-line-donor --efficiency-tier 11/5 3/10000 --width 1/14000 --jobs 3
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.76999 0.77 --row-efficiency --nonnegative-offset --tied-ratio-cap 7 --rank-deficit-donors --four-line-donor --efficiency-tier 11/5 3/10000
python -B NeuralNetworkResearch/MAIS-O4/verify_second_cap_row_reduction.py --interval 0.76 0.77 --slabs 20 --covered-ratio 7 --balance-slack 3/10000 --jobs 2
```

The first two accept 140 and two slabs, and the last accepts twenty.

## Deficit-adjusted donor at activation 0.78

The replays below give the same strict four-column exclusion for
\(q\in[0.77,0.78]\). Use the strict shortest-row comparison
\(F<\mu^2+Kp\). On the other three rows use the ordinary tangent when
\(p\ge E=3/20\), with allowance \(\epsilon=9/20000\) below that cutoff.
If two or three rows draw slack, the shortest efficiency is at most
\(1/2\) and \(D\) is at least \(1/2-2E\) or \(3/2-3E\), respectively.
Its gain charge \(KD\) covers all of the slack in those cases.

If exactly one of the other rows draws slack, normalize its larger adjacent
column length squared to one. Write \(a,x,y\) for the slack row's squared
length, its opposite length, and the other adjacent length, in those units.
Then \(0<y\le1\) and \(a\le A_E=E/(1-E)\), since
\(p=a/(a+(1+y)/2)\). For \(x\le1\), the opposite-pair deficit gives
\[
D\ge D_1(a,x)=\frac{(a-x)^2}{(a+1)(x+1)(a+x+2)}.
\]
Indeed, with \(s=(1+y)/2\), the exact opposite deficit is
\(s(a-x)^2/[(a+s)(x+s)(a+x+2s)]\). The difference between the
cross-multiplied denominators factors as
\((1-s)[(3s-ax)(a+x)+2s(1+s)]\), which is nonnegative because
\(s\ge1/2\) and \(ax\le(a+x)^2/4\le1\). This inequality is [checked in Lean](../Formal/MAISO4RowEfficiency.lean).

For \(x\ge1\) the exact opposite deficit at fixed \(a,s\) is increasing
in \(x\), by factoring its \(x\)-dependence into the two increasing ratios
\((x-a)/(x+s)\) and \((x-a)/(a+x+2s)\). Its value at \(x=1\) is
at least \((1-A_E)^2/[2(A_E+1)(A_E+3)]\), which suffices to pay the
whole allowance. Otherwise the larger adjacent row is a donor distinct
from the shortest row. Its off ratios are \(u=\sqrt{a/2}\) and
\(v=\sqrt{x/2}\). On their containing rectangle the verifier checks
\(F\le T-\epsilon+KD_1(2u^2,2v^2)\) by charging the outward lower bound
on \(KD_1\) within each box. Both orders of the mixed reflected-atom
patterns are checked. Adding the four row comparisons proves the strict
gain bound because \(D_1\le D\).

```text
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.77 0.77999 --cross-hinge --row-efficiency --nonnegative-offset --tied-ratio-cap 8 --efficiency-deficit-tier 3/20 9/20000 --four-line-efficiency-donors --width 1/12000 --jobs 2
python -B NeuralNetworkResearch/MAIS-O4/verify_second_cap_row_reduction.py --interval 0.77 0.77999 --covered-ratio 8 --balance-slack 9/20000 --slabs 40 --jobs 2
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.77999 0.78 --cross-hinge --row-efficiency --nonnegative-offset --tied-ratio-cap 8 --efficiency-deficit-tier 3/20 9/20000 --four-line-efficiency-donors
python -B NeuralNetworkResearch/MAIS-O4/verify_second_cap_row_reduction.py --interval 0.77999 0.78 --covered-ratio 8 --balance-slack 9/20000
```

The four replays accept 120, 40, one, and one exact activation slabs, respectively. The compact continuation below gives an exact plateau in a common cap interval across \(1/\sqrt2\) for this whole activation range.

The two-tier choice \((E,\epsilon)=(17/100,3/10000),(13/100,11/20000)\) extends the plateau through \([0.78,0.785]\). The two row checks use independent subdivisions and each covers the entire interval. The multi-row deficit argument uses the largest cutoff and allowance. Each single-row comparison uses its own cutoff and allowance.

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.78 0.78499 --upper-hinge --row-efficiency --nonnegative-offset --tied-ratio-cap 8 --efficiency-deficit-tier 17/100 3/10000 --efficiency-deficit-tier 13/100 11/20000 --four-line-efficiency-donors --activation-polynomial --width 1/12000 --jobs 2
python -B NeuralNetworkResearch/MAIS-O4/verify_second_cap_row_reduction.py --interval 0.78 0.78499 --covered-ratio 8 --balance-slack 11/20000 --slabs 20 --jobs 2
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.78499 0.785 --upper-hinge --row-efficiency --nonnegative-offset --tied-ratio-cap 8 --efficiency-deficit-tier 17/100 3/10000 --efficiency-deficit-tier 13/100 11/20000 --four-line-efficiency-donors
python -B NeuralNetworkResearch/MAIS-O4/verify_second_cap_row_reduction.py --interval 0.78499 0.785 --covered-ratio 8 --balance-slack 11/20000
~~~

The four replays accept 60, 20, one, and one exact activation slabs, respectively.

## Analytic control for large ratios

For every $q\in[18/25,1]$, the large-ratio comparisons follow from the next estimate when $\max(u,v)\ge500$. Rescale the score by its largest off magnitude, reflect positive partners into variables with atoms at one, and call the resulting prediction
$$
R=(aX-Y-bZ+B)_+,
\qquad 0<a\le1/500,\quad 0\le b\le1.
$$
Here $X$ has the ordinary sparse-uniform law and $Y,Z$ are independent reflected or unreflected partners. The gain $F=(\mathbb E[XR])^2/\mathbb E[R^2]$ is unchanged by this score rescaling. The row efficiency is $p=a^2/(a^2+1+b^2)$. If $B\ge1+b$ the score is affine, so independent affine regression gives $F\le\mu^2+v_0p$.

Otherwise, if $B\le7/20$, a positive output requires $Y<a+7/20$. By Cauchy–Schwarz, dropping all further restrictions on $X$ and $Z$ gives
$$
F\le \mathbb E[X^2\mathbf1_{\{R>0\}}]
\le \frac q3\left(1-q+q(7/20+1/500)\right)<\mu^2.
$$
The worst atom for this event is at zero, and the final inequality uses $q(7/4-7/20-1/500)>1$.

For $7/20\le B\le1+b$, put $m=\mathbb ER$, $\sigma^2=\operatorname{Var}(R)$ and $\delta=\operatorname{Cov}(X,R)$. The map $x\mapsto\mathbb E[R\mid X=x]$ is nondecreasing and $a$-Lipschitz. The formula for covariance using two independent copies of $X$ thus gives $0\le\delta\le a v_0\le1/4500$. Also $m\le B+a$.

Condition on the event that the continuous component was chosen for both partners, and then on $X,Z$. For a unit uniform $Y$, the variance of $(t-Y)_+$ is $V(t)=t^3/3-t^4/4$ on $0\le t\le1$, equal to zero below zero and to $1/12$ above one. This nondecreasing function and $aX+B-bZ\ge B-Z$ give
$$
\sigma^2\ge q^2\int_0^1 V(B-z)\,dz\ge q^2 B L,
\qquad L=\frac{(7/20)^3}{12}-\frac{(7/20)^4}{20}.
$$
For $B\le1$, the integral divided by $B$ is $B^3/12-B^4/20$, increasing on the indicated range. For $1\le B\le2$ the integral is at least $1/30$ and $1/60>L$.

Divide the desired variance inequality by $qB$ and use $q\ge18/25$, $a\le1/500$ and $\delta\le1/4500$. The rational constants satisfy
$$
 \frac{(18/25)^3L}{4} > \left(1+\frac{1/500}{7/20}\right)\frac1{4500}
       +\frac{(1/4500)^2}{(18/25)(7/20)} .
$$
Hence $\mu^2\sigma^2>2\mu m\delta+\delta^2$, which is exactly $(\mu m+\delta)^2<\mu^2(m^2+\sigma^2)$. This proves $F<\mu^2$ throughout the clipping region. The zero-output case has gain zero.

The paired-slack replays verify $A-2K/3-\mu^2>\epsilon$, so $F\le\mu^2+v_0p<T-\epsilon$ for large ratios. The compensated replay verifies $A-2K/3+\epsilon>\mu^2$, giving $F<T+\epsilon$ for its large-ratio rows. The strict minimum-length bound follows from $p>0$ and $K>v_0$.

## Compact comparisons and continuation

The [existing all-cap comparison](ROW-EFFICIENCY-FRONTIER.md) certifies the ordinary tangent on the entire square of ratios up to the bound chosen in its replay. The [companion verifier](verify_second_cap_row_reduction.py) checks that the conditional own-row bounds at squared lengths $1/20$ and $9/2$ are both strictly below the equilateral trial loss on each slab. The all-cap replay must then select a lower squared length less than $1/20$ and an upper one greater than $9/2$. Their ratio exceeds 90. The ratio bound is taken in successive powers of $5/4$ and exceeds $\sqrt{90}$, so it is greater than 10.

In normalized coordinates $(a,b,B)$, with the larger off magnitude set to one, the ordinary comparison still needs $1/500\le a\le1/10$ and $0\le b\le1$. The strengthened comparison uses $1/500\le a\le10/7$ and $ra\le b\le1$, with the checked dyadic lower bound $r=11863283/16777216<1/\sqrt2$. The adjacent-row slack uses the same upper bound on $a$ and the full interval $0\le b\le1$. All domains use $0\le B\le2$. The [profiled gain monotonicity](SIGN-COMPARISON.md#a-nonnegative-offset-for-the-profiled-row) covers negative offsets and scores above the box are affine.

The checker covers both domains and all four reflected-atom patterns with outward intervals. It evaluates the conditional support formulas for $H=\mathbb E[R^2]$ and $C=\mathbb E[XR]$ at each row midpoint. It bounds the change away from the center activation by differentiating $TH-C^2$, using the moving reference for $A,K$ and differentiating the support weights for $H,C$. Convexity bounds $H$ below by its tangent in the row coordinates. For a maximal score increment $d$ across the box, the positive-part linearization error in $C$ occurs only within distance $d$ of the old hinge. Conditional on the partner inputs, this restricts the active own input to length at most $2d/a$ at the midpoint, so the remainder in $C$ is at most $2qd^2/a$. Adding the Hessian enclosure for the row-efficiency tangent gives a strict lower bound for $TH-C^2$ wherever the simpler analytic tests do not apply.

The compact search domain is uniform on the closed activation interval. If four-column optimizers occurred at caps decreasing to $c_4$, compactness of their activations, parameters and four normalized lines would give a limiting optimizer whose nonzero directions are a subset of the equally spaced four-line frame. A limit with four nonzero columns contradicts the strict row comparison. A limit with three would have to be equilateral by the three-feature all-cap theorem, which no three-line subset of the equally spaced four-line frame can be. A limit with two or fewer loses strictly by the first packing jump. For $c$ sufficiently near $c_4$ the cap is still below $\cos(\pi/5)$, so these exhaust the possibilities. This gives the equilateral-plus-one-drop value for four features. By the packing reduction the same cap interval gives the exact value $q-3A(q)+(m-3)v_0$ for every planar $m\ge4$.

At a fixed cap the frontier is continuous in $S$ by the same compact-domain argument. The cap $c_4$ is a continuity point of the three-feature frontier by the [planar jump classification](PLANAR-CONTINUITY-AND-SWITCH.md). Thus the jump size at $c_4$, for any $m\ge4$, equals the continuous nonnegative function $P_{3,2,S}(c_4)+v_0-P_{4,2,S}(c_4)$. It is semialgebraic over the real algebraic numbers by the [support integration argument](PROOF.md). It is positive at both the [dense end](DENSE-SECOND-CAP.md) and the [sparse end](ATTAINMENT-AND-PLANAR-JUMPS.md). Its zero set has a nondegenerate interval component containing $S=53/200$. The two endpoints of that component are distinct interior algebraic sparsities, and the jump size is positive on short exterior intervals adjoining it.

Run these checks from the repository root together with the [three-feature all-cap replay](ROW-EFFICIENCY-FRONTIER.md).

```text
python -B NeuralNetworkResearch/MAIS-O4/verify_second_cap_row_reduction.py --interval 0.72 0.72999 --slabs 20 --pair-slack 7/20000 --opposite-slack --jobs 3
python -B NeuralNetworkResearch/MAIS-O4/verify_second_cap_row_reduction.py --interval 0.72999 0.73499 --slabs 10 --pair-slack 1/10000 --jobs 3
python -B NeuralNetworkResearch/MAIS-O4/verify_second_cap_row_reduction.py --interval 0.73499 0.74001 --slabs 10 --jobs 3
python -B NeuralNetworkResearch/MAIS-O4/verify_second_cap_row_reduction.py --interval 0.74001 0.75 --slabs 20 --jobs 3
python -B NeuralNetworkResearch/MAIS-O4/verify_second_cap_row_reduction.py --interval 0.75 0.754 --slabs 8 --jobs 3
python -B NeuralNetworkResearch/MAIS-O4/verify_second_cap_row_reduction.py --interval 0.754 0.76 --slabs 12 --balance-slack 1/10000 --jobs 3
```
