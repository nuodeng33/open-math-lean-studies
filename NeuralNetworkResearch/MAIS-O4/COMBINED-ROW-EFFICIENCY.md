# Combined row-efficiency correction

For the three-feature problem, write \(q=1-S\). The combined certificate
joins the equilateral plateau at \(q=.61\) to the band \([.605,.61]\).
It uses the [partitioned weighted estimate](THREE-FEATURE-ANISOTROPY-COMPENSATION.md)
and the balanced row-efficiency argument.

The correction to the row efficiency tangent is
\[
 B(q)\left(e^2-\kappa m^2+\frac{\tau}{81}(3p-2)_+^8\right)
 +\epsilon(q)\left(V(p)-H_1(p)-H_2(p)\right),
\]
where
\[
\begin{aligned}
 \kappa&=33/50, & \tau&=5/2,\\
 B(q)&=.01015-.106(q-.605), & \epsilon(q)&=.00128-.045(q-.605),\\
 V(p)&=(20p-19)_+^2, &
 H_1(p)&=\operatorname{clip}\bigl(1/2+L(1/2-p),0,1\bigr),\\
 H_2(p)&=\min\{1,(3-20p)_+^2\}.
\end{aligned}
\]
Use \(L=8\) on \([.605,.608]\) and \(L=10\) on \([.608,.61]\).

If \(p_{\rm high}=1-\delta>.95\) is the only row with a positive credit,
the other two efficiencies sum to at most \(1+\delta\). The complementary
identity \(H_1(p)+H_1(1-p)=1\) and the Lipschitz bound \(L\) show that their
first charges sum to at least \(1-L\delta\). This dominates
\(V(p_{\rm high})=(1-20\delta)^2\), since \(0\le\delta<1/20\) and \(L\le20\).
With two high rows the remaining efficiency is at most \(1/10\).
Both charges then equal one. Three high rows are impossible because
\(\sum_i p_i\le2\). Thus the balanced correction sums to at most zero.
The existing partitioned estimate pays for the eighth-power correction
without using this balanced budget.

The certified affine comparison retains the following origin reserve
throughout the full band:
\[
 A(q)+K(q)/3-q/3
     -(\kappa-\tau/81)B(q)+\epsilon(q)>\frac{1}{100000}.
\]
Since the local box is in the zero region of the balanced correction,
the local certificate uses the weighted margin alone. This margin is
even in the antisymmetric ratio coordinate \(x\). With \(z=x^2\) and
\(|x|\le R\), its nonnegative linear term \(a z\) dominates
\(a z^2/R^2\). The transformed polynomial has no constant or linear
shape terms and admits an integrated matrix check in \((z,y,t)\).
The local and bias-clamp proofs cover \([.605,.61]\) in one exact
activation slab.

The lower and upper production replays cover 13 and 8 exact exterior slabs, respectively. Run them from the repository root.

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_middle_activation_bridges.py combined-lower --width 1/4000 --jobs 2
python -B NeuralNetworkResearch/MAIS-O4/verify_middle_activation_bridges.py combined-upper --width 1/4000 --jobs 2
~~~

## Scalar certificate obstruction at q=.600

The diagnostic below checks a limitation of this proof, using exact
rational inequalities. It applies to the full scalar row comparison
with the same weighted shape and rank-deficit multiplier, a balanced
correction that is flat to second order at \(p=2/3\), and either
of the available positive bonuses with coefficient at most three.

The antisymmetric derivative at the stationary equilateral row gives
a necessary lower bound \(B_{\min}\) on \(B\). Indeed along
\((u,v)=(1/2+x,1/2-x)\), the efficiency is below \(2/3\), so the positive
bonus vanishes. The far-projector deficit bound then gives a necessary
lower bound \(\kappa_{\min}\) on \(\kappa\).

The diagnostic fixes two rational trial rows of complementary efficiencies
\(p,1-p<2/3\) and includes the perfect row \(p=1\). One obtains the second
ratio pair by scaling the first by \(p/(1-p)\) and applying a rational
rotation. The first two rows receive no positive bonus. The perfect
row can receive at most \(B/27\), and the balanced correction over the
three rows is nonpositive. Writing \(f_1,f_2\) for the tested trial gains,
the necessary comparison is
\[
 3A-q/3-f_1-f_2
 \ \ge\
 B_{\min}\left(
 \kappa_{\min}(1+m_1^2+m_2^2)-e_1^2-e_2^2-1/27
 \right).
\]
The available gain difference is below \(0.007191\), while the required
difference exceeds \(0.007506\). The diagnostic uses two exact fixed
biases and certifies a strict reserve exceeding \(1/5000\).
The obstruction concerns the specified scalar certificate at this activation.

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_combined_row_obstruction.py
~~~

## A Gram restriction at the scalar obstruction

For \(q\in[.595,.605]\), every three-column tied Gram with loss at most the equilateral trial in the collinear comparison has \(p_i<.987\) on each stored row. This geometric constraint excludes the \(p=1\) row from the obstruction's competitive triples.

Fix a stored row of squared length \(a\) and efficiency \(p\). Project both other columns onto the line perpendicular to this row. Let \(s\in\mathbb R^2\) be the pair's projections onto the row's unit direction, so \(\|s\|^2=a(1-p)/p\). Conditional on the input of the selected row, projection subtracts \(ss^\top\) from the retained Gram. Shift each retained bias to preserve the conditional score mean. The score change in the two retained rows is exactly \(s\,s^\top(X-\mu\mathbf1)\). Its \(L^2\) norm is \(\sqrt v\,\|s\|^2\), and the ReLU change is no larger. The projected pair is one-axis, so if \(L\) is the original loss and \(L_i\) the selected row loss, then
\[
\sqrt{F_2(1-q)}\le\sqrt{L-L_i}+\sqrt v\,a(1-p)/p.
\]

The certified chord bound between \(q=.580,.615\) and the rational equilateral witness give \(F_2(1-q)-E(q)>.00312\) on \([.595,.605]\), where \(E(q)\le v\) is the witness loss. A candidate with \(L\le E(q)\) has \(a<6\) by the conditional own-active loss bound. If \(p\ge.987\), put \(D=(1-.987)/.987\). The squared inequality would require
\[
.00312 < \frac{2aD+a^2D^2}{9}-L_i .
\]
For \(a\le1\) the right side is at most \((2D+D^2)/9\). For \(1\le a\le6\), use \(L_i\ge(.595/3)((a-1)/(a+1))^2\). The six Bernstein slabs in the replay prove that this upper bound is below \(.00312\) everywhere. [Exact comparison](verify_early_collinear_exclusion.py)

## Cap-centered balance on q in [.600,.605]

The Gram restriction gives a continuous extension of the equilateral
plateau to \(q=.600\). Use \(P=.987\), \(\rho=.05\), \(a=1-\rho\),
\(d=P-a\), and \(\tau=5/2\) throughout. The schedule on each band is

| Activation interval | \(\kappa\) | \(B(q)\) | \(\epsilon(q)\) |
| --- | --- | --- | --- |
| \([.600,.6025]\) | \(.701\) | \(.010665-.106(q-.600)\) | \(.00089-.044(q-.600)\) |
| \([.6025,.605]\) | \(.68\) | \(.0104-.1(q-.6025)\) | \(.00078-.04(q-.6025)\) |

In the combined correction use
\[
\begin{aligned}
 V_P(p)&=\bigl((p-a)_+/d\bigr)^2,\\
 H_{1,P}(p)&=\operatorname{clip}\bigl(1/2+8(1-P/2-p),0,1\bigr),\\
 H_2(p)&=\min\{1,((3\rho-p)_+/\rho)^2\}.
\end{aligned}
\]
For \(0\le p_i\le P\) with \(\sum_i p_i\le2\), the sum of
\(V_P-H_{1,P}-H_2\) is nonpositive. If the only positive credit is at
\(p_h=P-\delta>a\), the other efficiencies sum to at most
\(2-P+\delta\). The identity \(H_{1,P}(t)+H_{1,P}(2-P-t)=1\)
and the Lipschitz bound \(8\) make their first charges sum to at
least \(1-8\delta\). This covers the credit since
\[
 V_P(p_h)=(1-\delta/d)^2\le1-\delta/d\le1-8\delta.
\]
If two credits are positive, each is at most one and the other
efficiency is at most \(2\rho\), where both charges equal one.
Three positive credits violate \(\sum_i p_i\le2\).

The exact root and tangent checks retain the same partitioned deficit
charge. The balance term vanishes on the integrated local box and on
the ratio domain \(u,v\in[.4,.6]\) used for the correlated Taylor
bound. This follows from \(p\in[25/43,25/33]\) on the latter domain.
The affine and nonlinear comparisons enclose the cap-restricted
ratio boxes directly. The Gram restriction applies because any model
competitive with the optimized equilateral model also competes with
the trial used in the collinear comparison. Summing the three row
comparisons bounds its gain by \(3A(q)\). The equilateral model
attains that gain at coherence \(1/2\), which is the three-line
packing minimum in two dimensions.

Both replays use five slabs of width 0.0005. The all-inhibitory box
counts in increasing order of activation are 4,779,623, 4,252,667,
3,837,561, 3,487,187, and 3,177,223 on the lower band and 2,493,669,
2,044,569, 1,746,729, 1,523,705, and 1,343,425 on the upper band.
Each slab also checks both reflected atom patterns and the affine
domain.

Run the certificate from the repository root.

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_middle_activation_bridges.py capped-combined-lower --width 1/2000 --jobs 5
python -B NeuralNetworkResearch/MAIS-O4/verify_middle_activation_bridges.py capped-combined --width 1/2000 --jobs 5
~~~
