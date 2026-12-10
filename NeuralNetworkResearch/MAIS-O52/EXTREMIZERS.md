# Which finite groups attain the universal decay bound?

For mean full-table cross-entropy with ReLU and Euclidean decay, the single-neuron threshold $\Lambda(G)$ from [the variational proof](EXACT-DECAY-THRESHOLD.md) equals $1/(4\sqrt 2\,g)$ **if and only if** $G$ has a subgroup of index two, where $g=|G|>1$. For all other groups the inequality is strict, including every odd cyclic group. This is a strictness theorem, with no uniform quantitative gap claimed.

## Necessity and all extremizers

Assume a single nonzero triple achieves the positive upper bound. Recall the two estimates

$$
|C|\le\frac{\|w^\circ\|}{2g}\min(\|u^\circ\|,\|v^\circ\|)
\le\frac{\|u\|^2+\|v\|^2+\|w\|^2}{4\sqrt2\,g}.
$$

Equality throughout forces zero means, $\|u\|=\|v\|>0$, and $\|w\|=\sqrt2\,\|u\|$. To track equality in the first bound, fix $a$. Subtract $|u_a|$ from $|u_a+v_b|$, using $\sum_b w(ab)=0$. The inequalities for this row are

$$
\sum_b (|u_a+v_b|-|u_a|)w(ab)
\le \sum_b |v_b|\,|w(ab)|\le\|v\|\,\|w\|.
$$

All rows saturate since their nonnegative deficits sum to zero. Equality in the second inequality gives $|w(ab)|=(\|w\|/\|v\|)|v_b|$ for every $a,b$. Varying $a$ shows $|w|$ is constant and nonzero, and then so is $|v|$. Interchanging rows and columns gives constant $|u|$. Thus $u,v$ take values $\pm h$, and $w$ takes values $\pm\sqrt2 h$, for $h>0$. Each positive set $A,B,D$ has cardinality $g/2$.

The gate equals $2h{\bf1}_{A\times B}$. Its correlation is at most $(2h)(\sqrt2 h)/4$ with equality exactly when $AB\subseteq D$. For any $a\in A$ the sets $aB$ and $D$ have the same cardinality, hence $aB=D$. Fix $a_0\in A$. The subgroup $H=\{s:sB=B\}$ contains $a_0^{-1}A$ and is proper, since $B$ is nonempty and proper. It has index two and $A=a_0H$. The set $B$ is a single right coset of $H$, hence a coset of this normal subgroup, and $D=AB$. The quotient sign character $\chi$ of $G/H$ therefore gives exactly the following extremizers, where $\epsilon,\eta\in\{-1,1\}$:

$$
(u,v,w)=(h\epsilon\chi,\ h\eta\chi,\ \sqrt2 h\epsilon\eta\chi).
$$

Conversely these triples attain the upper bound by direct evaluation on the four sign pairs. Compact attainment on the sphere gives strictness whenever such a subgroup is absent. At any finite width, equality means each nonzero neuron independently has this form, since the total deficit is the sum of its nonnegative deficits. Different neurons can use different sign characters where the group admits them.

## Rate at the critical threshold

Let $r=\|\theta\|>0$, $x=\theta/r$, $s=r^2$ and $V=F^\circ(x)$. Write $L_x(s)=\mathrm{CE}(sV)$ and use $\lambda=\Lambda(G)$. The radial identity, also valid for each Clarke choice at a kink, is

$$
\frac{r'}r=-2\{\Lambda-C(x)+L'_x(s)-L'_x(0)\},\qquad
L''_x(s)=\mathbb E_{a,b}\operatorname{Var}_{\mathrm{softmax}(s V_{ab})}(V_{ab}).
$$

On the compact set of maximizing directions $C(x)=\Lambda>0$, $V\ne0$, hence $L''_x(0)>0$. By continuity there is a neighborhood of this set and constants $c,s_0>0$ such that $L'_x(s)-L'_x(0)\ge cs$ for $0\le s\le s_0$. Off the neighborhood, the continuous deficit $\Lambda-C$ has a positive minimum. Decreasing $c$ gives $r'\le-2cr^3$ on the whole sphere for small $r$. Since critical trajectories converge to zero by the [annulus argument](EXACT-DECAY-THRESHOLD.md), every trajectory has $\|\theta(t)\|=O((1+t)^{-1/2})$.

There is a matching critical trajectory on every sign-character group. Use one neuron with $u=v=h\chi$, $w=\sqrt2h\chi$, $h>0$. Put $T=\tanh(2\sqrt2 h^2)$. At the zero gates (opposite signs) take common slope $\alpha=(1-T)/2$. This is a realizable Clarke convex combination: common positive or negative perturbations of all input coordinates give respectively slopes one or zero at every tied gate. At same positive signs the expected $\chi(c)$ is $T$; opposite signs have zero expectation and label sign $-1$. Averaging over the two equal-size sign cosets gives

$$
\nabla_u\mathrm{CE}=\nabla_v\mathrm{CE}=-\frac{\sqrt2 h(1-T)}{4g}\chi,\qquad
\nabla_w\mathrm{CE}=-\frac{h(1-T)}{2g}\chi
$$

for this Clarke choice. Thus the ray is invariant and $h'=-2\Lambda h\tanh(2\sqrt2 h^2)$ at critical decay. It decreases to zero and $(h^{-2})'\to2/g$, so $h(t)\sim\sqrt{g/(2t)}$. Extra zero neurons have zero first derivative because their logits are second order in their weights. The example establishes sharpness of the uniform power, without a claim about the frequency of this ray under Gaussian initialization.
