# The quadratic selection law charges every key set

Fix a nontrivial finite group of order $g$, quadratic activation, finite width $m\ge1$ and $\lambda,\tau>0$. There is an explicitly bounded interval adjoining zero on which, except at countably many thresholds, **every subset of the nontrivial conjugate classes has positive limiting probability**. On the trivial group the law is always the point mass on the empty set. We use uniform-probability inner products throughout.

## The origin basin preserves prescribed logit patterns

Write the equation as $\dot\theta=-2\lambda\theta-R(\theta)$, where $R=O(\|\theta\|^2)$ near zero. For small initial norm $r_0$, comparison in $r'\le-2\lambda r+Kr^2$ gives $r(t)\le2r_0e^{-2\lambda t}$ (integrate the inequality for $e^{2\lambda t}r(t)$). Hence

$$
Z=\lim_{t\to\infty} e^{2\lambda t}\theta(t),\qquad
\|Z-\theta(0)\|\le 2Kr_0^2/\lambda .
$$

Given a reference unit direction with nonzero centered logits, every nearby direction has nearby normalized correlations. For initial vectors in a ball of radius $\eta r$ about $r e$, first choose $\eta$ small and then $r>0$ small. The bound places $Z/r$ in any prescribed neighborhood of $e$. Homogeneity cancels the scalar factor in the normalized logits. Every strict threshold pattern at $e$ therefore persists in the limiting weights on a positive-Gaussian-mass ball, at every fixed $\tau>0$.

## A witness for each subset

Let $S$ be a nonempty subset of the conjugation classes, $T=\bigcup_{j\in S}j$, and $D=|T|$, counting complex irreducibles individually. One neuron suffices. Set $u=v={\bf1}_{\{e_G\}}$ and $w=\sum_{\rho\in T}\chi_\rho$. Conjugation invariance makes $w$ real, and orthogonality gives zero mean and $\mathbb E_c w(c)^2=D$. Put $I_a={\bf1}_{a=e_G}$. The centered tensor is $h(a,b)w(c)$, where

$$
h=I_a+I_b+2I_aI_b,\qquad \mathbb E_{a,b}h^2=(2g+14)/g^2.
$$

Each additive term pairs to zero with every nontrivial target $\psi_\rho(a,b,c)=\chi_\rho(abc^{-1})$. At $(e_G,e_G)$, character orthogonality gives pairings $2/g^2$ on $T$ and zero off $T$. Consequently the exact class weights at this direction are

$$
b_j=\frac{2\sqrt{|j|}}{g\sqrt{2g+14}\sqrt D}\quad(j\in S),\qquad b_j=0\quad(j\notin S).
$$

All other neurons may start at zero in the reference direction. The open balls used in the probability argument vary **all** coordinates. For the empty set use $u={\bf1},v=0$, and any nonconstant centered $w$. Its centered logits depend only on $c$, so all target correlations vanish.

With $k=|\operatorname{Irr}(G)|-1$, any $0<\varepsilon<2/(g\sqrt{2g+14}\sqrt k)$ gives strict inequalities in every witness. On each corresponding ball the limiting weights yield precisely $S$ and the key sets eventually equal $S$. Existence of the full quadratic law outside countably many thresholds follows from the analytic extension at the origin and convergence at nonzero endpoints in [the quadratic proof](PROOF.md). Thus every atom $\mu_\infty(\{S\})$ is positive there. This proves O5(a,b) for quadratic activation and gives all four subsets positive mass in O55(b) for $S_3$. Both inclusion probabilities lie strictly between zero and one. The argument supplies support, not exact values of these masses.

These basins may have very small probability. Their predictors converge to uniform outputs. The measured correlations describe relative vanishing logits, with no classification-accuracy or learned-mechanism assumption.
