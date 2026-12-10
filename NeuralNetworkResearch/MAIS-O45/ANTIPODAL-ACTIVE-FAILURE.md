# Antipodal recovery can fail while nonzero codes strictly improve the loss

For the four signed axes $W^*=(e_1,-e_1,e_2,-e_2)$, let $0<S<1$ and $d\ge4$ be arbitrary. Put $\tau=\alpha/2$. For

$$
0<\varepsilon<1-1/\sqrt2,\qquad
M_\varepsilon=1-\varepsilon+\sqrt{1-(1-\varepsilon)^2},\qquad
\frac{\sqrt2+M_\varepsilon}{2}<\tau<\sqrt2,
$$

the population estimator has $\mathrm{REC}_S(W^*;d,\alpha,\varepsilon)=0$. Its optimal loss is strictly smaller than the loss of the zero dictionary. One explicit choice is $\varepsilon=1/100,\ \alpha=13/5$. Indeed $\sqrt{199}<15$ and $\sqrt2<10/7$, which imply $M_{1/100}+\sqrt2<13/5$, and $13/10<\sqrt2$.

**Bound on represented amplitude.** Fix a dictionary and an optimal code $a$ for $h\in[-1,1]^2$. Let $z=Da$ and $y=h-z$. One-sided optimality in each code coordinate gives $D_j\cdot y\le\tau$, with equality if $a_j>0$. Hence $z\cdot y=\tau\|a\|_1\ge\tau\|z\|$. If $z\ne0$, take the inner product of $h=z+y$ with $z/\|z\|$ to get $\|z\|\le\|h\|-\tau$. In all cases $\|z\|\le(\|h\|-\tau)_+\le\sqrt2-\tau$ in the stated range.

**Deleting atoms in recovery caps.** A nonzero atom whose normalized direction is within the required tolerance of any signed axis has a unit direction $u$ with $\max(|u_1|,|u_2|)\ge1-\varepsilon>1/\sqrt2$. On this arc, $\|u\|_1\le M_\varepsilon$ by monotonicity of $s+\sqrt{1-s^2}$ for $s\ge1/\sqrt2$. The atom length is at most one. Its inner product with $y$ satisfies

$$
D_j\cdot y \le \|u\|_1+\|z\|\le M_\varepsilon+\sqrt2-\tau<\tau.
$$

Consequently every optimal code has zero coefficient on every such atom. Start with any optimal dictionary (existence follows by compactness as in [the transfer proof](OVERCOMPLETE-TRANSFER.md)) and replace these atoms by zero. For every input an old optimal code still attains its old value; conversely every code after removal can be used in the old dictionary with the removed coordinates zeroed at no greater cost. The resulting dictionary is optimal and contains no qualifying signed-axis atom. Meanwhile a dictionary containing $(1,1)/\sqrt2$ has positive improvement on a neighborhood of the corner $(1,1)$ since $\tau<\sqrt2$. That neighborhood has positive probability when the two positive features fire near one and both negative features are silent.

The high-penalty negative region thus starts strictly before the universal zero-code threshold for each displayed tolerance. At $\alpha\ge2\sqrt2$ the zero dictionary also minimizes, including equality. The [high-sparsity positive region](PROOF.md) uses a one-feature-event argument. A previous [O46 submission, issue 20](https://github.com/Math-for-AI-Safety/MAIS/issues/20) already proves signed-axis recovery for one explicit tuple by the same single-cap gap mechanism. Its comparison concerns prescribed dictionaries. The positive region in this repository generalizes that mechanism over the parameters; the exact full O45(1) phase boundary remains undetermined. The strict cap bound above gives no claim at its lower equality endpoint.
