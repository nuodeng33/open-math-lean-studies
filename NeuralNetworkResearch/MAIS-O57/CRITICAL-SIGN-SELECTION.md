# The sign class at and above critical decay

Suppose $G$ has a unique subgroup of index two, and let $\chi$ be its sign character. This includes $S_3$ and $S_5$, whose abelianizations have order two. At every width $m\ge1$, every $\tau>0$, and every $\lambda\ge\Lambda(G)$, each sufficiently small threshold $\varepsilon>0$ has a positive-Gaussian-mass open set on which **all** complete Clarke trajectories have $K_\varepsilon=\{[\chi]\}$ at **all** finite times. A disjoint all-inactive open set has $K_\varepsilon=\varnothing$ throughout. In particular this extends the literal O57 conclusion to the previously missing value $\lambda=1/(480\sqrt2)$ at $S_5$, width 128. On both basins the original predictors converge to uniform probabilities.

## A monotone quotient

Write $\theta=r x$, $s=r^2$, $V(x)=F^\circ(x)$, and

$$
J(x,s)=\frac{\mathrm{CE}(sV(x))-\log g}{s},\qquad J(x,0)=-C(x).
$$

This extension is continuous, uniformly in $x$ on the unit sphere, by Taylor expansion of the finite-dimensional smooth loss. For fixed $x$, convexity gives $\partial_sJ\ge0$, and $J(x,s)\ge-C(x)$. Let $E=\mathrm{CE}+\lambda r^2$. Along a nonzero trajectory $E=\log g+s(\lambda+J)$. At every differentiability point of $E$, its radial derivative is $2r(\lambda+J+s\partial_sJ)$; it is continuous and therefore is also the pairing of every Clarke subgradient with $x$. The norm cannot hit zero at finite time because each chamber derivative of $E$ is $O(r)$ on bounded balls. At and above the critical value the radial identity gives $r'\le0$. The stratifiable chain rule yields $E'=-\|\dot\theta\|^2=-r'^2-s\|\dot x\|^2$ almost everywhere. Differentiating the scalar quotient, using $r'=-2r(\lambda+J+s\partial_sJ)$, now gives

$$
\frac{d}{dt}J(x(t),s(t))=-\|\dot x(t)\|^2+\partial_sJ(x(t),s(t))\,s'(t)\le0 .
$$

This proof uses no differentiability of the activation along a kink face.

## The threshold pattern on a neighborhood

On the compact set $M$ of unit maximizers of $C$, all nonzero output vectors $w_i$ are multiples of $\chi$ by [the equality classification](../MAIS-O52/EXTREMIZERS.md). Thus all centered logits are of the form $H(a,b)\chi(c)$, so all correlations outside $[\chi]$ vanish by matrix-coefficient orthogonality in $c$. The character expansion of the group delta now gives $\langle V,\psi_\chi\rangle=C(x)=\Lambda>0$ in probability-normalized inner products. Since $\|V\|\le1/\sqrt2$ on the unit parameter sphere, $b_{[\chi]}\ge\sqrt2\Lambda$ there. In particular the denominator stays away from zero on $M$.

Fix $0<\varepsilon<\sqrt2\Lambda$. Continuity and compactness give an open neighborhood $U$ of $M$ on which the same strict threshold pattern holds. Its complement has $C\le\Lambda-\delta$ for some $\delta>0$ (or the whole sphere already lies in $U$). Take $x$ sufficiently near a maximizer and $r>0$ sufficiently small that $J(x,r^2)<-\Lambda+\delta$. These choices contain a nonempty open set in parameter space. Along every trajectory from it,

$$
-C(x(t))\le J(x(t),s(t))\le J(x(0),s(0))<-\Lambda+\delta .
$$

Hence $x(t)\in U$ and the key set is the fixed singleton at all times. No limit-direction theorem at critical decay or exclusion of exceptional thresholds is needed. The positive probabilities here may depend on $\varepsilon$.

The [subcritical energy argument](../MAIS-O52/EXACT-DECAY-THRESHOLD.md) gives the earlier empty/nonempty result for $0<\lambda<\Lambda$. It need not identify the nonempty set as this singleton. Together the results cover all positive decay values for the literal S5 question. They leave open selection among different successful multiplication circuits.
