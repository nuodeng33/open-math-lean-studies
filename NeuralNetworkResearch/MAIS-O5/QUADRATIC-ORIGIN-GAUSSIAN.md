# Quadratic zero endpoints via a nonsingular endpoint map

The following classical argument proves the almost-sure zero-endpoint conclusion needed for O5(a) without analytic continuation in inverse time. It does not replace the analytic gradient inequality used for convergence of the original parameters.

Write the smooth equation as $\dot\theta=-2\lambda\theta-R(\theta)$, where $\|R(\theta)\|\le K\|\theta\|^2$ and $\|DR(\theta)\|\le K\|\theta\|$ near the origin. For $\|a\|<b$ and sufficiently small $b$, the rescaled path $z_a(t)=e^{2\lambda t}\theta_a(t)$ remains in the ball of radius $2b$, since its speed inside is at most $4Kb^2e^{-2\lambda t}$, with integral less than $b$. In particular $z_a$ has an endpoint $Z(a)$. Its vector field on that ball has Lipschitz constant $L(t)=2Kb e^{-2\lambda t}$. The difference estimate from Grönwall and integration of the difference of the velocities imply

\[
 \|Z(a)-Z(a')-(a-a')\|\le (e^{Kb/\lambda}-1)\|a-a'\|.
\]

Choose $b$ so this coefficient is less than $1/2$. Then $Z$ has a Lipschitz inverse on its image, which preserves ambient Lebesgue-null subsets of its domain. The set of parameters with zero centered tensor has measure zero for a nontrivial group and positive width. Indeed fix an input pair $(u,v)$ and distinct answers $c,c'$. Outside the hyperplane $u_1(u)+v_1(v)=0$, equality of the two logits restricts the single coordinate $w_1(c)$ to at most one value when all other coordinates are fixed. Fubini applies. Thus the centered tensor evaluated at $Z(a)$ is nonzero for almost every $a$ in the small ball.

Each zero-limit trajectory enters this ball at an integer time $N$. The finite-time smooth flow has a locally Lipschitz inverse by local reverse-time existence and uniqueness. Pull the exceptional set back by each such map and take the countable union over $N$. The union remains Lebesgue null and therefore Gaussian null. Cubic homogeneity then gives convergence of the normalized logits on every other zero-limit trajectory.

For Lean, this route substitutes the Grönwall difference estimate, finite-time flow and null-set transport for analytic ODE continuation. It is a candidate route for the remaining connection, not an end-to-end kernel certificate.
