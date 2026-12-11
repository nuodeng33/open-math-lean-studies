# Right-hand frontier at the dense four-line cap

Put $r=1/\sqrt2$ and $\varepsilon=\pi/4-\arccos c$. At $S=0$ there is an $\varepsilon_0>0$ for which $P_{4,2,0}(c)=P_{4,2,0}(r)$ throughout $0\le\varepsilon<\varepsilon_0$. For sufficiently small positive $S$, the local frontier has three analytic switches in $\varepsilon$, with leading coefficients
$$
\frac{\varepsilon_1(S)}{S^2}\longrightarrow 0.71321\ldots,\qquad
\frac{\varepsilon_2(S)}{S^2}\longrightarrow 5.82496\ldots,\qquad
\frac{\varepsilon_3(S)}{S^2}\longrightarrow 14.75425\ldots.
$$
In the cyclic numbering below, the active gap bounds are successively $\{1,2,4\}$, $\{1,2\}$, $\{2\}$, and the empty set after the plateau begins. The exact branches are determined by the profiled support objective and the respective equality constraints. For five features the same frontier adds one dropped-coordinate cost $v(S)$. [Exact dense cap value and lengths](DENSE-FOUR-LINE-CAP.md)

## 1. Angular curvatures at the dense optimum

Place the four projective angles at
$$
-\frac{s}{2},\quad \frac{\pi}{4}+w-\frac{t}{2},\quad
\frac{\pi}{2}+\frac{s}{2},\quad \frac{3\pi}{4}+w+\frac{t}{2}.
$$
The opposite strong and weak pairs have squared lengths $a,a$ and $b,b$ at the dense optimum. Write their antisymmetric squared-length and centered-bias displacements as $x,y$ and $\xi,\zeta$, respectively. The gap displacements in cyclic order are
$$
\gamma_1=w+(s-t)/2,\quad \gamma_2=-w+(s+t)/2,\quad
\gamma_3=w+(t-s)/2,\quad \gamma_4=-w-(s+t)/2.
$$
In a neighborhood of the equal gaps, the only coherence inequalities are $\gamma_j\ge-\varepsilon$. The two nonadjacent distances have a strict slack.

The affine loss is $1/6+(\tau-1)^2/6+|Z|^2/24+\sum_i e_i^2$, where $\tau=\sum_i a_i/2$, $Z=\sum_i a_i\exp(2\mathrm i\theta_i)$, and $e_i$ are the centered biases. The first variation of $Z$ is $2(x+bt)+2\mathrm i(y-as)$. The two reflections of the alternating frame split the tangent variables into independent blocks: $w$ alone, $(s,y,\zeta)$, $(t,x,\xi)$, and the common lengths and biases. For instance reflection in a strong axis reverses $s,y,\zeta,w$ and fixes $t,x,\xi$; reflection in a weak axis does the reverse except that it also reverses $w$. Reflections are taken at fixed centered biases, so their sign choices do not affect the dense loss.

Put $g=\sqrt{ab/2}$, $d=(a+2g-1)/2-e$, and
$$
S_0=\frac{a+1}{60a^2g^2}d^5,\qquad T=\frac{5g}{d}-2,
$$
where $e$ is the centered bias of a strong row. A strong row with two adjacent magnitudes $g_1,g_2$ and opposite entry $h$ has local clipping saving
$$
\frac{a+1}{60a^2g_1g_2}\left(d^5+\frac56d^3h^2+\frac1{16}d h^4\right),\qquad
d=(a+g_1+g_2-1)/2-e .
$$
This follows by conditioning on the opposite centered uniform and integrating the fifth power of its displaced threshold. The clipping chamber holds throughout a neighborhood by $0<d<\min(a,g)$ at the dense optimizer. Weak rows remain strictly affine there.

In the $(s,y,\zeta)$ block the two strong rows have the same adjacent pair of displacements. Their adjacent magnitudes divided by $g$ are $1\pm\ell+m$ through order two, where $\ell=(y/b-s)/2$ and $m=-(y/b+s)^2/8$. Their opposite entry has square $a^2s^2$ at order two. The quadratic term of the loss, omitting the separate $2\zeta^2$, is
$$
Q_s(s,y)=\frac{(y-as)^2}{6}
-2S_0\left(Tm+\ell^2+\frac{5a^2s^2}{6d^2}\right).
$$
In the $(t,x,\xi)$ block each strong row has two equal adjacent magnitudes. Their two first variations in $(a,g,e)$ are $\pm\mathbf v$ with $\mathbf v=(x,g(x/a+t)/2,\xi)$. The two second-order terms in the common magnitude are both $gm$ with $m=-(x/a-t)^2/8$. For
$$
S(a,g,e)=\frac{a+1}{60a^2g^2}\left(\frac{a+2g-1}{2}-e\right)^5
$$
the quadratic term of the loss is
$$
Q_t(t,x,\xi)=\frac{(x+bt)^2}{6}+2\xi^2-2S_0Tm-\mathbf v^\top D^2S\,\mathbf v .
$$
Finally the $w$ block keeps both opposite pairs orthogonal, leaving the affine loss fixed. The changes in the two adjacent magnitudes have opposite linear parts $\pm gw$ and common quadratic part $-gw^2/2$. The quadratic loss term is $S_0(T-2)w^2$.

Minimizing the quadratic terms in the length and bias displacements gives the profiled quadratic form $\lambda_s s^2+\lambda_t t^2+\lambda_w w^2$. The interval verifier using the certified $(a,b,e)$ enclosure proves
$$
\lambda_s\in(289,291)\,10^{-6},\quad
\lambda_t\in(238,240)\,10^{-6},\quad
\lambda_w\in(482,484)\,10^{-6}.
$$
These are the half-Hessian coefficients in the three displayed coordinates. The fixed-angle length-and-bias Hessian is positive definite, so the joint Hessian is positive definite as well. The dense alternating tuple is thus a free strict local minimum in all three gap directions.

## 2. Global localization and the signed analytic profile

By the compact search domain, every limit of global minimizers with $(S,c)\to(0,r)$ and $c\ge r$ is a dense cap minimizer. This follows by comparison with a dense cap minimizer kept feasible at the larger caps, and continuity of the loss and the constraint. The strict dense advantage over models with a dropped column keeps four columns stored. In the five-feature problem a cap sufficiently near $r$ precludes five stored columns. Hence all competing geometries localize to the same alternating dense tuple, up to cyclic labeling, signs and orientation. At $S=0$ the free strict local minimum then gives the asserted right-hand plateau. [Compact search domain](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain)

For positive $S$, use the centered nuisance inputs $X_j-\mu$, $\mu=(1-S)/2$, and hold the mean preactivation $1/2+e_i$ fixed in each row when changing signs. Near the dense tuple all support cube vertices remain away from the hinges. The opposite coefficients can pass through zero, but their integrals are analytic there: condition on the opposite input and integrate the stable nonzero coefficients first, using the unchanged signs of their cube vertices. If those coefficients are all absent, the conditional preactivation keeps a fixed sign. In either case the resulting expression is a polynomial in the small opposite contribution on the local chamber.

The adjacent sign product remains negative. To exclude three positive adjacent edges, flip a column incident to two such edges, preserving centered biases. Weak rows remain affine and hence are sign invariant. In a strong row, the conditional sign comparison has a uniform positive order-$S^2$ improvement for a positive adjacent coefficient near the dense tuple. This follows from the squared-tail formula: $D(t)/S^2$ converges uniformly to $(1/4-t^2)_+$, and the translated interval on which this limit is positive intersects the negative-intercept chamber on a set of positive partner measure with a strict margin. Below that chamber, the negative atom at the own cutoff contributes nothing. The opposite edge also changes sign under the column flip, but its cost is at most a constant times $h^2S^2$, where $h$ is its magnitude. Indeed $\sup D_h\le h^2S^2$ and the own-row third derivative has bounded total variation. For a sufficiently small neighborhood the improvement from at least one strong adjacent row dominates. Thus only the one-positive adjacent orbit can minimize. [Centered sign comparison](SIGN-COMPARISON.md)

Choose the positive edge to be between strong column 1 and weak column 2. The symmetries preserving the strong and weak pairs take any one-positive edge to this one. In this sheet the implicit function theorem profiles the eight length and bias variables near their dense values. The resulting analytic loss $\Phi(S,s,t,w)$ has positive definite angular Hessian in a fixed neighborhood and for sufficiently small $S$. The constrained optimizer is uniquely determined by minimizing $\Phi$ subject to the four linear gap bounds. The open-cap localization makes this local program exact for the global frontier.

## 3. Order-$S^2$ linear angular term

The first-order coefficient in $S$ is unaffected by any sign flip at fixed centered biases. In the all-continuous support, reflecting the flipped partner adds a constant $Sg$ to the old preactivation, where $g$ is its magnitude. The resulting first-order contribution is canceled by the one-zero support in which that partner is zero: the difference of its two endpoint row losses is the negative derivative of the dense uniform average times $g$. If a different feature is zero, the target sign can still be reflected at leading order. Supports with two zeros have weight $O(S^2)$. This identity holds for nearby shapes, including zero opposite coefficients by continuity. Consequently the dense loss and the first-order correction have both reflection symmetries from Section 1, so the first-order displacement of the free optimum has only common length and bias components. [Dense sign cancellation](DENSE-FIRST-CAP.md#4-the-finite-sparsity-rectangle)

The second-order sign premium for a strong row with positive adjacent magnitude $g_+$ and other adjacent magnitude $g_-$, at zero opposite entry, is
$$
\Pi(a,g_+,g_-,e)
=\frac{a+1}{12a^2g_-}\,d^3(2g_+-d),\qquad
d=(a+g_++g_--1)/2-e.
$$
For this calculation replace the squared-tail difference by its limit $(g_+^2/4-t^2)_+$ after dividing by $S^2$. At fixed other adjacent input the overlap with negative intercepts has length $(d-g_-v)_+$, where $v$ is uniform on $[0,1]$. Since $d<g_+,g_-$, integration first over that overlap and then over $v$ gives $g_+d^3/(6g_-)-d^4/(12g_-)$. The continuous own-row curvature factor is $(a+1)/a^2$. The term at zero intercept has a factor $S$ and does not contribute to order $S^2$. The dependence of this coefficient on the small signed opposite entry has zero derivative at zero by centered uniform symmetry. Changing the sign of the opposite entry itself costs only $O(h^2S^2)$ as above.

Averaging the objective over all column sign conjugations gives a reflection-invariant reference. The first-order coefficient is common to this reference and the one-positive sheet. In the second-order coefficient the reference contains one half of each adjacent sign premium and their sum is reflection invariant. Opposite sign premiums have zero angular derivative at the dense tuple. Thus the antisymmetric linear term of the one-positive sheet at order $S^2$ comes from the premium $\Pi$ on strong row 1 alone. Profiling the first-order common displacement adds only reflection-invariant terms.

For a perturbation $(s,t,w,x,y,\xi)$, the row-1 changes are
$$
\delta a=x,\quad \delta e=\xi,\quad
\delta g_+=g\left(\frac{x}{2a}+\frac{y}{2b}-w-\frac{s}{2}+\frac{t}{2}\right),\quad
\delta g_-=g\left(\frac{x}{2a}-\frac{y}{2b}+w+\frac{s}{2}+\frac{t}{2}\right).
$$
The unprofiled coefficients $l$ from this differential are
$$
l_w=g(\Pi_{g_-}-\Pi_{g_+}),\quad l_s=l_w/2,\quad
l_t=g(\Pi_{g_-}+\Pi_{g_+})/2,\quad
l_x=\Pi_a+l_t/a,\quad l_y=-l_w/(2b),\quad l_\xi=\Pi_e .
$$
Let $M_s,M_t$ be the symmetric coefficient matrices of $Q_s,Q_t$, and let $J=(x,\xi)$. Eliminating the same length and bias variables gives
$$
\ell_s=l_s-\frac{(M_s)_{sy}}{(M_s)_{yy}}l_y,\qquad
\ell_t=l_t-(M_t)_{tJ}\big((M_t)_{JJ}\big)^{-1}(l_x,l_\xi)^\top,\qquad
\ell_w=l_w .
$$
The verifier encloses these coefficients in
$$
\ell_s\in(0.00899175,0.00899179),\quad
\ell_t\in(0.00156140,0.00156144),\quad
\ell_w\in(-0.00517308,-0.00517306).
$$

## 4. Exact local active sets for small $S$

Set $(s,t,w)=S^2\mathbf h$ and $\varepsilon=S^2\eta$. The function
$$
\frac{\Phi(S,S^2\mathbf h)-\Phi(S,0)}{S^4}
$$
extends analytically to $S=0$, since the angular linear term of $\Phi$ vanishes through order $S$. Its leading objective is $\mathbf h^\top\Lambda\mathbf h+\ell^\top\mathbf h$, where $\Lambda=\operatorname{diag}(\lambda_s,\lambda_t,\lambda_w)$. Write the four gap constraints as $C_j\mathbf h\ge-\eta$ using the rows of the displayed gap equations.

The leading quadratic program has the following solutions. Define
$$
\eta_1=\frac{-2\ell_t-\ell_w}{8\lambda_t+2\lambda_w},\qquad
G_t=2\lambda_t\eta_1+\ell_t/2,\qquad
\eta_2=\frac{\ell_s/2-G_t}{2\lambda_s},\qquad
\eta_3=-C_2\mathbf h_0,\qquad \mathbf h_0=-\tfrac12\Lambda^{-1}\ell .
$$
For $0<\eta<\eta_1$, the active bounds are $1,2,4$ and $\mathbf h=(-2\eta,2\eta,\eta)$. With $G=\Lambda\mathbf h+\ell/2$, the three multipliers in the convention $G=\sum_j\nu_j C_j^\top$ are $G_s-G_t$, $G_s-G_w/2$, and $-G_t-G_w/2$. The last decreases to zero at $\eta_1$. For $\eta_1<\eta<\eta_2$, the active bounds are $1,2$ and $\mathbf h=(-2\eta,2\eta_1,\eta_1)$. The two multipliers are $G_s-G_t,G_s+G_t$, with $G_t>0$ and the first decreasing to zero at $\eta_2$. The fourth gap's slack increases from zero at rate two. For $\eta_2<\eta<\eta_3$, only bound 2 is active and
$$
\mathbf h=\mathbf h_0+
\frac{\eta_3-\eta}{C_2\Lambda^{-1}C_2^\top}\Lambda^{-1}C_2^\top.
$$
Its multiplier decreases to zero at $\eta_3$. Each inactive slack increases strictly, since the gap rows have the same component magnitudes and each differs from $C_2$ by at least one sign. For $\eta>\eta_3$ the free $\mathbf h_0$ is feasible. The verifier proves $G_t>0$, strict ordering, and
$$
\eta_1\in(0.713,0.714),\qquad
\eta_2\in(5.824,5.826),\qquad
\eta_3\in(14.752,14.757).
$$
It also checks that the free optimum has strictly positive slack in rows $1,3,4$ at $\eta_3$.

Every displayed active set consists of independent gap rows. Its equality-constrained stationary equations have an invertible bordered Hessian, because the profiled Hessian is positive definite. Thus each solution continues analytically in $(S,\eta)$. At every switch the departing multiplier has strictly negative derivative and the new slack strictly positive derivative in the adjoining branch. The adjacent stationary systems agree at the zero-multiplier point. The implicit function theorem therefore gives analytic switch functions $\eta_i(S)$ with the limits above and the same active-set sequence. Away from the switches the strict multiplier and slack signs persist by compactness on bounded $\eta$ intervals. At $\eta=0$ the gap simplex is a point, and the first branch is exactly the vertex with slack $4\eta$ in gap 3. After the third switch, the unconstrained local optimum remains feasible for all larger $\varepsilon$ in the localization range. This proves the stated exact branch characterization and $\varepsilon_i(S)=S^2\eta_i(S)$.

## 5. A strict lower bound on the dense five-feature critical cap

Append a fifth column $\sqrt\eta\,u$ to the dense alternating four-line optimizer, with $u$ a unit vector at angle $\pi/8$ and $\eta>0$ small. Its maximum correlation with the existing lines is $\cos(\pi/8)$. Hold the original centered biases fixed and give the new row mean preactivation $1/2$. The weak rows and the new row remain affine for sufficiently small $\eta$.

The planar covariance changes from $(a+b)I$ to $(a+b)I+\eta uu^\top$. The derivative of the affine loss at zero is $(a+b-1)/6$. In either strong row the new centered input displaces its threshold by a mean-zero uniform term of variance $\eta(W_i\cdot u)^2/12$. The clipping chamber persists, so the first derivative of the saving is $S_{ee}(W_i\cdot u)^2/24$, with $S_{ee}=20S_0/d^2$. The strong columns are orthogonal with squared length $a$, so their summed squared projections onto $u$ equal $a$. The verifier bounds the loss derivative by
$$
\frac{a+b-1}{6}-\frac{5aS_0}{6d^2}\in(-0.00070347,-0.00070345).
$$
Any sufficiently small fixed $\eta>0$ gives a strict improvement over the four-line configuration with a dropped fifth feature.

Choose a fixed $c_0>r$ in the dense right-hand plateau with $c_0<\cos(\pi/8)$. At $S=0$ the five-column trial beats $P_{5,2,0}(c_0)$. Continuity of the constrained value in $S$ and of the trial loss preserves the comparison for sufficiently small positive $S$. Right continuity in the cap then gives $c^*(5,2,S)>c_0$ on that interval. [Compactness and continuity](ATTAINMENT-AND-PLANAR-JUMPS.md)

The same $c_0$ and sparsity interval apply to $c^*(m,2,S)$ for every $m\ge5$. At $c_0$ the line-packing bound permits at most four stored columns. At $\cos(\pi/8)$ the five-column trial is feasible and any additional columns can be dropped. The two losses each acquire the same extra $(m-5)v(S)$, preserving the strict comparison.

## 6. Replay

~~~text
node NeuralNetworkResearch/MAIS-O4/verify_dense_four_line_right.cjs
~~~

The verifier uses the length and bias enclosures from the dense four-line cap certificate. It checks the Schur complements, profiled linear coefficients, leading switch intervals, and fifth-column derivative by outward interval arithmetic.
