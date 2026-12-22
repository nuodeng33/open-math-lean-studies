# Selecting nonhorizontal and nondegenerate nearest outputs if the full eight-product game has a gap

Use ordinary Euclidean coefficient norm. Let $K$ be the closed union of the **32 dominant histories** from [EIGHT-FLAGS](EIGHT-FLAGS.md) at degree 56 and $K_{\rm all}$ the full same-degree closure. Write $E$ for the unit-sphere worst error of $K_{\rm all}$. In particular $K\subset K_{\rm all}$. Write $d(z)=\operatorname{dist}(z,K)$.

Here is a necessary global configuration for a positive full error. There is no assumption about bounded inverse coordinates, finite contacts or the differentiability of the image walls.

**Theorem.** If $E>0$, one can choose a bounded monic centered polynomial $p$ with
$$
             1/4\ge d_0=d(p)\ge c E^{53/2}>0 .
$$
For **every** unit direction $b\in\langle X^3,X^4,X^5\rangle$ there is a point $p_b=p+tb$ on that ray, with $0<t\le R$ for a fixed constant $R$, such that the segment up to it misses $K$. At this point
$$
             c d_0^2\le d(p_b)\le d_0/\sqrt2 .
$$
Every near-best actual program in the 32 histories, with output $z$ satisfying
$$
              \|p_b-z\|^2\le d(p_b)^2+c d_0^{10},                 \tag{1}
$$
has the following property. Write its last product, with the coefficient in the final readout absorbed, as
$$
             z=M f g+w,\qquad \|f\|=\|g\|=1,\quad f(0)=g(0)=0,    \tag{2}
$$
where $w$ belongs to the space before the last product. Then
$$
      \mathcal D(M,f,g)=|M|(1-|\langle f,g\rangle|)
                    \ge c\,d_0^5 .                                \tag{3}
$$
This is a lower bound on the smaller of the two spectral magnitudes (allowing zero) of the symmetric product of the two operand vectors, up to a factor of two. It applies to **every** representation, with no upper bound on $|M|$.

On either of the two opposite quartic rays $b=\pm X^4$ the result is stronger. Replace $d_0^{10},d_0^5$ in (1),(3) by $d_0^6,d_0^3$ respectively. Every program meeting this tolerance belongs to one of just **eleven** histories
$$
             32,\ 45,\ 47,\ 48,\ 49,\ 52,\ 53,\ 54,\ 55,\ 56,\ 57.    \tag{4}
$$
None has a pivot at 44. In fact its quartic slope $\tau$ satisfies
$$
                  \left|\tau-\frac{z_{55}}{14z_{56}}\right|
                       \ge c\,d_0 .                                \tag{5}
$$
The other 21 histories, in particular every standard lift using a seven-product degree-44 readout, have squared distance at least $d(p_b)^2+c d_0^4$ at both points.

All constants are absolute for the indicated model and may be decreased in successive bounds. The strict comparisons persist on open balls nearby, which can be chosen to miss even $K_{\rm all}$. The restricting language about the 32 histories is essential. The theorem does not assert that each supplementary thin history has large error at these points. The selected points need not themselves maximize the spherical error.

## 1. A uniform interval with two one-sided tests

Take a unit worst target at positive full error. The normalization in [SEVEN-COMPETITION §4](SEVEN-COMPETITION.md) gives a bounded monic centered $p$ with $\operatorname{dist}(p,K_{\rm all})\ge c E^{53/2}$. Explicitly the leading coefficient, made positive, is $a>E$, and the next coefficient is $O(\sqrt a)$ by [BOUNDARY-AXES](BOUNDARY-AXES.md). Substitute $X\mapsto A X/\sqrt a$ and normalize to be monic and centered. The constant $A$ can be fixed large enough that the resulting polynomial is within $1/4$ of $X^{56}$, itself in $K$. Undoing the transformation on an approximant costs at most $C a(A/\sqrt a)^{53}$ since degrees zero through two are free. This gives the required lower bound. By [LOW-PLANE-56](LOW-PLANE-56.md) there exists a single $R\ge1$ with $d(p+Rb)=0$ for every such $p,b$. Indeed the entries at degrees at least six are bounded, whereas along each ray the norm of the last three active coefficients grows uniformly.

Put $h(s)=d(p+s b)^2$ and $\sigma=d_0^2/(2R)$. Take a global minimum on $[0,2R]$ of
$$
                       e^{2s}h(s)+\sigma s .                       \tag{6}
$$
At $0$ the value is $d_0^2$, and at $R$ it is $d_0^2/2$. Hence every minimizer $t$ is strictly positive and at most $R$. It has $h(t)>0$. Indeed if $h(t)=0$ then $h(t-v)\le v^2$, which decreases (6) for all small $v>0$. Since (6) would have been smaller at any earlier zero of $h$, the asserted segment avoids $K$. Also $h(t)\le d_0^2/2$, so the Lipschitz property of distance gives $t\ge (1-1/\sqrt2)d_0$.

For every actual or limiting competitor $z\in K$ at $p_b=p+tb$, set
$$
           n=p_b-z,\quad \epsilon^2=\|n\|^2-h(t)\ge0 .
$$
A key consequence of the minimum is the common estimate
$$
              \left|\langle n,b\rangle+h(t)
                         +\tfrac12\sigma e^{-2t}\right|
                    \le C_R\epsilon                                      \tag{7}
$$
when $\epsilon\le c d_0$. Indeed for both signs of small $v$, compare the minimum with the value at $t+v$ using $h(t+v)\le\|n+vb\|^2$. Equivalently
$$
      h(t)+\epsilon^2+2v\langle n,b\rangle+v^2
               \ge e^{-2v}\big(h(t)-\sigma e^{-2t}v\big).
$$
Use $v=\pm\epsilon$ and a bounded second-order remainder, or take the two one-sided derivatives for $\epsilon=0$. In particular the exact normal component is the same at **all** nearest outputs. We get $d(p_b)\ge c_R d_0^2$. Every competitor with $\epsilon\le c_R d_0^2$ obeys
$$
               -\langle n,b\rangle\ge h(t)+c_R d_0^2,\qquad
                              \|n\|\le d_0 .                       \tag{8}
$$
The exponential factor in (6) allows exclusion of the horizontal histories directly in the original metric.

## 2. Why the quartic test selects eleven histories

In all 32 words the quartic readout is available in reduced form $X^4+\tau X^3$, and every last product has two input degrees summing to 56, with the smaller at least eight and the larger at most 48. These statements follow from the list in [EIGHT-FLAGS](EIGHT-FLAGS.md). Before testing a particular approximation minimize the error by adding old linear readouts, retaining $M,f,g$ in (2). The new squared excess cannot increase. The old space has cap 48, so the leading and next coefficients are unchanged. Write $n$ for the new residual. It satisfies
$$
                 n_0=n_1=n_2=0,\qquad n_4=-\tau n_3.              \tag{9}
$$
In fact just projection on the first two gates and free initial entries suffices.

For either quartic ray, (8) gives $|n_4|\ge h(t)+c_R d_0^2$ for sufficiently small $\epsilon\le c_R d_0^2$. In particular $|n_3|\ne0$ at every such finite program. Since $(p_b)_{55}=0,(p_b)_{56}=1$ and $\|n\|\le d_0\le1/4$,
$$
       \left|\frac{z_{55}}{14z_{56}}n_3\right|
                     \le \frac{1}{21}\|n\|^2 .
$$
Thus (5) follows by subtracting, since $\|n\|^2=h(t)+\epsilon^2$. The prefix table of [PREFIX-56 §1](PREFIX-56.md) gives $z_{55}=14\tau z_{56}$ for every word outside (4). History 35 has the same relation by the direct successive ratios $2,3,6,12,14$ on its 8,12,24,48,56 registers. These identities are polynomial leading-coefficient rules and do not depend on a regular inverse. Even if a limiting space has a vertical quartic direction, the exclusion follows on the original approximating sequence. This proves the stated $c d_0^4$ squared gap for the 21 histories, by taking limits. The list (4) has no 44 pivot by direct inspection of [EIGHT-FLAGS](EIGHT-FLAGS.md).

## 3. A uniform two-factor test

We give a general estimate for any actual output (2) at the indicated excess, after making (9) hold. Normalize the operand signs so $\langle f,g\rangle\ge0$, and put $D=\mathcal D(M,f,g)$. Take
$$
                 U=\langle X,X^2,Q\rangle,\qquad
         Q=aX^3+b'X^4,\quad a^2+(b')^2=1,\quad a n_3+b'n_4=0.
$$
Here $Q$ is the normalized quartic line. For every unit $v\in U$ change the factors to
$$
           f\pm s v/\sqrt{|M|},\qquad g\mp s v/\sqrt{|M|}.
$$
The two new polynomials belong to the same history. Each input degree exceeds four, the old readout is unchanged, and there is no change of leading coefficient. Their displacements from the original output are
$$
        \pm\operatorname{sgn}(M)s\sqrt{|M|}(g-f)v
                                 -\operatorname{sgn}(M)s^2v^2 .
$$
The average squared distance is at least $h(t)$, whence
$$
   -2\operatorname{sgn}(M)\langle n,v^2\rangle
       \le \epsilon^2/s^2+|M|\,\|(g-f)v\|^2+s^2\|v^2\|^2 .
$$
Use the coefficient convolution bound $\|v\|_1\le2$ and
$|M|\|g-f\|^2=2D$. Taking $s^2=\epsilon/2$, or a limit at zero excess, gives
$$
            \operatorname{sgn}(M)\langle n,v^2\rangle
                                  \ge-4D-2\epsilon .              \tag{10}
$$
Neither an inverse, a Jacobian, nor an upper bound on $M$ was used. This estimate already applies at an arbitrary nearest-output test whenever these two opposite changes are allowed.

Here is the quantitative low-moment consequence. If $d'=\|n\|>0$ then
$$
 \begin{aligned}
   4D+2\epsilon&\ge c\,|n_3|^{4/3}/(d')^{1/3},\\
   4D+2\epsilon&\ge c\,|n_4|^2/d',\\
   4D+2\epsilon&\ge c\,|n_5|^4/(d')^3.                             \tag{11}
 \end{aligned}
$$
To prove this, put $m=\operatorname{sgn}(M)n/d'$, $x=m_3,y=m_4,z'=m_5$ and $\lambda=(4D+2\epsilon)/d'$. In the specified orthonormal basis the matrix of $v\mapsto\langle m,v^2\rangle$ is
$$
 \begin{pmatrix}
       0 & x & a y+b' z'\\
       x & y & a z'+b' m_6\\
       a y+b'z' & a z'+b'm_6 & \langle m,Q^2\rangle
 \end{pmatrix}.
$$
Adding $\lambda I$ makes it positive semidefinite. We can suppose $0<\lambda<1$, using an arbitrarily small increase at $\lambda=0$. Since the last diagonal entry before addition has magnitude at most two, the three principal minors give
$$
 \begin{aligned}
   |x|&\le\sqrt{\lambda(|y|+\lambda)},\\
   |a y+b' z'|&\le\sqrt{3\lambda},\\
   |a z'+b'm_6|&\le\sqrt{3(|y|+\lambda)} .
 \end{aligned}
$$
When $|y|\ge8\lambda$, use $a x+b' y=0$ to get $|b'|\le\sqrt{2\lambda/|y|}$ and $|a|\ge1/2$. The last bound gives $|z'|\le C(\sqrt{|y|}+\sqrt{\lambda/|y|})$. Substituting in the middle bound yields $|y|\le C(\sqrt\lambda+\lambda/|y|)$, hence $|y|\le C'\sqrt\lambda$. This holds in the other case as well. Consequently $|x|\le C\lambda^{3/4}$. If $|b'|\ge\lambda^{1/4}$ the middle bound gives $|z'|\le C\lambda^{1/4}$. Otherwise use the last bound for small $\lambda$, increasing the constant away from zero. This proves (11), including orientations approaching the vertical line.

In every low direction (8) forces at least one of $|n_3|,|n_4|,|n_5|$ to exceed $c_Rd_0^2$. Combining (11) with $d'\le d_0$ and taking $\epsilon\le c_R d_0^5$ gives (3). On the quartic rays use the second bound, allowing $\epsilon\le c_Rd_0^3$. On the cubic rays the first bound similarly gives $D\ge c_Rd_0^{7/3}$ when $\epsilon\le c_Rd_0^{7/3}$. This proves the theorem for the selected points.

## 4. An interval of the same scale, with one winning history

In fact a single point from the minimization of (6) can be replaced by a whole interval. Along **each** of the low rays there is an open interval $I\subset(0,R)$ of length at least $c d_0$ such that
$$
         c d_0\le d(p+t b)\le d_0\quad(t\in I),
$$
one fixed history among the 32 supplies the distance throughout $I$, and (8) holds with $c_Rd_0^2$ replaced by another fixed positive multiple of $d_0^2$. In (8) use the bound $2d_0$ in place of $d_0$ for an approximate residual. All rank and slope conclusions remain valid, with possibly smaller constants. In particular on the two quartic rays one can select winning histories from (4), not necessarily different on the two intervals.

To see this take $t_1$ the first point with $h(t_1)=e^{-2R}d_0^2/2$ and $t_0$ the last point before $t_1$ with $h(t_0)=d_0^2$. Throughout $[t_0,t_1]$ one has $e^{-2R}d_0^2/2\le h\le d_0^2$, and no zero has yet occurred. The function $e^{2t}h$ decreases by at least $d_0^2/2$ between the endpoints. Its absolute derivative is bounded almost everywhere by $C_R d_0$ by the Lipschitz bound on $d$. Thus the set of differentiability points with
$$
               h'(t)+2h(t)\le-\frac{e^{-2R}}{4R}\, d_0^2           \tag{12}
$$
has length at least $c_R d_0$. Indeed the remaining points can contribute at most $d_0^2/4$ to that decrease by integration.

Condition (12) itself is semialgebraic. All distances to the finitely many individual closures are semialgebraic, so partition the set by the first winning history in a fixed order. Uniform finiteness of components in one-dimensional semialgebraic fibers gives an interval of length at least $c'_R d_0$ with (12) throughout and one fixed winner. This uses only the fixed model and the displayed constants as parameters of the semialgebraic descriptions, allowing the ray and initial point to vary. Keep the middle half of that interval as $I$.

For $t\in I$ and $0<v<c''_R d_0$, integration on the original interval gives
$$
      h(t-v)\ge h(t)+2v h(t)+c_R v d_0^2 ,
$$
since the function $h$ is decreasing there. Compare with the distance squared of the same competitor at $t-v$, namely $h(t)+\epsilon^2-2v\langle n,b\rangle+v^2$. Taking $v=\epsilon$ or a limit for zero excess gives (8) in its indicated strengthened interval form.

## 5. Perturbations and the full closed cone

Take any point of an interval from §4. In a ball around it of radius $c d_0^3$ the lower and upper bounds on distance in §4 remain valid up to constants. Moreover every actual competitor at the new point with $\epsilon\le c d_0^2$ satisfies
$$
                    -\langle n,b\rangle\ge h_{\rm new}+c' d_0^2     \tag{13}
$$
where $n$ and $h_{\rm new}$ use that point. Indeed the original excess squared of that competitor is bounded by its new excess squared plus $C d_0$ times the radius, by the two triangle inequalities and the upper bound on distance. Thus one may apply the interval estimate and then change the residual and squared distance by at most $O(d_0^3)$ and $O(d_0^4)$ respectively, with constants as small as needed. For the quartic rays the leading entries of the perturbed target are $(1,0)+O(d_0^3)$, so the fixed-slope estimate of §2 persists, with the additional error $O(d_0^4)$ absorbed in (13). The proof of §3 is unchanged.

Let $Z$ be a fixed proper algebraic set containing the supplementary same-degree closures from [EIGHT-FLAGS](EIGHT-FLAGS.md). Within every ball just obtained there is a smaller ball of comparable radius at distance at least a fixed multiple of that radius from $Z$. To prove this pull back a defining polynomial to the unit ball, divide by its nonzero supremum and use the uniform first-derivative bound in that finite-dimensional polynomial space. A neighborhood of a point of maximum modulus, moved slightly toward the interior if necessary, contains the desired subball. Thus on a ball of radius at least $c d_0^3$ we have
$$
             \operatorname{dist}(p',K_{\rm all})\ge c d_0^3 .
$$
It retains the stated exclusion and rank bounds for all near-best programs in the dominant family. This step does not infer equality of the full and dominant distances.

## 6. A consequence for arbitrary positive-error worst targets

Even without moving from a Euclidean optimizer, (10)–(11) apply to every nearest direction of the dominant problem and to every sequence in the dominant histories approaching that output. Suppose the dominant worst error is $e>0$ and $y$ is a maximizing unit target. Let $q_i$ be the actual nearest output polynomials in any finite equilibrium with weights $\lambda_i$ as in [WORST-CONTACT](WORST-CONTACT.md). Write $n_i=y-q_i$. Then $\|n_i\|=e$ and $\sum_i\lambda_i n_i=e^2 y$. For each $q_i$ take the infimum $D_i$ of the lower limits of $\mathcal D$ over approximating sequences of those histories. Applying (11) in the limit and Jensen's inequality gives
$$
         \sum_i\lambda_i D_i
           \ \ge\ c\max\big\{
                     e^{7/3}|y_3|^{4/3},\
                     e^3|y_4|^2,\
                     e^5|y_5|^4\big\}.                              \tag{14}
$$
For this passage one can first project onto the free low entries as in §2. The change in the residual tends to zero because the excess squared tends to zero and bounds the squared correction. Thus a balance supported entirely by terminal products degenerating in the sense $D_i=0$ forces $y_3=y_4=y_5=0$. At *any* contact of this kind the residual vanishes at all three entries. This includes finite terminal squares modulo the old readouts.

The result uses the true terminal variations and requires no smooth inverse. In particular a large coefficient in the last multiplication cannot be removed from (3) or (14) without further control. The estimate is on the product scale times the angular loss. It does not establish an implication between the full errors at 44 and 56.

## 7. Smooth walls in the full problem

The same argument has a geometric consequence for the full cone, including the thin part. Use the monic centered slice without deleting the three free low entries. Through any open ball of missing targets one may choose a parallel line in the $X^4$ direction whose component outside $K$ containing the chosen point has two finite endpoints $z_-,z_+$ with the following properties.

* At each endpoint the boundary of $K$ is smooth and transverse to $X^4$. In a neighborhood $K_{\rm all}=K$, and an exterior unit normal $\nu$ can be chosen with $\nu_4>0$ at the left endpoint and $\nu_4<0$ at the right. Each endpoint is the unique nearest output in the **full** cone to $z_\pm+\delta\nu$ for all sufficiently small positive $\delta$.
* Every sequence of dominant programs tending to that endpoint eventually uses only (4). In particular no limit from history 39 can hit either endpoint. If $\nu_3\ne0$, the quartic slopes of all such sequences converge to $-\nu_4/\nu_3\ne0$. If $\nu_3=0$, all their absolute values tend to infinity. The terminal quantities in (2) satisfy
$$
                      \liminf \mathcal D(M_i,f_i,g_i)
                                  \ge c\delta|\nu_4|^2>0 .
$$
* Even allowing **all** supplementary histories, no program sequence converging to such an endpoint can have available quartic lines tending to the horizontal line. This assertion only requires availability of the corresponding readout shifts.

For the proof stratify the boundary and the supplementary closure together on the centered slice. The latter is thin on this slice by translation and leading normalization, which split the exact-degree locus into a product with the two normalization parameters. Each component of the complement of $K$ on an $X^4$ line is bounded by [LOW-PLANE-56](LOW-PLANE-56.md). Avoid the projections along $X^4$ of the lower-dimensional strata and of the critical sets on the boundary hypersurfaces. This is possible by semialgebraic dimension and Sard's theorem. The finite endpoints then lie in the smooth transverse strata. Locally the thin supplementary closure either misses each such point or is already in the boundary. A top-dimensional boundary stratum cannot be incident to another supplementary stratum of the same or lower dimension in a compatible frontier stratification. Thus the full cone agrees with $K$ locally. The same holds in the ambient space by the normalization product. The unit normals on the indicated exterior sides have the asserted signs by transversality. The nearest-point assertion follows from the local tubular neighborhood of the smooth hypersurface, taking $\delta$ smaller if necessary to exclude the complement of that neighborhood.

Any limiting quartic readout line at the endpoint lies entirely in the full closure, by using its normalized shifts on each program. It is orthogonal to $\nu$, so the slope claims follow from $\nu_4\ne0$. Equation (11) at $z_\pm+\delta\nu$ gives the lower bound on terminal separation for dominant approximants. The assertions persist as wall statements on smaller open patches of the transverse strata. The endpoints here belong to a component outside the dominant union. Thin subsets can further partition that component before the endpoints are reached.
