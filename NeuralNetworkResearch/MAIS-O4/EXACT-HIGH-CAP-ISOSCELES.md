# Exact high-sparsity optimum above the three-feature transition

Fix a cap $c$ with $c_0<c<1$, where $c_0\simeq0.60997578$ is the transition in the [three-feature high-sparsity envelope](THREE-FEATURE-HIGH-SPARSITY.md). Write $q=1-S$, $t=\sqrt{(1-c)/2}$, and $P_q(c)=P_{3,2,1-q}(c)$. For every sufficiently small positive $q$, all global minimizers, up to relabeling and an orthogonal transformation, have the signed normalized Gram entries

$$
(-c,-t,-t).
$$

The two columns whose correlation is $-c$ have equal squared lengths and biases. The squared lengths and the biases are uniquely specified by an analytic stationary branch described below. In particular, the exact optimizer saturates the cap and has the same normalized directions as the limiting optimizer.

## 1. Localization and cap saturation

The high-sparsity envelope gives a unique limiting normalized Gram matrix up to labels. In this limit all three squared lengths tend to one and all biases tend to zero. The uniform $O(q^2)$ risk bound also gives $(b_i)_+=O(q)$ from the all-zero input event. These conclusions hold for all minimizing sequences. Existence at each cap follows from [compact attainment](ATTAINMENT-AND-PLANAR-JUMPS.md).

Label the pair with largest absolute normalized correlation as $1,2$. Use orthogonal coordinates in which its two unit vectors are $(t_w,k_w)$ and $(t_w,-k_w)$, where $w$ is its negative correlation magnitude, $t_w=\sqrt{(1-w)/2}$, and $k_w=\sqrt{(1+w)/2}$. Write the third unit vector as $(-\cos\psi,\sin\psi)$. Near the limit $(w,\psi)=(c,0)$ the three negative correlation magnitudes are

$$
w,\qquad d_+=t_w\cos\psi+k_w\sin\psi,\qquad
d_-=t_w\cos\psi-k_w\sin\psi.
$$

Since $0<t<c$, in a fixed small neighborhood the only active coherence restriction is $w\le c$. Let $H(w,\psi)=h(w)+h(d_+)+h(d_-)$ with $h(d)=(2d^2-d^3)/3$. By the limiting envelope, $H(w,0)=F(t_w)$, whose derivative in $w$ at $c$ is strictly negative. Indeed $t_c<t_0$ lies on the strictly increasing part of $F$, and $t_w$ is strictly decreasing in $w$.

At any minimizer near this limit, the derivative of the loss in $w$, divided by $q^2$, tends to $H_w(c,0)$. To verify the derivative statement, decompose the loss by input supports.

- The all-zero loss and each own-active singleton risk are independent of $w$.
- For a row with inactive target and one active partner of negative raw correlation $-h$, the conditional loss is $(b_i)_+^3/(3h)$ whenever $(b_i)_+<h$. All off-diagonal magnitudes $h$ in this neighborhood are bounded away from zero. Its $w$-derivative, after multiplication by the singleton probability, is $O(q(b_i)_+^3)=O(q^4)$ at minimizing points.
- The two-active support has probability $q^2(1-q)$. Its conditional gradient is continuous in the neighborhood. For an active row, integrate over its own uniform input first. The remaining intercept stays strictly above minus the own squared length, since each limiting cross magnitude is less than one. The own-input integral has matching second derivatives at zero intercept. For the inactive row, the conditional risk at small bias is $(b_i)_+^4/(12hk)$ when its two cross magnitudes are $h,k$. In particular these terms have continuous second derivatives in the local parameters.
- The triple-active support has probability $q^3$ and a uniformly bounded conditional gradient. Its gradient is also uniformly Lipschitz. The own-input integral has a continuous first derivative and bounded piecewise Hessians in the own slope and intercept, including at the join where the reconstruction first becomes identically zero. On a parameter rectangle with own slope bounded away from zero, the gradient is Lipschitz by splitting line segments at the joins. Composition with the smooth intercepts and averaging over the two partners preserves this bound.

Thus the two-active terms supply the claimed limit of the derivative. If a minimizing sequence had $w<c$, then for small $q$ a feasible positive change in $w$ with the other coordinates fixed would strictly improve it. Consequently every optimizer has $w=c$ once $q$ is sufficiently small.

## 2. Strict convexity and symmetry on the boundary

For fixed $w=c$, the product of the two remaining magnitudes is

$$
d_+d_-=t^2-\sin^2\psi.
$$

The [fixed-$w$ pair calculation](THREE-FEATURE-HIGH-SPARSITY.md#2-exact-optimization-of-the-pair-coefficient) writes $h(d_+)+h(d_-)$ as a smooth function of $d_+d_-$ with strictly negative derivative at $t^2$. Hence $H_{\psi\psi}(c,0)>0$. This is the curvature in the free angle.

Use coordinates consisting of this angle and the six squared lengths and biases. Take a small fixed box about the limiting angle and lengths, and restrict each bias to $[-\varepsilon,Mq]$ with fixed sufficiently large $M$. Every minimizing point in these coordinates lies in such a box for small $q$. The box is convex, invariant under pair exchange, and feasible because its remaining normalized magnitudes are strictly below $c$.

On this box the sum of the own-active singleton Hessians is bounded below by $\gamma q$ on the six length and bias coordinates for some $\gamma>0$. Before the support weight, each is the own-input Hessian near slope one and zero intercept, whose limit is

$$
\begin{pmatrix}2/3&1\\1&2\end{pmatrix}.
$$

The all-zero term is convex. By the preceding two-active support calculation, the pure angular Hessian of those terms is bounded below by $\kappa q^2$ on the small box for some $\kappa>0$. Their remaining second derivatives are $O(q^2)$. The inactive-target singleton terms have pure angle second derivatives $O(q(b_i)_+^3)=O(q^4)$, mixed angle and other second derivatives $O(q(b_i)_+^2)=O(q^3)$, and pure length and bias second derivatives $O(q(b_i)_+)=O(q^2)$. The triple contribution plus a quadratic of curvature $O(q^3)$ is convex by the Lipschitz bound on its gradient.

For a length and bias increment $\xi$ and an angular increment $\zeta$, the potentially negative mixed term is bounded in magnitude by $Cq^2\|\xi\||\zeta|$. Young's inequality absorbs it into $(\gamma/4)q\|\xi\|^2+O(q^3)|\zeta|^2$. The pure error terms are absorbed into the same positive length and angle curvatures for small $q$. This proves strict convexity on the full boundary box.

Exchanging columns $1,2$ sends $\psi$ to $-\psi$, exchanges their lengths and biases, and preserves the loss. The unique minimizer in the box is therefore fixed by this exchange. In particular $\psi=0$ and the paired lengths and biases agree.

## 3. Exact analytic stationary system

Here is a scalar row formula that covers both the paired and singleton outputs. Let the own squared length be $a$, the bias be $b$, and the magnitudes of the two negative off-diagonal entries be $h,k$. Let $X,Y$ be independent sparse-uniform variables with the original law and put $Z=b-hX-kY$. Define the ordinary moments $Z_j=\mathbb E Z^j$ using $m_0=1$ and $m_j=q/(j+1)$ for $j\ge1$. For the positive-bias geometry near the limit, $0<b<\min(h,k)$ and $\max(h,k)<a+b$. Define

$$
\begin{aligned}
U_j&=(1-q)^2 b^j+\frac{q(1-q)b^{j+1}}{j+1}\left(\frac1h+\frac1k\right)
       +\frac{q^2 b^{j+2}}{hk(j+1)(j+2)},\\
T_j&=\frac{q^2(h+k-a-b)_+^{j+2}}{hk(j+1)(j+2)}
\qquad (j=2,3).
\end{aligned}
$$

These are $\mathbb E(Z_+)^j$ and $\mathbb E(-a-Z)_+^j$, respectively. The first formula integrates the zero, one and two active partner cases. For the second, only two active partners can contribute. Reflecting their uniform coordinates gives a triangle cut out by $hX+kY<h+k-a-b$ when this right side is positive. Our bounds ensure it is then smaller than each of $h,k$.

For a uniform own coordinate the scalar risk is

$$
\phi_a(z)=\frac{(a-1)^2}{3}+(a-1)z+z^2+
\frac{a+1}{3a^2}\bigl(z^3-(z_+)^3\bigr)+
\frac{(-a-z)_+^2}{a}+\frac{a+1}{3a^2}(-a-z)_+^3 .
$$

On $-a<z<0$ the first cubic correction accounts for ReLU clipping near zero own input. On $z\le-a$ the last two terms make the risk exactly $1/3$, the loss of zero prediction. Consequently the row formula is

$$
R(q;a,b,h,k)=(1-q)U_2+
q\left[\frac{(a-1)^2}{3}+(a-1)Z_1+Z_2+
\frac{a+1}{3a^2}(Z_3-U_3)+\frac{T_2}{a}+\frac{a+1}{3a^2}T_3\right].
$$

Let the paired squared length and bias be $A,B$, and the third squared length and bias be $D,E$. The exact boundary loss on the positive-bias branch is

$$
J(q,A,D,B,E)=2R(q;A,B,cA,t\sqrt{AD})
                  +R(q;D,E,t\sqrt{AD},t\sqrt{AD}).
$$

At the limiting geometry the argument of the positive part in $T_j$ is positive for paired rows, since $c+t>1$, and is negative for the third row, since $2t<1$. Select those branches in the formula. Together with the displayed polynomial for $U_j$, this defines an analytic extension across $q=0$ and zero biases. The four stationary equations

$$
J_A/q=J_D/q=J_B=J_E=0
$$

have a unique analytic branch through $(q,A,D,B,E)=(0,1,1,0,0)$. Indeed $J$ at $q=0$ is $2B^2+E^2$, so the slope derivatives are divisible by $q$ in the analytic extension. The Jacobian in $(A,D,B,E)$ at this point is

$$
\begin{pmatrix}
4/3&0&2&0\\
0&2/3&0&1\\
0&0&4&0\\
0&0&0&2
\end{pmatrix}.
$$

The diagonal slope and slope–bias entries arise from the own-active singleton integrals. The inactive-target singleton terms are cubic in bias and have no effect on this Jacobian. The invertible matrix gives the branch by the implicit function theorem.

### Bias signs and identification of the branch

For one pair with limiting negative correlation magnitude $d$, the derivatives of the joint-active loss in one squared length and its own bias are

$$
A_1(d)=-\frac d2+\frac{2d^2}{3}-\frac{d^3}{4},
\qquad
B_1(d)=-d+\frac{2d^2}{3}.
$$

For example, in the first row integrate over $x>dy$. The derivatives in its own slope and bias are $-d/2+d^3/4$ and $B_1(d)$, respectively. The derivative in the raw cross entry is $-2d/3+d^2/2$ in each row. Varying one squared length has cross-entry derivative $-d/2$, so adding the two cross contributions to the own slope derivative gives $A_1(d)$.

With $d_{12}=c$ and $d_{13}=d_{23}=t$, stationarity gives the individual expansions

$$
a_i=1+\alpha_i q+O(q^2),\quad
\alpha_i=-\frac32\sum_{j\ne i} A_1(d_{ij}),\qquad
b_i=-\frac{q^2}{2}\sum_{j\ne i}
       \left(B_1(d_{ij})-\frac32 A_1(d_{ij})\right)+O(q^3).
$$

The coefficient of $q$ in every bias is zero. At second order its equation contains the all-zero derivative, the own singleton derivative $q(a_i-1)$ to that order, and the joint-active derivatives $q^2 B_1(d_{ij})$. The omitted support terms either vanish at leading order or have higher event weight.

For $0<d\le1$,

$$
B_1(d)-\frac32A_1(d)=-\frac d4-\frac{d^2}{3}+\frac{3d^3}{8}
\le-\frac d4+\frac{d^2}{24}<0 .
$$

Thus the analytic solution has all biases positive for small positive $q$ and lies in the actual region of the formula $J$. Symmetry makes it stationary in the full boundary box as well, since paired derivatives agree there and the free-angle derivative vanishes. It belongs to the strict convexity box from §2. The localization and strict convexity therefore identify it with the global optimizer, and the exact cap value is $P_q(c)=J(q,A(q),D(q),B(q),E(q))$.

## 4. Uniform high-branch localization near the transition

There is a closed interval $I$ with $c_0$ in its interior on which the high branch above is jointly real-analytic in $(q,c)$ for $q$ near zero. For small positive $q$ its weights are feasible throughout $I$. Every global minimizer at a cap in $I$ whose normalized Gram matrix lies sufficiently close to the high limiting frame at that cap is on this branch, including at caps below $c_0$. The branch need not be globally optimal at those caps.

To see the uniform assertion, the two sign inequalities $H_w(c,0)<0$ and $H_{\psi\psi}(c,0)>0$ are strict at $c=c_0$. Indeed $F$ crosses the simplex value transversely at $t_0$, while the fixed-$w$ pair-product derivative is strictly negative there. The inequalities persist with margins on a sufficiently small closed interval about $c_0$. On this interval, $t_c$ and $c-t_c$ are bounded below by positive constants, and $1-c$ is bounded below as well. Thus the derivative estimates and the boundary convexity box in §§1–2 can be chosen uniformly. For any global minimizer the bounds $a_i\to1$, $b_i\to0$, and $(b_i)_+\le Mq$ are uniform in the cap, by the all-zero and singleton estimates. Consequently, whenever the normalized Gram matrix of such a minimizer is near the high frame, its local coordinates fall in the high box. The strictly negative $w$ derivative first forces $w=c$ there, and the boundary strict convexity then forces the unique box minimizer.

The square root $t_c$ is analytic near $c_0$. The branch choices for the lower tails in §3 are uniform there, since $c+t_c-1>0$ and $1-2t_c>0$ at $c_0$. The analytic Jacobian argument therefore treats both $q$ and $c$ as parameters. Shrink $I$ inside the resulting parameter neighborhood. The positive leading bias coefficients persist uniformly after this shrink, and the branch lies in the boundary convexity box for small positive $q$. This proves the stated identification and gives the analytic high-branch value $J(q,A(q,c),D(q,c),B(q,c),E(q,c))$ on $I$.
