# O51 — local classification on the critical penalty surface

This extends the [quadratic calculation](PROOF.md) for the original tied, freely biased [MAIS-O51 model](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O51.md). Let $0<S<1$, $q=1-S$, $\mu=q/2$, $v=q(1+3S)/12$, and $J=Iv$. Consider the point storing feature 1, $(w_1,w_2,b_1,b_2)=(1,0,0,\mu)$; a simultaneous sign flip of the weights gives the same result. The local classification for the pure feature-2 point follows by exchanging feature labels and dividing the loss and penalty by $I$.

Let $z_*$ be the positive root of
\[
f_S(z)=Sq z^2+(q/2+2S^2)z-q^2/4=0.
\]
It lies in $(0,\mu)$. Write $h=\mu-z_*$, $M=q(1-z_*)^4/4$, and $J_*=2qM/(9h)$. The exact local threshold is $\lambda_{\rm loc}=(J-H_-(S))/2$, with $H_-$ as in [the quadratic calculation](PROOF.md#2-optimize-both-signs-of-the-cross-weight). The pure point is a strict local minimum above $\lambda_{\rm loc}$ and fails to be a local minimum below it. At equality $\lambda=\lambda_{\rm loc}>0$ the classification is:

| Condition | Local behavior |
| --- | --- |
| $J>J_*$ | Strict local minimum |
| $J<J_*$ | Not a local minimum |
| $J=J_*$ and $S>S_*$ | Strict local minimum |
| $J=J_*$ and $S\le S_*$ | Not a local minimum |

Here $S_*$ is the unique root in $(0,1)$ of the degree-13 polynomial printed by [the exact checker](verify_local_boundary.py), and lies in $(0.0815684,0.0815685)$. At $J=J_*$, $S=S_*$ the first nonzero profiled increment is of order five and negative. This is a local result; the global phase boundary requires a separate mixed-state comparison.

## 1. The sign of the only critical direction

Write $H_+(S)$ for the best positive-cross quadratic coefficient. For $S\le 1/2$, put $z_0=1/2-S$ in the negative-cross coefficient. Direct subtraction gives
\[
 H_+(S)-H_-(z_0)=S^3(3-2S-4S^2)/12>0.
\]
Here $H_-(z)$ denotes the *unminimized* quadratic coefficient. For $S\ge 1/2$, the trial $z_0=0$ gives $H_+(S)-H_-(0)=q(8S-3)/48>0$. Thus $H_-(S)=H_-(z_*)<H_+(S)$ throughout the domain. The directional quadratic form at equality vanishes on exactly one ray (negative cross weights, with the slope and the two biases optimized). In particular the positive-cross direction never requires higher-order analysis.

## 2. Exact expression in a neighborhood of the null ray

Put $t=-w_1w_2>0$, $w_1^2=1+tA=:a$ and $b_1=tz$. Near the null ray $z$ is near $z_*$ and belongs to $(0,1)$. The second neuron is strictly active on the entire input square near the pure point. Profiling its bias gives its unique optimal value $b_2=\mu(1-t^2/a+t)$ and contributes $J[(1-t^2/a)^2+t^2]$ to the risk. Any other nearby $b_2$ adds exactly $I(b_2-\mu(1-t^2/a+t))^2$.

For the first row, put $d=z-Y$ and $M(z)=\mathbb E[(Y-z)_+^3]=q(1-z)^4/4$. The preactivation is $aX+td$. On $X=0$ the loss is $t^2(d_+)^2$. When $X$ is uniform, start with the squared affine residual $(tAX+td)^2$. If $d<0$, the clipping replaces that square by $X^2$ on $0\le X\le t(-d)/a$. Integrating the difference gives $-t^3(a+1)(-d)^3/(3a^2)$. For small $t$ this endpoint is always below $1$. Hence after profiling $b_2$ the excess above the pure objective is exactly $t^2 F(t,A,z)$, with
\[
\begin{aligned}
F(t,A,z)={}&q\big[A^2/3+A(z-\mu)+\mathbb E(z-Y)^2\big]
        +S\mathbb E[(z-Y)_+^2]+2\lambda\\
 &+J\big[1-2/a+t^2/a^2\big]-\frac{q t(a+1)}{3a^2}M(z).
\end{aligned}
\]
For $0<z<1$, $S\mathbb E[(z-Y)_+^2]=S^2z^2+Sqz^3/3$. The expression extends analytically around $(t,A,z)=(0,A_*,z_*)$, where $A_*=3h/2$. At $t=0$ its Hessian in $(A,z)$ equals
\[
 H=\begin{pmatrix}2q/3&q\\q&2q+2S^2+2Sqz_*\end{pmatrix}.
\]
Its Schur complement $D=q/2+2S^2+2Sqz_*$ is positive. The implicit function theorem produces a unique analytic optimizer $(A(t),z(t))$ near $(A_*,z_*)$. The angular quadratic expansion justifies using this neighborhood: any hypothetical sequence of nearby nonpure points with energy at most the pure value must have normalized increments approaching the sole null ray. Its $t$ is therefore positive, comparable to the norm of the increment, and $(A,z)$ approaches $(A_*,z_*)$. The strict convexity in a fixed small neighborhood then bounds its energy below by the profiled energy. If the profiled energy is negative, the optimizer along this curve gives explicit arbitrarily close competitors. Along $w_2=0$ equality of the losses with the pure objective requires exact reconstruction of the first feature and the mean bias for the second, hence the pure point itself locally.

## 3. Profile coefficients through order five

Expand $F=F_0+tF_1+t^2F_2+t^3F_3+O(t^4)$. The rational expression above yields
\[
\begin{aligned}
F_1&=2JA-2qM(z)/3,\\
F_2&=J(1-2A^2)+qAM(z),\\
F_3&=J(2A^3-2A)-4qA^2M(z)/3.
\end{aligned}
\]
At equality $F_0(A_*,z_*)=0$. The coefficient of $t^3$ in the energy is $F_1(A_*,z_*)=3h(J-J_*)$. When it vanishes, let $u=(u_A,u_z)=-H^{-1}\nabla F_1(A_*,z_*)$ and use $M'= -q(1-z_*)^3$. Then
\[
 u_z=-\frac{-2qM'/3-3J}{D},\qquad
 u_A=-3J/q-3u_z/2.
\]
The coefficients of $t^4$ and $t^5$ in the energy are respectively
\[
\begin{aligned}
 C_4 &=F_2(A_*,z_*)-3J^2/q-Du_z^2/2,\\
 C_5 &=F_3(A_*,z_*)+(-4JA_*+qM)u_A+qA_*M'u_z
 -q^2(1-z_*)^2u_z^2+Sq u_z^3/3.
\end{aligned}
\]
For the fifth-order coefficient, the terms involving the second derivative of $(A(t),z(t))$ cancel by $Hu+\nabla F_1=0$. The terms left over are $F_3+\nabla F_2\cdot u+u^\top\nabla^2F_1 u/2+\nabla^3F_0[u,u,u]/6$.

On the locus $J=J_*$, all denominators in these expressions are nonzero for $0<S<1$, $z=z_*$. Eliminating $z$ between $f_S(z)$ and the numerator of $C_4$ gives, up to a nonzero constant, $S^7(S-1)^7(S+1)^6(3S+1)^5$ times a degree-13 polynomial. The [checker](verify_local_boundary.py) counts exactly one root of this last polynomial in $(0,1)$ using exact polynomial arithmetic. It certifies $C_4<0$ at $S=2/25$ and $C_4>0$ at $S=9/100$ using rational enclosures of $z_*$. Continuity and the root count then give the signs on both sides and identify the unique zero. On the isolated root interval, rational interval substitution certifies $-0.09<C_5<-0.08$.

## 4. Consequence for the global transition

Suppose this axis stores a feature of greatest importance ($I\le 1$ after exchanging and rescaling the labels if needed), $\lambda_{\rm loc}>0$, and the equality classification gives failure of local minimality. Then the global pure threshold satisfies $\lambda_{\rm pure}>\lambda_{\rm loc}$. Indeed, the local curve provides a strict mixed improvement at $\lambda_{\rm loc}$ that persists at a slightly larger penalty $\lambda_0$. Every best pure point has positive definite directional quadratic growth at this $\lambda_0$. When $I=1$, the calculation at the other best pure axis is identical by symmetry. The pure-point neighborhoods therefore exclude competitors uniformly for $\lambda\ge\lambda_0$, by monotonicity of the penalty. The compactness and value-function argument in [the first-order global result](GLOBAL-STRUCTURE.md#a-first-order-transition-at-finite-sparsity) now applies with this choice of $\lambda_0$: pure and mixed optima coexist at $\lambda_{\rm pure}$, and the interference penalty of global optimizers below the transition is bounded away from zero near it.

For example, at $I=1,S=1/10$ the checker certifies $\lambda_{\rm loc}>0$ and a strictly negative cubic coefficient. Both strict inequalities persist for a neighborhood of $(I,S)=(1,1/10)$, using label exchange for $I>1$. This gives a first-order region around that point. The argument does not give the numerical value of the global transition.

The local analysis is a classical proof with the polynomial isolation and sign enclosures reproduced in SymPy. The [Lean module](../Formal/MAISO51LocalBoundary.lean) checks the branch minima, ReLU integrals, cubic jet and unique interior root of the projected polynomial. The elimination and the higher-order sign bounds remain in the Python checker, and the local stability argument is classical. No separate proof review of the full local result is claimed. No claim is made that the local threshold is the global transition.
