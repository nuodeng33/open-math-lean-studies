# Finite uniform endpoints for softplus

Consider the O92 single-neuron, zero-decay problem on $C_p$, with $\sigma_\beta(t)=\log(1+e^{\beta t})/\beta$ and $\beta>0$. The argument works on any finite group of order $g>1$. Every finite uniform stationary point with a nonconstant input vector is a **strict saddle**. For every $\tau>0$ the probability of converging to any such point from independent $N(0,\tau^2)$ coordinates is zero. The stationary points with both inputs constant also fail to be local minima. Thus the positive-probability finite uniform mixed-endpoint basin constructed for [ReLU](PROOF.md) has no counterpart of that kind for softplus. These statements leave open the almost-sure single-frequency question in O92(4).

## Hessian at uniform prediction

Every gate $h_{ab}=\sigma_\beta(u_a+v_b)$ is strictly positive. The output is uniform at each input pair if and only if $w$ is constant. Use $z=w-\bar w{\bf1}$ as output variable; the suppressed mean is an exact symmetry. At $z=0$ the loss is $\log g$ for all $u,v$. Its output gradient is the negative of the centered label signal

$$
A_c=\frac1{g^2}\sum_{ab=c} h_{ab}
       -\frac1{g^3}\sum_{a,b}h_{ab}.
$$

A uniform parameter is stationary precisely when $A=0$. The input-input block of its Hessian is zero. Its input-output block is the derivative of $-A$. For a perturbation of the single input coordinate $u_a$, the uncentered derivative vector across $c$ is

$$
g^{-2}\big(\sigma_\beta'(u_a+v_{a^{-1}c})\big)_{c\in G}.
$$

The logistic function $\sigma_\beta'$ is strictly increasing. If $v$ is nonconstant, this derivative has nonzero centered part. Likewise a perturbation in $v_b$ detects any nonconstant $u$. A nonzero mixed Hessian block and zero input-input block imply a negative Hessian direction: choose input direction $d$ with $D A[d]\ne0$, output direction $z'=D A[d]$, and the combined direction $(t d,z')$. Its Hessian quadratic form is $-2t\|z'\|^2$ plus the fixed output-output term. Large positive $t$ suffices. This proves the strict-saddle assertion.

## Gaussian basins

The smooth gradient flow exists for all positive times. Cauchy–Schwarz and energy dissipation bound displacement on $[0,T]$ by $\sqrt{T E(0)}$. Its time-one map is a local diffeomorphism by smooth ODE dependence and uniqueness. At a stationary point its derivative is $\exp(-\nabla^2 E)$, with an eigenvalue greater than one in each negative Hessian direction. The local center-stable manifold theorem supplies a neighborhood of the point such that every forward orbit remaining in it belongs to a lower-dimensional manifold. This statement allows a continuum of saddles. Cover those saddles by countably many smaller neighborhoods whose closures lie in their respective theorem neighborhoods. Any trajectory converging to a covered point eventually stays in one such theorem neighborhood. Countably many integer-time inverse images of countably many null manifolds form a null set, since the time maps are local diffeomorphisms. Absolute continuity of the Gaussian law proves the probability assertion. This is the usual strict-saddle avoidance argument for a nonisolated set; see [Panageas and Piliouras](https://arxiv.org/abs/1605.00405) for the countable-cover argument.

## The fully constant inputs

Suppose $u\equiv U$, $v\equiv V$ and $z=0$. Increase just $u_e,v_e$ by $t>0$. With $s=U+V$, the new gate table has two additive terms and a mixed term $\Delta_t{\bf1}_{a=e,b=e}$, where $\Delta_t=\sigma_\beta(s+2t)-2\sigma_\beta(s+t)+\sigma_\beta(s)>0$. The centered signal is $\Delta_t({\bf1}_{c=e}-1/g)/g^2$, so moving $z$ a sufficiently small positive distance along that vector strictly decreases the loss below $\log g$. Both perturbations can be made arbitrarily small. This excludes fully constant uniform local minima. It does not by itself bound their attraction probability or characterize other finite stationary points or diverging trajectories.
