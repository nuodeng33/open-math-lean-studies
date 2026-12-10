# Referee notes on the sparse phase limit and critical group decay

Reviewed 10 December 2026 against research revision `c5affec` and the pinned [O51 question](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O51.md) and [A5 model](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/agendas/A5/MAIS-A5.tex). This was a separate AI re-derivation. The phase limit and the two critical-flow arguments hold. The group-decay manuscript draft supplied for review dropped a factor of the group order when converting a ray amplitude to the full Euclidean norm.

## O51. Variational limit

Here $v=q/3-q^2/4$, $I>0$ is fixed and $\lambda=rq/3$. One can bound the rescaled risk uniformly over all weights and biases. Conditional on the other input, the scalar residual $Y(x)=x-(a x+z)_+$ satisfies $Y(x)-Y(y)\ge(1-a)(x-y)$ for $x\ge y$ when $0\le a\le1$. Taking an independent copy gives $\mathbb E Y^2\ge\operatorname{Var}(Y)\ge v(1-a)^2$. Nonnegative risk suffices for $a>1$. With $A=\min(w_1^2,1)$ and $D=\min(w_2^2,1)$ this gives

$$
\frac{3E}{q}\ge(1-3q/4)\big[(1-A)^2+I(1-D)^2\big]+2rAD.
$$

Opposite signed weights of squared lengths $A,D$ and zero biases realize the diagonal risk on the two singleton events. The two-active event costs $O_I(q^2)$ before rescaling. Hence the rescaled infimum differs from the minimum of $f=(1-A)^2+I(1-D)^2+2rAD$ by $O_I(q)$. The conditional variance estimate is also the input to ChengXinbu's finite-penalty bound. [Phase proof](SPARSE-PHASE-LIMIT.md) · [Prior variance inequality](https://github.com/Math-for-AI-Safety/MAIS/issues/37).

## O51. Geometries and threshold

For $0<r<r_0=\min(1,I)$ the Hessian is positive definite. Write $d=I-r^2$. The stationary equations give $A_*=I(1-r)/d$ and $D_*=(I-r)/d$, both strictly between zero and one. The value in the phase proof follows on substitution. Its strict gains over the two pure values are $1-f_*=I(1-r)^2/d$ and $I-f_*=(I-r)^2/d$. Compactness and uniqueness give convergence for every sequence of global minimizers. Their capped lengths eventually equal their actual lengths.

The origin bounds $(b_i)_+=O_I(\sqrt q)$. Along any subsequence with $b_i\le-\delta<0$, its own singleton error is at least $\int_0^1[x-(a_i x-\delta)_+]^2\,dx$. At an interior limit $0<a_i^*<1$ this integral strictly exceeds $(1-a_i^*)^2/3$, with a strict pointwise increase for every $x>0$. The other singleton own-error lower bound absorbs only $o(1)$ on the conditional scale. This rules out such a subsequence and gives $b_i\to0$. A same-sign subsequence would then contribute another $A_*D_*/3>0$ on a wrong-output singleton, again contradicting value convergence. The difference $A_*-D_*=r(1-I)/d$ proves strict imbalance for unequal importance. For $I=1$ the two limits agree. This alone establishes no exact finite-$q$ equality of magnitudes. The threshold result applies to opposite signs with freely varying magnitudes, whereas the upstream text also uses the narrower literal equation $w_2=-w_1$.

At $\lambda=r_0v$ the variance bound gives $E\ge r_0v$ by $(1-A)^2+(1-D)^2+2AD=1+(1-A-D)^2$ and $w_1^2w_2^2\ge AD$. For a mixed pair any further increase in $\lambda$ makes that bound strict. Since $r_0 q/3>r_0v$ for every $q>0$, the specified boundary scaling already forces pure storage, including $I=r=1$ where the limiting polynomial has a segment of minimizers. The strict subcritical gains and this upper bound squeeze $\lambda_{\rm pure}/q$ to $r_0/3$. Neither a second-order threshold shift nor the full finite-sparsity phase diagram follows.

## A5. Quotient and critical ray

Along any nonzero complete Clarke trajectory put $s=r^2$ and $J=(E-\log g)/s-\lambda$. Write $J_s$ for the partial derivative at fixed direction. The stratifiable energy chain rule and the common radial pairing give

$$
s\dot J=-s\|\dot x\|^2-r'\big[r'+2r(\lambda+J)\big],
\qquad r'+2r(\lambda+J)=-2rsJ_s .
$$

Thus $\dot J=-\|\dot x\|^2+s'J_s\le0$ at and above criticality. Convexity supplies $J_s\ge0$, and bounded chamber gradients of size $O(r)$ prevent finite arrival at zero from a nonzero start. At a maximizer the output character is the unique sign character, so its normalized threshold pattern persists on a neighborhood. A strict sublevel of $J$ traps the direction in this neighborhood. The inactive chamber gives the second, empty key set. These events establish the two positive liminfs asked for in O57 at the stated decays, even though both predictors converge to uniform. [Sign selection](../MAIS-O57/CRITICAL-SIGN-SELECTION.md) · [A5 audit](../A5-AUDIT.md).

For the explicit critical ray with input amplitude $h$, readout amplitude $\sqrt2 h$, and $T=\tanh(2\sqrt2h^2)$, a common tied-gate slope $(1-T)/2$ belongs to the Clarke hull by simultaneous upward and downward input perturbations. The two cosets give $p_u=p_v=-\sqrt2 h(1-T)\chi/(4g)$ and $p_w=-h(1-T)\chi/(2g)$ for the task loss. After adding the decay, $h'=-2\Lambda hT$ and $(h^{-2})'\to2/g$. Thus $h\sim\sqrt{g/(2t)}$ and

$$
\|\theta\|=2\sqrt g\,h\sim g\sqrt{2/t}.
$$

This factor $g$ is required by the agenda's counting Euclidean norm and mean cross-entropy. The proof note gives the correct amplitude and sharp exponent. The originally reviewed manuscript's Theorem 2 and its final conversion both omitted $g$. The example asserts existence of a trajectory. Its Gaussian mass and the normalized frequency counts from O52 remain undetermined. [Extremizers and critical rates](../MAIS-O52/EXTREMIZERS.md) · [Manuscript](../papers/group-decay/group-decay.tex).

The [group-decay verifier](../papers/group-decay/verify.py) and [A5 audit verifier](../MAIS-O5/verify_a5_audit.py) passed during review. An additional exact-rational check reproduced the stationary equations, both pure gaps and the difference of squared lengths for fifteen subcritical parameter pairs, and the conversion $t\|\theta\|^2\to2g^2$ for $g=2,6,120$. The limiting and nonsmooth arguments above use mathematical proofs.
