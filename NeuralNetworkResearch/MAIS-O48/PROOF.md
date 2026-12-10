# O48 — exact zero impurity threshold

**Current verification:** both printed clauses now have end-to-end Lean proofs. See [the finite-product frontier](../Formal/ALIGNMENT-FRONTIER.md), [the local minima](../Formal/ALIGNMENT.md), and the [upstream review thread](https://github.com/Math-for-AI-Safety/MAIS/issues/58#issuecomment-7580996298). The historical verification paragraph below describes the earlier draft.

Source: [MAIS-O48, Problem 5.8](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O48.md) (source blob 3c22df96677cc6c0fd77437bddd1402ed575a396). AI-assisted candidate proof, 2026-12-10. Let q=1-S, mu=q/2, v=q(1+3S)/12. All inputs are independent and distributed as S delta_0 + q Unif[0,1].

## Part 1: full answer

For every integer 1 <= k < m and every 0<S<1, the threshold delta*(m,k,S) is zero. In fact for every 0<e<1, letting delta_e=e^2/(1+e^2), we have

$$P'_{m,k,S}(\delta_e)\le (m-k)v-\frac{S^2\mu^2 e^2(1-e)^2}{(1+e^2)^2}.$$

Proof. Set a=(1,e)^T and use the hidden row a^T on X=x_1,Y=x_2, with zero bias. Its ReLU output h=X+eY is already nonnegative. Let P=aa^T/(a^Ta), and r=(X,Y)^T. Choose the two corresponding output rows and biases so their preactivations are the affine orthogonal projection
$$\widehat r=\mu\mathbf1+P(r-\mu\mathbf1).$$
Specifically the output column is a/(1+e^2) and the bias is mu*1-P(mu*1). Cov(r)=v I_2, so E||r-hat r||^2=v tr(I-P)=v. Applying output ReLU cannot increase squared error coordinatewise because r>=0. On X=Y=0 the first affine output equals -mu e(1-e)/(1+e^2), strictly negative, and clipping saves its square. That event has mass S^2. Thus the displayed upper bound for the pair holds. Store k-1 further independent coordinates exactly with separate pure rows and zero biases; set every remaining output to mu. There are m-k-1 such remaining coordinates. The weakest row alignment is 1/(1+e^2), so the construction is admissible. For any delta>0 choose e with delta_e<=delta. This proves strict improvement over the fully aligned baseline, hence delta*=0.

For completeness the baseline follows because k fully aligned rows can read at most k distinct features. An unobserved independent feature has conditional variance v, so every decoder pays at least (m-k)v; a coordinate projection attains it.

## Part 2: local minima under the literal statement

Take (m,k,S)=(2,1,1/2), W_A=(1,0), W_B=(1,1), hidden bias -3, output matrix zero and output bias (1/4,1/4). In an open neighborhood of each parameter vector the hidden gate is inactive on the whole input cube. The loss is then a sum of squared errors of constant predictions, minimized at the means. Both are non-strict local minima of loss 2v=5/24, with alignment 1 and 1/2 respectively. The loss gap is zero, less than v/10. This answers the literal definition, which takes the minimum over nonzero rows, not over functionally active neurons.

A stronger variant avoids inactive hidden gates. Take m=3,k=2, any S in (0,1). Set hidden bias (1,1). For A use rows (1,0,0),(1,0,0); for B use rows (1,1,0),(0,1,0). Set first output row (1/2,1/2) for A and (1,-1) for B, with first output bias -1 for A and 0 for B. Set the last two output rows zero and their biases -1. Then both reconstruct x_1 exactly; all hidden units are strictly active and both have nonzero outgoing weights. The last two output gates remain shut on the compact input cube throughout a neighborhood of each network. Hence the loss throughout that neighborhood is at least E[x_2^2+x_3^2]=2q/3, attained at these points. M_A=1, M_B=1/2, and losses agree. This is still a flat local-minimum construction with inactive output channels, not a proof of near-degenerate nontrivial fully active output minima.

## Audit scope

The rank-one projector identity and gain were checked by exact symbolic arithmetic in verify_static.py. The general proof is classical; no Lean or external acceptance claimed.

See [the discontinuity theorem and full-rank local-minimum witnesses](FRONTIER-JUMP.md) for the stronger right-limit estimates, second derivation, literature scope and remaining questions.
