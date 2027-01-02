# Log-rank research in Lean

**The general log-rank conjecture remains open in this project.** This branch contains checked reductions and partial results. It contains no paper and makes no claim to have proved the missing uniform bound.

[Minrui Xu](https://orcid.org/0009-0004-9123-7093). The investigation, code and tests were developed with substantial AI assistance in Codex, including separate AI reviews. Such reviews are not independent human peer review.

## General communication bounds from exact sign differences

Let $D$ be the minimum deterministic communication cost and $r$ the real rank of the 0/1 matrix. Write $L(a)=\lfloor\log_2 a\rfloor$ for positive integers and $L(0)=0$. These statements quantify over all finite input types, with no constraints on the distribution or the number of distinct rows.

| Lean result | Bound |
| --- | --- |
| [Rounds.subpolynomial](Lean/LogRank/AllPowers.lean) | For every real $\epsilon>0$ there exists $C_\epsilon>0$ such that $D\le C_\epsilon(1+r)^\epsilon$ |
| [Rounds.explicit_protocol](Lean/LogRank/ExactThreshold.lean) | If $r\le b^m$ and $b\ge 2^{1024(4^{m+1}+1)^3}$ for natural $m,b$, a protocol of cost at most $b^{8500}$ exists |
| [Rounds.power_inequality](Lean/LogRank/LogLogRate.lean) | If $m\ge1$ and $r\ge 2^{2^{26m}}$, then $D^m\le r^{17000}$ |
| [Rounds.rate](Lean/LogRank/LogLogRate.lean) | For all $r$, $D^{\lfloor L(L(r))/26\rfloor}\le(1+r)^{17000}$ |
| [Rounds.deep_protocol](Lean/LogRank/DeepProtocol.lean) | Let $k=m+1$ and $b=v^k$ for natural $m,v$. If $v\ge 2^{32768k^2}$ and $r\le b^m$, there is a protocol of cost at most $b^{8500}$ |
| [Rounds.deep_power](Lean/LogRank/DeepResult.lean) | If $m\ge 1$ and $r\ge 2^{262144m^4}$, then $D^m\le r^{17000}$ |
| [Rounds.deep_uniform](Lean/LogRank/DeepResult.lean) | For every $r$, $D\le\exp(782000(1+\ln(1+r))^{3/4})$ |
| [Grade.protocol](Lean/LogRank/GradeResult.lean) | For $k=m+1$ and $b=v^k$, it suffices to take $v\ge(2k+2)^{64}$ and $r\le b^m$ for the same $b^{8500}$ cost |
| [Grade.power_bound](Lean/LogRank/GradeResult.lean) | If $m\ge1$ and $r\ge(m+1)^{393216m^2}$, then $D^m\le r^{17000}$ |
| [Grade.uniform](Lean/LogRank/GradeResult.lean) | With $J=1+\ln(1+r)$, one has $D\le\exp(21335000\sqrt{J(1+\ln J)})$ |
| [Tuned.uniform](Lean/LogRank/TunedResult.lean) | With $J=2+\ln(1+r)$, one has $D\le\exp(13100\sqrt{J(1+\ln(J/(1+\ln J)))})$ |
| [StatePick.uniform](Lean/LogRank/StatePickResult.lean) | With $J=2+\ln(1+r)$, one has $D\le\exp(8922\sqrt{J(1+\ln(J/(1+\ln J)))})$ |

The earlier integer bound in `Rounds.rate` is vacuous at small ranks where the exponent is zero. Its asymptotic order is $\exp(O(\log r/\log\log r))$. The last row improves that order for large ranks. A proof of the conjecture would have to give $(1+\log r)^{O(1)}$ with a fixed exponent. The constants in the table are chosen for verification.

The proof builds on the interpolation and independent-pair ideas of [Song and Zhang](https://www.microsoft.com/en-us/research/wp-content/uploads/2026/12/log_rank_o_1_bound_2026.pdf) and [Luo](https://hexagonmath.org/pdf/2612.02635v1). Subpolynomial communication was previously established in those works. The last row attains the same asymptotic order as [Luo, Theorem 1.1](https://hexagonmath.org/pdf/2612.02635v1#page=1), namely $\exp(O(\sqrt{\log r\log\log r}))$. The present verification derives its own bounds from the protocol definitions. It does not assume either paper's estimates.

### Where the bound comes from

* [StartCharts](Lean/LogRank/StartCharts.lean) takes a real factorization of the sign table of rank $s\le r+1$. At an anchor $x$ and a column $y$, it fits $S_{iy}-S_{xy}$ on all rows $i$ by a linear polynomial on differences of common points.
* After division by a budget $A$, the normalized polynomial $f$ has squared coefficient norm at most one. Its values are $0$ and $-a$, where $a=2S_{xy}/A$. The [quadratic test](Lean/LogRank/SquareAdvVanish.lean) $f^2+a f$ therefore vanishes at every input. The split into ordered subsequences includes all repeated-letter multiplicities.
* [IterateProbes](Lean/LogRank/IterateProbes.lean) enlarges the shared coordinate system and charges the logarithm of the fraction of columns discarded at each anchor. [Square.advance_price](Lean/LogRank/SquareAdvance.lean) propagates the estimates for simultaneous probes to a vanishing residual. [Square.refit_double](Lean/LogRank/SquareSlotFit.lean) inverts those estimates by a finite sequence of moment tests. [JointRound](Lean/LogRank/JointRound.lean) recovers the original sign differences on **every** row at each retained cell. One round decreases the budget from $A$ to $A/b$ and increases the degree bound from $k$ to $4k$.
* The first proof [iterates](Lean/LogRank/IterateCharts.lean) a fixed number of times for each exponent. The quantitative proof [projects the fitted coefficients](Lean/LogRank/ProjectedLabels.lean) at each anchor onto the span of the actual evaluations. Here $s$ denotes the ordinary real rank of the given sign matrix. The sign differences have column rank at most $s$, even when discarded columns are set to zero. The quadratic list has rank at most $s^2+s$, and [taking a residual](Lean/LogRank/JetRankResidual.lean) cannot increase this rank.
* [Jet.crossed_contraction_rank](Lean/LogRank/JetRankFree.lean) imposes its dimension restriction on the original list rank. It works for arbitrary later contraction tests because their adjoint witnesses can be [projected first](Lean/LogRank/JetRankPreimage.lean). The size of the final alphabet still matters in the communication theorem. [TotalAlphabet](Lean/LogRank/TotalAlphabet.lean) and [MeasuredThreshold](Lean/LogRank/MeasuredThreshold.lean) bound this size and the inversion constants in terms of the final length $4^{m+1}$.
* [AnchorMask](Lean/LogRank/AnchorMask.lean) turns the exact difference into an indicator of agreement with the anchor. [RetainedCells](Lean/LogRank/RetainedCells.lean) counts these certificates, allowing different surviving labels at different anchors. [LocalMaskCost](Lean/LogRank/LocalMaskCost.lean) converts certificates on pullbacks to a deterministic protocol. This step uses the finite cover theorem of [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336) through the partial-word construction described below. The dependency audit follows the final bounds back to `StructureCompetition.W_le_iff_closed_nbhd_cover`.

### An explicit remainder for the ordinary deterministic protocol

For **every** finite Boolean table and every integer $r\ge 3$ bounding the ordinary real rank of the zero-one matrix, [Oriole.standard_all](Lean/LogRank/OrioleRank.lean) proves
$$
 \log(D(f)+1)\le
 \sqrt 8\,\sqrt{\log r\,\log\log r}+2^{40}\sqrt{\log r}.
$$
All logarithms here are natural. $D$ is deterministic binary communication depth. With $J=2+\log(r+1)$ the shifted bound also applies at rank zero and has additive term $2^{38}\sqrt J$. For $\log J\ge2^{60}$ the unshifted error coefficient can be replaced by $2^{34}+432$. The constants in these explicit errors are large. The change is a uniform rate of approach to $\sqrt 8$. The leading coefficient and order remain unchanged. This does not establish the polylogarithmic conjecture.

The [integer estimate](Lean/LogRank/OrioleDiscrete.lean) is independent of the earlier fixed-precision protocol theorem. Take $n=z^2$ with $z\ge8$, $p\ge 2^{4096n}$, $s\ge\max(5000p,2^{2^{40}n^2})$ and $B=s^p$. Then
$$
 r+1\le B^{256(n-2)^2p} \quad\Longrightarrow\quad D(f)\le B^{64(n+10)} .
$$
The proof uses the following steps.

* [Regroup the error](Lean/LogRank/QuartzError.lean) of the symmetrized matching detector by the exact size of its residual support. The [count](Lean/LogRank/QuartzCount.lean) for size $j$ is at most $\binom mj 2^j$ on $m$ active slots. With $g\ge128m$, the gain from $\binom gj$ applies before summing the remaining layers.
* [Separate the two prices](Lean/LogRank/LumenProbe.lean) with a single regularized least squares fit. [Rank descent](Lean/LogRank/Nacre.lean) can then use a [different replication count](Lean/LogRank/Pilgrim.lean) from the required number of successful physical matches. At precision $t^{-d}$ the [supported measurement](Lean/LogRank/Lumen.lean) costs $t^{4d+8q+4}$ times the logarithmic rank factor in retention, with squared injection scale $4t^{4d+30}$. Here $q$ is chosen separately.
* The [schedule](Lean/LogRank/OrioleSchedule.lean) has $n$ blocks of $32p$ steps. At block $i=0,\ldots,n-1$, put $a=\min(i+1,n-z)$, $d=16a$ and $q=\min(d,z)$. Gain $8(a-1)$ digits per step and finish with $4n$ steps of gain four. Holding the precision fixed in the last $z$ blocks keeps the extra cost of $q$ inside the final budget. The area lost to that cap is quadratic in $z$.
* After [refitting](Lean/LogRank/OrioleFit.lean) and [clipping](Lean/LogRank/OrioleBlocks.lean), the usual rank descent gives an actual protocol. [Choose the square parameter from the rank](Lean/LogRank/Dawn.lean) so that $n$ is comparable to $\sqrt{\log J}$. The [ratio](Lean/LogRank/OrioleCoefficient.lean) is $\sqrt8\,(n+10)/(n-2)$, giving the claimed additive error.


### A single obstruction before the terminal interval

[Fold.obstruction_rank](Lean/LogRank/ScoriaRank.lean) keeps the actual sign fits from the two frequency scales. Write $h=2k$, $J=1000\log K$ and
$$
 \phi(t)=0.999t+0.971\max(t-0.106J,0),\qquad X=e^{-0.5225J}.
$$
Under the explicit [window](Lean/LogRank/ScoriaWindow.lean), [scale](Lean/LogRank/ScoriaBase.lean) and [recovery](Lean/LogRank/ScoriaFailure.lean) hypotheses, a tested fit of length greater than
$$
 16^{-p}+(16p+4^h)\,2^{6h+1}\,16^\ell X+\delta
$$
forces one time $0\le t<1.5J$ maximizing $e^{-2\phi(t)}\|(\Gamma_t P_t)^2\|_2^2$ along the trajectory. Here $\Gamma_t$ is the [diagonal heat multiplier](Lean/LogRank/KelvinBase.lean). The maximum exceeds $X^4$. At that same time,
$$
 \|O_t-P_t^2\|_2^2>\tfrac16\|(\Gamma_t P_t)^2\|_2^2 .
$$

The proof uses the [actual observed bound](Lean/LogRank/Marble.lean) $e^{-2.095J}$ through $1.5J$ and [backward propagation from the endpoint](Lean/LogRank/ScoriaTerminal.lean) after it. The choice of a supplementary matrix works simultaneously for the [rotation estimates](Lean/LogRank/Auriga.lean), the [peak argument](Lean/LogRank/KelvinTerminal.lean) and the actual measurements. A [single integration by parts](Lean/LogRank/CoronaCross.lean) shows that every allowed time split must then violate at least one of the [three error estimates](Lean/LogRank/CoronaPhysical.lean) at the prescribed tolerances. Ruling out this alternative still requires an upper bound on the error. Neither the tested fit bound nor a lower communication coefficient is asserted here.


### Measurements on two copies with a shared time parameter

[Fold.clocks_rank](Lean/LogRank/VirgaRank.lean) carries the estimates below to [one pair of actual polynomial trajectories](Lean/LogRank/VirgaRun.lean) for every tested sign fit. Write $P_t$ for the transformed input and $O_t$ for the transformed square. Both use the same nilpotent word algebra and the same two sets of letters. [The two fields agree as $O_T=P_T^2$ at the end](Lean/LogRank/IrisPath.lean). Away from the endpoint their difference still has to be estimated.

The original kernel and the chosen supplementary matrix have [different frequency assignments](Lean/LogRank/AxisFlowBase.lean), with scales $R_0(t)=\kappa_0 e^t$ and $R_1(t)=\kappa_1 e^{2t}$, respectively. The second scale is allowed because the [matrix comparison](Lean/LogRank/VirgaClocks.lean) uses $A_t A_t^\top+F_t$. In the notation below these are the ridge filters at the two scales. For $T=(N+1)\log16$ and $q_t=8e^{-4(T-t)}\le1$, the [full observation bound](Lean/LogRank/VirgaContinuous.lean) at every real $t\le T$ is
$$
 \|O_t\|_2^2\le 2^{15h}e^h\left(25^h B_t+h(h+1)51^h q_t\right)
$$
where $B_t$ is the sum of the absolute [mixed square prices](Lean/LogRank/AdjoinPlusPair.lean) at orders zero through $h$. The single additive error includes the zero spectrum.

On this same trajectory the [residual marker](Lean/LogRank/VirgaPrices.lean) can use the smaller of the absolute price below and a [weighted sum of input energies](Lean/LogRank/IrisClock.lean) at the band times. [Recovery](Lean/LogRank/Iris.lean) controls the original coefficient pairing if the input energies obey the indicated growth estimate. This leaves the transfer from the observed square back to the input as the main gap in this approach to lowering the coefficient.


### An absolute estimate on the same supplementary family

[Fold.screened_rank](Lean/LogRank/NimbusRank.lean) gives [joint control](Lean/LogRank/NimbusControl.lean) for every retained sign fit on the tested branch. Use the notation of the selection statement below, with floor $t$ in place of $\xi$. Once the family has been chosen, take **any** permitted inverse price with scale $X=2^{12h}\sqrt{4\cdot 2^{31h}\xi}$ and any active cutoff $l$. For each $i$ put
$$
 M=16^{2h}(h+1)R_{0,i}^2+8b^2 R_{1,i}^2,\qquad
 D=R_{0,i}^2+8b^2\,16^{2j} R_{1,i}^2.
$$
The [score](Lean/LogRank/NimbusDuo.lean) $t+\mathcal E_p(C_i)$ is at most
$$
 t+2\, e^{2h}160^h
 \left(16^{-2l}D+256\sqrt{(h+1)\max(1,M)}\,X\right).
$$
This quantity can replace the unknown score in the derivative inequality below, simultaneously for all unit directions. The preimage price $D$ occurs only in a term that decays with $l$.

The [support identity](Lean/LogRank/HelioSupport.lean) and the [positive root of the mean](Lean/LogRank/NimbusRootMean.lean) write $C_i=2HH^\top$ with $H$ a contraction of squared Frobenius norm at most $M$ and a common preimage of squared operator norm at most $D$. [Cutting once](Lean/LogRank/NimbusRead.lean) and using the subspace bound on the retained part gives the estimate. The same selected matrix satisfies the [rotation inequality](Lean/LogRank/HelioGram.lean). The [mixed square bound](Lean/LogRank/AdjoinPlusPair.lean) holds for arbitrary rectangular blocks $U,V$ with $UU^\top\preceq A_i A_i^\top$ and $VV^\top\preceq F_i$. These are estimates on the retained coefficients. The deterministic communication bound above is unchanged.


### Choosing one supplementary family for all filters

[Fold.selected_rank](Lean/LogRank/MicaRank.lean) retains the exact sign fits and gives a [joint estimate](Lean/LogRank/MicaBalance.lean) on the tested branch. Choose a finite set $T$ and positive scales $R_{0,i}$ on the original kernel. This fixes filters $A_i$. Then choose a prefix $G_j$, an allowance $b>0$, a floor $0<\xi\le1$ and positive scales $R_{1,i}$. A single list of directions gives a matrix $V$ of Hankel blocks and filters $F_i$ on $V$. Both families use ridge parameter $R_{\ell,i}^{-2}$. The [trace bound](Lean/LogRank/MicaTrace.lean) is $\|V\|_F^2\le8 b^2$ and the [projection error](Lean/LogRank/MicaLegal.lean) is independent of the number of blocks.

For the [symmetric tensors](Lean/LogRank/MicaWord.lean) $p_l=(\sqrt h\,\alpha)^l\operatorname{read}(\mathrm{letter}(I),g,l)$ put
$$
 \mathcal E_p(C)=\sum_{l=1}^h \frac{\langle p_l,C^{\otimes l}p_l\rangle}{l!},\qquad
 \mathcal R_p(C,x)=\sum_{l=1}^h
 \frac{\langle p_l(x,\cdot),C^{\otimes(l-1)}p_l(x,\cdot)\rangle}{(l-1)!}.
$$
Write $C_i=A_i+F_i$. For every $i$ and **all** unit-ball vectors $w$ in the prefix, including those chosen after $V$,
$$
 (bR_{1,i})^2\,\mathcal R_p(C_i,(I-F_i)w)
 \le 4\{1+|T|(2h-\log\xi)\}\{\xi+\mathcal E_p(C_i)\}.
$$
The same filters give the [full mixed square estimates](Lean/LogRank/Adjoin.lean) on $[D A_i,D F_i]$. [Polar compression](Lean/LogRank/AdjoinScreen.lean) lets the first block alone pay for its inverse. The filters need not commute.

[Finite selection](Lean/LogRank/MicaChoice.lean) starts with no extra directions. A violation increases the filter by a [positive rank-one term](Lean/LogRank/MicaRankOne.lean) on the unresolved direction. [Summing all marked slots](Lean/LogRank/MicaEnergy.lean) gives the exact derivative normalization. The [sum of logarithms](Lean/LogRank/MicaRise.lean) increases and the [bare tensors](Lean/LogRank/MicaBare.lean) bound it above. This proves termination. Transferring these estimates to a stronger bound on the fitted polynomial remains a separate problem.


### Adding directions after the fit

[Fold.survey_rank](Lean/LogRank/FlintRank.lean) gives the same exact sign fits, retention and width as the other Fold results. The [single pair of short coefficients](Lean/LogRank/FlintSurvey.lean) now controls the square of the polynomial on enlarged spaces chosen after the fit. The following statements apply on the branch where the norm is tested. Write $h=2k$, $D$ for the Sobolev down-scaling and $K_u$ for the weighted Hankel kernel.

* **Sharp prefixes.** Fix $i\le j\le N$ and any list of columns $V$ in the larger prefix $G_j$. The [joint orthogonal projection](Lean/LogRank/FlintExtend.lean) $A$ fixes both $G_i$ and $V$, lands in $G_j$ and has rank $\operatorname{rank}G_i+m$, where $m=\operatorname{rank}((1-G_i)V)$. The [square measurement on $DA$](Lean/LogRank/FlintPrefix.lean) uses the *earlier* inverse bound $4^h16^i$. It pays the extra $m$ just once in the residual term for the whole tensor. The later index $j$ still enters the projection error. All slot counts use this same $A$. The result also applies to nonorthogonal or redundant lists.
* **Soft filters.** For any finite matrix $V$ with empty row zero and any $R>0$, take $F$ to be the [regularized filter](Lean/LogRank/FlintJoint.lean) for $K_uK_u^\top+VV^\top$ at parameter $R^{-2}$. The operator costs of the two [right factors](Lean/LogRank/FlintPair.lean) together are bounded by $R^2/4$ on every unit vector. In the [measured bound on $DF$](Lean/LogRank/FlintFilter.lean) the additional residual is at most $(R/2)^2\|V\|_F^2$, with a separate operator charge for $(I-P)DV$. No number of ambient coordinates occurs.
* Both statements use a [single test inequality](Lean/LogRank/FlintScreen.lean). The [distance to a Hankel fit](Lean/LogRank/FlintResidual.lean) and the [cost of removing the observation projection](Lean/LogRank/FlintRemove.lean) are different quantities. Keeping them separate lets the square measurement and the preceding estimates on the original polynomial use the same directions.

The discounted square measurement still needs to be transferred through the inverse to improve the communication bound.


### A posterior subspace pays its own dimension

[Fold.family_rank](Lean/LogRank/SkylarkRank.lean) uses the same retained labels, exact fits and budget as the preceding spectral estimates. Fix a permitted price and an active prefix $G_j$. For **every** square contraction $H$ with $G_j H=H$, including choices depending on the measured polynomial, [Skylark.subspace](Lean/LogRank/Skylark.lean) proves
$$
 L^{2s}\|\operatorname{read}(D H,g,s)\|_2^2
 \le 256\cdot160^s
 \sqrt{(h+1)\max(1,\|H\|_F^2)}\,X
 \qquad(1\le s\le h).
$$
Here $D$ is the same down-scaling, $h=2k$ and $X$ is as in the preceding estimate. In particular an orthogonal projection of positive rank $m$ costs $\sqrt m$, once for the entire tensor. There is no charge for the inverse cost or the size of the surrounding prefix.

The proof [isolates one direction](Lean/LogRank/Cinder.lean) carrying all possible top-degree terms. Each other column can be [marked by one new letter](Lean/LogRank/AmberBase.lean) without exceeding the original degree. The [projection residual](Lean/LogRank/Amber.lean) includes every position of that letter. The old observations [hold on the enlarged alphabet](Lean/LogRank/Ivory.lean) and an [explicit right factor](Lean/LogRank/SkylarkPreimage.lean) retrieves all the desired columns with a common cost. The extra coordinates appear only in this proof.

For two slots a [common span](Lean/LogRank/SkylarkSpan.lean) contains the smaller prefix and the responses needed on the larger one. The resulting [full rectangle and band inequalities](Lean/LogRank/SkylarkDecay.lean) imply
$$
 16^{-i-j}\|J_i T J_j\|_F^2 \le
 16^{-j}\,160^2\cdot512\cdot16^h(h+1) X
 \qquad(i\le j).
$$
This strengthens the dependence on the later band from $4^{-j}$ to $16^{-j}$ at a larger prefactor. The protocol bound above was obtained independently.


### Simultaneous estimates after choosing a subspace

[Fold.recover_rank](Lean/LogRank/JadeRank.lean) keeps the exact fits and all the preceding measurements on the same pair. Its [stronger alternative](Lean/LogRank/JadeDeck.lean) also bounds the original polynomial $g$ on products of **independently chosen vectors**. The proof uses both the zero right factor in the physical experiment and the earlier discounted test. It adds no selections or coordinates. The optional price test and the range of allowed singular bands are explicit.

Here $h=2k$ is the short degree, $L$ the reading scale, $G_j$ the cumulative spectral projection for the weighted Hankel kernel, and $D$ the Sobolev down-scaling. Write
$$
 X=2^{12h}\sqrt{4\cdot 2^{31h}\xi},\qquad C_s=32\cdot40^s X.
$$
At each [active](Lean/LogRank/JadeCombined.lean) index $j$ the squared Frobenius norm of the order-$s$ reading of $g$ on $L D G_j$ is at most $16^j C_s$. Its squared evaluation on any tuple of $s$ unit vectors is at most $C_s$. The second bound has **no factor depending on $j$**. Both hold for $1\le s\le h$.

* For the first estimate [inversion](Lean/LogRank/JadeInvert.lean) actually works with any contractive output of the weighted kernel with preimage norm at most $R/16$, $R\ge1$. Its squared price is $2\cdot 40^s R X$. The [filter](Lean/LogRank/JadeWeight.lean) pays the last band occupied by each tuple once. Its full sum telescopes, including the terminal band.
* For the second, [suffix closure](Lean/LogRank/JadeRay.lean) permits a new spectral test on the maximizing direction. The empty suffix supplies the new preimage. [Real diagonal maximization](Lean/LogRank/JadePolar.lean) incurs no factorial loss.
* Let $T$ be the two-slot matrix on $LD$ and $J_i$ the individual bands. Intersecting the two bounds yields
$$
 16^{-i-j}\|J_i T J_j\|_F^2\le
 4^{-j}\,16^h\sqrt{h+1}\,C_2\qquad(i\le j).
$$
The [matrix estimate](Lean/LogRank/JadeCross.lean) first takes a minimum at the two prefixes. Compression to the bands gives the displayed geometric decay.

This controls a specific contribution to the inverse problem. A stronger general communication exponent does not follow from these estimates alone.


### Testing a direction chosen by the fit itself

[Fold.profile_rank](Lean/LogRank/FoldRank.lean) starts from any finite Boolean table with a nonempty column set and a bound on its ordinary real rank and returns [exact fits](Lean/LogRank/FoldReduced.lean) of the sign differences on the surviving labels. At each such cell the norm of the returned coefficients either is at most $\rho^t$, or is controlled by a **single pair of short word vectors** at every time and every spectral cutoff. The [profile](Lean/LogRank/FoldProfile.lean) includes a pair $g,u$ with $\|g\|,\|u\|\le1$, $u$ permutation invariant, $g$ of degree at most $k$ with no constant term, and
$$
 \|v\|\le\langle g,u\rangle+\delta .
$$
The reads of $g^2$ on the Brook letters of $u$ satisfy the explicit [band bound](Lean/LogRank/FoldBand.lean). Relative to the usual squared read price, the second choice in [arm](Lean/LogRank/FoldDiscount.lean) charges $2(1-\rho)$ for motion times a squared operator price, and $9/K^{400}$ times a squared Frobenius price. For the [early preimage](Lean/LogRank/FoldEarly.lean) these prices grow as $\exp(2s)$ and $\exp(4s)$ at time $s$, up to factors depending only on the short degree. The tail, correction, projection and terminal band errors are separate terms. The alternative is uniform in the cardinalities of the two inputs.

[Fold.unrestricted](Lean/LogRank/Fold.lean) also allows an arbitrary [rule](Lean/LogRank/FoldGuide.lean) taking a fit direction to a unit Frobenius target, nonexpanding and compatible with extension by zero. This includes the [physical Hankel rule](Lean/LogRank/FoldOpticGuide.lean). For $0\le\rho<1$, each of $t$ trials on a still undecided cell either shrinks the length by a factor at most $\rho$ or certifies the rule at the new normalized minimum. Indeed, when the old and new lengths are positive, the squared distance of the two normalized directions is [exactly](Lean/LogRank/FoldAngle.lean) twice one minus their length ratio.

The [trials](Lean/LogRank/FoldSeries.lean) use the same original coordinates and fresh letters disjoint outside them. The old target keeps all suffixes, including earlier fresh coordinates. Its original rows alone go into the fresh test. An [intersection identity](Lean/LogRank/FoldSum.lean) makes this a valid preparation for the combined chart. The [weighted energy](Lean/LogRank/FoldCharge.lean) pays for the original chart once and adds the new contributions. Logarithmic retention loss grows linearly in the number of trials, while the extra width exponent is at most $\mathrm{height}(t)$. Different cells may succeed on different trials. Their [witnesses](Lean/LogRank/FoldWitness.lean) embed in the final chart. The spectral conclusions use the witnessing subalphabet of each cell.

This improves control of the measured directions. No improvement to the general exponent follows here. The estimates still need an inverse controlling the pairing from all the available measurements.


### A directional estimate for the actual sign measurements

[Drift.unrestricted](Lean/LogRank/Drift.lean) starts with a finite bit table of ordinary real rank at most $r$ with a nonempty column set. Write $h=\mathrm{height}(r)$. Choose $k\ge1$, $q\ge10^6$, $n\ge$ [the specified threshold](Lean/LogRank/ReachCutFeasible.lean) and $K=n^{8q^2}$ with

$$
  \ln((r+1)^2+(r+1)+1)\le \mathrm{factor}(q)(\ln K)^2.
$$

There is an initial unit-ball row chart of dimension at most $r+1$, with normalized sign-difference coefficients. After seeing these data prescribe an arbitrary matrix $F_{xy}$ of squared Frobenius norm at most one at each cell. Its number of columns is arbitrary and the list of targets has no rank constraint. For each physical scale $D\ge 2k$ there is one enlarged chart with a word isometry $U$ and a retained set at each anchor. Every retained cell still represents $2^{-(h+10)}(S_{iy}-S_{xy})$ **exactly at every row** $i$. Write $f$ for these coefficients and $a=2S_{xy}/2^{h+10}$.

For every subsequent contraction $H$ with columns in the positive graded moment space of that anchor, and every $0\le s\le 2k$, the ordered reads satisfy

$$
 \|\mathrm{read}(H,f^2+af,s)\|^2
 \le 4(2^{2k}-1)\,\mathrm{normPrice}(2k)^2 K^{-2000}
   \min_C\{\|H-U F_{xy}C\|_F^2 + 9K^{-400}\|C\|_F^2\}.
$$

The [exact minimization](Lean/LogRank/DriftRidge.lean) is encoded by a single regularized quadratic form chosen before $H$ or $s$. Its weight on a left singular direction of $U F_{xy}$ with singular value $\sigma$ is $9/(9+K^{400}\sigma^2)$. The same statement [applies in later stages](Lean/LogRank/DriftActual.lean) to normalized fits with a rank bound on the coefficient list.

[DriftCut.supported](Lean/LogRank/DriftCut.lean) compresses the prescribed directions using the span of the tested list. [ReachCut](Lean/LogRank/ReachCut.lean) supplies the simultaneous powers. The [propagation](Lean/LogRank/DriftStep.lean) charges the residual in the displayed minimum once per split, with squared injection amplitude at most $K^{4001}$ and log retention loss at most $K^{1604\cdot131}$ per step. [Recorded](Lean/LogRank/DriftFit.lean) includes the weighted energy and alphabet bounds. In directions orthogonal to the target the original estimate remains. A uniform communication improvement would require controlling which directions are needed in the inverse.


### Tensor readout at the scale of the original sign signal

Let $x_i,y_j$ be the mean-square normalized lists of an Equinox selection with parameter $L\ge 2$, and write $\lambda=1/\nu$ for its exact sign amplitude. Append $m$ copies of a unit-ball vector $v_i$ on the left and $n$ copies of $w_j$ on the right. Suppose for each fixed label the fraction of its own list with absolute inner product above $\eta_X$ is at most $\epsilon_X$, and likewise for $Y$. Write $u_i=v_i^{\otimes m}\otimes x_i$ and $z_j=w_j^{\otimes n}\otimes y_j$.

[River.transfer](Lean/LogRank/RiverTransfer.lean) proves that every contraction $D$ satisfies

$$
 \left(\mathbb E_{i,j}\langle D u_i,z_j\rangle^2\right)^2
 \le (\lambda^2\eta_X^{2m}+4\epsilon_X)
     (\lambda^2\eta_Y^{2n}+4\epsilon_Y).
$$

No trace or dimension bound on $D$ is required. The proof uses the exact [within-list second moment](Lean/LogRank/EquinoxPurity.lean) and a [trace inequality](Lean/LogRank/RiverWeight.lean).

For the table's own vectors set $\phi_m(x)=(x/\sqrt2)^{\otimes m}\otimes x$. Write $h=\mathrm{height}(r)$. [River.hard](Lean/LogRank/River.lean) takes an integer $d\ge1$ and a depth above its explicit protocol threshold. It yields a single balanced, resistant restriction on which the following holds for all $m$ with $4d^2(h+4+2m\ln d)\le L$. Every contraction $D$ and real gain $b$ with $2b^2\le a^2 d^{2m}$, $0<a\le1$, obey

$$
 \mathbb E_{i,j}\left(S_{ij}-b\nu\langle D\phi_m(x_i),\phi_m(y_j)\rangle\right)^2
 \ge (1-a)^2 .
$$

This lower bound concerns one common operator on the displayed tensor powers. It does not bound the performance of arbitrary adaptive protocols.


### A balanced restriction that retains communication hardness

[Equinox.ranked](Lean/LogRank/Equinox.lean) starts with any nonempty finite bit table of ordinary real rank at most $r$ and any $L>0$. For a nonempty restriction $U\times T$, let $\nu(U,T)=\|S_{U,T}\|_*/\sqrt{|U||T|}$ for the sign table $S$. Choose a [maximizer](Lean/LogRank/EquinoxPick.lean) of $\ln(|U||T|)-L\ln\nu(U,T)$ and write $\nu=\nu(U,T)$. The negative log relative area is at most $L(\tfrac12\ln(r+1)-\ln\nu)$.

The [two lists](Lean/LogRank/EquinoxTied.lean) in dimension at most $r+1$ have exact pairings $\langle x_i,y_j\rangle=S_{ij}/\nu$. Each list has mean squared norm one and **every** squared norm is at most $1+2/L$. Their second moments coincide. Each row has mean squared inner product $\nu^{-2}$ with its own list, and the same holds on the column side.

For a contraction $D$, write $q_V(D)$ for the root mean square of $\|Dx_i\|$ on $V$ and use the same notation on the column list. The common measurement $q_U(D)=q_T(D)$ works for every later choice of $D$, with no Frobenius limit. For all nonempty $V\subseteq U$, $W\subseteq T$,

$$
 |q_V(D)-q_W(D)|^2
 \le \frac{4+2\ln(|U||T|/(|V||W|))}{L}.
$$

Each [one-sided tail](Lean/LogRank/EquinoxTail.lean) of $\|Dx_i\|$ or $\|Dy_j\|$ at distance $b>0$ from the common measurement is at most $\exp(2-Lb^2/2)$. All averages use the uniform law on the indicated labels.

[Equinox.forced](Lean/LogRank/EquinoxForce.lean) combines this selection with the actual protocol bound. Fix $c>\sqrt8$, $L\ge2$, $h=\mathrm{height}(r)$ and natural numbers $a,b,m$ with $a\ge Lh$. If

$$
 D(f)>h(a+b+m+1+h)+3,
$$

then on an injective restriction there is a selection as above for which **every** further subtable retaining at least a $2^{-b}$ fraction on each side costs more than $m$ bits. Its own $\nu$ satisfies
$\ln(m+1)<C_c\sqrt{2+\ln(1+r)}+c\sqrt{T_0\ln T_0}$ with $T_0=2+\ln(1+4\nu^2)$. The area bound is relative to the injective restriction. The argument uses [a full factorization of the selected table](Lean/LogRank/EquinoxPrice.lean), with no additional removal of rows or columns. It does not exclude this case.


### Separate the rank from the cost of a factorization

[Willow.leading](Lean/LogRank/WillowLeading.lean) gives a communication bound with two parameters. Let $r$ bound the ordinary real rank of the bit matrix. Suppose every nonempty subtable has a further restriction retaining at least half the labels on each side, on which the **exact sign table** factors as inner products of vectors with row norms at most one and column norms at most $A\ge 0$. Each restriction may choose its own factors. Write $R=2+\ln(1+r)$ and $T=2+\ln(1+A^2)$. For every $c>\sqrt8$ there is a constant $C_c$ independent of both parameters and the input sets such that

$$
 \ln(D(f)+1)\le C_c\sqrt R+c\sqrt{T\ln T}.
$$

* [Willow.price](Lean/LogRank/Willow.lean) applies to one global factorization. [Willow.factors](Lean/LogRank/WillowGeneral.lean) allows the two domains and the factor space to be indexed in different universes. [Willow.growth](Lean/LogRank/Willow.lean) gives every coefficient strictly above $\sqrt{8\theta}$ in front of $\sqrt{\ln r\,\ln\ln r}$ if $A^2\le M r^\theta$ for fixed $M,\theta\ge0$ and sufficiently large $r$.
* [Equinox.by_nuclear](Lean/LogRank/EquinoxTrace.lean) allows $A=2\Gamma$ where every actual nonempty sign submatrix has nuclear norm at most $\Gamma$ times the square root of its area. This uses [clipping on the two sets of labels](Lean/LogRank/EquinoxAffordable.lean).
* [Equinox.by_minors](Lean/LogRank/EquinoxTrace.lean) allows $A=16L\,\mathrm{height}(r+1)$ when each positive-order square sign minor of order $j$ has absolute determinant at most $L^j$, $L>0$. [Equinox.large_minor](Lean/LogRank/EquinoxTrace.lean) gives injective row and column indices witnessing a violation whenever the corresponding communication bound fails.

The [step](Lean/LogRank/WillowSteps.lean) and [scale choice](Lean/LogRank/WillowScale.lean) pay for the span of the tests independently of the precision of the physical iteration. In particular the result gives $\exp(O(\sqrt{\ln r}))$ bits when $\ln(2+\Gamma)=O(\ln r/\ln\ln r)$. The bound $\Gamma\le\sqrt{r+1}$ from rank alone still gives the earlier order in the worst case.


### Simultaneous tensor estimates at a polynomial threshold

[Grove.hard](Lean/LogRank/Grove.lean) starts with any finite Boolean table of ordinary real rank at most $r$. Put $h=\lfloor\log_2 r\rfloor+1$ for positive rank and $h=1$ for $r=0$. Choose integers $a\ge0$, $d\ge2$, and put $t=(a+3)h$. If

$$
 D(f)>8192\,d^2(a+3)h^3 ,
$$

there is a restriction by injections with a [selection](Lean/LogRank/CanopySelect.lean) at price $L=512d^2t$, dimension at most $r+1$, amplitude $(r+1)^{-1/2}\le c<1/(8d^2)$ and relative area at least $(r+1)^{-L/2}$ inside the restriction. The **same two lists** satisfy the following bound at length $m=\lceil t/\ln d\rceil$.

For every real linear map $Q:H^{\otimes m}\otimes J\to Z$ on either list, discard at most a fraction $(r+1)^{-a-2}$ of its labels. Write $Q_i(v)=Q(x_{i_1}\otimes\cdots\otimes x_{i_m}\otimes v)$. For every ordered tuple of retained labels, including repeated entries,

$$
 \|Q_i\|_F^2\le (r+1)^{-a-2}\|Q\|_F^2 .
$$

The choice of retained labels may depend on $Q$. There are no bounds on the finite auxiliary and output dimensions or on the operator norm. The conclusion controls all auxiliary coordinates together. For $a=2000$ it [implies the earlier response criterion](Lean/LogRank/GroveSmall.lean) with the new length. Fixed $d$ gives logarithmic length and a cubic threshold. Taking $d=h+1$ gives length $O_a(h/\ln(h+1))$ at a quintic threshold.

[The full auxiliary estimate](Lean/LogRank/GroveMass.lean) uses just the fraction $\epsilon$ of labels with absolute inner product above $\eta$ against each individual member of the unit-ball list. For any positive integer $b$ it removes at most $bm\epsilon$ of the list and bounds the squared response ratio by $1/b+\eta^m$. [Greedy deletion](Lean/LogRank/GroveStep.lean) would otherwise give $b$ violating witnesses with pairwise correlations at most $\eta^m$. [Their total energy](Lean/LogRank/GroveBessel.lean) contradicts the violations. This argument uses the one-coordinate tails and bypasses the dimensional restrictions of the short-product argument.

This is a structural implication for high communication. It leaves open whether the simultaneous estimates exclude such tables.


### One subtable for all scales and later tensor tests

[Canopy.select](Lean/LogRank/CanopySelect.lean) applies to every nonempty finite Boolean table of ordinary real rank at most $r$. For every $L>0$ there is a nonempty $U\times T$ with relative area at least $(r+1)^{-L/2}$ and unit-ball vectors in dimension at most $r+1$ satisfying

$$
 \langle x_i,y_j\rangle=c S_{ij},\qquad c\ge (r+1)^{-1/2},
$$

where $S$ is the sign table. For every $0<\delta\le1/4$ and every contraction $A$ with $4c^2\|A\|_F^2\le\delta^2$, each of the events $\|Ax_i\|^2>4\delta$ and $\|x_i\|^2\le1-\delta$ has fraction at most $\exp(2-L\delta/16)$ on $U$. The two bounds also hold for the columns on $T$.

The selection comes within one of the supremum of $L\ln c+\ln|U|+\ln|T|$ over all subtables and finite dimensional representations. [Whitening](Lean/LogRank/CanopyWashMaps.lean) on a set violating a tail bound retains at least half that set. The inverse change on the opposite side preserves all sign relations and the rescaling improves the score. The [tail estimates](Lean/LogRank/CanopySpread.lean) therefore hold simultaneously on the same two lists.

[Canopy.hard_table](Lean/LogRank/Canopy.lean) gives a further necessary condition. Fix $d\ge10^6$ and $B=\exp(103\,\mathrm{factorCost}(d)\sqrt{\ln(r+1)})$. If $D(f)>B$, there is a restriction by **injections** into the original row and column sets. Inside this restriction there is a selection of relative area at least $e^{-B}$ with $L=K^{204002}$, $K\ge 2^{256}$, $4K^{27200}c^2<1$ and an integer

$$
 1\le q\le 4002\sqrt{\ln(r+1)},\qquad r+1\le K^q.
$$

On either side, take any subsequent contraction $Q:H^{\otimes q}\otimes J\to Z$ with $\|Q\|_F^2\le(r+1)^2$, where $H$ is the factor space and $J,Z$ are arbitrary finite real Euclidean spaces. Remove a fraction at most $(r+1)^{-2000}$ of that list, once for this test. For **all** ordered tuples of remaining labels, including repetitions, and **all** auxiliary vectors of norm at most one,

$$
 \|Q(x_{i_1}\otimes\cdots\otimes x_{i_q}\otimes v)\|^2\le (r+1)^{-2000}.
$$

The retained labels can depend on $Q$. The original restriction, selection and length precede the test. [CanopyFree.both](Lean/LogRank/CanopyFree.lean) gives two product estimates without a bound on the dimension of the factor space under its scale and amplitude hypotheses. [Canopy.center](Lean/LogRank/CanopyCenter.lean) also extracts a translated list from an arbitrary finite unit-ball list.

Excluding this hard case would lower the order of the general upper bound. The implication by itself leaves that case open.


### From fixed tests to adaptive directions

[FacetFlow.uniform](Lean/LogRank/FacetFlowScale.lean) gives absolute constants $c>0$ and $N_0$. Take $N\ge N_0$ and finite real Euclidean spaces $H,L,Z$ of dimensions at most $r$ with $\ln(1+r)\le c(\ln N)^2$. Let $Q:H\otimes L\to Z$ be a contraction, and let $v_i$ be a nonempty uniform finite list in the unit ball of $H$. Suppose that **for each fixed** unit vector $w$,

$$
 \Pr_i\{\|Q(v_i\otimes w)\|>2/N\}\le e^{-N^{100}}.
$$

Then

$$
 \Pr_i\{\exists w,\ \|w\|=1,\ \|Q(v_i\otimes w)\|>2/N^{3/5}\}<e^{-N^3/8}.
$$

Here $K$ denotes the discrete scale chosen so that $K^{2000}\le N\le 2K^{2000}$. The exceptional sets in the hypothesis can be different for every direction. The conclusion permits a separate choice of direction after seeing the label. The constants are given by [PaneScale](Lean/LogRank/PaneScaleBudget.lean) at any fixed integer $d\ge10^6$.

* [Preparation](Lean/LogRank/PaneFlow.lean) restricts the two input lists to spectral bands. The lower bound on a signed response and the upper bound on the Frobenius mass use the same pair of bands. Test matrices chosen in later steps are controlled by retaining labels outside their individual exceptional sets.
* [The inner descent](Lean/LogRank/FacetFlowInner.lean) uses a [dyadic block of singular directions](Lean/LogRank/HalveFlow.lean) and [a lower bound for the average on two independent labels](Lean/LogRank/Pulse.lean). Large marginal components trigger an update on one side. The logarithm of the trace of a matrix power pays for the increase in both inverse norms. [Small components](Lean/LogRank/TemperFlow.lean) can be removed while retaining the lower bound up to a factor of $K$.
* [The outer descent](Lean/LogRank/FacetFlowOuter.lean) uses a [common contraction](Lean/LogRank/Graft.lean) $P$ to replace $Q$ by $Q(I-PP^*)$. It charges each loss of signed response against the decrease in the Frobenius mass of the test and the decrease in the squared norm of the corresponding dual vector. [The stopping argument](Lean/LogRank/FacetFlowTravel.lean) uses nested populations and a separate potential on every surviving label.

[FacetFlow.lists](Lean/LogRank/FacetFlow.lean) gives a version for matrix lists $R_i,B_i$ with separate span bounds and unrestricted finite physical dimensions. At the discrete scale it controls the operator norm of $R_i^*B_i$. [FacetFlow.joint](Lean/LogRank/FacetFlowJoint.lean) takes the next step. Given lists $A_i,R_i$ satisfying its rank and mass budgets, it chooses one population $U$ and one supported probe before receiving any later admissible $Q,S$ and witnesses. Writing $B_i=A_i S^*$ and $\tau=K^{-1000}$, at least a quarter of $U$ satisfies both

$$
 \|B_i\|_{\rm op}\le \tau,\qquad
 \|R_i^* B_i\|_{\rm op}\le 2\tau^{6/5}.
$$

The quarter may depend on the later choices. The log cost of preparing the population includes a term of order $K^{210000}\ln(2r+1)$. This estimate on two operator norms does not itself change the general bound on communication.


### Prescribed directions and asymmetric powers

[The matching step](Lean/LogRank/SlalomStep.lean) reuses a single left register through a block. [Separate costs for the two registers](Lean/LogRank/Slalom.lean) allow the price on the right to come either from the span of the responses or from the Frobenius norm of the test. For an integer $k\ge0$, [symmetrizing the left tensor power](Lean/LogRank/SlalomBoost.lean) increases the permitted operator norm of the witness from $2$ to $\sqrt{3k+4}$. In the width condition the left rank exponent $E$ becomes $E(k+1)$.

* The [supported probe](Lean/LogRank/GlideAim.lean) is chosen before the contractions $Q,S$. Under its rank, scale and probe hypotheses, at least half the selected indices obey $\|B_i^*v_i\|\le\max(t^{-d},\|B_i\|_{\rm op}/\sqrt{3k+4})$, where $B_i=A_i S^*$ and the unit directions $v_i$ were specified in advance.
* [The family version](Lean/LogRank/GlideAimFamily.lean) gives this estimate on the same half for every covered unit direction $v=F_i z$ with $\|z\|\le t^a$. The maps $F_i$ may be arbitrary subject to the mass and column span budgets. [For square maps on a space of bounded dimension](Lean/LogRank/GlideAimDim.lean) the matrices $A_i$ themselves can be supplied after the probe. The surviving half may depend on these choices.

This control of prescribed directions does not by itself bound the response of the whole matrix or improve the general communication estimate.


### Cost of the crossed test at a prescribed matrix rank

The rank of a list is the dimension of its linear span. The rank $m$ of an individual test matrix is a separate parameter. Write $\tau>0$ for the desired operator norm threshold, and $W$ for the squared probe scale. The allowed squared response in each fixed right direction is $1/W$.

* [Single and its threshold below capacity](Lean/LogRank/SieveExact.lean) and [the boundary case](Lean/LogRank/SieveBoundary.lean) prove a sharp statement. For $m\ge1$, $m\tau^2<1$, the universal one-label guarantee holds exactly when $W\ge m/\tau^2$. The same equivalence holds when $m\tau^2=1$ and $m\ge2$. The tester can choose any finite width. The proof at the boundary uses a [perturbed diagonal](Lean/LogRank/SievePerturb.lean) and [chooses signs](Lean/LogRank/SieveBalance.lean) after the probe. The perturbation ensures a strict failure of the requested threshold for every smaller budget.
* Consequently when $1/\tau^2$ is an integer at least two, [every rank cap at or above it](Lean/LogRank/SieveQuartic.lean) has exact worst-case cost $1/\tau^4$. Replacing the numerical charge by [actual one-label tests](Lean/LogRank/SieveLedger.lean) gives [the same infimum](Lean/LogRank/SieveSharp.lean) $\sqrt8$ with the earlier gain cap and subsequent dilations. This is a bound on that proof strategy. It gives no communication lower bound.
* For whole lists, [one-sided matching](Lean/LogRank/LensLeft.lean) needs only the action of the transpose on one vector. The [fixed-vector result](Lean/LogRank/Aim.lean) extends to [a family of subspaces](Lean/LogRank/SieveSpace.lean). Choose a common retained population and a probe first. For each subsequent admissible test, on at least half that population, every unit vector in the prescribed subspace has transpose response at most $\max(\tau,\|B_i\|_{\mathrm{op}}/2)$, where $B_i=A_i S^\top$. This includes a [quantitative angle constraint](Lean/LogRank/SieveAngle.lean) on the leading left singular directions. The family is chosen before the test matrices. Directions within it may depend on the test.
* For list rank at most $r$ and individual rank at most $m=t^{2a}$, [the full operator estimate](Lean/LogRank/SieveRank.lean) has threshold $\tau=t^{-d}$ at squared scale $4t^{30}m/\tau^2$. Here $0\le a\le d$, $rm\le t^e$, and the same [scale condition](Lean/LogRank/FrostScale.lean) as before is imposed on $d,e,t$. The log loss is at most $t^{4d+2a+16}\ln(1+(rm)^2)$. This improves the injection price for small individual ranks, with a separate retention cost. There is no assumption of contractivity on $S$ in this estimate.

A one-label obstruction for arbitrary matrices does not show that the polynomial matrices from Boolean tables attain it. The unrestricted communication bound below is unchanged.


### Every fixed coefficient above the square root of eight

[RillRun.standard_bound_all](Lean/LogRank/RillRank.lean) gives, for every real $c>\sqrt8$, a threshold depending only on $c$. For every integer $r$ above this threshold, all total Boolean functions on finite domains with ordinary real 0/1 rank at most $r$ satisfy

$$
 D(f)+1\le\exp\!\left(c\sqrt{\ln r\,\ln\ln r}\right).
$$

The input types can be in different universes and may be empty. [The shifted version](Lean/LogRank/RillRank.lean) uses $J=2+\ln(1+r)$ in place of $\ln r$. This improves the coefficient at the same growth order. The polylogarithmic communication bound remains unproved here.

* For each integer $n\ge8$ the [spectral estimate](Lean/LogRank/RillScaled.lean) reduces the remainder by a factor $n^{-2}$. [Two weighted maxima](Lean/LogRank/RillPeak.lean) apply at discount $\exp(-(2-1/n)t)$ with weights $2^{48}n$ and $2^{100}n^2$. The [inverse](Lean/LogRank/RillTransfer.lean) uses exponent $2-1/n$ and allows degrees through $L^{n+1}$ above a scale threshold that depends on $n$.
* The [schedule](Lean/LogRank/RillRunSchedule.lean) spends $32np$ steps at precision $ni$ for each $1\le i\le n$, then $4n^2$ at precision one. [Rounding the starting parameter](Lean/LogRank/RillRunBefore.lean) and [extracting the protocol](Lean/LogRank/RillEndDiscrete.lean) give the input and output exponents $A=256(n-1)^4$ and $W=64(n+4)^2$. The ratio $W/\sqrt{2A}=\sqrt8((n+4)/(n-1))^2$ [converges to $\sqrt8$](Lean/LogRank/RillEndCoefficient.lean). The [last change of variables](Lean/LogRank/RillEndLog.lean) uses the strict gap in $c$.
* [Budget.sharp](Lean/LogRank/RillEndSharp.lean) identifies exactly what is sharp. In the [numerical model](Lean/LogRank/RillEndBarrier.lean), a step with precision $a$, gain $g$ and $k$ remaining steps including itself satisfies $g\le8a$ and $64ap+2k\le Wp$. For $p,A>0$, $j$ steps and $Ap\le 2\sum g$, summation gives $16Ap^2+4j\le W^2p^2$. Thus every feasible ratio is strictly above $\sqrt8$, and [the schedules used here](Lean/LogRank/RillEndSchedule.lean) approach it. The infimum applies only to these accounting inequalities. It imposes no lower bound on deterministic communication and does not establish the endpoint $c=\sqrt8$.


### Regularizing the detector before averaging

[FrostRun.rank_bound and FrostRun.unrestricted](Lean/LogRank/FrostRank.lean) give an unconditional bound for all sufficiently large $r$. For $J=2+\ln(1+r)$, every finite Boolean table of real 0/1 rank at most $r$ satisfies

$$
 \ln(D+1)\le\frac{16386}{\sqrt{32504000}}\sqrt{J\ln J}
 \le \frac{23}{8}\sqrt{J\ln J}.
$$

This lowers the [previous coefficient](Lean/LogRank/BasinRunLeading.lean) from below $3.04$ to below $2.875$. The growth order remains the same.

* For precision $t^{-d}$ the [uniform crossed estimate](Lean/LogRank/FrostSupport.lean) keeps the squared probe scale $4t^{4d+30}$ and reduces the log loss for a list of rank at most $R$ from $t^{6d+32}\ln(R+1)$ to $t^{4d+8}\ln(R+1)$. The [base condition](Lean/LogRank/FrostScale.lean) is stronger. The retained population and probe are fixed before the two testing maps are chosen.
* For a fixed right input $w$, a [least-squares split](Lean/LogRank/FrostWitness.lean) gives $v=x+y$ outside a small exceptional set. The squared length of $y$ is at most $t^{-4}$, and the squared response to $x\otimes w$ is at most $t^{-2d-12}$. The split may depend on $w$.
* Regularize the [matching detector](Lean/LogRank/FrostShrink.lean) once for all pairs. The [paired fit](Lean/LogRank/FrostFit.lean) uses the input itself as a witness. In the expansion over subsets of positions, [many copies](Lean/LogRank/FrostPower.lean) of $y$ make the input small by contractivity. With few such copies, [enough tests](Lean/LogRank/FrostMixed.lean) still act on $x$. This gives the [independent bound](Lean/LogRank/FrostStage.lean) for the same map. [Rank descent](Lean/LogRank/FrostContradiction.lean) runs with $b$ where $t=b^{8d}$.
* The [schedule](Lean/LogRank/FrostRunSchedule.lean) spends $32p$ stages at each level from 6 through 253, followed by 3760 stages at level one. The [discrete bound](Lean/LogRank/FrostRunDiscrete.lean) admits $r+1\le B^{16252928p}$ at communication cost $B^{16386}$ under the large-parameter conditions. [Rounding](Lean/LogRank/FrostRunRound.lean) and the [coefficient estimate](Lean/LogRank/FrostRunLeading.lean) give the statement above. The proof reuses the earlier spectral inverse, with the former communication bounds excluded by the dependency audit.


### One choice of rows before choosing centers and side information

[Vineyard.from_rank](Lean/LogRank/VineyardReadouts.lean) starts with any finite nonempty Boolean table of ordinary real 0/1 rank at most $k$. Write $r=k+3$, fix the polynomial degree cap $d$, and take $0<\theta\le1/8$, $r\theta^4\ge36$ and an integer $n$ with $n\theta^4\ge9$. Put $\delta=\theta^{4d+4}/(64r)$ and $F=(2/\delta)^n$.

* [Selection](Lean/LogRank/VineyardTable.lean) gives a set $U$ of $N\ge |X|/F$ rows. In a common Euclidean space of dimension at most $r-1$ their vectors $z_i$ have norm at most one and second moment at most $I/r$. [Whitening](Lean/LogRank/VineyardWhiten.lean) preserves every sign column exactly with squared coefficient norm at most $2r$. For any unit vector, the absolute projection exceeds $\theta^2$ on at most $\delta N$ rows.
* A [single subset](Lean/LogRank/VineyardCosts.lean) $S\subseteq U$ retains at least half these rows. With $G_{ij}=\sum_{m=1}^d4^{-m}\theta^{2-2m}|\langle z_i,z_j\rangle|^m$, any deletion $T\subseteq S$ dropping the rank of the augmented rows $(1,z_i)$ by $\ell>0$ satisfies $N\ell\le8r|T|$ and $\ell\sum_{i,j\in T}G_{ij}^2\le32|T|^2$. [The local response bound](Lean/LogRank/VineyardSpread.lean) holds for every matrix whose Gram entries are bounded by $G$ in absolute value.
* Now take any nonconstant affine sign trace $f$ on $S$. [The error estimate](Lean/LogRank/VineyardPrice.lean) allows arbitrary side vectors $B_{mi}$ of norm at most one in any common finite dimension. For $H_i=\bigoplus_{m=1}^d 2^{-m}\theta^{1-m}z_i^{\otimes m}\otimes B_{mi}$ and $g_i=c+\langle z_i,b\rangle+\langle H_i,u\rangle$,
$$
  1\le \tfrac{27}{8}(\theta^4\|b\|^2+\theta^2\|u\|^2)+\tfrac{24r}{N}\sum_{i\in S}(f_i-g_i)^2.
$$
* [Translation](Lean/LogRank/VineyardUniform.lean) permits any center $o$ of norm at most one and $g_i=c+P(z_i-o)$, with ordered coefficient arrays $P_m$. The first term can then be replaced by $\tfrac{891}{4}\theta^4\sum_m 4^m\|P_m\|^2$. The constant is independent of $d$, while the retention cost depends on $d$. [An unweighted version](Lean/LogRank/VineyardTranslated.lean) replaces it by $868\theta^4(d+1)^5\sum_m\|P_m\|^2$ when $(1+2\theta)^d\le4$.
* For exact affine outputs on $S$, [one matrix](Lean/LogRank/VineyardTrim.lean) of rank at most $r$ in the masked affine space serves every later polynomial and center. It preserves the linear part given by the derivative at $-o$. The remaining coefficient has squared norm at most $64\theta^2\sum_m4^m\|P_m\|^2$. The same matrix has squared row norms at most eight on a common subset of at least $N/4$ rows.
* [Vineyard.alternative](Lean/LogRank/VineyardAlternative.lean) uses a protocol bound or an actual subtable with these conclusions in both orientations. Each orientation selects its own rows. At stability exponent $a$, at most a fraction $2F/s^a$ of the columns are constant on its selected $S$, where $s\ge2$ is the subtable's 0/1 rank. The proof audit separates this route from the preceding asymptotic bounds. The estimates restrict the cost of representations. They do not produce a cheap representation or improve the general communication rate.


### Successive spectral windows

[BasinRun.rank_bound and BasinRun.unrestricted](Lean/LogRank/BasinRank.lean) give the following bound for every sufficiently large $r$ and all finite Boolean tables of ordinary real 0/1 matrix rank at most $r$.
$$
 \ln(D+1)\le \frac{16386}{\sqrt{29056000}}\sqrt{J\ln J}
 \le \frac{76}{25}\sqrt{J\ln J},\qquad J=2+\ln(r+1).
$$
The [coefficient](Lean/LogRank/BasinRunLeading.lean) is strictly below $3.04$. This improves a constant within the same asymptotic order. It leaves the polylogarithmic question unresolved.

* The [successive estimates](Lean/LogRank/BasinIter.lean) split off an output band, charge its derivatives to the weighted gradient, and use the [reversed operator](Lean/LogRank/BasinBlock.lean) on the remaining input. The threshold rises to the sixteenth power at each step. The [scale calculation](Lean/LogRank/BasinScale.lean) bounds the cumulative cost. Two such steps suffice for the [sharper bound](Lean/LogRank/BasinSharp.lean) when $L\ge 2^{6400}$ and $d\le L^{2048}$.
* The [same trajectory](Lean/LogRank/BrookFluxTravel.lean) and its two exact derivative identities now give the [inverse](Lean/LogRank/BasinTransfer.lean) at input scale $dL$, which can be proportional to $d^{1+1/2048}$ for large $d$. The [refit](Lean/LogRank/BasinRunFit.lean) uses $L=c$ for $c^{1000p}=B$, and the [squared radius](Lean/LogRank/BasinRunEnergy.lean) pays $c^{2009}$ per step.
* The [schedule](Lean/LogRank/BasinRunSchedule.lean) uses $32p$ steps at each precision from 6 through 169, fills out $7938p$ steps at 170, then uses 3760 steps at precision one. The [discrete theorem](Lean/LogRank/BasinRunDiscrete.lean) covers $r+1\le B^{14530012p}$ with cost at most $B^{16386}$. Its proof passes through the new inverse, the rank-dependent selection and the original deterministic protocol. The audit checks that the preceding inverse and final bounds do not enter.


### Continuous transport of the slots

[BrookRun.unrestricted](Lean/LogRank/BrookRank.lean) applies to every sufficiently large $r$ and all finite Boolean tables with ordinary real 0/1 matrix rank at most $r$. With $J=2+\ln(r+1)$ it gives
$$
 \ln(D+1)\le \frac{17828}{\sqrt{31314000}}\sqrt{J\ln J}
 \le 3.186\sqrt{J\ln J}.
$$
The exact coefficient occurs in the theorem `rank_bound`. The [rounding step](Lean/LogRank/BrookRunLeading.lean) bounds it strictly by $3.186$. This is still a subpolynomial bound on communication. The polylogarithmic conjecture remains open in this project.

* The [inverse](Lean/LogRank/BrookTransfer.lean) takes the short length $d=2k$ and a scale $L\ge 4$ with $2^{6400}d^3\le L^{32}$. Its full input scale is $dL$, which can now be chosen proportional to $d^{35/32}$. The [recovery](Lean/LogRank/BrookRunRecovery.lean) preserves values on all rows. It uses the earlier screening of physical length and total weight.
* Work in the eigenbasis of the weighted Hankel square. The [first diagonal](Lean/LogRank/BrookDial.lean) passes through the spectral bands continuously, ending at the identity. The [second diagonal](Lean/LogRank/BrookDialLift.lean) stays between $1/2$ and $1$ and contributes to the derivative estimate. For weighted multiplication $M$, write $E(x)=\exp_M(x)-1$. The [chart](Lean/LogRank/BrookChart.lean) is the unique positive-order solution of $K=W(x-E(K)+K)$. Its finite expansion and [inverse differential](Lean/LogRank/BrookResolveSum.lean) use the nilpotent ideal of positive words.
* In the [two-slot algebra](Lean/LogRank/BrookSplitFuse.lean) vary the input by $X_s=x+y+M(E(K_s(x)),E(K_s(y)))$. The [two boundaries](Lean/LogRank/BrookFluxPair.lean) give the square of the transformed input and the transformed old product. To compare them at fixed time $t$, the [finite algebra generated by the path](Lean/LogRank/BrookStreamBase.lean) lets us [integrate the marked linear forms](Lean/LogRank/BrookIntegral.lean) from $t$ to the endpoint. This yields [an exact change identity](Lean/LogRank/BrookIntegralChange.lean) and a [differential equation](Lean/LogRank/BrookIntegralDynamics.lean) for the same marks. The [lower endpoint term](Lean/LogRank/BrookFluxSource.lean) uses a composition of derivatives on a single input before pairing it with a second copy.
* [Reversing the marked chains](Lean/LogRank/BrookChainPrice.lean) controls the differential operator across separated bands. The [operator estimate](Lean/LogRank/BrookFire.lean), [source estimate](Lean/LogRank/BrookSource.lean) and [weighted maximum](Lean/LogRank/BrookPeak.lean) give [uniform control](Lean/LogRank/BrookPeakAll.lean) over the whole interval. The [readout comparison](Lean/LogRank/BrookRatesInverse.lean) converts this control back to the original tensor tests.
* The [fitting step](Lean/LogRank/BrookRunFit.lean) uses $L=c^{100}$ where $c^{1000p}=B$. The [squared radius](Lean/LogRank/BrookRunEnergy.lean) increases by at most $c^{2207}$ per step. The [schedule](Lean/LogRank/BrookRunSchedule.lean) uses $\lfloor2912p/100\rfloor$ steps at each precision from 6 through 184, fills out $7879p$ steps at 185, and ends with 3760 steps at precision one. The [protocol](Lean/LogRank/BrookRunDiscrete.lean) covers $r+1\le B^{15658288p}$ at cost at most $B^{17828}$. The proof audit checks the new inverse, both differential identities, recovery, rectangle extraction and deterministic protocol. It excludes use of the preceding final bounds and the separate structural competition theorem.


### A separate quadratic correction at each projection

[ArcRun.leading](Lean/LogRank/ArcRunLeading.lean) and its coefficient comparison give, for every sufficiently large $r$ and all finite Boolean tables of ordinary real 0/1 rank at most $r$,
$$
 \ln(D+1)\le \frac{24376}{\sqrt{42892000}}\sqrt{J\ln J},
 \qquad J=2+\ln(r+1),\qquad \frac{24376}{\sqrt{42892000}}<3.722.
$$
The order is still $\exp(O(\sqrt{J\ln J}))$ for communication. The proof does not establish the polylogarithmic conjecture or claim an optimal coefficient.

* The [inverse](Lean/LogRank/ArcInverse.lean) works with short word length $d=2k$, slot scale $L\ge4$ satisfying $L^2\ge2^{256}d$, and input damping $dL$. The previous proof took $L=d$. For large $d$, the new damping is of order $d^{3/2}$. [Recovery](Lean/LogRank/ArcRecovery.lean) supplies this inverse to the [two-cutoff construction](Lean/LogRank/ArcCap.lean) and retains the exact target on all input rows.
* Let $D_0$ be the positive diagonal word weight, $E$ its two-slot shuffle, and $M$ the weighted concatenation. At the [sharp spectral cutoff](Lean/LogRank/ArcBandFilter.lean) $G$, use $B_G=GM(G\otimes G)$ and the [modified slot](Lean/LogRank/ArcBase.lean) $K_G=D_0-\tfrac12 E B_G^\top$. [The change of coordinates](Lean/LogRank/ArcReadCompare.lean) is controlled in both directions. A [shared position](Lean/LogRank/ArcGateIdentity.lean) with two uncorrected first-order inputs now has zero coefficient when both are inside the cutoff.
* The corrections at nested cutoffs need not agree. [Taylor expansion](Lean/LogRank/ArcTaylorLift.lean) at the larger cutoff costs two extra marks per order. Their multiplier factors through $P\otimes P-G\otimes G$ for $G\le P$. At least one mark therefore lies in $P-G$, where the [fourth-moment estimate](Lean/LogRank/ArcMark.lean) allows a factor $\sqrt{d/m}$ in a test of $m$ marked positions. [Transport](Lean/LogRank/ArcTransport.lean) sums these terms at a fixed cost per original mark. [Joint tests](Lean/LogRank/ArcCouple.lean), [increments](Lean/LogRank/ArcRange.lean) and the [peak estimate](Lean/LogRank/ArcPeak.lean) then control the original square.
* In [one step](Lean/LogRank/ArcRunFit.lean) the scale after the observation is $c^{501}$ with $c^{1000p}=B$. The [squared radius](Lean/LogRank/ArcRunEnergy.lean) is bounded by $B^{390}(c^{3009})^t$. The [schedule](Lean/LogRank/ArcRunSchedule.lean) spends $\lfloor 2563p/120\rfloor$ stages at each precision from 6 to 252, then fills out $7955p$ stages at 253, followed by 3760 stages at precision one. The [protocol](Lean/LogRank/ArcRunDiscrete.lean) covers $r+1\le B^{21448850p}$ with cost at most $B^{24376}$. The audit traces the new proof through the actual recovery, rectangle and protocol and excludes the preceding inverse and final bounds.


### Separating word length and total letter weight

[ThinRun.leading](Lean/LogRank/ThinRunLeading.lean) gives, for all sufficiently large ordinary real rank bounds $r$ and all finite Boolean tables of bit rank at most $r$,
$$
  \ln(D+1)\le \frac{32760}{\sqrt{58360000}}\sqrt{J\ln J},
  \qquad J=2+\ln(r+1),\qquad \frac{32760}{\sqrt{58360000}}<4.289 .
$$
The estimate has the same asymptotic order as the preceding bound. Neither a proof of the conjecture nor a claim of optimality is intended.

* [Recovery with two cutoffs](Lean/LogRank/TraceCapRecovery.lean) retains length at most $2k$ and total letter weight at most $W$ in the short moment. The compressed projection only needs the [columns inside the weight threshold](Lean/LogRank/TraceCapColumns.lean). The [residual identity](Lean/LogRank/TraceCapResidual.lean) charges the union of the omitted tails once. Under the stated per-letter scaling, the output coefficients have weight at most $2W$ and recover the same values at **every** original point.
* Starting a stage with weight bound $G$, [use](Lean/LogRank/WeightTollScale.lean) $W=32768G$ and an extra multiplier $B^{w/(4G)}$ on a letter of weight $w$. In a word of weight greater than $W$ their product exceeds $B^{8192}$. The [weighted row energy](Lean/LogRank/WeightTollShift.lean) charges $B^{w/G}$ in amplitude. The charge at $65536G$ together with the multiplier fits inside the charge at $2G$. [During selection](Lean/LogRank/WeightTollPass.lean), fresh letters cost a factor at most $B$ in amplitude and the existing coordinates keep their previous weights.
* In [one step](Lean/LogRank/ThinRunStep.lean) the permitted total weight grows by a fixed factor of 65536, independent of $k$. For up to $7989p$ steps [the active alphabet](Lean/LogRank/ThinRunLetters.lean) has log base two at most $B^6$. The [schedule](Lean/LogRank/ThinRunSchedule.lean) uses $16p$ stages at each precision from 10 through 339, $2708p$ at 340 and 3760 at 1. [The protocol](Lean/LogRank/ThinRunDiscrete.lean) costs at most $B^{32760}$ for $r+1\le B^{29185712p}$ under the scale hypotheses. [Rounding](Lean/LogRank/ThinRunRound.lean) uses 29180000 in place of 29185712.


### Quadratic damping in the recovery step

[QuadraticScale.leading](Lean/LogRank/QuadraticScaleLeading.lean) proves that for every sufficiently large $r$ and every finite Boolean table with ordinary real 0/1 rank at most $r$,
$$
    \ln(D+1) \le \frac{41799}{\sqrt{68660000}} \sqrt{J\ln J},
    \qquad J=2+\ln(r+1),\qquad \frac{41799}{\sqrt{68660000}}<5.045 .
$$
This improves the coefficient in the preceding estimate on this branch. The growth order is unchanged. The proof does not give a polylogarithmic bound or claim priority.

* Give a word of length $i$ the diagonal weight $w_i=(i+1)^2/4^i$. The [weighted merge](Lean/LogRank/SobolevMerge.lean) has squared operator norm at most eight at **every** cutoff. For each split into lengths $i,j$ its nonzero entry is $w_{i+j}/(w_i w_j)$, at most one and at most $2((i+1)^{-2}+(j+1)^{-2})$. Prefix and suffix lengths [each index the splits injectively](Lean/LogRank/SobolevSplits.lean).
* [Filter the conjugated moment matrix](Lean/LogRank/SobolevKernel.lean) and return each probe to the original word coordinates. [Shared slots](Lean/LogRank/SobolevTerm.lean) then cost a constant per slot in the change estimate. The inverse weight $4^d$ occurs in the global measurement scale. At short length $d=2k$, [the inverse](Lean/LogRank/SobolevInverse.lean) uses input damping $d^2$ and a factor $d$ per occupied slot. The [interpolation](Lean/LogRank/SobolevInterpolation.lean) uses $16^{255}\le 252^{128}$. [Graded recovery](Lean/LogRank/LinearRecovery.lean) preserves every required evaluation.
* At precision $a$ the [integer price](Lean/LogRank/QuadraticScaleFitBudget.lean) drops by $\max(4,8a-18)$. The [schedule](Lean/LogRank/QuadraticScaleSchedule.lean) takes $16p$ stages at each level from 89 to 433, $1662p$ stages at 434 and 3760 stages at 1. The [discrete theorem](Lean/LogRank/QuadraticScaleDiscrete.lean) bounds $D$ by $B^{41799}$ under its scale hypotheses and $r+1\le B^{34333896p}$. The [rounding step](Lean/LogRank/QuadraticScaleRound.lean) replaces 34333896 by 34330000 before passing to arbitrary large ranks.


### Raising the required fraction of matches

[Precision.leading and Precision.coefficient](Lean/LogRank/PrecisionLeading.lean) prove for every sufficiently large rank bound $r$ and every finite Boolean table of ordinary real 0/1 rank at most $r$ that
$$
   \ln(D+1)\le\frac{45336}{\sqrt{52000000}}\sqrt{J\ln J},
   \qquad J=2+\ln(r+1),\qquad 45336/\sqrt{52000000}<6.287.
$$
The coefficient improves the previous proof on this branch. The threshold is very large and the order of growth still exceeds every fixed power of $\ln r$. No claim of optimality or priority is made.

* [Uniform contraction](Lean/LogRank/MatchScale.lean) holds for any $d\ge16$ and $N=t^d$ under [Room](Lean/LogRank/MatchScaleBounds.lean). For a list of rank at most $r'\le t^e$, the logarithmic retention cost is at most $N^6 t^{32}\ln(r'+1)$, the squared probe scale is $4N^4 t^{30}$, and the common support width is $2(r'+1)N^4 t^{30}$. The selected population and probe must work for every subsequent pair of test maps in the theorem. The cost exponents in $N$ tend to six and four as $d$ grows. The base threshold grows too.
* [The detector](Lean/LogRank/MatchScaleMatch.lean) requires $da$ matches among $(d+1)a$ selected positions. The full tensor length is $256(18^{d+1}4\cdot 2^d+1)da$. The [rank descent](Lean/LogRank/MatchScaleDescent.lean) pays the length multiplier in the initial sketch. The [independent tests](Lean/LogRank/MatchScaleStage.lean) reduce the rank cost at every further scale.
* In the protocol take $d=1920$ and $B=L^{120}$. At precision $a$ the choice $t=L^a$ gives $N=(B^a)^{16}$ and squared probe scale $4B^{64.25a}$. The [schedule](Lean/LogRank/PrecisionSchedule.lean) spends $43p$ stages at each $a=70,74,\ldots,466$, then $1508p$ at $470$ and $3760$ at $1$. The [integer bound](Lean/LogRank/PrecisionDiscrete.lean) is $D\le B^{45336}$ under the scale hypotheses and $r+1\le B^{26021392p}$. [Rounding](Lean/LogRank/PrecisionRound.lean) pays for a multiple of 120 before converting to the stated bound. The audit traces this through the graded inverse, the new detector, the common rectangle and the protocol on the original inputs.


### Certificates only on actual columns

With the same parameters $H,a,M,k$ as in the next section, [Pledge.alternative](Lean/LogRank/PledgeAlternative.lean) retains the bound $D\le(3a+1)H^2+3$ or the same limits of $M+2r$ Boolean targets and $(M+2r)r^{-a}$ actual row mass. Again the labels are chosen before the basis and targets afterwards. The hypothesis on an individual recovery in the second case is now **local on the actual inputs**.

* Except on a fraction at most $r^{-2m-8k-8}$ of the columns, each column has a choice of at most $k$ basis positions and one label. On all remaining columns with those same answers, that label agrees with the target. No selection rule, consistency between choices of label indices, or specification on missing binary words is required.
* Alternatively allow each certificate its **own** error set, and allow a set of columns with no certificate. Each of these sets separately may occupy up to a fraction $r^{-2m-10k-9}$ of the full column domain. [Padding the observations](Lean/LogRank/PledgeCode.lean) and [choosing one certificate per padded pattern](Lean/LogRank/PledgeUnion.lean) give the first guarantee.

[Every word on up to $2k$ positions](Lean/LogRank/PledgeMatching.lean) occurs outside the common exception set. Otherwise even two distinct slopes would agree on the missing word. Link two certificates when they admit cube extensions which differ only at one specified bit. [Connectivity](Lean/LogRank/PledgeBridge.lean) follows by induction on the number of common positions with opposite fixed answers. Realize a word that resolves one conflict, using at most the union of the two position sets. [Label differences across links](Lean/LogRank/PledgeAgrees.lean) are fixed by the slope test, even on different columns with frequent joint values. [One nonzero difference](Lean/LogRank/PledgeLabels.lean) forces a literal, and otherwise connectivity gives a common label. [Affine support separation](Lean/LogRank/PledgeCorrect.lean) and [counting](Lean/LogRank/PledgeEstimate.lean) finish the proof. The audit checks this route independently of the total selection argument.


### Short certificates for choosing arbitrary auxiliary labels

Write $H=1+\lfloor\log_2 R\rfloor$ (one at zero) and $a=8H(6m+24k+15)$ for nonnegative integers $m,k$. For any finite Boolean table of ordinary real bit rank at most $R$, [Oracle.alternative](Lean/LogRank/OracleAlternative.lean) gives
$$ D\le (3a+1)H^2+3 $$
or one actual subtable of rank $a\le r\le R$ with the following property **in both orientations**.

Choose $M\le r^m$ arbitrary Boolean functions on the columns, called labels. A single basis of actual rows can then be chosen. Let $b(y)$ denote the $r$ answers on column $y$. A rule on the full binary cube selects a label, and the final answer is that label evaluated at $y$. Require that at every cube point **some** set of at most $k$ coordinates fixes the selection. [Adaptive binary query trees](Lean/LogRank/OracleQuery.lean) of depth at most $k$ satisfy this condition. Each target can use its own rule and error positions.

Even allowing a fraction $r^{-2m-8k-8}$ of wrong answers, the total number of distinct Boolean targets in the span of the rows and $1$ that such rules recover is **at most $M+2r$**. The [fraction of actual row indices](Lean/LogRank/OracleVolume.lean) covered is at most $(M+2r)r^{-a}$. Each recovered target is a basis row, its complement, or a member of a [fixed list](Lean/LogRank/OracleList.lean) of at most one target per auxiliary label. If the labels themselves are in the affine row space, those candidates are labels themselves.

**Why the number of possible trees drops out.** Two real affine descriptions of the same target, each valid on a different large set, cannot have different slopes in a well-chosen additional bit. Otherwise that bit belongs to a [sum of two low-dimensional spaces and the constants](Lean/LogRank/LatchConflict.lean). Even with different error positions, [pruning a basis](Lean/LogRank/LatchErrors.lean) suffices to [control each dimension](Lean/LogRank/LatchKernel.lean). [Tail word counts](Lean/LogRank/LatchWords.lean) and [conditioning on the other probes](Lean/LogRank/LatchHead.lean) yield [one basis](Lean/LogRank/LatchBasis.lean) that [prevents these conflicts](Lean/LogRank/LatchExtend.lean).

For every coordinate, compare any two edges of the full cube parallel to that coordinate. The four endpoints need at most $4k$ other probes in total. Outside [rare joint label values](Lean/LogRank/OraclePairs.lean), [the two differences must agree](Lean/LogRank/OracleDifference.lean), even at different columns. [A nonzero difference forces a literal](Lean/LogRank/OracleCube.lean). If all differences vanish, a single fixed label suffices on the remaining columns. The affine support bound [corrects](Lean/LogRank/OracleDecision.lean) the exceptional columns in the literal case.

The choice of the basis can depend on the menu. This does not bound unrestricted protocols by the number of basis queries.


### Strict quarter accuracy with arbitrary real observations

[Braid's exact test](Lean/LogRank/BraidRules.lean) concerns scores in the affine row span. A separate estimate, [Glide.alternative](Lean/LogRank/GlideAlternative.lean), allows **any** specified real score spaces and a real approximation error. For ordinary bit rank at most $R$, $H=1+\lfloor\log_2 R\rfloor$ (one at zero) and $k\ge0$, either
$$ D\le (193+138k)H^2+3 $$
or one subtable of rank $64+46k\le r\le R$ has the following property in both orientations.

Choose up to $r^k$ spaces $W$ of real functions on the column domain $Y$, each of dimension at most $k+1$ and containing $1$. Each space fixes a [list](Lean/LogRank/GlideList.lean) of at most $r^{20(k+1)}$ Boolean functions. A single basis of actual rows can now be chosen for all spaces. Let $b(y)$ record any $k$ different basis rows in any order. Suppose a Boolean target $g$ in the span of $1$ and all rows satisfies
$$ |g(y)-v(y)-c(b(y))|\le\delta < 1/4 $$
except on a fraction strictly below $1/[8(r+1)^2(2r+2)^k]$, with $v\in W$ and $c$ preserving parallelograms on the binary cube. In particular [any real linear combination](Lean/LogRank/GlideGate.lean) of these bits is allowed.

* If the range of $c$ has diameter at most $1/2$, then $g$ belongs to the preassigned list for $W$.
* Otherwise $g$ is **exactly one selected row or its complement** on all columns.

[Pairs of strict halfspaces](Lean/LogRank/GlideWindows.lean) control the [three open intervals where rounding fails](Lean/LogRank/GlideIntervals.lean) on each counterfactual word. To test a parallelogram, use [six simultaneous words](Lean/LogRank/GlideSix.lean), two setting the rounding rule and four for the test itself. The sum of the four absolute errors is strictly below one. [Rounding](Lean/LogRank/GlidePin.lean) preserves an integer equality and [the cube law](Lean/LogRank/CubeDictator.lean) forces a literal. [Support separation](Lean/LogRank/GlideCorrect.lean) corrects the remaining exceptional columns. No endpoint claim at $1/4$ is needed. This leaves the general communication bound unchanged.


### Boolean affine programs on every word

Let $R$ bound the ordinary real bit rank, let $k\ge0$ and put $H=1+\lfloor\log_2 R\rfloor$ (one at zero). [Braid.alternative](Lean/LogRank/BraidAlternative.lean) gives
$$ D\le (321+230k)H^2+3 $$
or one actual subtable of rank $64+46k\le r\le R$ with [the following property](Lean/LogRank/BraidRules.lean) in **both** orientations.

Choose up to $r^k$ linear spaces $W$ of real functions on the columns $Y$, each containing $1$, of dimension at most $k+1$ and contained in the span of $1$ and the rows. There is **one basis of actual rows** such that for any $k$ distinct basis positions in any order, with response word $b(y)$, and any one of the spaces, all of the following hold. Put
$$ \eta = \frac{1}{8(r+1)^2[2(r+1)]^k}. $$

* If $u,v\in W$ and $uv$ is nonzero somewhere, then for every word $b$ at least $\eta |Y|$ columns have $b(y)=b$ and $u(y)v(y)\ne0$.
* Select an arbitrary $p_b\in W$ for each word. The actual output at $y$ is $p_{b(y)}(y)$. Distinct programs [disagree on at least a fraction](Lean/LogRank/BraidRead.lean) $\eta$ of the indices. If the actual output is outside $\{0,1\}$ on **fewer** than $\eta |Y|$ indices, then $p_b(y)\in\{0,1\}$ for **every** $b,y$, including all pairs never read together.
* In particular if $p_b(y)=v(y)+c(b)$ with $v\in W$, then under this error bound [one summand is constant](Lean/LogRank/BraidBoolean.lean). For $c(b)=\sum_j a_j b_j$ with any nonzero coefficient the [only possibilities](Lean/LogRank/BraidAxis.lean) are a single coefficient $+1$ with $v=0$, or a single coefficient $-1$ with $v=1$. All other coefficients vanish.

[Selection](Lean/LogRank/BraidSelect.lean) uses degree two. [Quadratic support](Lean/LogRank/BraidProduct.lean) gives mass at least $1/(r+1)^2$ for a nonzero product. Choose a [large sign quadrant](Lean/LogRank/BraidSplit.lean) and preserve its two directions by [one-sided approximations](Lean/LogRank/BraidGap.lean). This yields [at most $r^{40k+40}$ test sets per space](Lean/LogRank/BraidLibrary.lean). Counting [word failures](Lean/LogRank/BraidOrders.lean) and then selecting [a single basis](Lean/LogRank/BraidBasis.lean) finishes the proof. The final Boolean test applies the product statement to $p_b(p_b-1)$. The exceptional case is a restriction on high communication, whose impossibility in general remains open.


### A full basis, all sublists and disjoint representations

For $k\ge1$ and $H=1+\lfloor\log_2 R\rfloor$ (one at zero), [SpanList.alternative](Lean/LogRank/SpanListRealize.lean) applies to every finite Boolean matrix of real bit rank at most $R$. It gives either
$$ D\le (6+41k)H^2+3 $$
or one subtable on actual indices, of rank $5+41k\le r\le R$, satisfying the following in **each orientation**.

1. Specify up to $r^k$ maps of the columns to $\mathbb R^{k-1}$. For each map form the intersection of the convex hulls after deleting fewer than $|Y|/r$ indices. Each such intersection is nonempty.
2. A single [basis of actual rows](Lean/LogRank/SpanListMenu.lean) works for all these maps. Select any ordered $k$ distinct members, any word in $\{0,1\}^k$, any of the maps and any point in its intersection.
3. There are at least $r^{30k}$ pairwise disjoint subsets of the columns giving that word. Each has at most $k$ indices, and its images [represent the point](Lean/LogRank/SpanListSimplex.lean) as a positive convex combination of affinely independent images.

The basis may depend on the family of maps. The subsets may depend on all the subsequent choices. Disjointness within a collection concerns the input indices.

[Rank stability](Lean/LogRank/SpanListStep.lean) leaves at least a rank reciprocal of the indices at every step of a basis construction. Build a [branching family](Lean/LogRank/SpanListFamily.lean) of bases. If two choice sequences differ, some changed position also changes its output. This [bounds the number of preimages](Lean/LogRank/SpanListDraw.lean) of every fixed ordered sublist after fixing the other choices. Thus [one basis](Lean/LogRank/SpanListAvoid.lean) avoids all the exceptional tuples supplied by [Bracket.multiple](Lean/LogRank/BracketThick.lean) for the specified maps. Finally, [successive deletions](Lean/LogRank/SpanListPack.lean) and [the index count](Lean/LogRank/SpanListSupply.lean) give the stated multiplicity. The general upper bound on $D$ is unchanged.


### All binary words over a common convex region

Fix $k\ge1$. For any finite Boolean table of ordinary real bit rank at most $R$, put $H=1+\lfloor\log_2 R\rfloor$ with $H=1$ at zero. [Bracket.alternative](Lean/LogRank/BracketWide.lean) gives either
$$D\le(5+40k)H^2+3$$
or a single actual subtable of bit rank $4+40k\le r\le R$ with the following property in **both** orientations.

Choose any map from its columns to a real space of dimension less than $k$, and integers $k\le s\le r$, $0\le t\le k$. Let $C_s$ be the intersection of the convex hulls obtained after deleting fewer than $|Y|/s$ column indices. It is nonempty. Of all ordered $t$-tuples of rows, counted with replacement, at most a fraction $r^{-2k}$ fail the following test.

* For **every** word in $\{0,1\}^t$, take the columns giving precisely that word. Their images contain $C_s$ in their convex hull, even after deleting any number of column indices strictly less than
$$\frac{|Y|}{2s[2(64r+1)]^t}.$$
The deletion may depend on the tuple, the word and the point of the region. The exceptional tuples may depend on the column map.

[Bracket.multiple](Lean/LogRank/BracketThick.lean) charges the dimension and the word length additively in the exponent of the selected rank. The key is [a single family of inner subsets of all large halfspaces](Lean/LogRank/BracketUniversal.lean). A [ray subtraction](Lean/LogRank/BracketCover.lean) records a vanishing coordinate at each step. [Paired blocks](Lean/LogRank/FlipsSwap.lean) and a [trace count](Lean/LogRank/BracketProfiles.lean) remove the ambient cardinality from the cost of hitting all errors. Every inner subset then participates in the same [word count](Lean/LogRank/BracketRun.lean). This gives a constraint on the high-depth case. It does not exclude that case.


### Row differences, real fibers and the two convex hulls

For an arbitrary table of ordinary real bit rank at most $R$, put $H=1+\lfloor\log_2 R\rfloor$, with $H=1$ at zero. For each integer $k\ge1$, [Echo.alternative](Lean/LogRank/EchoGeometry.lean) gives either
$$D\le(5+8k)H^2+3$$
or a single subtable on actual inputs, of bit rank $2\le r\le R$, with at most $2^R$ indices on each side, satisfying **all** the following properties in **both orientations**. Let $X,Y$ be its index sets, $p_x\in\{0,1\}^Y$ its rows and $V$ their real linear span. Indices are counted with multiplicity.

* [Translation](Lean/LogRank/EchoShift.lean). For every nonzero $v\in\mathbb R^Y$, at most $r^{-3-8k}$ of the rows satisfy $p_x+v=p_j$ for some $j$.
* [Real fibers](Lean/LogRank/EchoFiber.lean). Choose any subspace $W\subseteq\mathbb R^Y$ of dimension at most $k$. Outside at most a fraction $r^{-k}$ of the rows,
$$ (p_x+W)\cap V\cap[0,1]^Y=\{p_x\}. $$
The allowed perturbation within $W$ may depend on the row and can be arbitrarily small.
* [Convex hulls](Lean/LogRank/EchoBoth.lean). Map the columns by any $u:Y\to\mathbb R^{k-1}$. Intersect the convex hulls of the images remaining after deletion of fewer than $|Y|/k$ indices. This region is [nonempty](Lean/LogRank/EchoCentre.lean). Outside a fraction at most $r^{-k}$ of the rows, **the entire region** is contained in the hull of the images of each bit separately, even after removing any $|Y|/(4k(r+1))$ or fewer columns. The exceptional rows may depend on $u$. The deletions can depend on the point, the row and the bit.

[Selection](Lean/LogRank/EchoSelect.lean) uses the actual protocol cost and the normalized rank inequalities at exponent $4+8k$. A nonzero linear support [occupies at least a rank reciprocal](Lean/LogRank/EchoSupport.lean). A translation forces all its starting rows to agree on that support. For arbitrary directions, the sign of a linear score [has few sample patterns](Lean/LogRank/EchoTags.lean). [Sampling the disagreements](Lean/LogRank/EchoClose.lean) followed by [exact rank cleanup](Lean/LogRank/EchoNoisy.lean) bounds even the set of rows admitting a nearly pure large halfspace. [Separation](Lean/LogRank/EchoCaps.lean) turns this into the robust hull assertion. These restrictions on hard tables leave open whether such tables can occur for superpolylogarithmic $k$.


### Continuous real readouts and the monograph's menu error

Let $f$ be a Boolean table with nonempty finite sides, ordinary real bit rank $r$ and $N$ distinct rows. The targets are exactly those rows in the sup norm. A [device](Lean/LogRank/ReadoutModel.lean) fixes positive output width $m$, input width $n$, $m+n\le b$, and real $m\times n$ matrices $L_y$ of operator norm at most $\sqrt a$. A row may choose any unit output vector $u$ and input vector $z$ in the unit ball with $\|L_yz\|\le1$ on every column. The device attains the real profile
$$
                     g(y)=(1-\langle u,L_yz\rangle)/2 .
$$
This full collection of real devices is generally infinite. We use the minimax error $W_j$ and the intrinsic advantage $\Gamma=W_1-W_\infty$ from [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336). Neither the devices nor their attainable sets need to be discretized.

**Quantitative competition.** For $a\ge16$, $b\ge2$ and positive integer $j$, let $t=W_j$, $g=\max(0,\ln N-\ln j)$ and $\beta=(1/2-t)^2(\ln a)/a$. Then $W_\infty=0$, $0\le t\le1/2$ and [Readout.capacity](Lean/LogRank/ReadoutLimit.lean) gives
$$
 \beta g^2\le 4r\ln(b+1),\qquad
 \beta g\le r\theta\beta+2\ln(1/\theta)\ln(b+1)
                  \quad(0<\theta\le1).
$$
[Readout.competition and Readout.protocol](Lean/LogRank/ReadoutIntrinsic.lean) convert the first inequality into a strict lower bound on $\Gamma$ and the second into an ordinary deterministic protocol when $t<1/2$. Its depth is at most $n_0+1$ whenever
$$
      n_0\ln 2\ge\ln j+1+2\ln(r+1)\ln(b+1)/\beta.
$$

[Readout.cube_competition](Lean/LogRank/ReadoutCube.lean) gives the example at each rank satisfying the displayed conditions. On the $r$ coordinate queries with a constant column, for $2k\le r$ and
$$
        1024a\ln(b+1)<r\ln a
$$
one has **$W_{2^k}>1/4$ and $\Gamma>1/4$**, while the table itself has $D\le\lceil\log_2(r+1)\rceil+1$. Thus the competition is intrinsic to these continuous readouts. General interaction can evade it. Conversely [Readout.upper_one](Lean/LogRank/ReadoutUpper.lean) gives $W_1=0$ on every table of bit rank at most $r$ for $ad\ge r+1$, $a\ge1$, $b\ge 2(3a)^d$ with integer $d$. With $2^k$ strategies and $k\le r$ it suffices that $ad\ge r-k+2$ at that same width, by [fixing basis columns](Lean/LogRank/ReadoutResidual.lean).

**Proof path.** A strict error bound produces a finite catalogue. [Readout.finite_cover](Lean/LogRank/ReadoutCatalog.lean) uses the monograph's closed-neighborhood covering theorem on that catalogue. A [large set of distinct rows](Lean/LogRank/ReadoutPick.lean) then shares a single device with positive margin. Each query to a separating basis has two branches. The [robust entropy bound](Lean/LogRank/PhotonRobust.lean) charges $\beta p(1-p)$ for a split in proportions $p,1-p$. [Two](Lean/LogRank/PhotonSeparator.lean) [sums](Lean/LogRank/PhotonCharge.lean) along that tree give the two inequalities. Taking a limit handles the actual infimum over all devices. The proof audit checks the dependence of both the intrinsic separation and protocol on the monograph's theorem.

For exact linear readout there are also two direct bounds. With widths $n,m$ and squared price $a\ge1$, [Photon.count_read](Lean/LogRank/PhotonProtocol.lean) gives $4\ln N/(1+\sqrt a)^2\le\ln(m+n+1)$. [Photon.Branch.width](Lean/LogRank/PhotonShatter.lean) gives $k\ln a\le4a\ln(m+n+1)$ if a full binary tree of depth $k$ queries columns, each column chosen after the earlier answers, and every path has a witnessing row. The [variable test bound](Lean/LogRank/PhotonAdaptive.lean) allows the two branches to use different recognition probabilities.


### Quadratic products, two subspaces and an actual protocol

Assume both sides are nonempty. Let $s$ be the ordinary real rank of the sign table $(-1)^f$. Write $h_X(j)$ for the dimension of the span of products of exactly $j$ sign columns and $h_Y(j)$ for the same quantity after transposition. Set
$$
 m_X=1+\binom{s}{2}-h_X(2),
 \qquad e_X=h_X(2)-s,\qquad e_Y=h_Y(2)-s .
$$

* [Rigid.clique_protocol](Lean/LogRank/RigidClique.lean) proves
  $$D(f)\le\lceil\log_2 s\rceil+\lfloor\sqrt{2m_X}\rfloor+2.$$
  The number of distinct Boolean columns is at most $2(1+(s-1)2^{\lfloor\sqrt{2m_X}\rfloor})$. [Quadratic duality](Lean/LogRank/RigidCliqueDual.lean) bounds the second layer of the opposite side by $m_X$. All members of its lower family are cliques in a graph with at most that many edges. [Peeling a low-degree vertex](Lean/LogRank/RigidGraph.lean) counts those cliques. [Two successive product spaces](Lean/LogRank/RigidCliqueRows.lean) distinguish a row from its opposite.
* [Layers.Split.reduction](Lean/LogRank/RigidSplit.lean) also separates at most $2s$ Boolean column types from a residual table of sign-table rank at most $2m_X$ and bit rank at most $2m_X+1$. Any protocol on the residual table can be used after one branch bit. In a basis of actual columns, let $t$ be the sign-table rank of those columns with at least $k$ nonzero coefficients. [Layers.Split.active_rank](Lean/LogRank/RigidSplitSupport.lean) gives $(k-1)t\le k m_X$.
* The [two increments](Lean/LogRank/RigidDichotomy.lean) obey $e_X+e_Y\le\binom{s-1}{2}$. Choose integers $L,N\ge0$ with $\binom{L}{2}+\binom{N}{2}+1\ge\binom{s-1}{2}$. One of the following alternatives holds **for all** $d\ge1$. The original table has the [common representation](Lean/LogRank/RigidCommon.lean) at price $c_L(d)$, or its transpose has one at price $c_N(d)$. Here $c$ is the binomial volume ratio defined below. The first widths are bounded by $B_L(d+1)+\max(s-L-1,0)$ and $B_L(d)+\max(s-L-1,0)$, and the other alternative uses $N$. A [link count](Lean/LogRank/RigidLink.lean) bounds later growth even when the first dimension exceeds the selected parameter. The increment condition [survives row restrictions](Lean/LogRank/RigidRestrict.lean), which lets the proof cover the whole table.

These bounds allow both quadratic increments to be large. They give no polylogarithmic upper bound in that regime.


### Width without a degree restriction, and rigidity at the worst first price

For the simultaneous linear readouts below, put $a\ge1$ for the squared norm allowance, $r$ for the rank bound on the ordinary real bit table, and $m$ for output width. [Shell.trade](Lean/LogRank/ShellTrade.lean) compares two bounds **without** any degree or polynomial restriction on the input or output vectors.

* If $d$ is an integer and $ad\ge r+1$, every table with a nonempty column set has such a readout with **both** widths at most $(3a)^d$. The proof uses the [volume estimate](Lean/LogRank/ShellUpper.lean) and [all-row construction](Lean/LogRank/LayersAll.lean).
* If $k\ge1$ is an integer and $80ka\le r$, the coordinate table with the extra zero column has bit rank exactly $r$ and **every** readout satisfies $m\ge (200a)^k$. This lower bound already holds for the rank of the output list, even if the input width is completely unrestricted. More generally, [shattering $r$ columns](Lean/LogRank/ShellTrade.lean) forces output rank at least $(5r/(2k))^k$ on the selected rows.

Consequently, for $1\le a\le r/80$, the logarithm of the worst required output width has order $(r/a)\ln(2a)$, by rounding the two exponents in opposite directions. This concerns a simultaneous representation, even for tables with short interactive protocols.

**Robust version.** On the $r$ coordinate queries suppose the mean square Euclidean error for each individual query is at most $\varepsilon^2$, averaged over the uniform cube. Inputs are in the unit ball and outputs are unit vectors. For $0\le\varepsilon\le1/2$, $a>0$, $1\le k\le r/2$, the rank lower bound $(5r/(2k))^k$ holds when $80ka\le(1-\varepsilon)^2 r$. For all $0\le\varepsilon<1$ it suffices that $80ka\le(1-\varepsilon)^3 r$. [Shell.noise_limit and Shell.noise_all](Lean/LogRank/ShellAccess.lean) use a [trace overlap](Lean/LogRank/ShellNoise.lean) and [positive Fourier coefficients](Lean/LogRank/ShellWeight.lean) whose sum is bounded by the output rank. The [even moment argument](Lean/LogRank/ShellMoment.lean) uses a [polynomial recurrence](Lean/LogRank/ShellPolynomial.lean) and its [Walsh expansion](Lean/LogRank/ShellKraw.lean).

**Which tables have the worst first price?** At an interior level $1\le d<r$, if no nonempty support is possible below $c_r(d)$ in the degree-constrained model below, the original table has at most $r+1$ distinct Boolean columns. [Layers.extremal_protocol](Lean/LogRank/LayersExtremal.lean) gives a correct protocol of depth at most $\lceil\log_2(r+1)\rceil+1$. Equality of the growth ratio forces [a full second layer](Lean/LogRank/RigidPriceGrowth.lean), so that [the square identities](Lean/LogRank/RigidPriceColumn.lean) leave only basis columns up to sign. The [bit rank bound](Lean/LogRank/RigidPriceBit.lean) excludes opposite pairs. [Layers.hard_discount](Lean/LogRank/LayersExtremal.lean) gives a strict improvement at each interior level for any table requiring greater depth. It does not give a uniform size for that improvement.


### The exact price for the first support and a width bound for every row

Write $V_j$ for the real span of all entrywise products of exactly $j$ sign columns, including repetitions, with $V_0$ spanned by the ones vector. Put $B_r(j)=\sum_{i=0}^j\binom ri$ and $c_r(j)=B_r(j+1)/B_r(j)$. Assume the column set is nonempty. Both results use ordinary real rank of the bit table, bounded by $r$.

**Exact threshold.** Ask for positive semidefinite matrices $E,O$ on the rows with columns in $V_{d+1},V_d$, respectively. Require $E\succeq D_y O D_y$ for every column sign diagonal $D_y$, $E_{ii}\le aO_{ii}$ for every row, and $O_{ii}>0$ on at least one row. [Layers.threshold](Lean/LogRank/LayersExact.lean) proves, for every $r,d\ge0$, that this is possible for every such table with a nonempty row set if and only if
$$
                    a\ge c_r(d).
$$
The [example of rank exactly $r$](Lean/LogRank/LayersSharpCube.lean) has the $r$ coordinate queries on the full binary cube and one constant zero bit column. [Layers.cube_trace](Lean/LogRank/LayersSharp.lean) proves a stronger trace inequality for that table by [Walsh translation](Lean/LogRank/LayersSharpFourier.lean) and a [weighted edge count](Lean/LogRank/LayersShadow.lean). The example has a short interactive protocol.

**All rows.** [Layers.full_read](Lean/LogRank/LayersAll.lean) constructs a single common linear representation for every row with squared price $c_r(d)$. Input and output widths are at most $\dim V_{d+1}$ and $\dim V_d$, hence at most $B_r(d+1)$ and $B_r(d)$. The inputs lie in the unit ball and the outputs are unit vectors. After removing a support and rescaling each row, the final coordinates need not remain in the stated polynomial spaces. The first assertion only claims optimality under its explicit space conditions.

1. [One lower family](Lean/LogRank/LayersBasis.lean) of subsets of $r$ indices gives the dimensions at all degrees by cumulative counts. [Counting incidences](Lean/LogRank/LayersCounts.lean) gives $\dim V_{d+1}\le c_r(d)\dim V_d$.
2. More generally let $U,V$ be any two subspaces with $U\ne0$ and $D_yU\subseteq V$ for every $y$. [Layers.support](Lean/LogRank/LayersSupport.lean) gives a nonempty support at price $\dim V/\dim U$. For **each** positive choice of row weights, [orthogonal projection](Lean/LogRank/LayersProjection.lean) makes the weighted traces exactly the two dimensions. Normalize the total trace, use [compactness](Lean/LogRank/LayersBox.lean) and [separate from the negative orthant](Lean/LogRank/LayersMinimax.lean) to make the inequality simultaneous on every row.
3. [Remove the positive support](Lean/LogRank/LayersGlue.lean) and repeat. The [two rank drops](Lean/LogRank/LayersDrop.lean) pay for both contributions in the direct sum. This proves the stated full-table bounds without a multiplicative charge for the number of pieces.

A separate [weighted basis lemma](Lean/LogRank/HaloDesign.lean) provides isotropic coordinates with every squared row length bounded by dimension, including rows of zero weight.


### Common linear maps for all column signs

For a Boolean table $f$ put $S_{iy}=(-1)^{f(i,y)}$. In [the model used here](Lean/LogRank/HaloRead.lean), a unit vector $u_i$ and an input $z_i$ of length at most one are fixed by the row. Each column has one real linear map $L_y$, of squared operator norm at most $a$, with $L_y z_i=S_{iy}u_i$ for **every** row. The widths are the input and output dimensions. This model imposes a simultaneous readout condition which an interactive protocol need not satisfy.

[Halo.amplify](Lean/LogRank/HaloAmplification.lean) applies to every table of ordinary real bit rank at most $r$ with a nonempty column type. For integer $d\ge1$ the inputs can be unit vectors, with price
$$
 a=\frac{(r+2)^d+r^d}{(r+2)^d-r^d}\le 1+r/d.
$$
The two widths are bounded by the dimensions of the spaces of products of $d$ and $d-1$ sign columns, respectively, with repetitions. For length $j$ the [square-free bound](Lean/LogRank/HaloDegree.lean) is $\sum_{i\le j,\ i\equiv j\bmod 2}\binom{r+1}{i}$. Each output coordinate is itself in the length $d-1$ space.

* The [initial kernel](Lean/LogRank/HaloSeed.lean) uses actual sign columns. For positive semidefinite kernels $E,O$, require $E-D_y O D_y\succeq0$ for each diagonal sign matrix $D_y$. The [product rule](Lean/LogRank/HaloFusion.lean) combines two pairs by the even and odd sums of entrywise products. Each residual becomes the exact entrywise product of the two old residuals. The [diagonal charges](Lean/LogRank/HaloRatio.lean) give the price, and [Gram factorization](Lean/LogRank/HaloFrame.lean) and [linear lifting](Lean/LogRank/HaloMap.lean) give actual maps on the full coordinate spaces.
* For $r$ independent bit queries on the full cube and unit input and output vectors of widths $n,m$, [Halo.cube_rms](Lean/LogRank/HaloCube.lean) gives $r(1-e)^2\le 2a\ln(2\min(n,m))$ for mean square vector error at most $e^2$ on each coordinate under uniform input, $0\le e\le1$, $a>0$. The proof also gives the [binary entropy cost for each coordinate](Lean/LogRank/HaloCubeEntropy.lean) by comparing [all even moments](Lean/LogRank/HaloCubeMean.lean). At exact unit price, $2^r\le 2\min(n,m)$. With exact readout and output Walsh degree at most $j$, [Halo.walsh_lower](Lean/LogRank/HaloWalsh.lean) gives $r-j\le a(j+1)$ even for inputs in the unit ball.

The coordinate query itself has a short protocol by sending the index. These obstructions concern the representation.


### Entropy growth on the actual spectrum of a hard XOR restriction

Let $G=\mathbb F_2^n$, let $f:G\to\{0,1\}$, and use the communication table $f(x+y)$. Write $r$ for any upper bound on its ordinary real 0/1 rank, $D(f)$ for deterministic binary communication depth, and $h=1+\lfloor\log_2 r\rfloor$ with $h=1$ at zero. For every integer $k\ge0$ put
$$
 b=(4(k+1)^2 4^k h+1)h .
$$

[Prism.rich](Lean/LogRank/PrismResult.lean) gives an affine restriction $g(x)=f(s+Ax)$ with $|\ker A|\le 2^b$ and $D(g)\ge D(f)-2b$. Its **actual** Fourier support $T$ in the zero-one encoding has size $t\le r$, exactly [the real rank](Lean/LogRank/PrismSpectrum.lean) of the new table. If nonempty, it satisfies both conclusions below, in nats.

* For $X$ uniform on $T$ and **every** independent $Y$ on $G$,
  $$(k+1)H(X\mid X+Y)\le 6172\big(\ln(2t)+H(Y)\big).$$
* For **every** nonempty $U\subseteq T$ and nonempty $B\subseteq G$,
  $$(k+1)|U|\ln\frac{|U||B|}{|U+B|}\le 6172\,t\ln(2t|B|).$$

[Prism.hard](Lean/LogRank/PrismResult.lean) also allows a first law supported on $T$ with each atom at most $1/u$ for $u>0$. The first inequality then has an extra factor $t/u$ on the right. In all these statements both laws can be specified after the entire branch has been chosen.

**All shifts.** [Prism.tree](Lean/LogRank/PrismTree.lean) bounds every path of an adaptive restriction tree by $b$ parity bits per player. At each stage [choose the map](Lean/LogRank/PrismStage.lean) before the shift. On every shift either the rank drops below half or [pointwise domination](Lean/LogRank/PrismWeight.lean) and concavity give the conclusion. This uses [containment](Lean/LogRank/PrismImage.lean) of the new spectrum, allowing cancellations. Each party can [send a coset](Lean/LogRank/PrismCoset.lean). Following a worst branch and [composing the maps](Lean/LogRank/PrismTrace.lean) gives the single affine restriction above. Zero rank and singleton groups are included.

Taking $k$ of order $\ln h$ costs only a polynomial in $h$ and forces the normalized entropy loss to tend to zero for growing rank bounds. This does not yet bound the depth on the expanding leaves or treat partial XOR tables with arbitrary private domains.


### Entropy of an additive observation and the Walsh case of the crossed test

All entropies here are in nats. Put $C_k=4(k+1)^2 4^k$ for a nonnegative integer $k$.

**Uniform choice of quotient.** For any law of $X$ on a finite binary vector space, [Fork.dispersion](Lean/LogRank/ForkUniform.lean) constructs one idempotent linear map $P$ with
$$
  \ln|\ker P|\le C_k H(X),\qquad
  H(PX\mid PX+Y)\le\frac{3086}{k+1}\big(H(X)+H(Y)\big).
$$
The same map works for every law of the independent summand $Y$, chosen **after** $P$. Neither law has to be uniform. The proof is finite, including zero masses. In the code the conditional entropy is written as the sum of the two marginal entropies minus the entropy of the sum.

* [Fork.Source.split](Lean/LogRank/ForkGap.lean) conserves conditional entropy between a sum and its first summand given the sum. For $d=2h-h_+$, the two child costs add to $2d$ plus an averaged conditional mutual information. [Fork.Source.low](Lean/LogRank/ForkCycle.lean) bounds the second child's cost above a common baseline using that information, [a conditional BSG estimate](Lean/LogRank/SpreadBSG.lean) and [the entropic inverse theorem](Lean/LogRank/SpreadInverse.lean).
* [Fork.propagate](Lean/LogRank/ForkRate.lean) sends the coefficient $u$ to $3084u/(3084+u)$. A [finite-dimensional entropy minimum](Lean/LogRank/ForkMinimum.lean) controls the dyadic sums. The [second minimization](Lean/LogRank/ForkTransfer.lean) can depend on the new law. Only the first noise is converted to [a linear projection](Lean/LogRank/ForkQuotient.lean).

**Ordinary matrix ranks.** On the full binary cube write $u_g(x)=\sqrt{p_x}(-1)^{x\cdot g}$. Let $r$ bound the [real rank of the orbit](Lean/LogRank/ForkLeft.lean) with rows $u_g$. [Fork.ranked](Lean/LogRank/ForkRanked.lean) chooses a linear image of logarithmic loss at most $C_k\ln r$. Average uniformly on this image. For any subsequent real $Q,c,f$ with
$$
 Q^\top c_g=u_g\otimes f_g,\qquad
 \mathbb E_g\|Q(u_g\otimes v)\|^2\le a\|v\|^2\quad\text{for every fixed }v,
$$
the mean squared norm of $f_g$ is at most $a\,(rt)^{3086/(k+1)}\mathbb E_g\|c_g\|^2$ for $t\ge1$ bounding the [real rank of the translate matrix](Lean/LogRank/ForkTranslate.lean) with entries $f(x+y)_l$ on the full cube. Rank zero gives zero output. The calculation uses [frequency merging](Lean/LogRank/ForkMerge.lean), [Parseval](Lean/LogRank/ForkFourier.lean) and a [sum over collision probabilities](Lean/LogRank/ForkCollision.lean).

These ranks are attached to a specific family of tests. An arbitrary low-rank Boolean communication table need not provide the full Walsh orbit. The result does not lower the unrestricted communication bound below.


### Varying the precision in the unrestricted rank bound

For every sufficiently large $r$, **all** finite Boolean tables of ordinary real 0/1 rank at most $r$ satisfy
$$
   \ln(D+1)\le\frac{63000}{\sqrt{69254400}}\sqrt{J\ln J},
   \qquad J=2+\ln(r+1).
$$
Here $D$ is minimum worst-case binary protocol depth. [Slope.leading and Slope.coefficient](Lean/LogRank/SlopeLeading.lean) give the bound and the comparison $63000/\sqrt{69254400}<7.571$. The coefficient improves on the earlier estimates **in this project**. The threshold is extremely large. The order remains the subpolynomial order of [Luo's approach](https://hexagonmath.org/pdf/2612.02635v1), and the polylogarithmic conjecture remains unresolved.

1. [Mark two copies](Lean/LogRank/DoubleMark.lean) of the same derivative positions in the energy estimate. This retains a squared falling factorial. [Geometric weights](Lean/LogRank/DoubleMarkStrong.lean) up to 128 per stage and [interpolation](Lean/LogRank/DoubleMarkStrongPrice.lean) give a stronger inverse estimate. With the original measurement tolerance $\varepsilon=\delta^4$, [the exact graded recovery](Lean/LogRank/DoubleStrongRecovery.lean) bounds the **square of the squared coefficient norm** by $2^{256k}(d+1)\delta^7$. It also changes the row scale by $(2k)^2$. [Slope.energy](Lean/LogRank/SlopeEnergy.lean) charges that change on each use.
2. Let $B=s^p$, $s\ge\max(2^{96},5000p)$. The [settings](Lean/LogRank/SlopeParams.lean) are available for every sufficiently large $p$, with $k=8000000p$ and $c^{1000}=s$. In stage $t$ the sampling base is $B^a$. The [refit](Lean/LogRank/SlopeFit.lean) with $\delta=B^{-(4a-1)}$ reduces the price exponent by $7a-3$. The [plan](Lean/LogRank/SlopeSchedule.lean) respects $96ap\le6720p+6t$ so that the probes fit within the growing radius. Use $16p$ stages each at $a=70,\ldots,469$, then $1600p$ at 470, then 3760 at 1. The total decrease is $17313600p+15040$. [The iteration](Lean/LogRank/SlopeIteration.lean) ends at exponent 10 without a common-column assumption.
3. If $r+1\le B^{34627200p}$, the [initial allowance](Lean/LogRank/SlopeInitial.lean) is sufficient. [Common rectangle extraction](Lean/LogRank/SlopeCut.lean) followed by [the actual protocol](Lean/LogRank/SlopeDiscrete.lean) gives $D\le B^{63000}$. This is the integer input to [Rollover.convert](Lean/LogRank/RolloverLeading.lean). The audit checks that the proof uses the new graded inverse, the full sampling and extraction chain and the two-sender protocol. It excludes the weaker recovery and earlier final bounds as dependencies.


### Extracting one common rectangle from row-dependent marks

Let $r$ bound ordinary real 0/1 rank, $D$ denote deterministic binary communication depth and put $J=2+\ln(r+1)$, $U=1+\ln(J/(1+\ln J))$. The following estimates include all finite Boolean tables, with no promises on neighborhoods or strategies.

* [Rollover.uniform](Lean/LogRank/RolloverProtocol.lean) gives $\ln(D+1)\le762\sqrt{JU}$ for every rank bound.
* [Rollover.corrected](Lean/LogRank/RolloverProtocol.lean) gives $\ln(D+1)\le(4800/\sqrt{382})\sqrt{J(U+128)}$. [Rollover.leading](Lean/LogRank/RolloverLeading.lean) permits replacing $U+128$ by $\ln J$ for all sufficiently large $r$. The coefficient is about 245.59. The order of growth of the bound on $D$ is unchanged.
* [Ribbon.discrete](Lean/LogRank/RibbonDiscrete.lean) proves the integer bound. For $k\ge4$, $s\ge\max(2^{96},5000k)$, $B=s^k$ and $r+1\le B^{191k}$ one has $D\le B^{4800}$.

**Common rectangle.** Suppose $16\le H\le L$, $r+1\le 2^H$, both sides are nonempty, and each row has its own set of at least a $2^{-q}$ fraction of the columns. For row vectors of squared norm at most $E$ in at most $2^L$ coordinates, require [a certificate](Lean/LogRank/LocalMaskCost.lean) for each marked cell only. In the centered features of that row, the certificate reads 1 on the row and 0 on every row of opposite color in that column. Its squared coefficient norm is at most $1+u$, with $u$ a positive integer. Put $d=2^{33}H^2u(E+1)$. Then [Beacon.masked](Lean/LogRank/BeaconMasked.lean) gives a single monochromatic rectangle with base-two logarithmic losses at most
$$
  40H(4+d(L+2)+q)+1 \quad\text{and}\quad 40H(q+2).
$$
The charge for sparsity adds to the feature cost. The argument keeps a common set of columns through [successive updates](Lean/LogRank/BeaconChain.lean), with [a weighted selection](Lean/LogRank/TandemAsym.lean) and [exact preimages](Lean/LogRank/ParcelStep.lean). No assumption that the initial sets intersect is needed.

**From rank alone.** In the [graded contraction step](Lean/LogRank/SharpCrossGrade.lean) a list of rank at most $r'\le N^e$ with $2^{8192(e+3)}\le N$ costs at most $1+N^8\ln(r'+1)$ in log retention, with amplitude $2N^3$ and support width $2(r'+1)N^6$. The [iteration](Lean/LogRank/RibbonIteration.lean) uses $N=B^{272}$ and $3k$ stages, saving $B^{32}$ in norm allowance at each stage. Before the final rescaling the squared row norm is at most $B^{4001}$. The [terminal extraction](Lean/LogRank/RibbonCut.lean) and [return to the original inputs](Lean/LogRank/RibbonBlocks.lean) give losses $B^{4791}+1$ and $B^{2265}+1$ on every restriction. The protocol proof charges both senders on one tree. The audit traces the new estimates through these steps and checks that they do not use the previous communication bounds or the monograph's cover theorem.


### Smaller constants for unrestricted deterministic communication

Let $J=2+\ln(r+1)$ and $U=1+\ln(J/(1+\ln J))$. All logarithms in this paragraph are natural. Each bound below holds on **every** finite Boolean table of ordinary real 0/1 rank at most $r$, including zero rank and empty input types. $D$ counts the total depth of a correct binary protocol, with the [original minimum](Lean/LogRank/Protocol.lean) taken over both choices of sender at every step.

| Result | Upper bound on $\ln(D+1)$ |
| --- | --- |
| [Refine.compare](Lean/LogRank/RefineCompare.lean) | $2885\sqrt{JU}$ |
| [Refine.uniform](Lean/LogRank/RefineResult.lean) | $2633\sqrt{J\ln J}$ |
| [Refine.corrected](Lean/LogRank/RefineLeading.lean) | $(72000/\sqrt{5756})\sqrt{J(U+128)}$ |
| [Refine.leading](Lean/LogRank/RefineLeading.lean), for all sufficiently large $r$ | $(72000/\sqrt{5756})\sqrt{J\ln J}$ |

The first row uses the same scale as the previous coefficient 8922. The final row has coefficient about 949.013. Its threshold is extremely large. Neither row changes the asymptotic order $\exp(O(\sqrt{J\ln J}))$ of the upper bound on $D$.

**Integer calculation.** For $k\ge1$, $s\ge\max(2^{96},5000k)$ and $B=s^k$, [Refine.discrete](Lean/LogRank/RefineDiscrete.lean) gives
$$
         r+1\le B^{2878k}\quad\Longrightarrow\quad D\le B^{72000}.
$$
* [Clipping](Lean/LogRank/RefineBlocks.lean) pays one bit on each side and provides a factorization with price at most $2\sqrt{r+1}$. The initial allowance $(B^{32})^{45k}$ covers it.
* [Iterate](Lean/LogRank/RefineIterate.lean) $45k$ times. A step uses $2k$ residual tests, [sampling](Lean/LogRank/RefinePass.lean) with base $B^{17}$ and [recovery](Lean/LogRank/RefineFit.lean) with tolerance $B^{-260}$ and dilations $s^{262},s^{132}$. Each step saves a factor $B^{32}$ in the norm allowance on the surviving entries, with exact sign differences on every row. The [row energy](Lean/LogRank/RefineEnergy.lean) is at most $B^{53000}$ at the end.
* The [spectral test](Lean/LogRank/RefineEnd.lean) and [removal of the exceptional entries](Lean/LogRank/RefineClip.lean) give one monochromatic rectangle on the original table with losses at most $B^{71800}+2$ and $B^{17493}+4$. This holds on every restriction. Summing the two [sender budgets](Lean/LogRank/AsymBits.lean) of one tree yields the displayed bound.
* [Neighboring rank caps](Lean/LogRank/RefineAllSharp.lean) with $s=\max(2^{96},5000k)$ give the uniform logarithmic correction. A [separate argument](Lean/LogRank/RefineRate.lean) verifies each coefficient strictly greater than $72000/\sqrt{5756}$ in the eventual estimate.

The dependency checks for these results include graded recovery, the crossed contraction estimate, the spectral test and the actual binary protocol. They also check that the listed earlier communication bounds and the monograph's closed-neighborhood cover theorem do not enter these proof terms. The direct monograph applications are identified separately below.


### Separate costs for the two parties

Use the original binary protocol tree on a finite 0/1 matrix of real rank at most $r$. Let $H=H(r)$ be its rank cap's bit length, with $H(0)=1$, and $N=1+\lfloor\sqrt H\rfloor$. Count the bits [sent](Lean/LogRank/AsymBitsBase.lean) by a party along a path and take the maximum over all paths, separately for each party.

**Unrestricted interaction.** Prescribe either party. [Asym.directional](Lean/LogRank/AsymFree.lean) gives a single correct tree on which that party sends at most $2^{1600010N}$ bits and the other sends at most $2^{1140010(H(N)+1)N}$ bits. The order is free. Changing which party has the smaller allowance can change the tree. In asymptotic terms these bounds are $\exp(O(\sqrt H))$ and $\exp(O(\sqrt H\log(2+H)))$. Their sum gives a weaker general upper bound than [StatePick.uniform](Lean/LogRank/StatePickResult.lean). Obtaining the smaller cost for both parties on one tree is open here.

**Monochromatic rectangles.** [Asym.sizes](Lean/LogRank/AsymSizes.lean) applies to every such nonempty table. For positive integers $n\le a\le mn$ with $2n+2\le 2^m$ and $r+1\le 2^{an}$, there is a monochromatic rectangle with row and column losses at most
$$
       2^{530000(a+m)},\qquad 2^{1140000mn},
$$
respectively. Loss means the negative base-two logarithm of the retained fraction. The [square-root choice](Lean/LogRank/AsymSquare.lean) takes $a=n=N$ and $m=H(N)+1$.

* The [number of norm reductions](Lean/LogRank/AsymFit.lean) is independent of the inner splitting parameter. Put $v=2^{512m}$ and $b=v^{\lceil a/m\rceil}$. Retention at each anchor is charged using $b$ for all $n$ steps. Only the [final radius and alphabet](Lean/LogRank/AsymRoom.lean) require the larger allowance $v^n$.
* The [spectral test](Lean/LogRank/AsymPick.lean) chooses the expensive side without charging that allowance to the opposite side. [Removing errors](Lean/LogRank/AsymClean.lean) uses a basis of at most $r+1$ error rows and loses at most one more bit on the expensive side. [Asym.Blocks.bits](Lean/LogRank/AsymBits.lean) applies the resulting bounds on every subtable and constructs a tree with separate costs.

**Growing change budgets.** Let $C_k(r)$ be the worst minimum depth at rank exactly $r$ with at most $k$ speaker changes as defined below. For every $r$ and $k\ge 1$, [Asym.uniform](Lean/LogRank/AsymUniform.lean) gives
$$
 C_k(r)\le 1+\mathrm{price}(k,r)\le
 2^{\lfloor H/k\rfloor+3500200(N+1140000k(H(H)+1))}.
$$
Here $\mathrm{price}$ is the minimum sum of message widths for a common schedule valid at every rank up to $r$. Only the small loss enters the [rank reduction](Lean/LogRank/AsymStripDrop.lean). The large loss must [fit in the next message](Lean/LogRank/AsymStrip.lean). [Rounding both budgets](Lean/LogRank/AsymCeil.lean) allows this at every $k$. [Asym.window](Lean/LogRank/AsymWindow.lean) also gives the smaller additive exponent $1600200N$ whenever $k\ge 2$ and $1140000(H(N)+1)N\le \lfloor H/k\rfloor+1$.

Together with [Asym.uniform_lower](Lean/LogRank/AsymUniform.lean), the finite bounds imply $\log_2 C_k(r)=(1+o(1))H/k$ for $1\le k=o(\sqrt{H/\log H})$. Indeed $r\ge 2\cdot17^k$ eventually, and the relative error is $O(k/\sqrt H+k^2\log(H)/H)$. This limiting observation follows on paper from the displayed estimates. The large constants make the estimates useful mainly as asymptotic results.

The [proof audit](Lean/Audit.lean) checks the new proof paths and separately excludes six earlier communication results and the monograph's closed-neighborhood cover theorem from the six listed endpoints. The new proof uses the project's [finite extraction](Lean/LogRank/Extraction.lean), the sign interpolation machinery and the spectral test. The separate two-message interpretation in terms of structural competition below uses the monograph directly.

### Exact rank exponent at a fixed number of speaker changes

Use the original [binary protocol tree](Lean/LogRank/Protocol.lean). Every internal node specifies which party sends the next bit. On a path count transitions between different senders. Take the maximum over paths, with no charge for the first sender. For $k\ge1$ let $C_k(r)$ be the least depth cap that works for **every** finite 0/1 table of ordinary real rank **exactly** $r$, with at most $k$ [speaker changes](Lean/LogRank/TurnsSwitch.lean). Each table may choose its own tree, with message lengths depending on the transcript.

[Turns.tree_exponent](Lean/LogRank/TurnsLimit.lean) proves for each fixed positive integer $k$ that
$$
       \lim_{r\to\infty}\frac{\ln C_k(r)}{\ln(r+1)}=\frac1k.
$$
The same exponent holds for [a single list of widths](Lean/LogRank/TurnsExponent.lean) common to all tables of rank at most $r$ and for [table-dependent widths and order](Lean/LogRank/TurnsFlexible.lean) at exact rank. In those two formulations the next speaker decodes after the last of $k$ messages. A [final bit](Lean/LogRank/TurnsSend.lean) makes the answer common. Conversely, [packing each run](Lean/LogRank/TurnsPad.lean) of bits into a message of length at most the tree depth leaves the final run to be evaluated locally by the decoder.

For $r\ge2\cdot17^k$ the [lower bound](Lean/LogRank/TurnsWorst.lean) is witnessed by a single symmetric table of exact rank $r$ whose unrestricted depth is at most $2H(r)+1$. Any tree with at most $k$ changes needs depth at least $(r+1)^{1/k}/16$. Starting from a table of rank one, a [step](Lean/LogRank/TurnsHardStep.lean) replaces $f$ by $(u,(i,x))\mapsto f(x,u_i)$. Fix a frequent first message and use a large projection of the surviving words at an address with a large surviving receiver fiber. This eliminates one message. [Identity submatrices](Lean/LogRank/TurnsHardRank.lean) and [padding](Lean/LogRank/TurnsHard.lean) ensure exact rank.

For the [upper bound](Lean/LogRank/TurnsStage.lean), take any single table of rank at most $r$ and unrestricted cost at most $d$. Let $m\ge0$, $b\ge1$ and $w$ be integers with
$$
       2b(d+1)\le w,\qquad H(r)\le w,\qquad rH(r)\le b^m w^2 .
$$
It has $m+2$ alternating messages with at most $4w$ bits in the first and $2^{101}w$ in each remaining message. The base case uses the two-message result below. For each further step, the first speaker uses a [cover](Lean/LogRank/TurnsBlocks.lean) with row price $w/(r+1)$. The [second speaker](Lean/LogRank/TurnsSecond.lean) finds, on every remaining column set, a block where the **entire column strip** has lower rank subject to [integer rounding](Lean/LogRank/TurnsArithmetic.lean). This uses the large rectangle guaranteed by the unrestricted protocol. The choice of column block and the first message of the smaller protocol are sent together.

The [asymptotic calculation](Lean/LogRank/TurnsRate.lean) takes $d=r^{o(1)}$ from the previously checked unrestricted bound. The constants in the power estimate depend on $k$ and the extra exponent. The limit gives no polylogarithmic upper bound when the number of changes grows with rank.

### Two messages from ordinary real rank

The [two-message model](Lean/LogRank/MailCore.lean) prescribes a first speaker. Alice sends a label computed from her row. Bob chooses a reply using that label and his column. Alice can then give the exact bit. Announcing this bit to Bob costs one further bit.

For any finite Boolean matrix of ordinary real rank at most $r$, put $H(r)=1+\lfloor\log_2 r\rfloor$ for positive $r$, $H(0)=1$, and $q=1+\lfloor\sqrt{rH(r)}\rfloor$.

* [Tile.both](Lean/LogRank/TileReply.lean) supplies a protocol with message lengths $3q,2^{101}q$ in each of the two prescribed orders. The encoders can differ between orders. This gives $O(\sqrt{r\log(2+r)}+1)$ total bits with one reply. The unrestricted depth bounds above are asymptotically smaller.
* [Tile.split](Lean/LogRank/TileReply.lean) gives the asymmetric pair $2a+H(r),2^{95}b$ whenever $H(a)\le b$ and $rH(a)\le ab$. In particular one may spend $O(\log r)$ bits first and $O(r\log\log r/\log r)$ on the reply for large $r$.
* [Mail.lower and Mail.mirror_lower](Lean/LogRank/MailLower.lean) give the opposite bounds. With the prescribed speaker, the square lookup of rank $\lfloor\sqrt r\rfloor^2$ requires at least $\lfloor\sqrt r\rfloor$ total bits in the two messages. A single symmetric table of rank at most $8n^2+3$ requires one message of length at least $n$ in either order. Both families have logarithmic unrestricted communication. The worst-case estimates differ by a square root of a logarithm.

**How the protocol finds structure.** For a real price $0<\tau\le1$, [select](Lean/LogRank/MailStable.lean) a row set maximizing log cardinality minus $\tau$ times the rank on those rows. It loses at most $\tau r$ in natural log mass. Any further restriction on which $t$ independent functions in its column span vanish costs at least $\tau t$ in log mass.

The selected row set works for **all** integer-valued functions in its real column span and **all** real centers. For any finite family of distinct such functions with mean squared distance at most $p>0$ from the center, [Tile.sturdy_points](Lean/LogRank/TileLocal.lean) bounds the log cardinality by
$$
  2^{93}(m+1)p/\tau\quad\text{when}\quad
  \tau\,\dim V\le2^{m+91}p.
$$
Here $V$ is the retained column span, $m$ a nonnegative integer. Set $p=1$ to bound the number of column patterns. [Covering the distinct rows](Lean/LogRank/Mail.lean) then supplies the two encoders.

**The counting argument.** The entropy argument takes inspiration from [Blackthorn on sums](https://hexagonmath.org/2612.03597v1). For background on weakly stable lattices see [Letwin, Reis and Rothvoss](https://arxiv.org/abs/2610.29238). The finite sum and lattice results used in this proof are proved inside the project.

1. [Dyad.sum_atom](Lean/LogRank/Dyad.lean) bounds atoms of a sum in a binary group in terms of the costs of all affine cosets, with an adjustable coefficient on subgroup size. The proof uses the [entropy inverse theorem](Lean/LogRank/SpreadInverse.lean) on conditional subset sums.
2. For the integer span $L$ of point differences, let $F_j(L)$ be the supremum of $n j\ln2-\ln v$ over independent $n$-tuples of volume $v$, including the empty tuple. If $P\le L$ maps into a subgroup $U$ modulo $2L$, [dividing dependent residues](Lean/LogRank/TileDifference.lean) gives $F_{j+1}(P)\le F_j(L)+\ln|U|$.
3. [One choice of subset](Lean/LogRank/TileChoose.lean) pays for every level using the sum of prices $2^{-j}F_{j+1}$. Each level uses [a different number of samples](Lean/LogRank/TileSchedule.lean). [Signed representatives](Lean/LogRank/TileDigits.lean) yield distinct points with a uniform norm bound. On summing the increments, the logarithm of the basis volume cancels the same charge in the [Euclidean volume bound](Lean/LogRank/TilePack.lean).
4. This proves [affine concentration](Lean/LogRank/TileCapture.lean) and [point counting](Lean/LogRank/TileCount.lean) in any weakly stable subgroup. [Applying concentration to projected coordinate vectors](Lean/LogRank/TileWidth.lean) bounds the smallest normalized volume in the integer-valued column space. The [dual step](Lean/LogRank/TileShort.lean) uses the integral kernel and orthogonal complement.

**Structural competition.** The [actual targets](Lean/LogRank/MailBookRows.lean) are the 0/1 row functions in the real sup norm. A strategy fixes an arbitrary encoder of columns into $2^b$ symbols. Each target may be decoded by a different real function of those symbols. By the monograph's [closed-neighborhood cover theorem](https://doi.org/10.5281/zenodo.25578336), [Mail.book](Lean/LogRank/MailBookCover.lean) gives $W_{2^a}=0$ if the two-message protocol of budgets $a,b$ exists, and $W_{2^a}=1/2$ otherwise. At equality the constant half decoder always works. The [upper and lower instances](Lean/LogRank/MailBook.lean) call both the rank results and the cover theorem. On the symmetric example with $a<n$ and $1\le b<n$, both orders have $W_\infty=0$ and $\Gamma=W_{2^a}=1/2$. At $b=0$ the gap is zero.

### Sharp budget after retaining a fixed fraction of each side

Put $H=H(r)=1+\lfloor\log_2 r\rfloor$ for $r>0$, $H(0)=1$, $T(r)=(r+1)H(r+1)^2$, and $\lambda=\log_2 3$. The common budget $k$ bounds the two log ranks of the masks and the squared norms of the factors, as in [ProductRate](Lean/LogRank/ProductRateObstruct.lean). A rectangle has loss at most $b$ if **each** side retains at least a $2^{-b}$ fraction. All ranks of Boolean tables are ordinary real 0/1 ranks.

[ChoiceLocal.fixedLoss](Lean/LogRank/ChoiceLocalFixed.lean) gives a worst-case budget of order
$$
  \Theta_b\!\left(r^{1/4}\sqrt{\log r}\right)
$$
at every fixed nonnegative integer loss $b$. The upper bound is exact realization of the entire table at $k\ge4$, $k^4\ge4T(r)$. The lower bound allows choosing the rectangle and **then** both masks and a real response with uniform signed error at most $1/2$. It holds even on examples with $D=O_b(H)$. The constants here depend on $b$.

* [ChoiceLocal.sharp](Lean/LogRank/ChoiceLocalSharp.lean) gives a single table for each $1024\le\ell\le\lfloor\log_2 r\rfloor$, with rank at most $r$ and rank bit length at least $H/16$. It defeats all choices with
$$
  2^\ell k^4\le T(r),\qquad b\le4(\ell/2048)^\lambda .
$$
  Its communication cost is between $4(\ell/2048)^\lambda$ and $6H+204(\ell/1024)^\lambda$. Set $\ell=2048(b+1)$ for fixed loss. In [ChoiceLocal.boundary](Lean/LogRank/ChoiceLocalBoundary.lean) the choice $\ell=2\lfloor\log_2 H\rfloor$ excludes $k^4\le r$ up to loss of order $(\log H)^\lambda$ when $\lfloor\log_2 H\rfloor\ge1024$.
* [ChoiceTree.subcritical](Lean/LogRank/ChoiceTreeSubcritical.lean) uses a simpler [cyclic address table of exact rank](Lean/LogRank/ChoiceLeafExact.lean) $2^{2s}(2^{2s}-1)$. For fixed integers $0\le4p<q$ and $\lfloor\log_2 r\rfloor\ge1024q$, one example works for **all** $k^q\le r^p$ and $b\le (H/(4096q))^\lambda$. Its communication cost is at most $205H^\lambda$. There is no matching general upper bound here for variable loss.

The sharper example starts from [the orthogonal bases construction](Lean/LogRank/ChoiceLocalLeaf.lean) at loss four. [Zero padding](Lean/LogRank/ChoiceLocalPad.lean) gives masks of nonconstant row norm. The [entropy charge](Lean/LogRank/ChoiceWeight.lean) tracks their surviving trace mass. [Centering and perturbation](Lean/LogRank/ChoiceVariance.lean) give the covariance estimate after the holes are removed. Both examples use the same [eight-way selector](Lean/LogRank/ChoiceCore.lean). At least [five branches on each side](Lean/LogRank/ChoiceProjection.lean) have sufficiently large projections. A common branch can be [selected on both sides](Lean/LogRank/ChoiceTreeInside.lean) by three uses of a mixing table. The [area estimate](Lean/LogRank/ChoiceMixArea.lean) supplies [mixing at loss $64\cdot3^h$](Lean/LogRank/ChoiceMix.lean) with [rank bit cost $O(2^h)$](Lean/LogRank/ChoiceTreeBuild.lean).

**Comparison with communication.** Let $D_*(r)$ denote the largest deterministic cost at rank at most $r$. Let $B_*(R,k)$ denote the worst minimum loss for the half-unit signed error test, and $E_*(R,k)$ its exact counterpart. The [maxima are attained](Lean/LogRank/ChoiceReverseMax.lean) for $k\ge1$. For any integer $b\ge0$ put
$$
 u=3\lfloor H(b)/2\rfloor(H+1),\qquad
 g=\max\{0,\lfloor(D_*(r)-4)/(H+1)\rfloor-H-12\}.
$$
If $\lfloor\log_2 R\rfloor\ge u+256$, $k\ge1$ and $2^{u+132}k^4\le R$, [ChoiceTree.reverse_tradeoff](Lean/LogRank/ChoiceReverse.lean) gives
$$
 \min\{b,g\}<B_*(R,k)\le E_*(R,k)\le D_*(R)+1.
$$
The [restriction](Lean/LogRank/ChoiceReverseInterval.lean) is fixed before the depth of the tree and the width of its leaves are chosen. Taking $b=r+1$ gives $D_*(r)\le(H+1)(B_*(R,k)+12+H)+3$. This compares different rank caps. No improvement to the general communication exponent follows from these lower bounds.

### What survives on every large rectangle

Measure a rectangle by the least integer loss $b\ge0$ for which each side retains a fraction at least $2^{-b}$. Write $M(f)$ for the least loss of a monochromatic rectangle of $f$. Ranks are ordinary real ranks of 0/1 matrices.

**Unconditional comparison.** Fix any nonempty finite Boolean table of rank $r_0$ and any integer $n\ge\max(8,H(r_0))$, where $H$ denotes bit length. In [the amplified table](Lean/LogRank/JointAddressAmplify.lean) the players supply $66n$ input positions of $f$ and, on each side, a word with $2^{66n}$ letters of $132n$ bits each. The $66n$ output bits form the common address. Output the inner product modulo two of the letters at that position. The new rank lies between $r_0^{66n}$ and $(8(r_0+1))^{66n}$.

* $B(f,n)$ is the [first loss](Lean/LogRank/JointAddressThresholds.lean) on the amplified table at which **either** test succeeds. One test allows an arbitrary real response with sup error at most $1/2$ on the whole retained sign table at product budget $2^{4n}$. The other allows a menu of $2^{2n}$ policies of budget $2^{2n}$ on that rectangle and asks for $W_{2^{2n}}\le1/2$. This includes equality of the infimum with the threshold, without assuming attainment. Both tests allow fresh masks after restriction. A half unit of signed error is a quarter on the 0/1 scale.
* A [menu target](Lean/LogRank/JointAddressMenuCore.lean) is the retained sign table on one pair of fixed outer words, zero outside those fibers. A policy fixes the masks. The response and its factors can change with the target. The [extension lemma](Lean/LogRank/JointAddressMenuExtend.lean) extends any policy on nonempty fibers without increasing rank, preserving feasibility of zero-extended responses in both directions.
* $E(f,n)$ is the first loss for [simultaneous exact success](Lean/LogRank/JointAddressLoss.lean). One actual policy of the smaller budget must realize the full restricted sign table and every target. Realizing the full table suffices because the two factors can be cut by indicators. The same rectangle passes the larger exact product test.

[JointAddress.interval](Lean/LogRank/JointAddressInterval.lean) gives
$$
 M(f)\le 2\lfloor B(f,n)/n\rfloor+134,\qquad
 B(f,n)\le E(f,n)\le 66n M(f).
$$
The [upper construction](Lean/LogRank/JointReturn.lean) keeps all selector inputs in a fixed monochromatic rectangle so one stored letter suffices.

For every nonempty $f$ of rank at most $r$, [JointAddress.measure](Lean/LogRank/JointAddressMeasure.lean) selects one nonempty restriction $g$ before $n$ is specified. For all $n\ge\max(8,H(r))$, with $H=H(r)$,
$$
 D(f)\le (H+1)(2\lfloor B(g,n)/n\rfloor+138+H)+3,\qquad
 E(g,n)\le 66n(D(f)+1).
$$
In particular [at $n=2H+8$](Lean/LogRank/JointAddressOnce.lean) the bound is $D(f)\le(H+1)(H+138)+3+B(g,n)$ and the amplified rank is at most $2^{(3+H)66n}$. There is no separate polynomial charge for the mask budget in this estimate. The restriction $g$ may be small. Bounding $B$ on some easy restriction does not bound the one selected here. The rank of the test table has increased. No smaller asymptotic general bound for $D$ follows yet.

**Where the estimates come from.**

1. Assume both colors occur on every rectangle of loss at most $2m+6$, $m\ge64$. On $s\ge66n$ copies retain any two sets at loss at most $nm$. Give each row word and each column word its own list of at most $2^{8n}$ guesses for the full address. [JointSelect.escape](Lean/LogRank/JointSelectEscape.lean) gives a pair missed by **both** lists. The lists may use the entire local word and both retained sets. There is no minority-frequency assumption. The proof [charges a mismatch by a factor of four](Lean/LogRank/JointSelectPower.lean). At each position either affordable letters realize the prescribed bit or a [large conditional weight](Lean/LogRank/JointSelect.lean) pays for a mismatch. Averaging over target strings gives the contradiction.
2. In each [large fiber](Lean/LogRank/JointAddressFibers.lean), [translations](Lean/LogRank/RelayCover.lean) cover the entire word space. Attach the translation number to the mask. [Transport](Lean/LogRank/JointAddressTransport.lean) preserves both the price and every pulled-back error by correcting the Walsh signs in the two factors. The [short lists](Lean/LogRank/JointAddressList.lean) are the positions at which conditional covariance tests fail. A [common position](Lean/LogRank/JointAddressPair.lean) defeats both masks. For menus the proof first tensors the members and then uses the monograph's [closed-cover theorem](Lean/LogRank/JointAddressMenuLower.lean). The [amplification theorem](Lean/LogRank/JointAddressForce.lean) includes a simultaneous lower bound on $W_j$ and the competition advantage, with $W_\infty=0$.
3. [JointAddress.separation](Lean/LogRank/JointAddressSeparation.lean) gives actual examples of unbounded rank with $D\le H^2$. For any fixed polynomial in $H$ as the mask budget and any fixed $\alpha<\log_2 3$, even loss $O(H^\alpha)$ is insufficient. The Lean statement uses integer powers $2^p<3^v$ for rational exponents $p/v$. On the displayed sequence $H=\Theta(h^3 2^h)$ and the excluded loss is $2h^2(h+1)3^h-1=\Theta(D)$. Here [even grid moments](Lean/LogRank/RelayGrid.lean) supply list avoidance directly. The examples satisfy the conjectured communication bound.

### Switching masks after the two addresses become known

Here we use the actual $W_j,W_\infty,\Gamma$ of [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336). The signed outputs carry the sup norm. The full proof dependencies of [SlotMenu.tradeoff](Lean/LogRank/SlotMenuTrade.lean) and [SlotMenu.exponential](Lean/LogRank/SlotMenuExponential.lean) include the book's closed-neighborhood covering theorem.

**What is fixed.** For $n\ge16$ put $L=2^{4n}$ and $m=2^{20}(\lfloor L/n\rfloor+1)$. In the address table below, reveal the pair of addresses $(p,q)$ and ask for the entire response function on the two remaining words, $F_{p,q}(u,v)=(-1)^{G(u_q,v_p)}$. A [policy](Lean/LogRank/SlotMenuCore.lean) is a pair of real unit-vector masks on the two word spaces, with both ranks at most $2^k$. Its feasible set consists of **all** real tables giving a twisted factorization at price $k$ with these masks. The factors, their dimension and the output may vary with the target. An approximating table may use every coordinate of both words. The menu is chosen before the addresses, its member afterwards. This models the cost of retaining a fixed library of features. It does not restrict a general interactive protocol to a finite library.

For $12n+2\le k\le L/2$ the following hold for the family of **all** such policies, with no assumption that the optimal menu is attained.

| Quantity | Bound |
| --- | --- |
| $W_\infty$ | $0$ |
| $\Gamma=W_1-W_\infty$ | at least $1/2$ |
| $W_j$ for $j\ge1$, $jk\le L$ | at least $1/2$ |
| $W_j$ for $jk\ge2^{26}L$ | $0$ |

In particular at $k=12n+2$, the bit count of one letter, $W_{2^{3n}}\ge1/2$ while $W_m=0$. Both the least positive menu size for error strictly below $1/2$ and the least positive menu size for zero error are of order $L/k$ throughout this range. A half unit here refers to **signed output** and corresponds to a quarter unit in 0/1 coordinates. The estimate does not assert an exact transition at the threshold.

* [SlotDual.robust](Lean/LogRank/SlotDualRobust.lean) uses a polar test built separately from the two signal factors and the two masks. [Expanding the test](Lean/LogRank/SlotDualExpand.lean) and [bounding both sets of coefficients](Lean/LogRank/SlotDualRead.lean) limits its sensitivity to a perturbation of sup norm $\epsilon$ by $\epsilon\sqrt d$, independent of the word lengths or factor dimensions. On the [original unsplit table](Lean/LogRank/SlotDualTable.lean), the lower bound below therefore survives arbitrary changes of each signed entry by up to $1/2$, with $2^{70}$ replaced by $2^{78}$.
* [Joining](Lean/LogRank/SlotMenuJoin.lean) any $j$ candidate policies by tensoring their masks costs at most $jk$ bits on each side. This contains the feasible outputs of each member, with no increase in the price of the final factors. When $jk\le L$ the list has a [common query](Lean/LogRank/SlotMenuWitness.lean) on which every member has error at least $3/4-t/(2L)$ simultaneously for every subsequent choice of factor price $t\ge0$. In particular this bound is at least $1/2$ for $t\le L/2$. [SlotMenu.selected](Lean/LogRank/SlotMenuClosed.lean) applies the finite closed-cover theorem to any proposed finite list. Taking the infimum across such lists proves the lower bound for the unrestricted family, including closure limits.
* For [exact coverage](Lean/LogRank/SlotMenuUpper.lean), store a group of letters of the first word as one coordinate vector and take a constant mask for the second word. This handles all queries whose selected first-word position lies in that group. The number of policies counts groups of positions.

These are bounds on the specified masks. They do not establish invariance under changes that allow the masks themselves to vary freely within one policy.

### Sharp cost of one pair of masks on the whole table

The product test has a sharp worst-case budget, even on examples with a short deterministic protocol. Write $H(r)=\mathrm{height}(r)$ and $B_r=(r+1)H(r+1)^2$. The common budget $k$ in [ProductRate.Cheap](Lean/LogRank/ProductRateObstruct.lean) limits both mask ranks to $2^k$ and limits each **squared** norm in the [twisted factorization](Lean/LogRank/PairBlockLift.lean) to $k$. Its final dimension can be any finite integer.

[SlotMix.sharp](Lean/LogRank/SlotMixSharp.lean) proves both inequalities below. All ranks of Boolean tables are over the reals with entries 0 and 1.

* Every finite table of rank at most $r$ passes for $k\ge4$ and $k^4\ge4B_r$.
* For **every** $r\ge\mathrm{SlotMix.limit}(16)$ there is a finite square table of rank $r_0\le r$ with $D\le6H(r_0)$ on which **every** $k$ with $2^{70}k^4\le B_r$ fails. Here the same table works for all these $k$ and all choices of both masks. The [integer interpolation](Lean/LogRank/SlotMixInterval.lean) only needs a first crossing of the rank budget.

Thus the maximum of the least global budget over tables of rank at most $r$ has order $\Theta(r^{1/4}\sqrt{\log r})$. The constants are verification bounds. [SlotMix.separate](Lean/LogRank/SlotMixSeparation.lean) also proves the quantifier distinction directly. For any fixed $A,p$ and any minimum rank, one table of at least that rank has, on **each** nonempty restriction, a rectangle retaining at least $2^{-6H(r_0)-1}$ on both sides where budget **one** suffices. On the whole table every budget through $A H(r_0)^p$ fails. The [criterion equivalent to log-rank](Lean/LogRank/ProductRateCriterion.lean) allows a new rectangle and new masks. This example satisfies that local requirement and leaves the conjecture open.

#### Construction and lower bound

1. [SlotTable](Lean/LogRank/SlotTable.lean) uses $m$ addresses and a small table $G$ on an alphabet. The two inputs are $(p,u)$ and $(q,v)$, where $u,v$ are words of length $m$. The output is $G(u_q,v_p)$. Send the addresses, one letter and the answer. With a Walsh alphabet of size $d$, [SlotMove.bound](Lean/LogRank/SlotMovePair.lean) gives a price of at least $\sqrt d\,(1-4(1+k)/m)$ for mask ranks at most $2^k$. [SlotMove.elementary](Lean/LogRank/SlotMoveExample.lean) gives rank at most $2^{4n+12}$, communication at most $4n+16$ and failure at every $k\le2^n$.
2. For the sharp order, [SlotBases](Lean/LogRank/SlotBases.lean) constructs two disjoint families of $t$ real mutually unbiased orthonormal bases in dimension $d=4t^2$ using binary fields. A letter is a basis and a vector within it. The [sign kernel](Lean/LogRank/SlotLetters.lean) is $\sqrt d\,\langle a_i,b_y\rangle$. The rank bound on the full Boolean input is $m^2d+1$ even though the alphabet has $td$ letters.
3. For an arbitrary unit mask of rank at most $2^k$, condition on letters one at a time. [SlotSmooth.bound](Lean/LogRank/SlotSmoothBound.lean) gives, per coordinate, a parent covariance root $R$ and conditional roots $T_z$ admitting approximations $V_zR$ with $V_z^\mathsf T V_z\preceq M I$. The sum over coordinates of the mean squared Frobenius errors is at most $m/M+4(1+k)/\ln M$ for $\ln M\ge4$. The proof uses a [Sylvester equation](Lean/LogRank/SlotSmoothOperator.lean) and a [spectral entropy estimate](Lean/LogRank/SlotSmoothPrice.lean). The chosen restrictions may repeat inputs. All averages count multiplicity under the source law of the pullback.
4. The centered projections $a_z a_z^\mathsf{T}-I/d$ from distinct bases are orthogonal in the Frobenius inner product. [SlotVariance.price](Lean/LogRank/SlotVariancePrice.lean) bounds the nuclear norm of their mean tensor product with $(V_zR)^\mathsf{T}(V_zR)$ by $M/\sqrt t$. [SlotPerturb.bound](Lean/LogRank/SlotPerturbBound.lean) pays for the change back to the actual roots. [One address pair](Lean/LogRank/SlotMixPick.lean) works on both sides.
5. On the selected inputs the sign twist, normalized by the number of cells, equals $\sqrt d\,UV^\mathsf{T}$. The rows of $U$ use the first party's signal vector and both masks, and $V$ uses the second party's signal and the same masks. Their [two covariances](Lean/LogRank/SlotMixDistance.lean) are close to the same product with $I/d$ in the signal factor. The [Powers–Størmer inequality](Lean/LogRank/SlotFidelityPowers.lean) and [polar factors](Lean/LogRank/SlotFidelity.lean) give $\|UV^\mathsf{T}\|_*\ge1-\|U^\mathsf{T}U-V^\mathsf{T}V\|_*/2$. This forces [price at least $3\sqrt d/4$](Lean/LogRank/SlotMixLower.lean). The [parameters](Lean/LogRank/SlotMixScale.lean) are $t=2^{4n}$, $M=2^n$ and $m=2^{20}(\lfloor t/n\rfloor+1)$ for $n\ge16$. The saving of a factor of $n$ in the number of addresses supplies the square root of the logarithm in the worst budget.

The lower bound is for this representation only. In particular, it does not bound the number of bits in a deterministic protocol from below by that price.

### Two estimates on the full table from ordinary real rank

Let $S_{iy}=1-2f(i,y)$, $r\ge\operatorname{rank}_{\mathbb R}(f)$ and $\Gamma=\sqrt{r+1}$. There are unit vectors $a_i,b_y$ in dimension at most $r+2$ with
$\langle a_i,b_y\rangle=S_{iy}/\Gamma$. In [RankDesign.chart_tight](Lean/LogRank/RankDesignChart.lean), maximize a column covariance determinant, use a rank-one perturbation to bound the leverage of **every** column, and complete the shorter side with one spare coordinate. [Weave.pair_chart](Lean/LogRank/WeavePowers.lean) handles the empty table as well. Put $P_{ix}=\langle a_i,a_x\rangle$ and $Q_{jy}=\langle b_j,b_y\rangle$.

**Powers.** For this same choice of $P,Q$, take any nonnegative integers $m,n$. The table on pairs of cells
$$
 C_{(i,j),(x,y)}=S_{iy}P_{ix}^{m}Q_{jy}^{n}
$$
has an exact inner-product factorization with both squared norms at most
$$
 \max\!\left\{4,\frac{2\Gamma}{\sqrt{(m+1)(n+1)}}\right\}.
$$
This is [Weave.whole](Lean/LogRank/WeaveWhole.lean). The two masks are generated by tensor powers of the original chart, of ranks at most $(r+2)^m$ and $(r+2)^n$. The factors of $C$ can depend on both degrees and have no dimension bound in this assertion.

For $\rho=(m+1)(n+1)/\Gamma^2\le1/4$, [Weave.UnitPair.low](Lean/LogRank/WeaveBalance.lean) gives the sharper price $(1+4\rho)/\sqrt{\rho}$. The [two sums of tensor words](Lean/LogRank/WeavePacket.lean) have respective multiplicities $(m+1,n)$ and $(m,n+1)$. Their inner product has the requested term and terms with extra crossings. On signs every pair of extra cross factors has known absolute value. The corrections at index $j$ involve the same problem with degrees reduced by $j$ and with the roles exchanged when $j$ is odd. [Strong induction](Lean/LogRank/WeavePeel.lean) pays for all corrections, including the change of norm budgets when swapping. For larger $\rho$, a [change of the cross amplitude](Lean/LogRank/WeaveDilate.lean) preserves both Grams exactly and restores $\rho=1/4$.

Consequently [Weave.uniform](Lean/LogRank/WeaveBudget.lean) gives the existing [ProductRate.Cheap](Lean/LogRank/ProductRateObstruct.lean) property on **every** finite input whenever
$$
 k\ge4,\qquad k^4\ge 4(r+1)\,\mathrm{height}(r+1)^2.
$$
The same $k$ bounds the two base-two log widths and the common squared-norm price. This is a structural estimate at $k=O((r+1)^{1/4}\sqrt{\log(r+2)})$. Substitution in [ProductRate.protocol](Lean/LogRank/ProductRateProtocol.lean) does not improve the general communication bound above. The sharp examples above rule out a polylogarithmic budget on the whole table.

**Exponential masks.** On the same chart write
$K_{ij,xy}=\exp(u(P_{ix}-1)+v(Q_{jy}-1))$.
For $u,v\ge0$ and $\theta^2(r+1)\le uv$, the matrix
$K_{ij,xy}\exp(\mathrm i\theta(S_{ij}-S_{xy}))$
and its second partial transpose are separable over the complex numbers, by [PhaseGram.signedWave_sep](Lean/LogRank/PhaseGramSigned.lean) and [PhaseGram.rank_separable](Lean/LogRank/PhaseGramRank.lean). At $\theta=\pi/2$ the two matrices have real entries $K_{ij,xy}S_{ij}S_{xy}$ and $K_{ij,xy}S_{iy}S_{xj}$ respectively. [PhaseGram.signed_finite](Lean/LogRank/PhaseGramSigned.lean) expresses the first as a finite nonnegative sum of outer products of $u_\ell\otimes v_\ell$ with themselves. Conjugating only $v_\ell$ gives the second with the same weights. Each local vector has sup norm at most one. The number of terms is at most one plus the real dimension of the ambient complex matrix space.

The proof starts with [four product vectors](Lean/LogRank/PhaseGramBernoulli.lean), multiplies the corresponding positive combinations entrywise and passes to the [closed separable cone](Lean/LogRank/PhaseGramClosed.lean). [Finite-dimensional convexity](Lean/LogRank/PhaseGramFinite.lean) gives the exact finite decomposition. The term bound depends on the input sizes, and the scale condition for full signs still grows with rank. No short protocol follows from separability alone.

### An exact trace norm test using only column selection

[SwapDual.claim_iff](Lean/LogRank/SwapDualExact.lean) gives the following one-sided formulation of the original conjecture. Write $H=H(r)$ for the bit length of the real rank cap of the bit matrix, with $H(0)=1$. The missing assertion is that some positive integers $K,p$ work uniformly with $h=K H^p$.

In **each** nonempty restriction, keep every row, choose at least a $2^{-h}$ fraction of the columns and write $S_{iy}=(-1)^{f(i,y)}$ on this subtable. Choose unit row vectors $a_i$, column vectors $B_y$ and unit labels $g_i$. The two vector spaces may be different and each has dimension at most $2^h$. Require
$$
 \langle B_y,a_i\rangle=S_{iy},\qquad \mathbb E_y B_yB_y^\mathsf T\preceq I.
$$
At a fraction at least $2^{-h}$ of the row anchors $x$, require the following inequality for **every** list of real vectors $v_i$ in any common finite dimension. Both norms are sums of singular values.
$$
 \left\|\sum_i (a_i-a_x)v_i^\mathsf T\right\|_*
 \le \sqrt{k}\left\|\sum_i a_i\big(v_i\otimes(g_i-g_x)\big)^\mathsf T\right\|_* .
$$
The equivalence fixes $k=2$. More generally, with $k\ge1$, $h\ge H$ and retained column fraction $2^{-b}$, [SwapDual.cost](Lean/LogRank/SwapDualLocal.lean) gives
$$
       D(f)\le 65{,}000{,}000\,h^5 k+(H+1)b.
$$
For the converse, a short protocol supplies a large rectangle. In its selected columns all rows in the rectangle have one pattern. [One extra coordinate](Lean/LogRank/SwapDualSwitch.lean) suffices to extend the calculation to **all** rows. Use $(1,0)$ on this class and $(0,a_i)$ outside. The two parts each cost one in the squared operator bound.

At fixed data and a fixed anchor, [SwapDual.all_iff](Lean/LogRank/SwapDualCriterion.lean) equates the inequality to existence of matrices $D_j$ satisfying
$$
 a_i-a_x=\sum_j(g_i-g_x)_j D_j^\mathsf T a_i,\qquad
                \sum_j D_jD_j^\mathsf T\preceq kI .
$$
The proof first uses scalar trace against vector weights in the signal space. [Hahn–Banach extension](Lean/LogRank/SwapDualExtend.lean) supplies a single linear functional on the whole rectangular matrix space. Its coefficient matrix gives the ordered readout. Conversely, [polar rotation](Lean/LogRank/SwapDualAll.lean) handles arbitrary dimensions without any loss. The [protocol](Lean/LogRank/SwapBasisProtocol.lean) uses a first block for $a$ and subsequent blocks for $g$. Centering $a_i$ produces a term with coordinates $\langle a_x,D_jv\rangle$. The [frame estimate](Lean/LogRank/SwapBasisCore.lean) pays for this term at every step.

Here are two ways to apply the test.

* When $g_i=a_i$, take $E_i v=v\otimes a_i$. It suffices to have a map $R$ with symmetric output and $E_i^\mathsf T R E_i=I$ for every row. [SwapBasis.Paired.solve](Lean/LogRank/SwapBasisSlices.lean) needs only $\|R^\mathsf T E_x\|^2\le k$ at the chosen anchor. The map may be chosen again at another anchor. No symmetry on its input is imposed.
* Above the depth bound, [persistence](Lean/LogRank/SwapDualSurvive.lean) gives a parent rectangle in which **every** further rectangle retaining at least $2^{-b}$ of each side fails in both orientations. For each permitted pair of data sets there, [SwapSignal.outside](Lean/LogRank/SwapSignalColumn.lean) gives, outside a fraction strictly below $2^{-h}$ of the anchors, weights with positive semidefinite gain $M=\sum_i(a_i-a_x)v_i^\mathsf T$ and test matrix $Z=\sum_i a_i(v_i\otimes(g_i-g_x))^\mathsf T$ such that $\operatorname{tr}M>\sqrt k\|Z\|_*$. Whenever $c,z$ read the same true sign column $y$ from the two lists, $c^\mathsf T Z(v\otimes z)=-S_{xy}c^\mathsf T Mv$ for all $v$. Consequently, for any list of these column readings $c_j,z_j$ with column indices $y_j$, and any $u_j$ with $\sum_j c_j u_j^\mathsf T\succeq I$, the [operator inequality](Lean/LogRank/SwapSignalMixed.lean) is
$$
  \left\|\sum_j S_{x y_j} c_j (u_j\otimes z_j)^\mathsf T\right\|_{\mathrm{op}}>\sqrt k .
$$
These conclusions still leave open how to meet the test at polylogarithmic cost on a large column set for arbitrary real-rank inputs.

### Ordered quadratic readouts and a fourth-moment condition

Let $H=H(r)$ be the bit length of the ordinary real rank cap, with $H(0)=1$. With $k\ge1$ and $b\ge0$ natural, [BlockFourth.cost](Lean/LogRank/BlockFourthLocal.lean) proves
$$
    D(f)\le 65{,}000{,}000\,H^5 k + (H+1)b
$$
under the following condition. In every nonempty restriction find a further rectangle retaining at least $2^{-b}$ of **each** side and choose either orientation. The signs $S_{iy}=(-1)^{f(i,y)}$ on it have a representation in a space of dimension $n\le 2^H$ with
$$
 S_{iy}=\langle a_i,B_y\rangle,\qquad \mathbb E_y B_y B_y^\mathsf T=I .
$$
Such [coordinates exist](Lean/LogRank/BlockMomentWhite.lean) in the real rank of the sign table. In these coordinates require a list of at most $\lfloor\sqrt k\rfloor$ arbitrary real matrices $E_j$ such that
$$
 \mathbb E_y(B_y^\mathsf T M B_y)^2\le k\|M\|_F^2
 \quad\text{whenever}\quad \langle M,E_j\rangle_F=0\quad\text{for all }j.
$$
[BlockFourth.claim_iff](Lean/LogRank/BlockFourthExact.lean) proves that the existence of natural constants $K,p\ge1$ allowing $b=k=K H^p$ uniformly is equivalent to the original conjecture. A short protocol gives a constant subrectangle for the easy implication. It is open here how to obtain this condition from rank alone.

The proof also yields two less restrictive tests on a given table.

* [BlockComm.protocol](Lean/LogRank/BlockCommProtocol.lean) and [bound_le](Lean/LogRank/BlockCommScale.lean) give the first term alone when **every** nonempty restriction has, in one orientation, unit $a_i$, $\mathbb E B_y B_y^\mathsf T\preceq I$, the same exact sign equation and dimension bound, and the following identity at at least $2^{-H}$ of the anchors $x$. For all rows $i$ and all input vectors $v$ it reads
$$
 \langle v,\Delta_i\rangle=\langle Rv,\Delta_i\rangle+
      \sum_j(\Delta_i)_j\langle D_jv,\Delta_i\rangle,\qquad
 \Delta_i=a_i-a_x,\qquad
 \|R\|_F^2\le k,\quad \sum_j D_jD_j^\mathsf T\preceq k I .
$$
The matrices can change with the anchor. Each use of the recursion keeps only the second factor. A joint bound on the indicated **order** of the matrix products controls the next list of inputs.
* [BlockMoment.protocol](Lean/LogRank/BlockMomentCost.lean) derives the identity from a signed third moment $T_x(v)=\mathbb E_y S_{xy}\langle v,B_y\rangle B_y B_y^\mathsf T$ in isotropic coordinates. For an arbitrary orthogonal projection $P$ it suffices that $\|T_x((I-P)v)\|_F^2\le k\|v\|^2$ and that the linear map $v\mapsto(\Delta_i^\mathsf T P T_x(v)P\Delta_i)_i$ have rank at most $k$. Indeed $\Delta_i^\mathsf T T_x(v)\Delta_i=-2\langle v,\Delta_i\rangle$ by the Boolean identity. Use the orthogonal projection $R$ onto the row space of that linear map. On $(I-R)v$ the ordered product $(I+P)T_x((I-R)v)(I-P)$ recovers the observed quadratic form. The symmetry of the three indices gives the [joint estimate](Lean/LogRank/BlockMomentAxis.lean). The fourth-moment assumption gives this test with $P$ projecting onto the span of $\mathbb E_y S_{xy}(B_y^\mathsf T E_j B_y)B_y$. The resulting [residual factors](Lean/LogRank/BlockFourthResidual.lean) through pairs of exceptional indices.

For the quantitative step use $s=H+1$ and a block of $m+1$ copies of $(\sqrt s,a_i)/\sqrt{s+1}$ with $m=32(s+1)k$. Averaging one tangent vector over the [orthogonal placements](Lean/LogRank/BlockTiltMore.lean) makes its squared cost at most $\|v\|^2/(16k)$ and keeps the same scalar multiplier for every direction. After $H+1$ blocks the [sum estimate](Lean/LogRank/BlockQuadEstimate.lean) bounds the mean squared cost by $1+n/2^H\le2$. Each successful anchor has at least half its columns with [exact witnesses](Lean/LogRank/BlockCommMark.lean) of squared norm at most eight. Their shared alphabet has log size at most $388 H^3 k$. This gives an actual input to the per-column protocol.

[Persistence](Lean/LogRank/BlockFourthSurvive.lean) gives a single nonempty parent rectangle above the displayed depth bound. All its subrectangles retaining $2^{-b}$ of both sides fail the ordered test in **both** orientations. The [fourth-moment violation](Lean/LogRank/BlockFourthObstruct.lean) there holds against every allowed exceptional list. The order of these restrictions matters. [BlockLimit.separation](Lean/LogRank/BlockLimitSeparation.lean) proves that the equality table of order $n$ has real bit rank $n$ and communication cost at most $H(n)+1$, yet even a **single** qualifying anchor on the whole table forces $n\le68k+1$. This rules out a direct whole-table assertion at polylogarithmic price.

### A two-thirds spectral test with independent choices of columns

The [exact criterion](Lean/LogRank/RootTableExact.lean) uses a common parent rectangle and tests all subsequent subrectangles. Its input is the ordinary real rank bound $r$ on the bit matrix. Fix a natural $k\ge\max(3072,H(r))$ and write $u=16k^2$.

* If $D(f)>(H(r)+1)(k+8\cdot256u^3+7+H(r))+3$, [RootTable.persistent](Lean/LogRank/RootTableSurvive.lean) finds nonempty row and column sets, up to injective relabelling. **Every** subrectangle retaining at least $2^{-k}$ of each of these sets has the obstruction below in both orientations. Each subrectangle and each orientation may have its own witnesses.
* [RootTable.Persistent.cost](Lean/LogRank/RootTableReverse.lean) gives $D(f)\ge k$ from any such parent rectangle. A shorter protocol would produce a monochromatic subrectangle of the required size. On a constant table a [one-dimensional replacement](Lean/LogRank/RootTableMonochrome.lean) violates the obstruction.
* [RootTable.claim_iff](Lean/LogRank/RootTableExact.lean) equates the original conjecture with the uniform exclusion of such parents for some $k=A H(r)^p$, where $A\ge3072$ and $p\ge1$ are natural constants. The forward proof uses the same original protocol on all pairs of subsets. The converse gives $D(f)\le16777237 k^7$. Uniform exclusion remains open.

Here is the [obstruction](Lean/LogRank/RootTablePanel.lean) in one orientation of a table on $X\times Y$. There are columns $T$ with $2|Y|\le2^u |T|$, an integer $j$ with $j+k\le u$, and a finite list of real vectors $z_y$. An [exact realization](Lean/LogRank/RootTableSignal.lean) uses unit vectors $b_i$ of span dimension at most $2^j$, vectors $d_i$ in the unit ball, and linear maps $A_x$ such that
$$
 \mathbb E_x A_x^\mathsf T A_x\preceq I,\qquad
 \langle A_xz_y,d_i\rangle=(-1)^{f(i,y)}\langle b_x,b_i\rangle
 \quad (y\in T,\ i,x\in X).
$$
Let $C=\mathbb E_{y\in T}z_yz_y^\mathsf T$, $R=C^{1/3}$ and $L=\operatorname{tr}R^2$. We have $L>k$. The set $T$ maximizes $\ln |T|-k\ln L$ among its own nonempty subsets, recomputing $C$ on each subset. [Low values](Lean/LogRank/RootTableFinish.lean) would supply the two lists of responses in the per-column rank criterion.

Use an eigenbasis of $C$ and write $a_i=R_{ii}$, $w_y=R^\dagger z_y$ in that basis. Take any finite nonempty family indexed by $x$ (the indices can be unrelated to $X$). Put $B_x=P_xP_x^\mathsf T\preceq Q_xQ_x^\mathsf T$. Choose $D$ with $DD^\mathsf T=\mathbb E_x B_x$. Require that $D^\mathsf Tz_y$ have **some** exact realization on $T$ at the increased allowance $j+k$. Suppose that for $s>0$, $c\ge0$, a natural $n$ and a real $\epsilon$,
$$
 \mathbb E_x\|Q_x^\mathsf Te_i\|^2\le1,\quad
 \mathbb E_x\|Q_x^\mathsf T R Q_x\|_F^2\le cL,\quad
 s\,\mathbb E_x\operatorname{tr}(R B_x)\le L,\quad
 6(1+n)\le \epsilon k,\quad 3\epsilon(1+c)\le 2^{-6}.
$$
Then **one** $x$ satisfies, for **every** nonempty $S\subseteq T$ with $|S|\ge2^{-n}|T|$ and every family $v_y$,
$$
 \mathbb E_{y\in S}\left[
 s^{-1}\|P_x^\mathsf T R(w_y-v_y)\|^2+\langle v_y,Rv_y\rangle
 \right]>\epsilon L .
$$
The stronger sufficient hypothesis $s\operatorname{tr}R\le L$ is also accepted by the Lean interface. All averages are uniform. Zero eigenvalues contribute zero.

The [subset estimate](Lean/LogRank/RootSelectRows.lean) allows unrelated sets $S_x$ even if they have empty intersection. It transfers small costs on them to full-set average cost at most $(2\epsilon+6(1+n)/k)L$. The proof uses a [weighted square-root distance](Lean/LogRank/RootSelectGap.lean) and [orthogonal projection](Lean/LogRank/RootSelectOptimal.lean). A [single matrix test](Lean/LogRank/RootPriceStep.lean) then bounds the next two-thirds trace by $L/4$. The [choice of $j$](Lean/LogRank/RootTableWindow.lean) and [near-optimality](Lean/LogRank/RootTableRigidity.lean) force a strict lower bound of $L/4$ for every replacement on the same $T$. These estimates require no positive lower bound on the nonzero eigenvalues.

### Two Gram matrices and a factorization on pairs of cells

Write $S_{iy}=(-1)^{f(i,y)}$ and let $k\ge\max(64,H(r))$. Choose any two lists of real unit vectors $b_i,a_y$ with span dimensions at most $2^k$. For a row pair $(i,j)$ and a column pair $(x,y)$ form the real matrix
$$
    C_{(i,j),(x,y)} = S_{iy}\,\langle b_i,b_x\rangle\,\langle a_j,a_y\rangle .
$$
The sign uses the **crossed** indices $i,y$. The [test](Lean/LogRank/ProductRateObstruct.lean) asks for such lists and a factorization $C_{(i,j),(x,y)}=\langle P_{ij},Q_{xy}\rangle$ with $\|P_{ij}\|^2,\|Q_{xy}\|^2\le k$. The factor space can have arbitrary finite dimension.

* One instance on the full table implies $D(f)\le20 k^{1411}$ by [ProductRate.protocol](Lean/LogRank/ProductRateProtocol.lean). The hypothesis passes to every restriction, with the same vectors.
* If each nonempty restriction has a further rectangle retaining at least $2^{-q}$ of each side on which the test passes, then $D(f)\le20 k^{1411}+(H(r)+1)q$ by [local_cost](Lean/LogRank/ProductRateLocal.lean). Above that depth [persist](Lean/LogRank/ProductRateProtocol.lean) rules out the test on **every** such rectangle inside a common hard restriction.
* [ProductRate.claim_iff](Lean/LogRank/ProductRateCriterion.lean) gives exactly the original log-rank conjecture when the **rectangle** version with $q=k=A H(r)^p$ is required uniformly, for some fixed natural $A\ge64,p\ge1$. A protocol yields a monochromatic rectangle with both factors one-dimensional. The proof leaves open the existence of suitable lists and a factorization with polylogarithmic cost for every input.

#### How the fixed product is used

1. [One optimization](Lean/LogRank/JointPickMax.lean) chooses the sets and the minority color together. It maximizes the log area less a multiple of each covariance entropy and a multiple of the logarithm of the color density plus a positive offset. The tangent to the logarithm gives a linear cost. [This cost cancels](Lean/LogRank/JointPickTilt.lean) in the entropy comparison between a subset and its complement. On the [selected rectangle](Lean/LogRank/JointPickResult.lean) the density $p$ is positive, and on any further rectangle retaining a $2^{-1000k}$ fraction of each side that density is at least $(1-k^{-400})p$. All quadratic measurements of operator norm at most one on either vector list change in mean by at most $k^{-400}$ under the corresponding one-sided restrictions.
2. [Dyadic spectral selection](Lean/LogRank/PairBandSelect.lean) retains energy at least $1/(2(k+1))$ on each side. Let $u_y,v_i$ be the retained column and row data, with covariance bounds $aI,bI$ respectively. For the minority indicator $F$, use $g=F$ or $g=F-p$. Form blocks $W_{iy}=g_{iy}(Q_i u_y)(P_y v_i)^\mathsf{T}$ with orthogonal projections. Denote by $E$ the mean squared Frobenius norm of a block and by $T$ the mean over $i,x$ of the squared Frobenius norm of $\mathbb E_y W_{iy}W_{xy}^\mathsf{T}$. The [band inverse](Lean/LogRank/PairBandInverse.lean) and the [original factorization](Lean/LogRank/PairBlockLift.lean) give
$$
             abE^3\le4(k+1)^2T .
$$
3. For $p\ge k^{-30}$ use the [centered moment](Lean/LogRank/PairEstimateDense.lean). For $p\le k^{-30}$ keep the indicator and [cut locally](Lean/LogRank/PairBandLocal.lean) in each neighborhood. The calculation for a rare color uses the following [two-sample inequality](Lean/LogRank/PairMomentExchange.lean). Fix two projected lists $u_y',u_y''$, weights $g_y\ge0$ and real $h_y$. With $L(u)=\mathbb E_{y,z}g_yg_zh_y^2\langle u_y,u_z\rangle^2$ under independent draws,
$$
   2\|\mathbb E_y g_y h_y u_y'(u_y'')^\mathsf{T}\|_F^2
              \le L(u')+L(u'').
$$
Here $g_y=F_{iy}F_{xy}$ and $h_y=\langle P_yv_i,P_yv_x\rangle$. The squared coefficient is on one of the two samples, so [averaging the input side](Lean/LogRank/PairEstimateFee.lean) gives $\mathbb E_{i,x,y}g_y h_y^2\le 4bp^2$. The [other side](Lean/LogRank/PairEstimateSparsePower.lean) uses the overlap of two actual neighborhoods. It retains one more factor of $p$.
4. Both cases give $T\le abp^3 k^{-20}$ and [energy](Lean/LogRank/PairCutFloor.lean) $E\ge p/(256(k+1)^2)$. These are [incompatible](Lean/LogRank/ProductRateSeparate.lean) with the interpolation bound. The proof does not charge the number of distinct inputs. The exponent $1411$ is a verification bound, with no optimality claim.

### Paying for each column's responses

[ColumnCost.run](Lean/LogRank/ColumnCostThreshold.lean) gives an upper bound of $8192u^4$ bits, for $u\ge\max(8,H(r))$, under the following test on **each nonempty restriction**. Either orientation may be used. On the oriented table $f$ with row set $X$ and column set $Y$ use arbitrary finite-dimensional real vectors $z_i$ of norm at most one. Give each column $y$ a matrix of responses
$$
      M_y[x,i]=\langle w_{xy},z_i\rangle.
$$
On a fraction at least $2^{-u}$ of **all cells** $(x,y)$ require $\|w_{xy}\|^2\le u$, $M_y[x,x]\ge1$, and $M_y[x,i]=0$ whenever $f(i,y)\ne f(x,y)$. Other responses may have either sign. The arithmetic mean over $y$ of $\operatorname{rank}M_y$ must be at most $2^{u+1}$. There is no bound on the dimension of $z$, the rank of the concatenation, or the number of choices of $w_{xy}$ in a column. Unused vectors can be set to zero.

* [Two readouts](Lean/LogRank/ColumnCostRelative.lean) suffice. Suppose $R_y[x,i]=\langle a_{xy},c_i\rangle$ and $V_y[x,i]=\langle b_{xy},v_i\rangle=(-1)^{f(i,y)}R_y[x,i]$. Require $\|c_i\|^2+\|v_i\|^2\le2$ everywhere, with $\|a_{xy}\|^2+\|b_{xy}\|^2\le 2u$ and $R_y[x,x]\ge1$ on the marked cells. The average rank of $R_y$ must be at most $2^u$. This holds, for example, if just one feature space has dimension at most $2^u$. In fact the two ranks coincide. Concatenating the vectors with the sign at the anchor and dividing by $\sqrt 2$ cuts $R_y$ to its two same-answer blocks.
* [The two equivalences](Lean/LogRank/ColumnCostCriterion.lean) show that taking $u=A H(r)^p$ in either test for all rank caps and tables is equivalent to the original log-rank conjecture. A large monochromatic rectangle supplies the reverse implication with one real coordinate on each side. The missing step is to exhibit such certificates uniformly with polylogarithmic cost.
* [The quantitative version](Lean/LogRank/ColumnCostProtocol.lean) permits different parameters on every restriction. Replace $2^{-u},u,2^{u+1}$ by $2^{-q},k,2^d$ respectively. Take $r\le a4^j+1$, $a,k\ge1$, $n\ge q+3$, $2^n\ge 2a$. If
$$
 q+1+128(n+2)k\big(H(k)+9+q+n+d\big)\le 8p,
$$
the cost is at most $(H(r)+1)(8p+7+H(r))+200000(2^j-1)+3$. Above that cost there is one subtable ruling out all such parameters in both orientations.

The [rank reduction](Lean/LogRank/ColumnCostRank.lean) projects each test vector onto the span of the data without changing any response. Let $A_y$ project onto the span of the projected test vectors in column $y$. Its trace is at most $\operatorname{rank} M_y$. [Compression](Lean/LogRank/ColumnCostLoss.lean) takes a spectral cutoff of $\sum_y A_y^\mathsf{T}A_y$. On every individual row, at most a fraction $1/(4\cdot2^{q+1}\cdot2\cdot2^n)$ of columns can have squared projected-away response energy above $1/(16k)$. The same proof allows arbitrary matrices $A_y$ when each test is $A_y^\mathsf{T}v$ with both squared norms at most $k$ and the corresponding trace budget. The [order of choices](Lean/LogRank/ColumnCostBalance.lean) matters. First project, then make the entropy selection on the projected features, then pick one column. [Trimming both answer sets](Lean/LogRank/ColumnCostClash.lean) costs a factor of two. The residual on every surviving opposite answer has [one common factorization](Lean/LogRank/ColumnCostTest.lean) even when all the witnesses vary.

### Selecting rows by the entropy of a covariance matrix

[StatePick.uniform](Lean/LogRank/StatePickResult.lean) applies to all finite Boolean tables. For $J=2+\ln(1+r)$ and $M=\sqrt{J(1+\ln(J/(1+\ln J)))}$ it gives $D\le \exp(8922M)$. This improves the explicit coefficient in the estimate below. The asymptotic order is unchanged.

Here is the general test used in the proof. For data $Z$ with row lengths at most one, put $Z_S=Z[S,:]/\sqrt{|S|}$, $A_S=Z_S^\mathsf{T}Z_S$ and $\mathcal H_S=-\sum_i\lambda_i(A_S)\ln\lambda_i(A_S)$ with $0\ln0=0$. The trace may be less than one. For integers $k\ge1$, $n,h\ge0$ and nonempty $S$ with $\mathcal H_S\le h+1$, [choose_set](Lean/LogRank/StatePickTrial.lean) retains $T\subseteq S$ satisfying

$$
  |S|\le 2^{128(1+n)k(h+1)} |T|.
$$

For **all** $A,B\subseteq T$ of relative size at least $2^{-n}$ and **all** real matrices $L$ of compatible width and squared Frobenius norm at most $k$, even chosen after seeing $A,B$,
$$
   \big|\|LZ_A^\mathsf{T}\|_*-\|LZ_B^\mathsf{T}\|_*\big|\le 1/4 .
$$
[View.lower](Lean/LogRank/StatePickPrice.lean) makes $\operatorname{rank}Z\le 2^h$ sufficient for the entropy condition. The [selection](Lean/LogRank/StatePickChoice.lean) maximizes $\ln |T|-64(1+n)k\,\mathcal H_T$. The [scalar inequality](Lean/LogRank/StatePickScalar.lean), [overlaps of orthogonal bases](Lean/LogRank/StatePickOverlap.lean) and [mixture inequality](Lean/LogRank/StatePickMixture.lean) bound the squared Frobenius distance to $\sqrt{A_T}$ for every [conditional square root](Lean/LogRank/StatePickStability.lean). The [test](Lean/LogRank/StatePickTest.lean) uses the identity $\|LZ_A^\mathsf{T}\|_*=\|L\sqrt{A_A}\|_*$. This is the finite entropy selection method used also in the independent-pair argument. It allows singular covariances.

[StatePick.protocol](Lean/LogRank/StatePickRule.lean) gives a deterministic protocol when every nonempty restriction passes the following test in either orientation. For $a\ge1$, $r\le a4^j+1$, use common outer budgets $p,j,a$.
* Designate a $2^{-d}$ fraction or more of the rows. Mark a fraction at least $2^{-q}$ of the columns in each designated row. Require $\mathcal H_S\le h+1$ on the designated rows, $q+2\le n$, $2a\le 2^n$, $q\le8p$ and $d+128(1+n)k(h+1)\le 8p$.
* Given a column and one answer, take any nonempty group of marked rows with this answer and any nonempty group with the opposite answer. Some test $L$ as above must give a strictly larger nuclear norm on the first group, with gap greater than $1/4$. The [error factor](Lean/LogRank/StatePickLeak.lean) on the opposite group may have arbitrary rank.
* The cost is at most $(H(r)+1)(8p+7+H(r))+200000(2^j-1)+3$ with $H(r)=1+\lfloor\log_2 r\rfloor$ for $r>0$ and $H(0)=1$. The [conflict](Lean/LogRank/StatePickConflict.lean) uses a single balanced restriction from the exact rank descent.

For the unconditional bound, [the Gaussian kernel](Lean/LogRank/StatePickGaussian.lean) at parameter $5u$ amplifies the original witnesses. Only its finite part with diagonal loss at most $1/32$ is used to select rows. The [full identity](Lean/LogRank/StatePickGram.lean) controls the opposite group. Taking $u=b^{22}$, truncation at $160b^{1174}$ and $k=2$ gives $h=320b^{1177}$. This passes directly from [the retained labels on every row](Lean/LogRank/StatePickTerminal.lean) to a [protocol of depth at most $b^{2215}$](Lean/LogRank/StatePickRun.lean). [Clipping and one further rank descent](Lean/LogRank/StatePickDescent.lean) give $b^{2221}$, and $2221\cdot241/60<8922$. A [square-root fallback](Lean/LogRank/StatePickShort.lean) handles the complementary range. The polynomial interpolation and rank estimates are shared with the earlier calculation. This extraction has its own proof and does not require the partial-word menu argument.

### A smaller bound for all finite Boolean tables

Put $J=2+\ln(r+1)$, $U=1+\ln(J/(1+\ln J))$ and $M=\sqrt{JU}$. [Tuned.uniform](Lean/LogRank/TunedResult.lean) gives $D\le\exp(13100M)$, including rank zero and empty inputs. This saves a factor in the explicit exponent and subtracts $\ln(1+\ln J)$ inside its logarithmic weight. As $J$ grows, $U/\ln J$ tends to one. A polylogarithmic bound would require an exponent of order $\ln J$.

1. On **every** restriction, the sign matrix has nuclear norm at most the square root of its area times $\sqrt{r+1}$. [Clipping the two sets of vectors](Lean/LogRank/TunedTrace.lean) retains at least half of each side at factorization cost $2\sqrt{r+1}$. This permits an exponent $2k$ for rank and $k$ for coefficient size.
2. For $b=v^k$ and $v\ge (2k+2)^{64}$ the [inverse estimate](Lean/LogRank/GradeBudget.lean) uses $[2(2k+1)]^{128k}\le b^3$. The length costs at most $b$, so precision $b^{-8}$ leaves $b^{-4}$ for the squared error. This uses $(2(2k+1))^2\le (2k+2)^3$. The [alphabet cost](Lean/LogRank/BlendCapacity.lean) and the probe reserve can each be compared with $b$ separately.
3. After $k$ rounds, the [logarithm of the loss of retained cells](Lean/LogRank/TunedSeparate.lean) is at most $b^{1029}$ in base two. The exact mask costs at most $b^{22}$. [Sampling](Lean/LogRank/TunedSamples.lean) uses degree $40b^{1174}$ and $2^{2b^{1029}}$ columns. The [count](Lean/LogRank/TunedScreen.lean) fits depth $b^{3240}$. The resulting [protocol](Lean/LogRank/TunedProtocol.lean) costs at most $b^{3250}$ on the retained rectangle, and the [rank recursion](Lean/LogRank/TunedTrace.lean) costs at most $b^{3256}$ on the original table.
4. Set $x=J/M$. For $x<12000$, use $D\le r+1$. Otherwise [choose](Lean/LogRank/TunedTuning.lean) $k=\lfloor x/8\rfloor+1$ and $v=\lceil\exp(4M/k)\rceil$. The [range estimate](Lean/LogRank/TunedRate.lean) and [rounding bounds](Lean/LogRank/TunedBase.lean) give both reserves, $J\le 2k\ln b$ and $4M\le\ln b\le 241M/60$. Finally $3256\cdot241/60<13100$.

### Paying for prediction errors only once

Let $r$ bound the original real bit rank. Let $H=1+\lfloor\log_2 r\rfloor$ for $r>0$, and put $H=1$ at $r=0$. Suppose that for **each** nonempty restriction $F$ one can replace its entries by a Boolean table $G$ with $D(G)\le k$ and $r\,e(F,G)\le b$, where $e$ is the fraction of changed cells and $k,b$ are nonnegative integers. [Cascade.exact_of_edits](Lean/LogRank/CascadeError.lean) proves
$$
 D(f)\le (H+1)(k+6+H)+200000\lfloor\sqrt{32b}\rfloor+3 .
$$
This puts the square-root term outside the rank logarithm. The replacement protocol, edited cells, and even the rank of the replacement can depend on $F$. One still needs useful upper bounds on $k,b$ from the rank alone to obtain log-rank this way.

The more general [Cascade.bound](Lean/LogRank/CascadeInteractive.lean) uses integers $a\ge1$, $j\ge0$ with $r\le a4^j+1$. Under error $e\le1/(4a)$ it gives $D(f)\le P(r,k+2,j)$, where
$$
 P(r,p,j)=(H+1)(p+4+H)+200000(2^j-1)+3 .
$$
The [descent](Lean/LogRank/CascadeGeometric.lean) uses two rank halvings for each reduction of the dyadic scale. At scale zero it continues with no further sparse amplification. If the protocol bound fails, the [witness](Lean/LogRank/CascadeWitness.lean) selects a rank scale at which the [same absolute minority rate](Lean/LogRank/CascadeSpread.lean) applies.

### Local tests with arbitrarily many finite coordinates

[TraceCover.claim_iff](Lean/LogRank/TraceCoverCriterion.lean) gives an equivalent form of the original conjecture. In the [sparse witness criterion](#sparse-one-sided-polynomial-witnesses) keep all the exact interpolation conditions, the success fraction and the prescribed grid size. Allow the common points $z_i$ to have **any finite dimension**. Replace the original dimension and radius tests by the following local requirement. Set $d=40u^2$, $a=2^u$ and $h=8(dH(a+1)+3)$. For **each** ordered list of $2^h$ rows, repetitions allowed, choose either of the following tests. Averages use the uniform law on positions in that list.

* Choose an origin $v$, a subspace of dimension at most $a$ and approximants $w_i$ in it. The [affine test](Lean/LogRank/TraceCoverAffine.lean) asks for
  $$\mathbb E_i\left[\|z_i-v\|^2+d\,\|z_i-v-w_i\|^2\right]\le u.$$
* Alternatively choose an origin $v$ and positive integer lengths $l_j$ with $\sum_j 2^{-l_j}\le1$. The [coding test](Lean/LogRank/TraceCoverTests.lean) asks for
  $$\mathbb E_i\sum_j l_j(z_{ij}-v_j)^2\le u^2/2.$$

All local choices may change from list to list. Only the trace estimate uses these approximations. A witness still has value one at its anchor and vanishes at every actual opposite entry. For $u\ge\max(32,H(r))$, if every sampled grid passes in some orientation, the [resulting protocol](Lean/LogRank/TraceCoverCriterion.lean) costs at most $2^{21}u^7$ bits. Whether one can always arrange the tests and witnesses together at a polylogarithmic budget remains open here.

The common sufficient condition in [TraceCover.protocol](Lean/LogRank/TraceCoverProtocol.lean) is that the uniform Gaussian matrix with entries $\exp(-5u\|z_i-z_j\|^2/2)/2^h$ on each list dominates a symmetric matrix of rank at most $(a+1)^d$ and trace at least $7/8$. [Orthogonal projection](Lean/LogRank/TraceCoverProjection.lean) gives the first test. For the second, retain orders below $D=20u^3$ and words of total length at most $D$. [Kraft counting](Lean/LogRank/TraceCoverWords.lean) bounds their number by $D2^D$. The [first moment](Lean/LogRank/TraceCoverMoment.lean) of the full series bounds the [lost trace](Lean/LogRank/TraceCoverWeighted.lean) by $5u$ times the mean weighted energy divided by $D$. The [cube argument](Lean/LogRank/TraceCoverCube.lean) uses this trace bound before [word disambiguation](Lean/LogRank/TraceCoverSquare.lean), whose proof uses the closed-neighbourhood theorem of [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336).

### Lower bounds surviving erasures and independent choices of representatives

With $a\ge1$, $r\le a4^j+1$ and $P$ as in the prediction bound above, [TraceCover.robust](Lean/LogRank/TraceCoverResult.lean) applies if $D(f)>P(r,p,j)$. A single actual nonempty restriction works in both orientations. Keep any fraction at least $2^{-q}$ of **each** side for $0\le q\le p$. Choose $m\ge3$, $8\ell+3\le p-q$ and $(4+H(2a))\,8m\le\ell$. Erase at most $1/(256a)$ of the remaining cells and colour the remaining column labels with at most $2^b$ colours, $b+3\le5\ell$. For $k\ge1$ with $2^{3\ell+3+b}(k-1)$ below the remaining column count, [one colour](Lean/LogRank/TraceCoverResilient.lean) realizes every word on the same $8m$ rows with $k$ disjoint unaltered copies.

Complete the erased cells arbitrarily and select one copy independently for each word. For any $u\ge1$ and any feature map on the column labels, ask for either bit independently at each coordinate. If at most $1/31$ of the requested cells lack a [cheap exact witness](Lean/LogRank/LocalMaskCost.lean) of budget $u$, the following [conclusions](Lean/LogRank/TraceCoverEscape.lean) hold simultaneously on the selected copies.

* The uniform Gaussian matrix at parameter $5u$ cannot dominate any matrix with trace at least $7/8$ and rank at most $2^{2(m-2)}$.
* For **every** origin and Kraft code the mean weighted energy exceeds $(m-2)/(40u)$. For any $s\ge1$ and $(b'+1)^s\le2^{2(m-2)}$, every $b'$-dimensional affine approximation has mean squared radius plus $s$ times its mean squared error greater than $s/(40u)$, with radius measured from its chosen origin.

The [loss estimate](Lean/LogRank/TraceCoverFailure.lean) counts misses against just the requested bit in each coordinate. That bit occurs in half of the words.

### Two different tolerances on one hard table

If $D(f)>P(r,p,j)$, [Cascade.both](Lean/LogRank/CascadeMain.lean) selects an actual nonempty restriction $F$ working in both orientations. Every replacement of depth at most $p-2$ changes more than $1/(4a)$ of its area. In addition take
$$
 8\ell+3\le p,\qquad d\ge3,\qquad (4+H(2a))(d+1)\le\ell,
 \qquad z+3\le5\ell .
$$
Erase at most $1/(256a)$ of the cells, and colour the columns arbitrarily with at most $2^z$ colours. There are $d+1$ row coordinates on which one colour supplies every word with all its cells intact. Choose those coordinates **before** any completion of the missing entries. Represent the columns as bit vectors. On the selected coordinates [the unrestricted real subspace errors](Lean/LogRank/DualBandTable.lean) at dimension $d$ satisfy
$$
 (W_1,W_2,W_3)=(1/2,1/6,0),\qquad W_\infty=0 .
$$
On the whole table, $W_1=1/2$ and $W_2\ge1/6$ at dimension $d$, while $W_2\ge1/4$ in every smaller dimension. Projection is essential for the equality at $1/6$.

[DualBand.frontier](Lean/LogRank/DualBandFrontier.lean) gives the **full closed region** for two proper real linear subspaces freely chosen to cover the Boolean cube in at least four coordinates. With sup norm radii $u,v\ge0$ the feasible pairs are exactly
$$
 \{u\ge1/4\}\ \cup\ \{v\ge1/4\}\ \cup\ \{u\ge1/6,\ v\ge1/6\}.
$$
If one space has codimension at least two, [a single word](Lean/LogRank/DualBandCommon.lean) forces both distances to be at least $1/4$. Choose its normal to annihilate the sign pattern of a normal to the other space. The four sign classes then satisfy an extra linear identity. The endpoint constructions use [two orthogonal directions](Lean/LogRank/DualBandFour.lean) supported on four coordinates.

The four-class method and symmetric $1/6$ construction come from the parallel Hodge project of this repository. Here the real subspaces are free and no algebraic-cycle realization is asserted. The error functional and perturbation control use [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336).

### Frequent words and a quadratic tolerance to errors

Use the rank cap $r$, depth $D$, height $H$ and nonempty hard input sets of the [half-unit theorem](#exact-half-unit-errors-on-a-common-restriction) below. Under $D(f)>H(r)(c+H(r))+3$, [Abundant.persistent](Lean/LogRank/AbundantMain.lean) strengthens the conclusion on **one** restriction of rank at most $s$, with $c+1<s\le r$. For $0\le q<c$ let $F$ be the subtable obtained by retaining any fraction at least $2^{-q}$ of each fixed input set. Write $m,n$ for its numbers of rows and columns. Both orientations work for all the following choices.

For any $h+4\le c-q$ take $t=s$. Alternatively choose an integer $j\ge0$ with
$$
 4^j\le s+1,\qquad h+25000\cdot 2^j+4\le c-q,\qquad
 t=2\big(\lfloor s/4^j\rfloor+1\big).
$$
Then [Limits](Lean/LogRank/AbundantLimits.lean) and [Survives](Lean/LogRank/AbundantStable.lean) give the following conclusions.

* **Communication.** For any replacement table $G$ and nonnegative integer $a$ with $D(G)+1+a\le h$, the changed fraction $e$ satisfies $te>1-2^{-a}$. The [signed test](Lean/LogRank/AbundantInteractive.lean) applies more generally to two positive rectangle decompositions. If each colour has positive rectangle cost at most $2^k$ and $k+1+a\le h$, their total score against reward $1$ and error penalty $t$ is strictly below $mn/2^a$.
* **Many copies.** Erase at most a fraction $1/(128t)$ of the entries. Fix $\ell$ with $8\ell+3\le h$. In **any** colouring of the columns with at most $2^z$ colours, $z+3\le5\ell$, one colour contains all binary words on a common set of $d$ actual rows for $(4+H(t))d\le\ell$. Each word has at least $\lceil n/2^{3\ell+3+z}\rceil$ witnesses. All these [witnesses](Lean/LogRank/AbundantCopies.lean) are distinct columns, and the full rectangle has no erased cells.
* **A common choice before further deletions.** There are sets $U,V$ of at most $8t\ell$ rows and at least $n/2^{\ell+1}$ columns with no erasures on $U\times V$. For **every** $W\subseteq V$ of size at least $n/2^p$, where $p+2\ell+2\le8\ell$, and every such $d$, some $d$ rows of $U$ realize every word at least $n/2^{p+2\ell+2}$ times in $W$. These $d$ rows may depend on $W$.
* **Real subspaces.** Complete the erased entries by any bits. For $d\ge1$, $(4+H(t))(d+1)\le\ell$, $1\le J\le2^z$ and $z+3\le5\ell$, the resulting table has $W_J=1/2$, $W_\infty=0$ and $\Gamma=1/2$ at dimension $d$, with the same two-sided perturbation guarantee as below. The single-orientation readout gives the statement for the transpose. Apply the other orientation to the transposed erasures to recover the original orientation.

In the second parameter range, [Square](Lean/LogRank/AbundantSquare.lean) permits an erased fraction $4^j/(512(s+1))$, and $D(G)+2\le h$ implies $e>4^j/(8(s+1))$. Thus a cost linear in $2^j$ allows a quadratic increase in these fractions. The factor $25000$ makes this useful only at large budgets.

The proof [amplifies a sparse minority](Lean/LogRank/AbundantBalance.lean) at the true rank before applying a strip bound. [Successive row choices](Lean/LogRank/AbundantProcess.lean) split all large classes of equal answers while keeping many columns clean. If each possible support missed its required frequency on one word, [removing those words](Lean/LogRank/AbundantPrune.lean) would leave too few traces by Sauer–Shelah. A [weighted count](Lean/LogRank/AbundantShort.lean) for the supports keeps $H(t)$ independent of the length of the process. These implications still require the high-depth hypothesis.

### Interactive predictions and stable determinants on the same inputs

For a nonempty restriction $F$ of the original bits, one may replace $F$ by **any** Boolean matrix $G$ of the same shape. Write $e(F,G)$ for the fraction of entries changed. Set $H(b)=1+\lfloor\log_2 b\rfloor$ for $b>0$, $H(0)=1$, and use nonnegative integer budgets. For a real bit rank cap $r$, define
$$
 P(k,b)=k+1+H(b)+4(b+1),\quad
 E_r(f)=\max_{F}\min_{G,b:\,r e(F,G)\le b}P(D(G),b).
$$
Take the value zero for empty input domains. [Spectrum.sandwich](Lean/LogRank/SpectrumEnvelope.lean) proves
$$
 E_r(f)\le D(f)+6,\qquad D(f)\le H(r)\big(E_r(f)+H(r)\big)+3.
$$
Here $G$ can use an unrestricted interactive protocol. Its real rank need not be bounded by $r$. To prove the upper bound, [weight](Lean/LogRank/SpectrumCredit.lean) each answer by $b+1$ and subtract the rank cap for each error. A [rectangle estimate](Lean/LogRank/SpectrumDensity.lean) finds a block of error at most $(b+1)/r$ for positive $r$ with one answer. Greedy selection excludes it on the hard input sets. The argument extends to two [tests of bounded positive rectangle cost](Lean/LogRank/SpectrumScores.lean).

[Spectrum.joint](Lean/LogRank/SpectrumJoint.lean) proves that the very same two sets used for the half-unit error theorem below can be chosen with these additional properties for **every** permitted submatrix $F$, both orientations and every $q<c$.

* For every $G,b$ with $s e(F,G)\le b$, one has $c-q<P(D(G),b)$.
* Put $J=1+\ln(s+1)$ and $G_L=1+\ln(2L)$. If $2L\ge1$ and
  $$
   2+\left\lfloor\exp(7633000(\sqrt J+\sqrt{G_L(1+\ln G_L)}))\right\rfloor\le c-q ,
  $$
  then the nuclear norm of the sign matrix $S_F$, divided by the square root of its area, exceeds $L$. Let $M$ be **any real matrix**, of any rank, with root mean square error at most $\delta$ relative to $S_F$. Take $B\ge0$ with
  $$
       8B H(s+1)+\sqrt{s+1}\,\delta\le L .
  $$
  At some order $1\le k\le s+1$ the [mean squared determinant](Lean/LogRank/SpectrumEscape.lean) of $k$ by $k$ submatrices of $M$ exceeds $B^{2k}$. Indices are drawn uniformly and independently **with replacement**. Repeated rows or columns contribute zero. In particular there is an actual minor of magnitude greater than $B^k$.
* If $|M_{ij}|\le1$, [the order is greater than $B^2$](Lean/LogRank/SpectrumPlenty.lean), and the probability of an actual minor larger than $(B/2)^k$ in absolute value exceeds $(B^2/k)^k/2$. For a changed bit table take $M=S_G$ and $\delta=2\sqrt{e(F,G)}$.

The key [projection](Lean/LogRank/SpectrumFrame.lean) is onto the column space of the **original** sign table. Its nuclear norm is preserved and the squared error cannot increase. The [compressed singular directions](Lean/LogRank/SpectrumMoment.lean) of the proxy pull back to orthonormal frames on the old coordinates, so the ordered sums still refer to minors of $M$ itself. This keeps both the maximum order and the error multiplier [independent of the proxy rank](Lean/LogRank/SpectrumPerturb.lean). The quantitative threshold for the spectral assertion is very large. Neither the threshold nor the envelope inequality bounds general communication by a fixed power of log rank yet.

### Exact half-unit errors on a common restriction

Use $H(t)=1+\lfloor\log_2 t\rfloor$ for $t>0$ and $H(0)=1$. If
$$
 D(f)>H(r)(c+H(r))+3
$$
for an integer $c\ge1$ and $r$ at least the real bit rank, [Erasure.persistent](Lean/LogRank/ErasureMain.lean) selects an actual restriction, a rank cap $c+1<s\le r$ for it, and nonempty sets of its rows and columns. Fix these sets once. For any $0\le q<c$, keep **any** fraction at least $2^{-q}$ of each. Call this new matrix $F$. Both orientations satisfy the following statements at every allowed budget.

* **Missing cells.** Erase any fraction at most $b/s$ of the entries. If $q+4b+H(s)d\le c$, [more than $d$ coordinates](Lean/LogRank/ErasureForce.lean) realize every binary word on distinct actual labels, with no erased cell in the resulting rectangle. One side supplies the coordinates, the other the labels.
* **Arbitrary changes.** On changing at most $b/s$ of the entries to any bits, let $G$ denote the changed matrix. For every $d,j\ge1$ with $j\le 2^z$ and $q+4b+z+H(s)d\le c$,
  $$
    W_j(G,d)=1/2,\qquad W_\infty(G,d)=0,\qquad\Gamma(G,d)=1/2 .
  $$
  The strategies are **all** real linear subspaces of dimension at most $d$. The targets are actual bit vectors in the sup norm. The upper bound uses the line through the constant midpoint. For the [lower bound](Lean/LogRank/ErasureChanged.lean) a strict improvement would allow thresholding readouts at $1/2$ on every unchanged cell. Complementary words on a cube force linear independence even when the coordinate thresholds vary. [Erasure.maximal_of_forbidden](Lean/LogRank/ErasureExact.lean) also gives $W_j-W_\infty\ge1/2-2(\eta+\delta)$ under the [two-sided perturbation hypotheses](Lean/LogRank/VolumeObservation.lean) of the monograph application below.
* **Randomized prediction.** In the first assertion take $128d$ in place of $d$. On the resulting complete cube, every Boolean prediction matrix of column VC dimension at most $d$ is correct on **strictly fewer than two thirds** of the entries on average. Consequently no mixture of such predictors can reach probability $2/3$ of a correct answer at every unmasked cell. This includes a fresh real rank-$d$ threshold representation at each draw, with no margin bound. Transpose for the other orientation.

The proof starts with [rank descent](Lean/LogRank/ErasureCost.lean). The obstruction gives two input sets where large subsets still have high strip rank measured against **all** opposite inputs. [Greedy selection](Lean/LogRank/ErasureClean.lean) finds high-rank coordinates while retaining a $2^{-4b}$ fraction of labels with no erasures on the selected coordinates. On a basis of at most $s$ coordinates each surviving word determines a whole column of the resulting block. Too few distinct words would force a large class agreeing on the selected coordinates, hence a low-rank strip. A [Sauer–Shelah count](Lean/LogRank/ErasureCube.lean) turns many words into a cube, and [grouping by the menu index](Lean/LogRank/ErasureLibrary.lean) costs only $z$ bits.

### Random sign representations and communication

Suppose a probability distribution of real matrices of rank at most $d$ predicts each entry correctly with probability at least $2/3$. A positive entry predicts true and a nonpositive entry false. [Erasure.RandomSign.protocol](Lean/LogRank/ErasurePublic.lean) gives
$$
 D(f)\le128d\,H(r)+1.
$$
For success $1/2+x$ with $0<x\le1/2$, the same file gives $D(f)\le H(r)\lfloor 6d\ln(6/x^2)/x^2\rfloor+1$. The first inequality holds even for arbitrary Boolean predictors of column VC dimension at most $d$. See [Lower Bounds for Approximate Sign Rank, Definitions 1.1 and 1.13](https://arxiv.org/abs/2605.01038) for the distinction between approximate and probabilistic sign-rank. The random-matrix assumption here uses the latter quantifiers. The real rank $r$ refers to the original bits.

On $n$ points, [tilting the shatterer count](Lean/LogRank/ErasureSauer.lean) by $t^{|S|}$ gives at most $(1+t)^n t^{-d}$ patterns for $0<t\le1$. For a fixed prediction word, summing $\exp(u\cdot\#\mathrm{correct})$ over all binary targets gives $(1+e^u)^n$. Thus [averaging over the cube](Lean/LogRank/ErasurePressure.lean) bounds accuracy even when one chooses among all patterns separately for each target. Take $u=\ln 2$, $t=1/128$ for the [constant-error estimate](Lean/LogRank/ErasureThird.lean). A basis of actual coordinates then gives the [one-message index plus answer](Lean/LogRank/ErasureDirect.lean).

Two local conditions are equivalent to log-rank. In each, a single orientation suffices on each tested pair of input sets, with all choices allowed to depend on that pair.

1. [Erasure.claim_iff_half](Lean/LogRank/ErasureCriterion.lean) uses [Fit](Lean/LogRank/ErasureHalf.lean). At rank cap $s$ take $h=A H(s)^p$ with fixed integers $A>0,p\ge0$. Inside each nonempty pair of input sets, retain at least $2^{-h}$ of each side and allow arbitrary changes on at most $h/s$ of the retained area for $s>0$. Achieve error **strictly below** $1/2$ with at most $2^h$ spaces of dimension at most $h$. At $s=0$ the edit constraint is vacuous. This changes both the dimension range and the tolerance relative to the half-rank rounding tests below.
2. [Erasure.claim_iff_test](Lean/LogRank/ErasureIff.lean) uses [Answer](Lean/LogRank/ErasureLocal.lean) with a polynomial budget $c=A H(s)^p$. After paying $q$ for the two retained fractions, each at least $2^{-q}$, and $4b$ for the erasures, require $q<c$ and $q+4b+128d H(s)\le c$. On every completely observed cube there must be a predictor of column VC dimension at most $d$ with average accuracy at least $2/3$. Each cube may use a separate predictor.

The uniform existence assertion in either test is still open here. In the reverse direction a short exact protocol provides a large monochromatic block, so no erasures or changes are needed.

### Separating real rank from factorization cost

Let $S_{xy}=(-1)^{f(x,y)}$. Write $\gamma_2(S)$ for the infimum of $A\ge0$ over exact factorizations $S_{xy}=\langle u_x,v_y\rangle$ in any finite-dimensional real Euclidean space with $\|u_x\|\le1$ and $\|v_y\|\le A$. This quantity differs from the adaptive advantage $\Gamma$ in the monograph. Set
$$
 J=1+\ln(r+1),\qquad G=1+\ln(1+\gamma_2(S)),\qquad R(J,G)=\sqrt J+\sqrt{G(1+\ln G)} .
$$
For **every** finite Boolean table, [Blend.uniform](Lean/LogRank/BlendNorm.lean) gives
$$
 D(f)\le \exp(7633000\,R(J,G)).
$$
When $G(1+\ln J)\le J$, [Blend.improved](Lean/LogRank/BlendNorm.lean) gives $D(f)\le\exp(15266000\sqrt J)$. The saving concerns the asymptotic order of the exponent in this range. The numerical constants are larger than in the rank-only estimate, and no improvement of the worst-case order is claimed.

[Orthogonal projection](Lean/LogRank/BlendFactors.lean) first reduces the dimension to the rank of $S$ without increasing either radius. [The iteration](Lean/LogRank/BlendIteration.lean) uses independent integer budgets $p,k$: a bound $r+1\le b^p$ for probe selection, and $A\le b^k$ for the number and order of successive refits. For $b=v^k$, $k\ge1$, the [sufficient conditions](Lean/LogRank/BlendCapacity.lean) include
$$
 v\ge(2k+2)^{64}, \qquad \max\{2^{64(2p+4)},2^p(2k+2)^{64k}\}\le b .
$$
[Blend.Room.protocol](Lean/LogRank/BlendFixed.lean) then costs at most $b^{8500}$. [Rounding the two budgets separately](Lean/LogRank/BlendOptimum.lean) gives the bound with $A=1+\gamma_2(S)$, which avoids assuming the infimum is attained.

### Local nuclear norms, determinants and stable menu errors

For a nonempty restriction $F$ let $\nu(F)=\|S_F\|_*/\sqrt{\#\mathrm{rows}(F)\,\#\mathrm{cols}(F)}$, using the nuclear norm of its sign table. Write $H(t)=1+\lfloor\log_2 t\rfloor$ for $t>0$, $H(0)=1$. Suppose every nonempty restriction contains a further restriction retaining at least $2^{-q}$ of **each** side and satisfying $\nu\le L$, where $2L\ge1$. Then [Volume.bound](Lean/LogRank/VolumeBound.lean) gives
$$
 D(f)\le C(r,q,L):=H(r)\left(q+2+\left\lfloor\exp(7633000\,R(J,1+\ln(2L)))\right\rfloor+H(r)\right)+3.
$$
The analogous $\sqrt J$ exponent under $(1+\ln(2L))(1+\ln J)\le J$ holds [locally](Lean/LogRank/VolumeProtocol.lean) as well. The proof [retains at least half](Lean/LogRank/VolumeClip.lean) of each side of the selected restriction at exact factorization cost $2L$, then charges for [choosing a piece](Lean/LogRank/VolumePiece.lean) and [reducing rank](Lean/LogRank/VolumeInduct.lean).

A sufficient test for $q=0$ is $|\det M|\le B^k$ on each actual $k$ by $k$ minor of $S$, with $B\ge1$. Take $L=8B H(r+1)$. Compare the classical determinant and factorization estimates of [Matoušek, Nikolov and Talwar](https://arxiv.org/abs/1408.1376). The Lean argument uses [ordered Cauchy–Binet sums](Lean/LogRank/VolumeOrdered.lean) to bound the [singular value tails](Lean/LogRank/VolumeMoment.lean), then [sums the tails](Lean/LogRank/VolumeTrace.lean) over binary scales. It uses no external estimate as an axiom.

With the same $B,L$, if $D(f)>C(r,q,L)$ then [Volume.robust_family](Lean/LogRank/VolumeMain.lean) finds **one actual nonempty restriction** with the following properties. For every $0\le h\le q$, keep any $2^{-h}$ fraction or more of each of its sides. The resulting table $F$ satisfies all of these conclusions simultaneously.

* Its sign table has [a minor](Lean/LogRank/VolumeLargeMinor.lean) of order $B^2<k\le\operatorname{rank}(S_F)$ with $|\det M|>B^k$.
* For every $d\ge1$ and $1\le j\le2^{q-h}$, the worst-case sup norm error of any menu of at most $j$ real subspaces of dimension at most $d$ on the **bit rows** is at least
  $$\frac{L-\sqrt{d+1}}{2\sqrt{r+1}}.$$
  The same holds independently for the bit columns. Fully adaptive choice has zero error. The lower bound is positive when $d+1<L^2$. A single subspace close to a large set of rows would give a [low nuclear norm estimate](Lean/LogRank/VolumeApprox.lean) on their restriction.
* Under the [two-sided observation hypotheses](Lean/LogRank/VolumeObservation.lean), the gap between a $j$-element menu and full adaptation decreases from this lower bound by at most $2(\eta+\delta)$. Here $\delta$ bounds target motion and $\eta$ bounds strategy error transfers. This step invokes both perturbation theorems of [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336) in Lean. The hypotheses allow infinite strategy families.

These implications provide simultaneous necessary conditions for high communication. The existence of a large determinant or a large menu error alone does not give the converse.

### Exact squares up to a leading constant of two

Write $D=D(f)$ for the deterministic cost with an answer at every leaf, $r$ for the ordinary real rank of the 0/1 matrix and $H(n)=1+\lfloor\log_2 n\rfloor$ for $n\ge1$, with $H(0)=1$. The entries and input labels in the next result are those of the original matrix.

[Frontier.witness](Lean/LogRank/FrontierWitness.lean) gives a submatrix of size $2^n$ by $2^n$ with depth **exactly** $n+1$, for each positive $n$ with
$$
 n^2+68000n(H(n)+12)<4D .
$$
Equivalently, if all squares of that size save the last bit, then $D\le n^2/4+17000n(H(n)+12)$. In particular [Frontier.interval](Lean/LogRank/FrontierRange.lean) applies throughout
$$
 1\le n\le 2\lfloor\sqrt D\rfloor -34000(H(D)+12).
$$
The constants are large. For moderate sizes, the earlier [bound from color covers](Lean/LogRank/TallyScale.lean) can give a longer interval. The present assertion is for individual lengths. It does not require that the squares be nested.

**Rank-sensitive version.** Set $h=H(n)+12$, $J=n+1+32768h$, $z=\log_2\max(1,r)$. Under the same saving hypothesis [Frontier.sensitive](Lean/LogRank/FrontierResult.lean) gives
$$
 4D\le 2Jz-z^2 + 800(n+1)h + 8n .
$$
This concerns the exact-depth variant of [Mackenzie's question in §7](https://arxiv.org/pdf/2609.28691#page=23). A universal positive multiple of $D$ in place of the square-root scale is still missing. The argument gives no uniform polynomial bound on $D$ in terms of $\log r$ alone.

**Proof outline.**

* For $D>n+1$, [padding](Lean/LogRank/FrontierBudget.lean) lets the hypothesis test arbitrary samples with replacement. [Compression](Lean/LogRank/FrontierCompress.lean) uses the logarithmic-loss result below to reduce both log alphabet sizes to $O(n^2)$ at a one-time cost of at most $2n$ bits.
* Work at current rank $k$. At each [price](Lean/LogRank/FrontierRoute.lean) $c$ a strip on one side is large if it accounts for at least $2^{-c}$ of that side's current remainder. A greedy cover at several prices can send the price first, then the index within that class and then the answer protocol on its strip. The first two descriptions together cost at most $c+3h$. Each strip is tested against the entire other side. If neither orientation has a sufficiently cheap cover, there are [two nonempty residual sets](Lean/LogRank/FrontierRefusal.lean) on which the respective offers all fail.
* From each residual set [sample](Lean/LogRank/FrontierSample.lean) $m=2^n$ inputs. For any $a\ge n+1$ selected positions with strip rank $j<a$, the sample guarantees an actual strip of rank at most $j$ and relative size at least $2^{-c}$ whenever $c(a-j)\ge(n-\lfloor\log_2 a\rfloor+5)a$. Count the unordered positions, and guess the pivot set by one bit per selected position. Only $a-j$ free positions have to be tested after holding the others fixed.
* At a [chosen depth](Lean/LogRank/FrontierLevel.lean) with $b$ bits left, follow larger children of the sample protocol. The [resulting rectangle](Lean/LogRank/FrontierCross.lean) has side lengths $a,u$ with $au\ge m2^b$. The two strip ranks $j,v$ against the full opposite domains obey $j+v\le k+2^{b-1}$. If $n-\lfloor\log_2 k\rfloor\le4h$ use $2^b$ comparable to $k$. Otherwise use $2^b$ between $64kh/S$ and $128kh/S$, where $S=n-\lfloor\log_2 k\rfloor+32768h$.
* For both sides long compared with $k$, [the sum of the log rank decreases](Lean/LogRank/FrontierJoint.lean) pays for the two index costs. When [one side is short](Lean/LogRank/FrontierUnbalanced.lean), the other side either provides a cheap strip or forces a much larger proportional rank drop on the short side. Thus one strip of rank $j'<k$ suffices with $2(c+3h)\le S\log_2(k/\max(1,j'))$. [Concavity](Lean/LogRank/FrontierPotential.lean) charges this to the change of $2Jz-z^2$ in [rank induction](Lean/LogRank/FrontierInduction.lean). At rank at most $1024(n+1)^2$ use the earlier bound from [Evasive.Avoid.bound](Lean/LogRank/EvasiveWitness.lean).

### Exact depth after deletions and arbitrary flips by short labels

Write $D$ for depth with a public answer at the leaf, $H(r)=1+\lfloor\log_2 r\rfloor$ for $r>0$, $H(0)=1$, and $C_c$ for the minimum number of monochromatic rectangles covering color $c$. All ranks without an indicated field are real ranks of the 0/1 matrices.

**A family at the quadratic scale.** For each integer $a\ge2^{44}$ there exists a Boolean table $F$ of side $2^a$, with zero diagonal, rank $r$ and nonnegative rank at most $2^{B(2a+2)}$, where
$$
  B(j)=131328\max(16,4\lfloor\sqrt j\rfloor+6).
$$
[FlipTest.existence](Lean/LogRank/FlipTestBoard.lean) and [FlipTest.severe](Lean/LogRank/FlipTestSevere.lean) give $H(r)^2\le2^{44}a$ and $a+1\le (B(2a+2)+2)H(r)+2$. The same table has the following property.

1. Independently delete up to one eighth of the rows and up to one eighth of the columns.
2. Put $d=\lfloor a/2\rfloor$. Assign any $d$-bit label $u(x)$ to each remaining row and any $d$-bit label $v(y)$ to each remaining column. Choose any Boolean function $Q$ of the two labels.
3. The modified table $F(x,y)\mathbin{\mathrm{xor}}Q(u(x),v(y))$ has depth **exactly $a+1$**. All choices may depend on the original table and the deletions. The labels are local descriptions of the changes and are not communicated as free messages in the protocol.

This allows dense changes. It includes every Boolean replacement $G$ on the surviving rectangle for which the **real difference** $F-G$ has rank at most $d$. It also includes every change with binary mask of rank at most $d$ over $\mathbb F_2$. [Reduction of an integral minor](Lean/LogRank/FlipTestMinor.lean) bounds the latter rank by the former. [Counting profiles](Lean/LogRank/FlipTestParity.lean) and [tabulating the mask](Lean/LogRank/FlipTestProfile.lean) convert binary rank into two private labels. Only the mask uses the smaller field. In particular this result does not give a superquadratic separation in terms of the original log-rank.

**Transfer to original inputs and smaller scales.** Suppose $r\le2^a$ bounds the rank of a given table. If $C_c>2^{33a+58}$ for **one** color $c$, [FlipTest.from_cover](Lean/LogRank/FlipTestExtract.lean) selects $2^a$ distinct original rows and columns with matching diagonal entries of color $c$. On this same ordered square, take any $4\le n\le a$ and $d\ge0$ with
$$
  2d\le n,\qquad 2^{d+6}(r+1)\le2^n .
$$
For **every** choice of between $3\cdot 2^{n-2}$ and $2^n$ matched positions, the resulting square retains depth $n+1$ under all changes by $d$-bit labels. [Unmatched rows and columns](Lean/LogRank/FlipTestOverlap.lean) can also be kept so long as the two lists have at least $3\cdot2^{n-2}$ common positions and the row side has at most $2^n$ positions. If an observed rectangle menu has $W(2^{33a+58})>2\delta$, [the same conclusion](Lean/LogRank/FlipTestExtract.lean) follows by the closed-neighborhood covering theorem in [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336).

[PairedSample.sublists](Lean/LogRank/PairedSampleSublists.lean) gives the unchanged-answer version with $C_c>2^{16a+24}(2r+1)$ and $16r\le 2^n$, still for $4\le n\le a$ and $3\cdot2^{n-2}\le m\le 2^n$ matched positions. These claims are strongest when the cover logarithm is much larger than the logarithm of rank. The hypotheses do not ensure that the displayed ranges of smaller scales are nonempty for every parameter choice.

**Counting argument.** A large cover gives a [finite distribution on matched cells](Lean/LogRank/PairedSampleSource.lean) on which every monochromatic rectangle of that color has small mass. For a putative cheap sample, [choose both bases from the sample](Lean/LogRank/PairedSamplePrepare.lean). Exposing the first basis costs at most $r$ positions. The second, of size $k$, is on the other side, so the remaining [tree](Lean/LogRank/TallyTree.lean) requires at most $2^{n-1}-k$ additional reads. This leaves at least $m-r-2^{n-1}$ free positions in a sample of length $m$. For arbitrary flips, [fix the Boolean function once](Lean/LogRank/FlipTestTagged.lean) and enlarge the alphabet of pairs by the two tags. Its truth table costs $2^{2d}$ bits and the tags cost $2dm$. The new rank is at most $2(r+1)(2^d+1)$ by the [exclusive-or rank estimate](Lean/LogRank/LabelChange.lean). Inside a common patch [fix the two tags](Lean/LogRank/FlipTestColor.lean) to get a large monochromatic rectangle in the original table. [One count](Lean/LogRank/FlipTestSample.lean) rules out any short sample in all the tested sublists and both projection collisions. The existence result uses the block construction following [Pabbaraju](https://arxiv.org/abs/2608.02533v2) for its sparse diagonal distribution.

**Remaining target.** [FlipTest.claim_iff_test](Lean/LogRank/FlipTestCriterion.lean) proves that it would suffice to find fixed natural $A,p$ such that, for each rank cap $r$, one can choose a color $c$ and a length $2(H(r)+6)\le a\le A H(r)^p$ for which **every** table of side $2^a$, rank at most $r$ and diagonal $c$ permits a saving of one bit after some deletions and flips of the type in steps 1–3. This is equivalent to the general conjecture. No such choice is established. The examples constrain the usable scale even for zero diagonal.

### One list across a whole interval of exact ranks

In a separate construction, [Nested.main](Lean/LogRank/NestedSuccessor.lean) gives a single pair of lists of $2^a$ sets on $p=2^{B(a)}$ points for $a\ge2^{42}$. The lists are chosen before all of the following parameters.

* Take any $1\le n\le a$, $r\ge p$, $m\ge0$ with $3\cdot2^n\le4(r+m)$ and $r+m\le2^n$. Select any ordered sublist of $m$ matched positions. Enlarge the ground set to $r$ and include all $r$ singletons on both sides.
* For the [intersection matrix](Lean/LogRank/NestedKit.lean) of size $r+m$, the depth is $n+1$ and the ordinary rank, nonnegative rank and minimum size of a 1-cover are all $r$. All rows and all columns are distinct. The ones have a disjoint partition with $r$ rectangles. One can exchange any selected pair for an extra singleton, changing only its row and column after reindexing. [Nested.successor](Lean/LogRank/NestedSuccessor.lean) proves that the rank rises by one while depth stays fixed.
* Put $L=\lfloor p/(15a+20)\rfloor$. In [the construction](Lean/LogRank/NestedLoads.lean), every zero rectangle hits at most $L$ of the $m$ matched zero cells. Even [fractional covers](Lean/LogRank/NestedWeight.lean) of the zeros with nonnegative weights of total mass $W$ satisfy $WL\ge m$. If $4r\le2^n$, [Nested.competition](Lean/LogRank/NestedGaps.lean) gives the stable menu gaps for color 0 at budget $2^{n-B(a)-1}$ and for color 1 at every positive budget below $r$. For admissible displacement $\delta<1/4$ and positive budget $k$, [the observed threshold](Lean/LogRank/NestedGaps.lean) satisfies $W\le1/2$ exactly when $r\le k$.

The two constructions have different quantifiers. The shared-list result prescribes exact rank and keeps the singletons. The arbitrary-flip result allows independent deletions and only gives a rank bound.

### Exact depth at prescribed rank

Here $C_a(f)$ is the least number of monochromatic rectangles covering exactly the cells of color $a$, with overlaps allowed. The rank $r$ always refers to the real **0/1** matrix. Sending the answer counts towards the depth.

**Full depth and full available rank on the same original square.** For every $n\ge1$, if
$$
   \max(C_0(f),C_1(f))>2^{4n+6},
$$
[Tally.witness](Lean/LogRank/TallyFinal.lean) chooses $2^n$ distinct original row indices and $2^n$ distinct original column indices whose restriction $F$ satisfies
$$
  D(F)=n+1,\qquad \operatorname{rank} F=\min(r,2^n).
$$
When $r\le2^n$ the square can be required to contain **any specified nonsingular corner of size $r$**. [Tally.Miss.cover](Lean/LogRank/TallyFrom.lean) gives the tradeoff for prescribing additional inputs. In particular this gives exact depth at a linear input-length scale whenever the logarithm of either cover number is at least a fixed positive fraction of $D(f)$. For arbitrary tables [Tally.from_cost](Lean/LogRank/TallyScale.lean) proves the same joint conclusion if
$$
     D(f)>(4n+8)\min(n,H(r))+2 .
$$
Here $H(s)=1+\lfloor\log_2 s\rfloor$ for $s>0$, $H(0)=1$. This strengthens the unconditional square-root extraction below for depth and rank. The restrictions with simultaneous resistance to changes have separate hypotheses. The case where **both** cover logarithms and the log-rank are sublinear in $D(f)$ remains a difficulty for [Mackenzie's exact linear-scale question, §7](https://arxiv.org/abs/2609.28691). No priority claim is intended.

**How the count works.** Suppose all squares through a prescribed rank corner save the answer bit. For $t=n-1$, adding extra labels to that corner shows $r\le2^t$ by the [two color ranks](Lean/LogRank/TallyPatch.lean). Supply the two bases in advance and use $m=2^n-r$ ordered samples from any finite list of pairs. The two labels at a position can be arbitrarily correlated. Repeated labels are allowed in the count. [Padding](Lean/LogRank/TallyAvoid.lean) justifies testing them against the hypothesis on actual distinct indices.

* At a node with budget $t+1$ and corner size $k$, the [tree argument](Lean/LogRank/TallyTree.lean) exposes at most $2^t-k$ new positions and spends at most $t2^t+5(2^t-1)-2t+n(2^t-k)$ bits. One bit fixes the speaker. [Routing](Lean/LogRank/TallyRoute.lean) the $k$ inherited basis labels of that speaker uses $k$ bits. At child ranks $k_0,k_1$ only $k_0+k_1-k$ new labels in total are needed. They [complete the two independent lists](Lean/LogRank/TallyChild.lean). Restrict the opposite basis and choose a subbasis for free. At a node with budget $t+2$, each child adds at most $2^t$ labels, so fixing the number costs at most $t+1$ bits per child. The [bounds telescope](Lean/LogRank/TallyBill.lean). A final rank-one patch is allowed two bits.
* [Expose just the named positions](Lean/LogRank/TallyPin.lean). The [finite counting inequality](Lean/LogRank/TallyTrace.lean) composes along nested families, including the successive calls on the two children. It requires no conditional independence after adaptive selection. At the root at least $2^{n-1}$ positions remain unexposed. Thus a [common patch](Lean/LogRank/TallyMass.lean) of depth $n+1$ contains both labels of at least a $2^{-(2n+4)}$ fraction of the input pairs.
* For pairs of the chosen color, a [single rectangle](Lean/LogRank/TallyRect.lean) captures a $2^{-(3n+5)}$ fraction. Apply this on each residual set of uncovered representative cells. There are at most $2^{2r}$ representative cells, so [greedy covering](Lean/LogRank/TallyCells.lean) needs at most $(2r+1)2^{3n+5}\le2^{4n+6}$ rectangles. Restore duplicates by pullback.

**One test rank controls smaller ranks.** Suppose $r\le2^n$ and *every* square of side $2^n$ and exact rank $r$ has depth at most $n$. [Tally.savings and Tally.downward](Lean/LogRank/TallyExactRank.lean) give $C_a(f)\le2^{4n+6}$ for both colors and $D(f)\le(4n+8)H(s)+2$ for all tables of rank $s\le r$, regardless of their dimensions. Indeed [adjoining an identity block](Lean/LogRank/TallyDiag.lean) first raises the rank to $r$ without decreasing either cover number. When $s<r$ the subsequent restriction may use the added inputs. The cover-to-depth step is the one-color protocol discussed below. [Tally.claim_iff_tests](Lean/LogRank/TallyScale.lean) allows a larger test rank chosen separately for each requested cap $s\ge2$. Lengths $n\le A H(s)^p$ for fixed $A,p$ and test ranks in $[s,2^n]$ would imply the original conjecture with cost at most $(4A+10)H(s)^{p+1}$. The existence of these savings has not been proved.

**Where a uniform saving fails.** Put $b(n)=131328\max(16,2\lfloor\sqrt n\rfloor+3)$. For every $n\ge1$ and **every integer** $2^{b(n)}\le r\le 2^n$, [Tally.spectrum](Lean/LogRank/TallySharp.lean) selects $2^n$ distinct cliques and $2^n$ distinct stable sets in a graph on $r$ vertices. Both lists contain all singletons. On the very same intersection matrix $F$, [Tally.Exhibit](Lean/LogRank/TallyIncidence.lean) gives
$$
  D(F)=n+1,\qquad \operatorname{rank}_{\mathbb R} F=\operatorname{rank}_+ F=C_1(F)=r .
$$
The ones admit a disjoint partition into $r$ rectangles. A copy of the order-$r$ identity survives, and no two rows or two columns are equal. The interval is nonempty in particular for $n\ge2^{38}$. For every positive $n$, taking $r=\min(2^n,2^{b(n)})$ and using the identity when needed gives the same numerical conclusions. The [proof](Lean/LogRank/TallyPartition.lean) uses the block construction below following [Pabbaraju](https://arxiv.org/abs/2608.02533v2). Its unambiguous one-rectangles supply graph vertices, and its large zero-cover number triggers the extraction through the singleton corner. This gives a quadratic lower example at maximum depth, consistent with the conjecture.

**What uses the book.** [Tally.quadratic](Lean/LogRank/TallyBook.lean) gives $H(r)^2\le 2^{44}n$ and $n+1\le(H(r)+2)H(r)+2$ together with an exact stable transition for this same family. For every valid observation of the one-rectangle strategies and every $k>0$, $k\ge r$ implies $W(k)\le2\delta$, while $k<r$ implies $W(k)\ge1-2\delta$ and $W(k)-W_\infty\ge1-4\delta$. Hence for $\delta<1/4$ the test $W(k)\le1/2$ recovers $k\ge r$ exactly. In the opposite direction, on any input table a single observed color with $W(2^{4n+6})>2\delta$ suffices for [full depth with rank preservation](Lean/LogRank/TallyBook.lean). These observation statements use the finite-cover and closure theorems of [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336). The paired-sample counting and ordinary rank estimates are independent of those theorems.

### Logarithmic additive loss at a linear input length

For the same deterministic model, write $D=D(f)$ and $H(n)=1+\lfloor\log_2 n\rfloor$ for $n\ge1$. [Condense.linear](Lean/LogRank/CondenseLinear.lean) proves that for **every** positive $n$ with $3n<D$ there is a submatrix $G$ on $2^n$ distinct original row indices and $2^n$ distinct original column indices such that
$$
   n+1-D(G) \le 2H(n)+10 .
$$
For $D\ge4$, [Condense.third](Lean/LogRank/CondenseLinear.lean) takes $n=\lfloor(D-1)/3\rfloor$. Thus the additive loss from the **maximum on the selected square** is logarithmic at a fixed linear scale. The guarantee may be vacuous for small $n$. The separate square-root result below has zero loss.

[Hrubeš](https://doi.org/10.4230/LIPIcs.CCC.2024.13) and [Mackenzie](https://arxiv.org/abs/2609.28691) study hardness under restriction. Mackenzie's Theorem 1.1 gives a fixed relative error at a linear input length depending on that error. The bound here makes the relative error tend to zero while keeping the input length at a third of the cost up to rounding. The question in §7 about **exact** maximum depth at a linear scale remains open in this project. No priority claim is made.

**Sampling version.** Put $m=2^n$. If $c+2H(n)+10\le n$ and $D>c+2\min(c,L(r))$, [Condense.robust](Lean/LogRank/CondenseTypical.lean) finds a nonempty restriction of rank at most $2^{c+1}$. Under independent uniform sampling of $m$ rows and $m$ columns there with replacement, the fraction of list pairs with cost at most $c$ is strictly below $2^{-\lfloor m/32\rfloor}$. The exception is joint here. [Condense.pad](Lean/LogRank/CondenseOriginal.lean) enlarges the sampled images to distinct original positions when both original alphabets contain at least $m$ labels.

**Why the count is smaller.** At a vertex with parent rectangle $R\times C$ and sample $S\times T$, select bases of the sampled rows against **all of $C$** and of the sampled columns against **all of $R$**. [Condense.meet](Lean/LogRank/CondenseBasis.lean) shows that after retaining all labels represented by these spans, the rank at their intersection is at most the sampled rank. For internal vertices it is bounded by two to the remaining depth. For leaves apply the same operation to the opposite-color indicator, whose sampled rank is zero. [Condense.extend](Lean/LogRank/CondenseTree.lean) recombines the two child rectangles using one bit from the corresponding speaker.

Consequently a tree of depth $c$ starting at rank $d$ needs at most $B=2(d+1)+6c\,2^c$ recorded positions, with $d$ charged only at the root. [Counting](Lean/LogRank/CondenseCount.lean) gives at most $2^{(H(m)+2)B}$ possible rules. A rule reads a [fixed set of positions](Lean/LogRank/CondenseSupport.lean) in the paired word and applies to any values of those letters. [A volume bound](Lean/LogRank/CondenseRoot.lean) makes every successful rule retain at least fifteen sixteenths on both sides outside the exceptional set. The [resistant restriction](Lean/LogRank/CondenseRefuse.lean) excludes this outcome by the protocol estimate below, or by taking a full minor if the original rank is large.

### Stability under restrictions and changes of the table

[Resilient.robust_witness](Lean/LogRank/ResilientHeavy.lean) strengthens the extraction below. Given $2\le q\le2^n$ and
$$
     D(f)>88n(n+1)+q,
$$
one can select a single original square $F$ of side $2^n$. Its rank $s$ is at least $q$. It satisfies all the simultaneous conclusions of [Evasive.Joint](Lean/LogRank/EvasiveJoint.lean) with rank parameter $s$. The use of $s$ here matters since $s$ may be smaller than the original rank.

Take **any** rectangle in $F$ with both side lengths at least $s$ and shorter length $N$. Replace its entries by an arbitrary Boolean table $G$ such that the real rank of the difference is at most $\lfloor s/16\rfloor$. Then $2^{D(G)}>N$. If $N=2^j$, [the cost is exactly $j+1$](Lean/LogRank/ResilientExact.lean), even if the longer side is larger. The change is allowed to be dense.

This gives [another equivalent statement](Lean/LogRank/ResilientSaving.lean) of log-rank. With the same length and exact host rank quantifiers as the one-bit test below, one may choose **one** rectangle of side lengths at least the host rank $r$, choose **one** Boolean replacement within difference rank $\lfloor r/16\rfloor$, and achieve $2^{D(G)}\le N$. None of these choices has to be uniform across hosts. The universal existence assertion is still missing.

The [general extraction](Lean/LogRank/ResilientGeneral.lean) uses any integer $g\ge2$ in place of 8. The sufficient threshold is $gn(n+1)(g+3)+q$. In both orientations every list of $t$ distinct positions, $1\le t\le s$, has rank greater than $(1-1/g)t$. For $g\ge8$ and changes of rank $d$ with $2gd\le s$, [Resilient.rate](Lean/LogRank/ResilientRate.lean) gives $g\,2^{D(G)}>2(g-4)N$ for $N\ge s$. The proof counts the two speakers separately on [one path](Lean/LogRank/ResilientPath.lean). The estimate concerns depth, without a claim about the actual number of leaves.

**Fractional covers and observed menus.** For $g=8$, fix any color in such a Boolean replacement. Give nonnegative real weights, summing to $W_0$, to finitely many rectangles so that the weight covering each cell of that color is at least one. The rectangles can contain both colors. If their local ranks are at most $k\ge1$ and $4(d+k)\le3s$, [Resilient.fractional](Lean/LogRank/ResilientFraction.lean) gives
$$
 N \le (W_0+1)B,\qquad B=\left\lfloor\frac{4(s+d+k)-1}{7}\right\rfloor .
$$
Each rectangle has a side of size at most $B$. A [matching of the specified color](Lean/LogRank/ResilientMatching.lean) has at least $N-B$ edges, and [each rectangle meets at most $B$ of them](Lean/LogRank/ResilientWeight.lean). With $k=1$, $16d\le s$ and $(t+1)B<N$, [Resilient.persistent](Lean/LogRank/ResilientFraction.lean) gives the exact and observed competition gaps below at every such positive menu budget $t$. The observation error is independent of the rank of the change.

### Maximum communication on an actual square

Let $D$ be deterministic cost with both parties learning the answer, $r$ the real zero-one rank, and $H(r)=1+L(r)$. The following statements use the protocol in [Protocol.lean](Lean/LogRank/Protocol.lean).

**Unconditional extraction.** [Evasive.witness](Lean/LogRank/EvasiveWitness.lean) proves that for **each** integer $n\ge1$ satisfying
$$
  88n(n+1)+2 < D(f),
$$
there are $2^n$ distinct original row indices and $2^n$ distinct original column indices on which the restricted table has cost **exactly $n+1$**. This is the maximum allowed by sending an input and the answer. This statement does not guarantee that the square preserves the original rank. If the rank is at least $2^n$, [a nonsingular minor](Lean/LogRank/EvasiveMinor.lean) already suffices.

**Comparison with prior work.** [Hrubeš, CCC 2024, Propositions 10–11 and Remark 12](https://doi.org/10.4230/LIPIcs.CCC.2024.13) discusses the distinction between high and maximal cost on a smaller square. [Mackenzie, Theorem 1.1 and §7](https://arxiv.org/abs/2609.28691) gives a linear input-length scale for fixed relative error and asks about exact maximal cost at a linear scale. The result here gives exact maximal cost at a square-root scale. It leaves the linear-scale question open and does not assert maximum one-partition number.

**One-bit criterion.** [Evasive.claim_iff_one_bit](Lean/LogRank/EvasiveOne.lean) proves that the original real-exponent conjecture is equivalent to this statement.

> There are uniform natural constants $A,p$ such that for each $r\ge2$ one can choose a single integer $n\le A H(r)^p$, with $2^n\ge r$, for which **every** $2^n$ by $2^n$ Boolean matrix of rank **exactly** $r$ has cost at most $n$.

The length is chosen before the table. Saving the one bit for every table at that length remains unproved. If such lengths through rank $R$ are bounded by $b$, [Evasive.scale](Lean/LogRank/EvasiveStep.lean) bounds every table of rank at most $R$ by $8H(R)(10(b+1)+H(R))+2$ bits.

**Two other equivalent tests** use the same quantifiers on $A,p,r,n$ and the square. Each replacement below suffices by itself.

* [Evasive.claim_iff_crowded](Lean/LogRank/EvasiveBook.lean). In every such square some $1\le t\le r$ distinct positions on one side span dimension at most $7t/8$, tested against the entire opposite side.
* [Evasive.claim_iff_observed](Lean/LogRank/EvasiveBook.lean). In every such square there is a color, a positive menu budget $k$ with $(k+1)r\le 2^n$, and a [valid observation](Lean/LogRank/MenuStable.lean) with $W(k)-W_\infty<1-4\delta$. The observation includes a nonempty finite collection of strategies and allows errors on both the target and strategy sides. [Evasive.claim_iff_either](Lean/LogRank/EvasiveBook.lean) allows the choice between this test and saving one bit to depend on the individual matrix.

**Proof and common witness.** Failure of hereditary strip extraction on both sides at rank threshold $\lfloor7r/8\rfloor$ and retained fraction $2^{-10(n+1)}$ gives [one square](Lean/LogRank/EvasiveJoint.lean) with the same rank $r$ as the current table, maximum depth, and all the following properties at once.

1. Each choice of $t\le r$ distinct positions on either side retains rank greater than $7t/8$ for $t>0$. The [sampling argument](Lean/LogRank/EvasiveSample.lean) counts deficient lists, fixes their positions and invokes [sample rank recovery](Lean/LogRank/SampleRank.lean). A [single linear map](Lean/LogRank/EvasiveExtend.lean) recovers every old sublist after replacing a redundant label by an independent one. Repeating this step yields full rank. The case $t=2$ guarantees distinct labels.
2. For either color, a cover of its cells by $k$ rectangles, each of rank at most $r/2$ on its **entire** rectangle, requires $(k+1)r>2^n$. Rectangles may overlap and contain both colors. [Evasive.panels](Lean/LogRank/EvasivePanels.lean) uses the one-sided dimension bounds to remove small projections.
3. For either color and every positive $k$ with $(k+1)r\le2^n$, exact rectangle menus have error at least one and adaptive error zero. Under every valid observation the errors obey $W(k)\ge1-2\delta$ and $W(k)-W_\infty\ge1-4\delta$. The [proof](Lean/LogRank/EvasiveCompetition.lean) uses the closed-neighborhood criterion and the global-closure maximum of [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336) through [MenuObservation.gap](Lean/LogRank/MenuStable.lean).

To see maximal depth, put $s=2^{L(r)}$. A depth-$n$ protocol would give [a rectangle of area at least $2^ns$](Lean/LogRank/EvasivePath.lean) at which the remaining budget is $L(r)$ bits. The two color ranks together cost at most $s$ leaves. Yet [the rank on this rectangle](Lean/LogRank/EvasiveArea.lean) exceeds $s/2$. Its complementary color rank is at most one lower, which forces more than $s$ leaves since $s$ is even. [Internal descent](Lean/LogRank/EvasiveDescent.lean) uses only restrictions of the original table and converts absence of such a maximum-depth square into the unconditional cost bound above.

### Hard restrictions and a saving at a single input length

Write $H(t)=1+L(t)$, with $L(0)=0$. All costs use binary trees with a bit at each leaf as the output. No distribution or prior restriction on the number of input labels is assumed.

* [Subtable.compact](Lean/LogRank/SubtableWidth.lean) gives an **actual submatrix** of every table $f$ of real bit rank $r$ and cost $D$. It has the **same rank**, at most $2^{D+11}$ rows and at most $2^{D+11}$ columns. Its cost is at least $D-2L(r)$. The proof [adjoins a full-rank minor](Lean/LogRank/SubtableKeep.lean) to two sampled images.
* [Subtable.hard](Lean/LogRank/SubtableHard.lean) gives a stronger sampling statement with a different rank guarantee. Put $m=256(r+1)(c+H(r)+1)2^c$. If $D>c+2\min(c,L(r))$, some nonempty restriction $U\times V$ has a set of exceptional words in $U^m$ and a separate set in $V^m$, each of fraction strictly less than $2^{-\lfloor m/32\rfloor}$. **Every** pair of nonexceptional words gives a table of depth greater than $c$. Sampling uses positions with replacement. This table has rank at most $r$. A rank cap can be used in place of $r$ in the sample size.
* [Subtable.claim_iff_one_length](Lean/LogRank/SubtableCriterion.lean) proves an equivalence. For each rank $r$ it suffices to find **one** nonnegative $c\le A H(r)^p$, for uniform $A,p$, with the following property. Put $h=H(r)+H(c+H(r)+1)+9$ and $n=c+h$. On the single square of side $2^n$, every Boolean table of rank **exactly** $r$ admits a saving of $h$ bits over the length $n$ of one input. In symbols $D+h\le n$. The missing uniform saving is an open step. [Subtable.transfer](Lean/LogRank/SubtableSquare.lean) then bounds cost by $c+2\min(c,L(r))$ for all input sizes at that rank.

Here is the local protocol estimate behind the sampling result. On each nonempty restriction, one can choose a further nonempty rectangle and a depth-$c$ protocol for it. Both the protocol and the two retained fractions may change with the restriction. If the fractions sum to at least $1+u$, where $2^{-n}\le u\le1$, [Polar.local_bound](Lean/LogRank/PolarRestriction.lean) proves
$$
 D\le \min\{c+2L(r)+18n+22,\quad 3c+20n+22\}.
$$
The [rank estimate](Lean/LogRank/PolarAdaptive.lean) $ur\le 2^c$ uses two bases on the **same** minor. If both fractions are at least $15/16$, [Polar.fifteen](Lean/LogRank/PolarFull.lean) gives $D\le c+2\min(c,L(r))$ directly.

[One message](Lean/LogRank/PolarCore.lean) joins the column sets of two protocols while intersecting their row sets, or conversely. [A chain of at most three additional rectangles](Lean/LogRank/PolarChain.lean) on changing restrictions increases the surplus to at least $u+u(1-u)/8$ at three extra bits. [Iteration](Lean/LogRank/PolarRepeat.lean) and [balancing](Lean/LogRank/PolarBalance.lean) give the two large fractions. [Two more bits](Lean/LogRank/PolarDouble.lean) square each common deficit up to a factor four. Eventually all [distinct profiles](Lean/LogRank/PolarComplete.lean) are present. Only one local protocol runs along a path.

For sampling, [each leaf](Lean/LogRank/SubtableIndex.lean) needs at most $r+1$ sample positions per side to determine its two monochromatic closures. [Recursion](Lean/LogRank/SubtableTree.lean) extends both sides of the sampled protocol simultaneously. Per side, the possible rules inspect at most $(r+1)2^c$ letters each and their count is bounded by $2^{(2+(r+1)H(m))2^c}$. [Freezing those positions](Lean/LogRank/SubtableRisk.lean) bounds the fraction of words that a rule can cover with a small output set. The [exceptional sets](Lean/LogRank/SubtableRare.lean) account for every rule before the protocol is chosen.

For the binary extensions in the next section [Polar.shifts](Lean/LogRank/PolarShifts.lean) sharpens the exceptional bound. If $r\le n$ and the extension has rank at most $2^n$, a fraction strictly below $2^{-n}$ of shifts can satisfy $D(f)>c_i+2\min(c_i,L(r))$, where $c_i$ is the deterministic price of the change. The endpoint protocol uses the one-color observation theorem and the closed-neighborhood cover from [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336).

### Public changes on polynomial and exponential enlargements

For a Boolean table $f:X\times Y\to\{0,1\}$, let $r$ be its ordinary real 0/1 rank, $H(r)$ its binary length with $H(0)=1$, and $D(f)$ its deterministic cost. An extension of a test $F$ means any Boolean table $M$ with $M(l(x),e(y))=F(x,y)$ for some input maps. No linearity or injectivity is required. For a public column map $T_i$ write $N_i(a,z)=M(a,z)\oplus M(a,T_i z)$.

#### All binary translations

[Relay.uniform](Lean/LogRank/RelayUniform.lean) gives absolute integers $a,p,C,N$. For each $n\ge N$ and **every** $f$ of rank $r\le n$, its [test](Lean/LogRank/RelaySizes.lean) $F$ satisfies
$$
 r\le R=\operatorname{rank}F\le a n^p\le 2^n,\qquad D(f)\le D(F)\le D(f)+C H(n).
$$
For every extension on a binary cube of columns $G=\mathbb F_2^B$, with arbitrary finite row set and total rank at most $2^n$, [Relay.almost_all](Lean/LogRank/RelayDensity.lean) gives
$$
  2^n\big|\{i\in G:\ D(N_i)+4H(r)<D(f)\}\big|<|G|,\qquad T_i z=i+z .
$$
Here $n$ can be the original rank for sufficiently large $r$. The polynomial bound controls rank only. The table and the cube may be very large. A [completion](Lean/LogRank/RelaySharp.lean) of rank **exactly** $R$ has $D(N_i)\le D(f)+C H(n)$ for *every* shift. Put the columns at distinct unit vectors and fill the rest with zero. Bob reports two occupancy bits. One occupied endpoint takes one test call. If both are occupied, the public shift determines their unordered pair unless it is zero, in which case the output is zero.

[Relay.examples](Lean/LogRank/RelayExamples.lean) gives a simultaneous two-color version for all sufficiently large $m$. For some $2^{2m-4}\le r\le 2^{131328m+4}$, a test $F$ has rank in $[r,a r^p]$ and
$$
 m^2\le D(F)+3,\qquad D(F)\le 8192m^2+2+C H(r).
$$
Every binary completion of rank at most $2^r$ has one exceptional set of fraction strictly less than $2^{-r}$. Outside it $m^2\le D(N_i)+4$ and **either** color requires at least $2^{m^2}/16$ rectangles. At every positive integral budget below that number the exact menu error is at least one, the exact adaptive error is zero, and every valid observation has $W(d)\ge1-2\delta$ and $W(d)-W_\infty\ge1-4\delta$. [Relay.stable](Lean/LogRank/RelayStable.lean) uses the deletion and flip estimate and the [stability proof](Lean/LogRank/RelayGap.lean) uses the finite-cover and closure theorems of [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336). These costs are compared to the bit-length of the original and test ranks. There is no quadratic claim relative to a completion's own rank or a change's own rank. The underlying diagonal bound follows the approach of [Pabbaraju](https://arxiv.org/abs/2608.02533v2).

#### General common endpoint laws

Suppose a nonempty finite list of maps $T_i$ satisfies the same law for $T_i z$ under uniform $i$ for every $z$. [Relay.result](Lean/LogRank/RelaySharp.lean) uses a different test. For each fixed positive integer $k$, when $r\ge\max(2,\mathrm{threshold}(k))$ and the alphabets are nonempty, it has rank $r\le R\le16384r^3$. Every extension of total rank at most $(R+1)^k$ under any such list has **some** $i$ with $D(N_i)+4H(r)\ge D(f)$. The unit-vector completion still has rank $R$ and all its translations cost at most $D(f)+2H(r)+17$. This variant uses the [unconditional subpower bound](Lean/LogRank/RelayPrice.lean). It makes no density claim for a general list.

#### Proof map

1. In the [first test](Lean/LogRank/RelayTable.lean), Alice has a word $\theta=((i_j,y_j))_{j\le t}$ and Bob has $(j,x)$ with $x\in X^q$. Return $f(x_{i_j},y_j)$. For $q=t=128r$ the allowed extension eventually has a protocol of cost at most $r$. On arbitrary repeated inputs find a large constant rectangle of the extension using the endpoint distribution. Its row projection is large at some $j$. The common law gives a single map sending many $x$ tuples into the column set there. [Two projections](Lean/LogRank/RelayReturn.lean) give retained fractions at least $15/16$ on each input alphabet. The public change protocol recovers this rectangle of $f$ after transposition and a constant output flip.
2. The [second test](Lean/LogRank/RelayOuter.lean) replaces $j$ by $w_h$ with $h\in[n+1]$ on Alice's side and $w\in[t]^{n+1}$ on Bob's. A fraction at least $2^{-n}$ of shifts admitting a $2^n$-rectangle cover of even one color implies an [endpoint protocol](Lean/LogRank/RelayVisible.lean) of polynomial cost $b=\mathrm{Periods.total}(n)$. Choose $t=2^{22}(b+1)$ and $q=64(b+2)+1$. For each endpoint and $h$, select a constant rectangle containing that endpoint and at least $2^{-b-1}$ of the words $\theta$. It [excludes](Lean/LogRank/RelayTags.lean) at most $64(b+1)$ inner positions by projection loss. [Slice.exception](Lean/LogRank/SliceException.lean) leaves at most a $2^{-n-1}$ fraction of unusable shifts for each pair of repeated samples. Among the others one common rectangle label works on at least $2^{-b-2}$ of the tuples at a fixed $w,h$. [Relay.copies](Lean/LogRank/RelayCopies.lean) gives a transposed copy up to a constant flip on at least $15/16$ of each sample. The shift and the copy can depend on the samples. For the stable examples the identity samples suffice.
3. [Exact amplification](Lean/LogRank/RelayExact.lean) turns these partial protocols into a protocol on the whole input. Give both alphabets arbitrary positive-total integer weights. At uncovered fraction $1/L$, choose three patches in succession, adding $L$ times the original weight of each missed point after each of the first two choices. On either side the new uncovered fraction under a [majority vote](Lean/LogRank/RelayAmplify.lean) is at most $6/L^2$. The parties spend two bits each to agree on one valid child. After $H(r)$ levels this covers all distinct rows and columns and uses one chosen patch protocol per run. This reasoning is deterministic.

These are limitations on reducing communication by public changes. They leave the general log-rank conjecture open.

### Preserving hard subtables under larger extensions

[Slice.all_tables](Lean/LogRank/SliceAll.lean) and [Slice.examples](Lean/LogRank/SliceFamily.lean) quantify over **all extensions and all common endpoint laws** at a larger additive rank budget. Write $H(r)=1+\lfloor\log_2 r\rfloor$, $H(0)=1$. All ranks in the statements are ordinary real ranks of 0/1 tables. For any fixed natural number $n$, the allowed increase in rank is the integer part of $R^{n/(n+3)}$, with $R$ the rank of the table being extended. Thus any fixed power strictly below one is possible. The polynomial bound on its rank depends on this choice. The table itself can be much larger, with $s |X|^q$ rows and $q^s |Y|$ columns for the parameters below.

#### Containment

Given an arbitrary table $f$ on nonempty finite domains of rank $r$, put $s=2^{H(r)+42}$. One finite table $F$ satisfies
$$
 r\le R\le s^{n+3},\qquad D(f)\le D(F)\le D(f)+(n+1)(H(r)+42)+44.
$$
Take any table $M$ containing $F$ by row and column maps, allowing new rows, new columns and repeated profiles. Assume $(\operatorname{rank} M-R)^{n+3}\le R^n$. Take any nonempty finite list of maps $T_i$ on the column domain of $M$ such that $T_i z$ for uniform $i$ has the same distribution for all $z$. All translations on any finite group are one example.

Except for at most a $2^{-s}$ fraction of the list, each table
$$
  N_i(x,z)=M(x,z)\oplus M(x,T_i z)
$$
contains, by input maps, a restriction of $f$ to at least **seven eighths of each input set**, up to some flip depending only on the column. The restriction, maps and flips may depend on $i$. The conclusion is simultaneous over every cell of the selected subtable. There is no hypothesis on a protocol for $N_i$.

* The [selector](Lean/LogRank/AxisLayout.lean) has entries $F((j,x),(w,y))=f(x_{w_j},y)$ with $x\in X^q$, $w\in[q]^s$. [Slice.containment](Lean/LogRank/SliceLift.lean) works for all $s$ and every prescribed integer rank increase $a>0$ with $q=2^{42}a$. The power statement takes $a=s^n$. Rank is at most $sqr$.
* The [mixed-response construction](Lean/LogRank/FibreIntegrate.lean) and [two disjoint interpolation lists](Lean/LogRank/FibreMaximal.lean) yield [Fibre.plan](Lean/LogRank/FibreFreeze.lean), detailed below. At each $j$, freeze the common coordinates and vary just one group of the other coordinates. A single [color class](Lean/LogRank/SlicePaint.lean) projects onto at least seven eighths of the row alphabet except on at most $32a$ axes. The proof counts a Cartesian product containing the class. Use $2^{18}$ equal groups, choosing a color class separately in each group. Excluding frozen axes, the group of an endpoint's one exceptional axis and the short lists of poor projections from all groups [rejects](Lean/LogRank/SliceBuckets.lean) at most $2^{-16}$ of the choices.
* [Slice.exception](Lean/LogRank/SliceException.lean) keeps **one word** $w$ across the retained columns. Count the rejected positions $L$ of the word at its endpoint. For any fixed endpoint, averaging $2^{16L}$ over the word costs at most $2^s$ by the [product bound](Lean/LogRank/SliceWeight.lean). At a map with no successful word and position, each word loses more than one eighth of the columns at every position. Averaging the same weight over columns now costs at least $2^{2s}$ by an [integer inequality](Lean/LogRank/SliceMass.lean). Sum over maps using the common law. On a successful word, [choose one lift per row](Lean/LogRank/SliceOccurs.lean) in a common fiber. Every retained endpoint is constant on the lifted rows, which gives the column flip.

#### Cost on almost every change

For each $m\ge16$ and $n\ge0$ the [examples](Lean/LogRank/SliceFamily.lean) start from the switched diagonal construction of [BlockSwitch](Lean/LogRank/BlockSwitch.lean) below. Its rank $r$ satisfies $2^{2m-4}\le r\le 2^{131328m+4}$. With $s$ and $R$ as above, $m^2\le D(F)+3$ and $D(F)\le8192m^2+2+(n+1)(H(r)+42)+44$. On every allowed extension the same exceptional fraction $2^{-s}$ suffices simultaneously for both colors. For each remaining change $N$,
$$
 m^2\le D(N)+4,\qquad
 2^{m^2}\le16d
$$
whenever $d$ monochromatic rectangles cover either color. This uses the actual [deletion and flip estimate](Lean/LogRank/BlockTwistDelete.lean). For every $0<d<2^{m^2}/16$ the [stable menu gap](Lean/LogRank/SliceGap.lean) gives error at least one on the exact menu, adaptive error zero on that menu, $W(d)\ge1-2\delta$ and $W(d)-W_\infty\ge1-4\delta$ on every valid observation. The audit tracks the last conclusion to the finite cover and closure theorems in [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336). The base lower bound uses the approach of [Pabbaraju](https://arxiv.org/abs/2608.02533v2).

#### Full recovery with one change call per execution

For the same selector with arbitrary $s$ and $q\ge20a+2$, suppose an extension has added at most $a$ to the rank. If a fraction at least $2^{1-s}$ of a family with common endpoint law have protocol cost at most $c$, then [Fibre.recover](Lean/LogRank/FibreObstruction.lean) gives
$$
  D(f)\le c+2H(r)+H(s)+2H(q)+3.
$$
This recovers every input pair. Bob can choose which cheap change protocol to run using his input column. [Fibre.signed_recovery](Lean/LogRank/FibreObstruction.lean) permits the ordinary real rank of the $\pm1$ encoding for the increase test, replacing $a$ by $a+2$ in the arity requirement. [Fibre.all_tables](Lean/LogRank/FibreRelative.lean) uses $s'=2^{H(r)+5}$, $q'=32(s')^n$ and $L'=(2n+3)(H(r)+5)+6$ on all finite input types, including empty ones. For that test and the same power condition on added rank, the proportion of changes with cost strictly below $D(f)-L'$ is less than $2^{1-s'}$.

At a fixed position $j$, subtract a combination of at most $a$ selected columns from each endpoint to kill its mixed differences. The remainder is additive across axes. Its increments are functions $d_z(i,x)$ with $d_z(i,x_0)=0$ at a fixed basepoint. The label of selected binary outputs costs at most $a$ bits.

1. Choose as many columns as possible, at most $k$ of them for two lists of $k$ tests on $2k$ distinct axes, so that the selected increments interpolate arbitrary real data on **each** list. The [two binary cubes](Lean/LogRank/FibreSumset.lean) obtained by activating subsets of either list have $2^k$ points each and [additive energy](Lean/LogRank/FibreEnergy.lean) at most $6^k$ each. The sumset is read from the label and the selected outputs, hence has size at most $2^{a+k}$. [Cauchy–Schwarz](Lean/LogRank/FibreGrowth.lean) gives $16^k\le2^{a+k}6^k$ and $k\le3a$.
2. Fit any new column separately on the two lists. If the first fit fails at a fresh axis and the second fails at a different fresh axis, both lists [extend](Lean/LogRank/FibreExtension.lean). Therefore after fixing at most $6a$ common axes, one extra axis per endpoint suffices. The label plus selected outputs costs at most $4a$ bits. The [determination theorem](Lean/LogRank/FibreFreeze.lean) holds on every input.
3. Freeze also the extra axis. At most $4a$ more axes can admit a nonempty subset whose intersection with **every** projected label class has size below half the subset. Otherwise [take the product](Lean/LogRank/FibreCover.lean) of these subsets to contradict the label count. At most $10a+1$ axes have been excluded. The [common law count](Lean/LogRank/FibreUseful.lean) provides a short list of public directions on compressed column labels. Bob sends a direction index, a position, the chosen axis and the extra axis. Alice sends a fiber index on compressed rows. [One public call and one bit](Lean/LogRank/FibreQuery.lean) finish the computation.

#### A version for low-rank fits on rectangles

[Axis.examples](Lean/LogRank/AxisExamples.lean) keeps the stronger panel conclusion of the four-choice example below. With the same $k,m,p$, the rank increase can reach $2^k$ in place of $k$, using $2^{2k+13}$ choices per position. The upper bound on the test table's cost is $8192m^2+m+3k+17$. The bound is additive. The argument uses a [maximum determinant basis](Lean/LogRank/AxisSpanner.lean) to obtain a bounded low-rank fit to the mixed differences. The additive residual has few axes with [large oscillations](Lean/LogRank/AxisInfluence.lean). At the others [inverse-linear rounding](Lean/LogRank/AxisRounding.lean) bounds the true rank of the axis restrictions. The resulting [low-rank correction](Lean/LogRank/AxisDecoder.lean) permits the resistant panel theorem. This argument and the deletion argument have different conclusions.

None of these bounds exclude changes becoming easier after a rank increase proportional to the tested rank. The quadratic lower bounds are consistent with the original conjecture. No uniform construction of cheap changes is assumed.

### Private changes and an obstruction for enlarged tables

[Motion.binary](Lean/LogRank/MotionPrivate.lean) permits an arbitrary number of copies of a binary cube $G$. On $F:X\times(Q\times G)\to\{0,1\}$ suppose $F(x,q,0)=0$ and, for each fixed $t$, the table
$$
  F(x,q,y)\oplus F(x,q,t+y)
$$
has a deterministic protocol of cost at most $c$. It must work jointly for all $q,y$, which are known only on the column side. Then $D(F)\le\operatorname{Motion.charge}(H(r),c)$ where $r$ is the ordinary real 0/1 rank of $F$. This is a polynomial independent of $|Q|$ and $|G|$.

* Let $\rho$ be an action of $G$ on any finite column set. If the change $f(x,y)\oplus f(x,\rho_t y)$ costs at most $c$ for every public $t$, [Motion.private_action](Lean/LogRank/MotionAction.lean) allows Bob to supply **both** $y$ and $t$ privately for cost $P(l,c)=\operatorname{Motion.charge}(2l+2,c)$ with $l=H(\operatorname{rank}_{\mathbb R}f)$. The private table has rank at most $(r+1)^2+1$ when $f$ has rank $r$. No freeness, transitivity or faithful action is needed. [A mean bound](Lean/LogRank/MotionAverage.lean) of $c$ suffices at cost $P(l,2c)$.
* If the cheap shifts include any $S\subseteq G$ of density at least $2^{-b}$, [Motion.private_set](Lean/LogRank/MotionDense.lean) allows Bob to select any element of $S$ at cost $2b+c+P(l,(4b+6)c)$. The proof uses a [short walk](Lean/LogRank/MotionWalk.lean) and one [occupied coset index](Lean/LogRank/MotionCosets.lean). [Motion.grows_price](Lean/LogRank/MotionPolynomial.lean) checks polynomial growth.
* [Motion.navigation](Lean/LogRank/MotionObserved.lean) allows different actions at successive steps. Suppose the column input can be reached from a starting point in a public list of size $2^b$ through $k$ such steps. Only Bob needs to know the starting point and the group element at each step. If every public change at each step has a one-color observation with $W(2^c)+2\delta<1$, then $D(f)\le b+1+k P(l,(c+2)(2l+2)+2)$. Conversely [Motion.public_gap](Lean/LogRank/MotionObserved.lean) turns a high cost of private change into a stable gap for both colors on at least one public change.

**Proof map.** The [common list](Lean/LogRank/MotionCommon.lean) retains a bounded selection from the heavy frequencies of one matrix-valued test. [Discarding other frequencies](Lean/LogRank/MotionDiscard.lean) still permits a gain in density. The list works for every fiber. This allows [one subgroup](Lean/LogRank/MotionGather.lean) for a sufficiently large fraction of the fibers, with a different coset in each. The [descent](Lean/LogRank/MotionRecursion.lean) produces many pairs in common fibers whose XOR is constant on a row set. [Two public queries](Lean/LogRank/MotionRectangle.lean) then yield a monochromatic rectangle. An arbitrary pullback can repeat entire fibers and sample them at arbitrary private positions. [Hereditary rectangles](Lean/LogRank/MotionHereditary.lean) suffice for the protocol. The same sampling and Fourier estimates as for one cube enter the common-list argument.

#### A reduction in the opposite direction

For **every** $f:X\times Y\to\{0,1\}$ of rank $r$ and every positive integer $s$, [form the table](Lean/LogRank/BoardRank.lean)
$$
  F((j,x),(w,y))=f(x_{w_j},y),\qquad
  j\in[s],\quad x\in X^4,\quad w\in[4]^s .
$$
Its rank lies between $r$ and $4sr$. Let $M$ be any table containing $F$ via row and column maps and with real 0/1 rank at most $\operatorname{rank} F + a$. Choose uniformly from any nonempty finite family of column maps $T_i$ of $M$. Suppose the distribution of $T_i z$ is the same for every $z$. If a fraction at least $2^{1-s}$ of the changes $M(x,z)\oplus M(x,T_i z)$ have cost at most $c$, then
$$
  D(f)\le c+H(r)+H(s)+3a+5.
$$
See [Common.reduction](Lean/LogRank/BoardBarrier.lean) and its specialization to translations on any finite group in additive notation. Each run calls one change protocol. Bob can select different cheap protocols for different input columns. The family can include noninvertible maps, and the cheap members need not have a common output distribution on their own.

* [Four-entry mixed differences](Lean/LogRank/BoardDefect.lean) vanish on the old columns. The [rank calculation](Lean/LogRank/BoardExcess.lean) bounds the number of new test profiles by $5^a$. Subtract one reference column per profile. Every change of one coordinate now has an effect independent of the other coordinates. The difference takes values in $\{-1,0,1\}$, so [at most two coordinates](Lean/LogRank/BoardClimb.lean) can have a rise of one at each position $j$.
* For a fixed endpoint at most $2^s$ of $4^s$ words fail everywhere. [Counting the incident pairs](Lean/LogRank/BoardTraffic.lean) shows that for each original column at least half of the cheap maps allow recovery by some word. A [small family of strips](Lean/LogRank/BoardReduction.lean) lets Bob select a public protocol along with a position, a coordinate, a profile and a bit. Alice uses [the reference restriction](Lean/LogRank/BoardRecover.lean) on the chosen axis. The word itself is never transmitted.

#### A stable two-color lower bound on almost every public change

[Switchboard.examples](Lean/LogRank/BoardFamily.lean) gives an unconditional family. For every integer $k\ge128$ set $m=2^{24}k$ and $p=5k$. One table $F$ satisfies
$$
  2^{m-1}\le\operatorname{rank}F\le2^{131332m},\qquad
  m^2/2\le D(F)\le8192m^2+m+k+5.
$$
For **every** extension with rank increase at most $k$ and every family of column maps with common endpoint law, there is one exceptional set of fraction at most $2^{-2^k}$. Outside that set the following conclusions hold simultaneously for each change $N$.

1. $D(N)+p\ge\lfloor m^2/2\rfloor$. Any cover of either color by $d$ rectangles with ordinary local rank at most $2^p$ on each full rectangle satisfies $2^p d\ge2^{\lfloor m^2/2\rfloor}$. Such rectangles may overlap and contain both colors.
2. For each color and every positive budget $d$ with $2^p d<2^{\lfloor m^2/2\rfloor}$, the exact rectangle menu has error at least one and adaptive error zero. Every [valid observation](Lean/LogRank/MenuStable.lean) has $W(d)\ge1-2\delta$ and $W(d)-W_\infty\ge1-4\delta$. The [Lean proof](Lean/LogRank/BoardGap.lean) invokes the finite-cover and closure results of [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336).

The [exceptional count](Lean/LogRank/BoardExceptional.lean) uses $s=2^{k+1}$ to make a single map work simultaneously for all original columns. The messages give a correction of rank at most $2^p$. [Pull back the local panels](Lean/LogRank/BoardInheritance.lean) and use the same [resistant family](Lean/LogRank/PanelResistance.lean) as in the quadratic results below, based on the diagonal-count method of [Pabbaraju](https://arxiv.org/abs/2608.02533v2). This excludes a uniform reduction in cost by taking public differences on such extensions. The lower bound is quadratic in the rank bit-length, consistent with log-rank. The hypotheses on the increase in rank matter.

### Interactive protocols for public differences on a binary group

Let $g:X\times G\to\{0,1\}$, where $G$ is a full finite binary cube. Repeated column profiles are allowed. Write $r$ for the real rank of the 0/1 matrix, $l=H(r)=1+\lfloor\log_2 r\rfloor$ with $H(0)=1$, and
$$
  \Delta_t g(x,y)=g(x,y)\oplus g(x,t+y).
$$
The shift $t$ is public. For each fixed shift the parties may use an arbitrary interactive deterministic bit protocol. All bounds below use exact agreement on all input pairs.

* [Periods.binary_protocol](Lean/LogRank/PeriodProtocol.lean). If every $D(\Delta_t g)\le c$, then $D(g)\le\operatorname{charge}(l,c)=O(((1+c)(1+l)^2)^6)$. In reverse, each derivative costs at most $2D(g)$.
* [Periods.quantile and Periods.average](Lean/LogRank/PeriodDistribution.lean). It suffices that a fraction at least $2^{-b}$ of shifts have cost at most $c$. The conclusion is $D(g)\le 2b+l+\operatorname{charge}(l,(4b+6)c)$. A mean cost of at most $c$ gives this conclusion with $b=1$ and threshold $2(c+1)$. No bound on the number of distinct columns of a difference is required.
* [Periods.claim_iff_observed](Lean/LogRank/PeriodCriterion.lean) uses the finite menus of [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336). It reduces the original conjecture to the following **unproved** condition. There are fixed natural numbers $A,p$ such that every finite Boolean table $f$ with nonempty column domain, for $k=A H(\operatorname{rank}_{\mathbb R} f)^p$, admits a [completion](Lean/LogRank/PeriodExtension.lean) on a full binary cube. All original columns occur and the real 0/1 rank of the completion is at most $2^k$. On at least a $2^{-k}$ fraction of all shifts, one color of the difference admits a [menu observation](Lean/LogRank/MenuStable.lean) with $W(2^k)+2\delta<1$. The color, target, strategies and tolerance may change with the shift. The forward implication can simply repeat columns. The reverse implication also permits new columns.
* [Periods.all_but](Lean/LogRank/PeriodObservation.lean). If $D(g)>2b+l+\operatorname{charge}(l,(4b+6)((c+2)(2l+2)+2))$, fewer than a $2^{-b}$ fraction of shifts are exceptional. At every other shift, for **both** colors and every valid observation, $W(2^c)\ge1-2\delta$ and $W(2^c)-W_\infty\ge1-4\delta$. The observed gap has content for $\delta<1/4$. An exact observation always exists. The proof calls the book's finite cover and global closure results through [decoding and gap estimates](Lean/LogRank/MenuStable.lean).

**Proof map.** Choose actual basis rows of a current rank-$h$ sign subtable. [Thinning](Lean/LogRank/PeriodPrepare.lean) either lowers rank on a large strip or controls the fraction of retained directions concentrating on *every* subspace of dimension at most $h/8$. The argument uses repeated halving of a projection and [integral determinant separation](Lean/LogRank/PeriodDeficit.lean). If almost all rows agree up to a sign on many pairs of columns with a common endpoint, a [basis of differences](Lean/LogRank/PeriodQuiet.lean) gives a constant rectangle. Otherwise [two opposite-color leaves](Lean/LogRank/PeriodPairCover.lean) force the selected columns into a direction-dependent union of small subspaces.

Tensor powers and [one positive contraction for the union](Lean/LogRank/PeriodSparse.lean) separate the average test for a fixed shift from that for a shift joining two surviving endpoints. A matrix sampling argument in the spirit of [Croot and Sisask](https://arxiv.org/abs/1003.2978) gives [common approximate periods](Lean/LogRank/PeriodCompare.lean). The verification expands ordered products, cancels singleton indices and uses a dyadic trace bound followed by scalar Fourier estimates. This forces a [coset with more than twice the current column density](Lean/LogRank/PeriodIncrement.lean). The proof charges increases of the log density deficit only to rank drops. The [descent](Lean/LogRank/PeriodDescent.lean) produces a large constant rectangle on every row subset against the whole column group. Two indices and one difference protocol finish the computation. For the quantile version, a [short walk](Lean/LogRank/PeriodDirections.lean) generates a subgroup with cheap differences and the column player selects a coset.

All polynomial prices are natural-number expressions in [PeriodPrices](Lean/LogRank/PeriodPrices.lean), [PeriodProtocol](Lean/LogRank/PeriodProtocol.lean) and [PeriodSubgroup](Lean/LogRank/PeriodSubgroup.lean). There is no inference from low rank alone to the existence of the required cheap differences.

### Independent labels, column extensions and two coupled menus

Let $f$ be a finite Boolean table with nonempty sides. A [division of cost $m$](Lean/LogRank/SpreadDivide.lean) consists of maps $p:X\to P$, $q:Y\to Q$, $|P||Q|\le m$, and local replies
$$
  f(x,y)=u(x,q(y))\oplus v(p(x),y).
$$
Both labels are chosen independently of the other label. Equivalently each block of the two partitions has rank one after sign encoding. The [bit protocol](Lean/LogRank/SpreadProtocol.lean) costs at most $t+4$ if $m\le2^t$.

[Spread.characterization](Lean/LogRank/SpreadApplications.lean) relates this model to two ways of adjoining columns. A division of cost $m$ realizes **both** conditions below at $N=m$. Each condition at $N\ge1$ yields a division of cost at most $N^{516}$.

1. [Set extension](Lean/LogRank/SpreadEquivalence.lean). Adjoin arbitrary binary columns to the set of distinct columns, obtaining $S\subseteq\mathbb F_2^X$. The sign vectors of $S$ have real span dimension at most $N$, and $|S+S|\le N|S|$.
2. [Random maps](Lean/LogRank/SpreadApplications.lean). Extend the domain on the column side, allowing repeats, with ordinary real rank of its sign matrix at most $N$. There are random maps $T$ of this domain into itself such that $Ty$ has one common law for every fixed $y$. The **arithmetic mean** of the numbers of distinct columns of $f(x,y)\oplus f(x,Ty)$ is at most $N$ for the extended table. The maps need not be invertible. The count for each map uses all columns, including labels outside the support of the common law.

In the forward direction [adjoin all independent flips](Lean/LogRank/SpreadInflate.lean) of the $P$ classes to the $Q$ base columns. The resulting sign matrix has rank at most $|P||Q|$. An input in this enlarged domain is a base label and a vector of flips. [Overwrite the base label and translate the flips](Lean/LogRank/SpreadExpand.lean) to obtain the required family of maps.

#### Bounds before taking logarithms

Write $R$ for the **ordinary real rank of the sign matrix** of the extension. If the set doubling ratio or the mean number of derivative columns is at most the positive integer $K$, the corresponding [set](Lean/LogRank/SpreadDivide.lean) and [random-map](Lean/LogRank/SpreadTransfer.lean) bounds are $RK^{515}$ for the product of the label counts. In particular, without adjoining any columns, for a pointwise-uniform family and mean count at most $2^b$, [Spread.derivative_protocol](Lean/LogRank/SpreadChange.lean) gives
$$
   D(f)\le H(r)+515b+4,
$$
where $r$ is the ordinary real rank of the original 0/1 table and $H(r)=1+L(r)$. This hypothesis concerns distinct derivative columns. The general problem of allowing arbitrary interactive protocols for the derivatives is separate.

The [finite-law inverse theorem](Lean/LogRank/SpreadInverse.lean) is a self-contained formalization of a weaker-constant form of the entropic theorem of [Gowers, Green, Manners and Tao](https://arxiv.org/abs/2311.05762). The proof follows [Tao's symmetric reduction](https://terrytao.wordpress.com/2024/06/22/an-abridged-proof-of-martons-conjecture/) with a finite-dimensional minimum and a [conditional entropic BSG estimate](Lean/LogRank/SpreadBSG.lean), compare [Green, Appendix B](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf#page=47). Entropies use natural logs. The proof uses twice the usual entropic distance. See also the separate [PFR formalization](https://teorth.github.io/pfr/). The exponent here was chosen for a short verification.

* For the column law $\nu$, the entropy gain of the sum of independent copies is at most $\ln K$. In the random-map case the endpoints are independent without conditioning on the map. [Submodularity](Lean/LogRank/SpreadGain.lean) bounds this gain by the conditional entropy of the difference given the map.
* [Extract a set](Lean/LogRank/SpreadCoset.lean) $C$ of actual profiles of this law in an affine set $L$ with $|L|\le K^{514}\nu(C)|C|$. Normalize the rows by one column in $C$. Distinct normalized restrictions to $C$ are [orthogonal on $L$](Lean/LogRank/SpreadFlatRows.lean). The squared lengths after restriction bound the number of row labels by $R|L|/|C|$.
* Color a column by its differences from the representative row in each row class. All of $C$ has one color. For uniform mass on $S$, one representative per color gives [disjoint translates](Lean/LogRank/SpreadColor.lean) of $C$ inside $S+S$. For random maps, count the representatives landing in $C$ after one step. For each fixed map they give distinct derivative columns. [Averaging](Lean/LogRank/SpreadReturn.lean) gives at most $K/\nu(C)$ colors in either case, which cancels the mass in the preceding estimate.

#### Where independent choices fail

The [coupled formulation](Lean/LogRank/SpreadBook.lean) uses two instances of the finite-cover theorem from [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336). Choose any relation on rows. A row strategy is a set whose ordered pairs belong to the relation. A column strategy is a set on which every related pair of rows has constant XOR. Both sides use the same relation and may use overlapping covers. Their targets are the individual input labels with unit separation. For every $0\le t<1$, both menu errors can be brought to at most $t$ at product budget $m$ exactly when a division of cost $m$ exists. This step calls the monograph through [the finite menu construction](Lean/LogRank/SpreadFamily.lean). The additive inverse argument has its own proof.

For the [lookup example](Lean/LogRank/SpreadLookup.lean) Alice has an address $i$ and a word $x$ of length $n$. Bob's pointer at $i$ is either missing, giving zero, or selects one bit of $x$. For all $n\ge1$ the ordinary 0/1 rank is exactly $n^2$ and the cost is at most $H(n)+H(n+1)+1$. Yet [every division](Lean/LogRank/SpreadBarrier.lean) costs at least $2^n$. If Alice has fewer labels, at each address pick two words sharing a label and differing in a chosen bit. Independently setting each pointer to that bit or to missing forces $2^n$ different labels for Bob.

[Spread.lookup_menus](Lean/LogRank/SpreadSeparation.lean) shows a unit gap from the adaptive optimum on at least one of the two coupled menus at every product budget below $2^n$, for every reflexive relation. Both ordinary color rectangle menus already attain zero error at the stated protocol leaf bound. On **either orientation** of lookup, either kind of extension must have $N^{516}\ge 2^n$. The example rules out a universal small-cost extension of these types. It is consistent with the original log-rank conjecture.

### Full binary cubes and simultaneous differences

[Translates.binary](Lean/LogRank/ShiftCost.lean) concerns an arbitrary family of rows on the **full** cube $\mathbb F_2^\sigma$. Each row is given by an ordinary [polynomial over the binary field](Lean/LogRank/ShiftPolynomial.lean) of total degree at most $d$. The rank $r$ is the real rank of the original 0/1 table. Put $h=1+\lfloor\log_2 r\rfloor$ with $h=1$ at zero. Then
$$
 \log_2(\#\text{ distinct rows})\le 2^{d(d+1)/2}(h+1)^d,\qquad
 D\le 2^{d(d+1)/2}(h+1)^d+1 .
$$
The first display uses a nonempty row set. The Lean statement for [profile counting](Lean/LogRank/ShiftCost.lean) uses cardinalities instead of logarithms and covers empty row sets too. The estimate is independent of the cube dimension.

* Write $R$ for the ordinary real rank of the sign matrix $(-1)^f$, so $R\le r+1$. Let $U$ be a centered subspace of functions on the columns. For a finite family of maps $T_i$ with $T_i(y)$ uniform in $i$ for each fixed $y$, the [mean dimension](Lean/LogRank/ShiftAverage.lean) of $\{w\in U:w\circ T_i=w\}$ is at most $\dim(U)/2$. Orthogonal projection of the two evaluation vectors at $y,T_i(y)$ onto this subspace gives the same vector. The [leverage inequality](Lean/LogRank/ShiftFrame.lean) bounds its squared norm by a quarter of the squared norm of their sum before projection. Centering cancels the cross term on averaging.
* Take the centered part of the span of products of two sign rows. Its dimension is at most $R^2$. If $R\le 2^h$, there is [one list](Lean/LogRank/ShiftChoice.lean) of $2h+1$ maps that works for every row simultaneously. Two rows agreeing on all the corresponding binary differences have constant pointwise sign product. One bit distinguishes the two possibilities.
* The [recursive row description](Lean/LogRank/ShiftTree.lean) has cost $B(0,h)=1$ and $B(d+1,h)=1+(2h+1)B(d,2h)$. For translations of a full cube, each difference [lowers the degree](Lean/LogRank/ShiftDrop.lean) and has real sign-matrix rank at most $R^2$. Other choices of the maps at successive nodes are allowed if the same uniformity and terminal conditions hold.
* The power $d$ is [necessary for counting rows](Lean/LogRank/ShiftOptimal.lean). On $dn$ variables, arbitrary coefficient tables of multilinear forms in $d$ blocks of $n$ variables give $2^{n^d}$ distinct rows while the rank is at most $2^{dn}$. On these very examples the opposite party can send the column for $dn$ bits. The example makes no comparable lower bound on two-way communication.

The use of differences is related to the derivative-counting method in [Kaufman, Lovett and Porat](https://conference.iiis.tsinghua.edu.cn/ICS2010/content/paper/Paper_33.pdf). The argument here uses exact common tests on the real row space. The polynomial hypothesis is substantive. The result does not automatically extend to a restriction of the cube with the rank recomputed on that restriction.

### A common sample when the same permutations work throughout

For [fixed difference degree](Lean/LogRank/ShiftFixed.lean), use the same pointwise-uniform family of permutations at every node. They need not commute. Full binary cubes with degree at most $d$ satisfy this condition by translation. Define
$$
   B(k,d)=\sum_{j=0}^d\binom{k}{j}.
$$
[The binomial bound](Lean/LogRank/ShiftSample.lean) gives at most $2^{B(2h+d,d)}$ distinct rows and $D\le B(2h+d,d)+1$. The preceding tree argument still applies when the maps can change between nodes or need not be permutations.

* [The sampling estimate](Lean/LogRank/ShiftMiss.lean) holds on **every** finite Boolean table with nonempty column domain. Given $k$, choose an origin and a list of $k$ maps. Test the grid of columns obtained by applying each subword in order, including the empty one. One choice works for all pairs. If two distinct rows agree at every tested column then the fraction on which they differ is strictly less than $R^2/2^k$.
* In the centered part of a real function space $U$, take the columns of its [orthogonal projector](Lean/LogRank/ShiftQuadrature.lean). Their vector sum vanishes. Replacing $w(y)$ by $w(y)+w(T_i y)$ [doubles](Lean/LogRank/ShiftMass.lean) the total squared norm on average and preserves centering. Choose a map doing at most that and iterate. Cauchy–Schwarz for the resulting sum at a suitable origin bounds the relative size of every [missed indicator](Lean/LogRank/ShiftHit.lean) in $U$ by $\dim U/(2^k+\dim U)$ when $U$ contains the constants. For pairwise disagreement take the span of products of two sign rows.
* At degree $d$ distinct rows disagree on at least a $2^{-d}$ fraction of columns. A map sending an agreement to a disagreement yields [distinct differences](Lean/LogRank/ShiftDistance.lean), supported on a disagreement set at most twice as large. Thus $k=2h+d$ suffices for exact separation. A [recursive encoding](Lean/LogRank/ShiftDescribe.lean) uses the shorter grid and a difference on that grid, giving Pascal's recurrence.
* [Quantitative comparison](Lean/LogRank/ShiftScale.lean) under the ordinary real rank cap $2^{dn}$, for all integers $d,n\ge 1$. The maximum base-two logarithm of the number of distinct polynomial rows is between $n^d$ and $(15n)^d$. The upper bound uses $d^d B(k,d)\le (3k)^d$ for $d\le k$ from the [weighted binomial expansion](Lean/LogRank/ShiftWeight.lean). The lower examples still have two-way cost at most $dn+1$.

### A fixed measurement length for long polynomials

The [long-round proof](Lean/LogRank/DeepRound.lean) keeps the measurement horizon $2k$ fixed through $k$ rounds. At the beginning of round $j$, the representation has degree at most $K=4^j k$. Its quadratic test uses words through $2K$. The coefficient bound drops by a factor of $b$ in each round.

* [Damping](Lean/LogRank/JetDampCut.lean) a split by $2^{-l}$ on words of actual length $l$ gives a contraction. [ScaledPasses](Lean/LogRank/ScaledPasses.lean) pays for the enlarged coordinates and the retained list at each anchor. [Propagation](Lean/LogRank/ScaledPropagation.lean) permits any admissible later probe. [DeepMonitoring](Lean/LogRank/DeepMonitoring.lean) bounds the measurements of the full quadratic at all orders from $1$ to $2k$.
* [Square.refit_deep](Lean/LogRank/SquareDeep.lean) uses the even orders. The short moment matrix is compared with a [projection of the longer one](Lean/LogRank/SquareDeepProject.lean). The tail is charged to the additional dilation. The estimate depends exponentially on $k^3$ and only linearly on the full length. A final projection keeps the fitted sign differences exact on all rows.
* [LongAlphabet](Lean/LogRank/LongAlphabet.lean) bounds the dictionary size. [LongMaskEnergy](Lean/LogRank/LongMaskEnergy.lean) pays the factorial weight of each word separately. [LongAsymptoticPower](Lean/LogRank/LongAsymptoticPower.lean) selects an integer $v$ with $r\le b^m\le r^2$ at the indicated threshold. The [real bound](Lean/LogRank/LongAsymptotic.lean) includes small ranks via $D\le r+1$.

### Graded coordinates and measurements of all orders

For [Grade.uniform](Lean/LogRank/GradeResult.lean), a word carries its ordinary length and the sum of the positive integer weights assigned to its letters. The initial bounds are both $k$. One [round](Lean/LogRank/GradeRound.lean) replaces these two bounds $K,B$ by $4K,8kB$. It uses $2k$ measurements and reduces the coefficient norm bound by a factor of $b$.

* [GradeBroad](Lean/LogRank/GradeBroad.lean) allows moment vectors to take arbitrary values on overweight words. The orthogonal projection fixes all true evaluations. Its residual has support on the allowed words. This lets the proof use ordinary words throughout and still count only [active letters](Lean/LogRank/GradeGrowth.lean).
* The two sides of a split use factors $\gamma\beta$ and $\beta$, with $\gamma=2k$ and $\beta=1+1/\gamma$. Their reciprocals add to one. The resulting [contraction](Lean/LogRank/SkewCut.lean) charges only $\beta$ to the old coordinates. [GradeSplit](Lean/LogRank/GradeSplit.lean) includes the extra damping on the exposed index before projecting the remaining array.
* [CutRankSupport](Lean/LogRank/CutRankSupport.lean) bounds the number of probe columns needed by all anchors using a common index set. The discarded part contributes to the operator estimate. Every surviving fit still gives the required sign differences on all rows. [GradePass](Lean/LogRank/GradePass.lean) propagates the bounds to probes chosen after the data have been extended. The weight count in [GradeSize](Lean/LogRank/GradeSize.lean) increases additively in the exponent for each pass.
* [GradeWatch](Lean/LogRank/GradeWatch.lean) tests every order from $1$ to $2k$. The [finite moment computation](Lean/LogRank/FastInvWick.lean) and [series identity](Lean/LogRank/FastInvIdentity.lean) feed the [inversion bound](Lean/LogRank/FastInvInverse.lean). The price in [GradeRecover](Lean/LogRank/GradeRecover.lean) is now $[2(2k+1)]^{128k}(2K+1)b^{-8}$ for the fourth power of the recovered norm before rescaling. The coefficient support bound follows by comparing the [two word lengths](Lean/LogRank/GradeRecoverSnap.lean) only on the required columns of the moment matrix.
* [GradeMany](Lean/LogRank/GradeMany.lean) iterates on a single sequence of enlarged data sets. The final restriction to active letters preserves every evaluation. [CoupledAsym](Lean/LogRank/CoupledAsym.lean) optimizes the integer parameter and handles small ranks. The audit traces the final bound to these steps and the monograph's finite-cover theorem.

### Why a fixed initial segment of measurements can fail

[NilTest.late_boolean](Lean/LogRank/NilResult.lean) concerns the uniform refitting step. It gives an example for every $j\ge 0$, $k>8\cdot 2^j$ and $d\ge 2k$. There are $n=2^j$ variables. The rows are all subsets of these variables and the sole Boolean column distinguishes the full subset. Its communication cost is at most one bit.

Let $z_X=\tau 1_X$ with $\tau>0$ and use the empty subset as the anchor. After damping by $L$, a coefficient vector $p$ of squared norm at most one gives $u$ with values $0$ and $a\tau^n$. The [quadratic](Lean/LogRank/NilBoolean.lean) $q=u^2-a\tau^n u$ vanishes at every vertex. For a measurement of order $t$, each of its $t$ slots uses a column of a contraction $H$ into the actual positive moment span. The squared norm of the readout sums over all choices of slots.

* For **every** such $H$ and every $t\le j+1$, the squared norm is less than $\epsilon^2$.
* Given any fixed $B$, the scales can be chosen to satisfy the [tail and normalization conditions](Lean/LogRank/NilFailure.lean) while every exact refit on $R z_X$ through degree $2d$ has fourth power of its coefficient norm greater than $B\epsilon$.
* On this same instance, [Square.refit_deep_fast](Lean/LogRank/FastInvDeep.lean) forces some $j+1<t\le 2k$ and an admissible $H$ for which the squared norm exceeds $\epsilon^2(1+\operatorname{tr}(HH^\top))$.

The [algebraic version](Lean/LogRank/NilProjection.lean) gives exact zero measurements with an orthogonal projection onto the range of the truncated Hankel matrix after deleting its constant row. The projection need not be a moment projection of any finite point set. Its [recursion](Lean/LogRank/NilGenerate.lean) uses a real zero of $\sum_{i=0}^p\binom pi^2(-t)^i$ to kill the remaining cross term in a quotient by powers of individual variables. A [deformation](Lean/LogRank/NilDeform.lean) preserves the prescribed two values on finite cubes. [Compactness](Lean/LogRank/NilTube.lean) makes the bounds uniform over scale-dependent probes, and [alternating sums](Lean/LogRank/NilCube.lean) give the lower bound on every refit. The initial coefficients need not be minimum norm. This obstruction applies to shortening the uniform lemma. It puts no lower bound on the communication of a general table.

### How many orders have to be measured?

The same obstruction can be placed in a specific interval of orders. The [order sets](Lean/LogRank/LiftSchedule.lean) below are chosen before seeing the input. Write $T$ for any finite set of nonnegative integers, with gaps allowed. The prefactor $C$ in a putative bound may depend arbitrarily on the degree parameters and on $T$.

| Guarantee for every input | Necessary measurements | A sufficient set |
| --- | --- | --- |
| [CoversFits](Lean/LogRank/LiftOrders.lean), a graded refit through degree $2d$ with price $C\epsilon$ for the fourth power of its norm, even with unit weights and a single signed Boolean column | $T$ meets $(s,2s]$ for every integer $1\le s\le k/6$, for any fixed $d\ge 2k$ | $\{1,\ldots,2k\}$ with the price in [Grade.recover](Lean/LogRank/GradeRecover.lean) |
| [CoversInverse](Lean/LogRank/LiftSchedule.lean), a fourth-power pairing bound of $C\eta$ with the Hankel error in [Fast.inverse](Lean/LogRank/FastInvInverse.lean), for input degree at most $k$, word cap $2k$, and orthogonal projection onto the positive-degree moment span | $T$ meets $(s,2s]$ for every integer $1\le s\le(k+1)/2$ | $\{1,\ldots,2k\}$ with the price in that theorem |

In both cases $k\ge 1$. The highest required order grows at least linearly with $k$. Taking disjoint intervals with $s=1,2,4,\ldots$ proves a logarithmic lower bound on the **number** of distinct orders. The two conclusions are different. No linear lower bound on that number is claimed.

The [compression identity](Lean/LogRank/LiftCompress.lean) replaces a word in the old letters by a single new letter. For $s\ge 1$, every original polynomial supported on those words and without a constant term admits an expression of physical degree at most $s$ that agrees on sums of up to $s$ lifted points. The proof groups repeated choices of the same point and keeps multiplicities. [Multilinearity](Lean/LogRank/LiftTransport.lean) transfers these identities to probe columns in the span of the corresponding evaluations, and [one scale](Lean/LogRank/LiftPick.lean) works for all admissible probes through order $s$. Above $2s$ the quadratic readout is zero by degree when each probe column has zero constant coordinate.

* [linear_obstruction](Lean/LogRank/LiftResult.lean) uses this construction for a signed Boolean column. The [cost bound](Lean/LogRank/LiftCube.lean) holds for every output fit regardless of support. On that very input a test at an order in $(s,2s]$ exceeds its allowed threshold by [graded recovery](Lean/LogRank/LiftGrade.lean).
* [linear_inverse_obstruction](Lean/LogRank/LiftInv.lean) uses a [normalized alternating sum](Lean/LogRank/LiftMoment.lean) and the orthogonal projection onto the true positive moment space. Completing the missing long entries gives the required [approximate Hankel estimate](Lean/LogRank/LiftMomentCost.lean). The [large later test](Lean/LogRank/LiftInvLate.lean) uses the same projection and coefficient pair. Its probe is fixed by the projection.

These examples use very large but finite alphabets. The lower bounds on measurements concern the stated uniform guarantees. They do not assert that every input requires a long measurement, or that a particular table from the protocol construction must follow these examples.

### Exact equivalence for minimum-norm inputs

For $1\le k$, $2k\le d$, every finite set of orders $T$ and **the same real constant** $C$, [minimum_iff](Lean/LogRank/TagEquivalence.lean) proves
$$
 \mathrm{CoversMin}(T,k,d,C)\ \Longleftrightarrow\ \mathrm{CoversFits}(T,k,d,C).
$$
The input polynomial $p$ has degree at most $k$ and zero constant term. Before damping, its interpolation points are $(z_i-z_x)/L$. In [CoversMin](Lean/LogRank/TagMinimum.lean) the data are translated so $z_x=0$ and the polynomial is the unique minimizer of the squared Euclidean norm of the ordered coefficients. [Minimal](Lean/LogRank/TagProjection.lean) requires membership in the span of the truncated evaluation vectors and the exact Pythagorean identity against every fit of that degree. The two values $0,a$ encode the signed difference from a Boolean anchor. The quadratic after damping is $u^2-au$. The allowed new fit may use every word of length at most $2d$.

The quantifiers over alphabets and row sets matter. Given finitely many strict tests on one column, the proof adds rows with one extra real coordinate per interpolation group. A [univariate polynomial](Lean/LogRank/TagPoly.lean) assigns the two allowed values to $k+1$ distinct nonzero positions in each group. [Interpolation](Lean/LogRank/TagAgree.lean) forces every matching degree-$k$ fit to agree with the starting polynomial on the entire old coordinate space, even after minimization. At degree $k+1$ a [separate polynomial](Lean/LogRank/TagSelect.lean) identifies the group, so its contribution can be removed from a moment vector.

As the marker positions grow, the added coefficient energy tends to zero. [Compactness](Lean/LogRank/TagTube.lean) handles probes that vary with those positions. [A square probe](Lean/LogRank/TagRect.lean) realizes all the limiting measurements in the original space, without increasing the mass charge. Scaling the signal by $0<c<1$ gives strict inequalities. [Closing the price inequality](Lean/LogRank/TagLimit.lean) as $c$ tends to one removes the slack.

A small exact threshold follows from [TagShort](Lean/LogRank/TagShort.lean) and [TagResult](Lean/LogRank/TagResult.lean). Under the same degree assumptions an empty list suffices with $C=1$ for $1\le k\le5$. For every $k\ge6$, any uniformly sufficient list must contain order two, regardless of $C$. The doubling intervals and the logarithmic lower bound on the list length also apply to minimum-norm fits.

The argument allows unbounded point radii and changes the alphabet and row set. It neither preserves a prescribed sequence of data enlargements nor imposes optimality across different choices of coordinates. The threshold is for these two uniform refitting statements only. It gives no threshold in the communication cost of Boolean tables.

### Exact classification of lists up to degree eleven

Let $1\le k$ and $2k\le d$. The following table characterizes lists in the uniform Boolean refitting problem above. It applies to arbitrary input fits and to the unique minimum-norm input. The positive statements through eleven hold with $C=1$, independently of the alphabet, precision and point set.

| Degree budget $k$ | Condition on the list $T$ |
|---|---|
| $1$ through $5$ | Every list works, including the empty list. |
| $6$ through $11$ | A list works for some finite price exactly when $2\in T$. |
| $12$ and above | Every sufficient list contains $2$ and at least one of $3,4$. This is only a necessary condition. |

See [from_two and minimum_to_eleven](Lean/LogRank/TwiceCover.lean) and [the singleton threshold](Lean/LogRank/TwiceResult.lean).

Put $\delta=1/(LR)$ and pair the scaled polynomial $u$ against a unit positive moment $w$ on the enlarged data. Write $A$ for the joined matrix of $w$ on short words and $B$ for the interior part of the two-way split of $u$. With short restrictions indicated by subscripts, the [two-slot identity](Lean/LogRank/TwiceExpand.lean) is
$$
 \langle u^2,\operatorname{mix}(w,w)\rangle
 =2\langle u,w\rangle^2+4u_{\le k}^{\mathsf T}ABw_{\le k}
 +\langle B,ABA^{\mathsf T}\rangle_F .
$$
The [slice lemma](Lean/LogRank/TwiceSlice.lean) retains a genuine positive moment after reducing the word bound $m$ to $m-k$. If $Y$ bounds all the shorter pairings and $X$ denotes the current one, the [resulting estimate](Lean/LogRank/TwiceStep.lean) is
$$
 2X^2\le 3\varepsilon+80\delta^2 Y+400\delta^4 .
$$
For $6\le k\le11$, put $\varepsilon=\rho^{300}$. Then $\delta\le\rho^{40}/12$. For small precision the [three steps](Lean/LogRank/TwiceRise.lean) from $m=2d-3k$ to $2d$ raise the guaranteed exponent of $\rho$ from $40$ to $60,70,75$. At larger precision the norm estimate suffices directly. The negative statements use the earlier necessary conditions on orders. These thresholds concern measurement schedules only. They give no lower bounds on the communication cost of a table.

### A shorter schedule inside the all-table protocol

[Horizon.uniform and Horizon.power_bound](Lean/LogRank/HorizonResult.lean) give the same bounds on $D$ as the graded protocol above, with fewer splits during construction of the lists. Set $k=m+1$ as before. In each of $k$ coefficient descents the previous construction used $2k$ splits. The [new iteration](Lean/LogRank/HorizonMany.lean) uses
$$
 h(k)=\max(0,\lfloor(k-10)/9\rfloor)
$$
per descent, with total retention cost counted at $k h(k)$. In particular $h(k)=0$ through $k=18$. These are auxiliary splits, not bits or communication rounds. The lower bound on the scale $v$ is unchanged.

* The [first slot](Lean/LogRank/HorizonPass.lean) vanishes for every residual before any split, since its columns are orthogonal to the graded evaluation span. Each further split supplies one additional order, including after recoding.
* At order $n$, positive probes discard words of length below $n$. When $(2k/L)^{2n}\le\varepsilon$, [damping](Lean/LogRank/HorizonTail.lean) alone bounds the squared unprojected read of the shortened square by $(2k+1)\varepsilon$. This is weaker than a bound of order $\varepsilon^2$ on every projected read. The [finite window](Lean/LogRank/HorizonWindow.lean) accepts either estimate independently at each order. [Weighted recovery](Lean/LogRank/HorizonRecover.lean) consequently retains its fourth-power price.
* In [the new descent](Lean/LogRank/HorizonLift.lean) use $L=v^{28}$ and $R=v^4$, keeping $LR=v^{32}$. Relax the tolerance to $b^{-6}$. Since $2k\le v$ and $b=v^k$, any required order satisfies $9n<k$. The [count](Lean/LogRank/HorizonCount.lean) and [price estimates](Lean/LogRank/HorizonCost.lean) keep the same final coefficient and radius bounds.
* For uniform Boolean refitting, [Horizon.cover](Lean/LogRank/HorizonCover.lean) shows that all $n\ge2$ with $2n<k$ suffice at the previous full-list price. An [even-only variant](Lean/LogRank/HorizonEven.lean) uses $n=2s$ with $s\ge1$ and $4s<k$, at a larger price. Both apply also to minimum-norm inputs. The even-only variant is independent of the shortened all-table protocol.

### An aggregate estimate for shared letters

[Exchange.variable_bound](Lean/LogRank/ExchangeResult.lean) controls a sum of overlapping insertions. Let $A,B$ index $m,n$ positions, respectively, and use real finite-dimensional coordinate spaces $O,J,I$. At each $a\in A$ let $C^a_j:O\to I$ be a family indexed by a basis of $J$. Assume
$$
 \sum_j (C^a_j)^\top C^a_j\preceq 1,\qquad
 \sum_j C^a_j (C^a_j)^\top\preceq \delta_a^2,\qquad \delta_a\ge0,
$$
where the right sides are scalar multiples of the respective identities. Let $p$ be a tensor with one $O$ index per $A$ position and one $J$ index per $B$ position. Require symmetry only in the $B$ positions. At site $a$ apply $C^a_j$ to that index and insert $j$ into the $J$ indices. Sum over the $n+1$ possible positions of the new symbol, dividing by $\sqrt{n+1}$. The sum over $a$ of squared norms of the results is at most
$$
   \left(m+n\left(1+\sum_a\delta_a\right)\right)\|p\|^2.
$$
No assumption about independence of the indices of $p$ enters the estimate.

The [position identity](Lean/LogRank/ExchangeOrbit.lean) leaves diagonal terms and exchanges. Fixing the exchanged symbol gives local blocks $K^a_{jk}=(C^a_k)^\top C^a_j$. The remaining coordinates are carried unchanged. [Rotating the shared index](Lean/LogRank/ExchangeCross.lean) bounds the interaction between two different sites by $\delta_a\delta_b$. A [Gram estimate](Lean/LogRank/ExchangeGram.lean) and [diagonal subtraction](Lean/LogRank/ExchangeBound.lean) give $\|\sum_a K^a\|^2\le1+(\sum_a\delta_a)^2$. Applying this estimate for each retained position proves the stated result.

For [the actual Hankel filters](Lean/LogRank/ExchangeHankel.lean), take at each site the array
$$
 \frac{1}{\sqrt{d+1}}\,\mathrm{shared}(H_i)\,((I-H_{i+l})\otimes I)
$$
with $H_j$ the regularized map at stage $j$ on words through length $d$. Its normalized slices satisfy the two bounds with $\delta=16^{-l}$ by [moving the residual next to the Hankel matrix](Lean/LogRank/ExchangeLink.lean). Thus $16^l\ge m$ suffices for an aggregate estimate of $(m+2n)\|p\|^2$. The starting stage and gap may also vary by site. The filter estimate concerns one shared letter. The bound on communication displayed above does not use this refinement.

### How much separation is needed at degree two?

For a schedule $g(m,n)$ use the same pair of stages $i,i+g(m,n)$ at all $m$ positions. The [linear energy condition](Lean/LogRank/GapSchedule.lean) asks for a constant $C$ such that the sum of squared norms of the insertions is at most $C(m+n)\|p\|^2$ for all finite alphabets, all real point configurations, all admissible unit-ball moments and all inputs symmetric in the $n$ retained positions. Admissible moments here lie in the span of evaluations with zero empty-word coefficient. Signed combinations are allowed.

[Gap.linear_iff_clog](Lean/LogRank/GapResult.lean) proves that this holds exactly when one nonnegative integer $b$ works for all sizes in
$$
  \lceil\log_{256}(\min(m,n))\rceil\le b+g(m,n),
$$
with the left side taken as zero for $\min(m,n)\le 1$. In particular any schedule bounded on the diagonal fails. The choice with $b=0$ and equality works. The base reflects the scale $16$ used by the filters.

For the [upper bound](Lean/LogRank/GapUpper.lean), the degree-two truncation leaves only the empty column on the shared side. The exchange terms then admit the bound $m(1+n/256^{g(m,n)})\|p\|^2$. For the [converse](Lean/LogRank/GapWitness.lean), the five fixed points $0,\pm e_0,\pm e_1$ give a unit-ball moment supported on the two repeated letters, with respective coefficients $1/2$ and $1/(2\cdot16^{g(m,n)})$. A unit input at stage zero forces at least $m(n+1)/(169\cdot256^{g(m,n)})$ energy. This characterizes a single insertion estimate. It does not impose a necessary cost on general communication protocols.

### A common cubic test for arbitrary gaps and dimensions

Each of the $m$ sites may use its own gap $\ell_a$. Write $S=\sum_a256^{-\ell_a}$, with the list of gaps allowed to depend on $(m,n)$. [Bands.test_iff](Lean/LogRank/BandsResult.lean) and [Bands.moments_iff](Lean/LogRank/BandsResult.lean) give four equivalent conditions.

* $(n+1)S\le K(m+n)$ with one $K$ for all sizes.
* The normalized insertion energy has a uniform linear bound for all finite arrays satisfying the two operator estimates with $\delta_a=16^{-\ell_a}$.
* The bound holds on actual moment inputs in every degree with one common moment and one starting stage across the sites.
* It holds on the [specified test](Lean/LogRank/BandsLower.lean) in degree three. For each size and list of gaps this uses a single moment from the span of evaluations on the Boolean cube, stage $m$ and a single basis input.

For the [upper estimate](Lean/LogRank/ExchangeSquared.lean) the energy is at most
$$
   \left(2m+n\left(1+\sum_a\delta_a^2\right)\right)\|p\|^2.
$$
To see why the square appears, apply the adjoint operator for one fixed symbol after insertion and sum the resulting pairings over that symbol. For two distinct sites the ordinary actions commute, so the [exchanged pairing](Lean/LogRank/ExchangeOff.lean) involves the two full block images. [Summing off the diagonal](Lean/LogRank/ExchangeBalance.lean) and using the rotated estimate gives the squared charges. Completing the square closes the estimate.

For the converse, [four private letters per site and one shared letter](Lean/LogRank/BandsWitness.lean) support two symmetric cubic terms per site. The two terms have a common marker and coefficients $16^{-m}/2$ and $16^{-m-\ell_a}/2$. [Polarization](Lean/LogRank/BandsPolar.lean) realizes each block by signed differences of Boolean evaluations. The small coordinate retains two thirds of its amplitude in the residual. The [selected matrix entries](Lean/LogRank/BandsEntry.lean) give a total energy at least $(n+1)S/576$ on a unit input.

In particular [Bands.sharp](Lean/LogRank/BandsResult.lean) extends the degree-two criterion for a common gap to all of these arrays. This threshold is for the insertion estimate. No claim about a necessary cost for general protocols follows from it.

## Quadratic communication and low-rank changes of the output

[BlockLift.necessary_two](Lean/LogRank/BlockExponent.lean) proves that every positive real exponent in a valid uniform log-rank bound must be at least $2$. The constant $C>0$ can be arbitrary, and the assertion includes the additive $+C$. The existence of *any* fixed exponent is still unresolved here.

The quadratic lower bound is known from [Pabbaraju, Sections 3–4 and Corollary 4.2](https://arxiv.org/abs/2608.02533v2). Our Lean proof follows the unambiguous terms and diagonal counting argument, using a four-letter gadget, a different selection of terms and a different spectral estimate. For $m\ge16$, [family_exists](Lean/LogRank/BlockBounds.lean) supplies a total Boolean table with

$
4^m\le r\le 2^{131328m},\qquad
m^2\le D\le8192m^2+1.
$

* For $n=64m$, the alphabet is a pair of bits. A site is active when both bits differ. A candidate names one block and its complete set of active sites, of size **at least** $m$. It tests inactivity on prefixes of other blocks. The [prefix lists](Lean/LogRank/BlockTape.lean) are chosen once for all subsets by a first-hit exponential moment argument. A [comparison of two hitting times](Lean/LogRank/BlockBoard.lean) rules out simultaneous candidates. One [factorization](Lean/LogRank/BlockFactor.lean) therefore gives the ordinary rank upper bound and a cover of the true cells. An [identity minor](Lean/LogRank/BlockPlant.lean) gives the opposite rank bound.
* On a single active block the answer must be true for each eligible set when all other blocks are quiet. The two local [Walsh kernels](Lean/LogRank/BlockKernel.lean) have disjoint supports. Summing over the eligible sets gives a [multiplier](Lean/LogRank/BlockSpectrum.lean) at least $1$ at the origin and at least $-2^{-m^2}$ everywhere. [Parseval and diagonal counting](Lean/LogRank/BlockDiagonal.lean) force every false cover to have at least $2^{m^2}$ members.
* [BlockCompetition](Lean/LogRank/BlockCompetition.lean) compares the errors of the two rectangle menus on this same table. The book's finite-cover theorem is used in converting cover bounds into errors and in the bounds for perturbed menus. The spectral estimate is independent of that theorem.

For every one-colour cover of size $k$, any product probability law admits a [monochromatic rectangle](Lean/LogRank/BlockProductSides.lean) with both side masses at least $1/(k+1)$. The rectangle can have either colour. Thus the grid cost $b_t$ in the next section is [at most](Lean/LogRank/BlockProduct.lean) $2\log_2(k+1)$ even with arbitrary repetitions of rows and columns.

### Two different modifications

1. [BlockSwitch](Lean/LogRank/BlockSwitch.lean) adds one AND bit per side by XOR and allows arbitrary row and column flips, including dependence on the auxiliary bits. The same board works for every pair of local flips. Each colour requires at least $2^{m^2}/8$ rectangles. Product rectangles remain large and $b_t=O(m)$ on all input lists. [A deletion version](Lean/LogRank/BlockTwistDelete.lean) gives the loss as a function of how many rows and columns remain.
2. [PanelRobust](Lean/LogRank/PanelRobust.lean) instead adds equality of two $m$-bit labels by XOR. Put $L=275421069312$ and $H(r)=1+\lfloor\log_2 r\rfloor$. There are base tables $F$ of arbitrarily large rank $r$ with the following properties.

   * For $F$, any product probability law admits a monochromatic rectangle of mass at least $2^{-262660H(r)}$. The price of every positive even grid on every pair of nonempty finite input lists is at most $262660H(r)$.
   * Choose **any** total Boolean table $G$ of the same shape with $r(G)^L\le r$. Set $T=F\oplus G$, $s=r(T)$. This includes $G=0$. Then $H(s)^2/L\le D(T)\le8194H(s)^2$.
   * If $d$ rectangles cover either selected colour of $T$, and the restriction of $T$ to each entire rectangle has rank at most $k$ with $k^L\le s$, then $d^L\ge2^{H(s)^2}$. The rectangles can overlap and contain both colours. Ordinary monochromatic menus below this bound have a unit error gap and the stated [stability under observation](Lean/LogRank/MenuStable.lean).

The [key calculation](Lean/LogRank/PanelLower.lean) fixes both extra labels and uses the rank bound on that slice together with the inherited short cover of the true cells of the original board. This controls the number of original diagonal indices in the slice. The [equality test](Lean/LogRank/LabelMarker.lean) ensures that every diagonal block of the modified table has both colours. The proof imposes no communication bound on $G$. The product-law and grid conclusions in the second construction concern $F$ itself. A fixed but very small positive exponent $1/L$ limits the ranks of the corrections and the local fits. These results are compatible with the log-rank conjecture.

## Even sign grids and the exponent in the original question

For a nonempty finite table let $S$ be $1$ on true cells and $-1$ on false cells. Draw $t$ independent uniform row indices and $t$ independent uniform column indices, with replacement. Define

$
B_t=\mathbb E\prod_{i,j=1}^t S(X_i,Y_j),\qquad b_t=-\frac{\log_2 B_t}{t}.
$

[EvenPanel](Lean/LogRank/EvenPanel.lean) and [ParityDebit](Lean/LogRank/ParityDebit.lean) implement this convention. For positive even $t$, any monochromatic rectangle of relative area $a$ gives $B_t\ge a^t$. This [restriction argument](Lean/LogRank/GridBlockPrice.lean) uses the nonnegativity of even powers after averaging one side at a time. In particular $B_t>0$ and $b_t\le D+1$.

For the [address table](Lean/LogRank/ParityPrice.lean) with $4^n$ leaves and $n>0$, take $t=2(n+1)3^n$ and alphabet size $q=4t\,4^{4(n+1)}4^n$. Each leaf reads its own address. The gate is $\Xi_2$ up to a permutation, from [Chiarelli, Hatami and Saks, Section 3](https://arxiv.org/abs/1801.08564). We substitute independent copies at all four inputs. Pinning $u$ leaves bounds the absolute mean by $u/3^n$. The [repeat count](Lean/LogRank/ParityHits.lean) controls the addresses that have to be pinned in each list of columns.

The result is $B_t\le 2^{t-t^2}$, $q^{2^n}\le r\le(7q)^{2^n}$ and $t-2\le D\le 37n3^n$. With $\alpha=\log_2 3$, [matched_scales](Lean/LogRank/ParitySharp.lean) gives, on these same tables and sides,

$
b_t,\ D=\Theta\left(\frac{(\log r)^\alpha}{(\log\log r)^{\alpha-1}}\right).
$

[arbitrarily_large](Lean/LogRank/ExponentFloor.lean) rejects every positive real exponent $c<\alpha$ for both $b_t$ and $D$ with the additive constant from the original statement. The examples have $t\le r$. This tests the grid approach. A stronger quadratic lower bound for $D$ is known, see [Pabbaraju, Corollary 4.2](https://arxiv.org/abs/2608.02533v2). No converse from grid moments to protocols is assumed in the communication bounds above.

## Scope

[The upstream problem](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/LogRankConjecture.lean) uses a total Boolean function, the real rank of its 0/1 table, and a deterministic binary protocol tree. [Protocol.lean](Lean/LogRank/Protocol.lean) reproduces the upstream definitions under their original namespace and license. The compilation does not import upstream conjecture declarations. [Growth.lean](Lean/LogRank/Growth.lean) defines `LogRank.Claim` with both positive real constants outside all the finite domains. The additive constant also covers ranks zero and one.

For the following statements $r$ is the real rank and $H(r)=1+\lfloor\log_2 r\rfloor$ for $r>0$, with $H(0)=1$. Names are in `LogRank` unless specified.

| Verified entry point | Conclusion |
| --- | --- |
| [`LogRankConjecture.log_lower_bound_all`](Lean/LogRank/Growth.lean) | The textbook lower bound, including rank zero with Lean's logarithm convention |
| [`computes_rank_succ`](Lean/LogRank/RowCodes.lean) | An unconditional $r+1$ bit protocol |
| [`finite_reduction`](Lean/LogRank/RowCodesReduced.lean) | At most $2^r$ distinct rows and columns, preserving rank, cost and both cover profiles |
| [`computes_of_covers`](Lean/LogRank/Halving.lean) | Overlapping covers of sizes $n<2^t$ and $m<2^h$ yield a $2ht$ bit protocol |
| [`computes_cover_height`](Lean/LogRank/LargeBlockLibrary.lean) | If $n+m\le 2^h$, the cost is at most $h(H(r)+1)$ by choosing a side at each rank reduction |
| [`claim_iff_covers`, `claim_iff_width`](Lean/LogRank/Criteria.lean) | Equivalence with a uniform $2^{A H(r)^p}$ bound on both rectangle covers, or on the nonnegative width of the 1-matrix over all tables |
| [`claim_iff_half`](Lean/LogRank/CriterionHalf.lean) | Equivalence with the one-sided condition below |

For each rank cap $R$, put $k=2^{A H(R)^p}$. In every table of rank $r\le R$, choose a side before seeing the private inputs. **Every** subset of the chosen side must contain a subset of relative size at least $1/k$ of rank at most $\lfloor(r+1)/2\rfloor$ against **all** inputs on the opposite side. The choice can differ between tables. Proving this for some fixed $A,p$ is still required. A proof of equivalence supplies no such constants.

## Relation to the monograph

Chapter 7 of [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336) treats a finite menu fixed before the target. Here the target is a cell of a given color and a strategy is an arbitrary legal monochromatic rectangle. Distinct cells have separated real codes. A common zero marker handles empty colors, empty rectangles and empty domains. [`covers_iff_menu`](Lean/LogRank/Menu.lean) invokes `StructureCompetition.W_le_iff_closed_nbhd_cover` to identify coverage by $k>0$ rectangles with zero menu error. [`claim_iff_menus`](Lean/LogRank/Criteria.lean) applies the identification to the original bit model. The two directional matchings in [`MenuObservation.half`](Lean/LogRank/MenuStable.lean) may use different partners. The threshold $1/2$ still detects coverage under errors smaller than $1/4$ in that model.

The monograph supplies the quantitative language and the finite-cover theorem. A bound on menu size as a function of the ordinary real rank is a further mathematical input. The nonnegative width predicate is imported from [PolygonXC](../PolygonXC/Lean/PolygonXC/Basic.lean).

### Actual subspaces and rounding

For fixed dimension and menu size this is a form of [Temlyakov's nonlinear Kolmogorov width](https://doi.org/10.1007/BF02312773) on a finite target set. A second application of Chapter 7 takes the actual 0/1 row vectors as targets in the sup norm. A strategy supplies a linear subspace for readout. This is related to the subspace selection question in §10.9 of the monograph. Its special sphere and codimension-two hypotheses are not assumed here.

- [realMenu_le_iff](Lean/LogRank/RealMenu.lean) treats spans of subsets of the actual rows. The finite-cover theorem identifies the exact cover at every nonnegative tolerance strictly below $1/(q+1)!$ for a dimension budget $q$. [RealMenuDet](Lean/LogRank/RealMenuDet.lean) proves the separation by an integer minor.
- [freeMenu_lt_iff](Lean/LogRank/RealMenuFree.lean) allows *all* real linear subspaces of dimension at most $q$, without assuming any basis appears in the table. The tolerance $1/((q+1)(q+1)!)$ suffices to round without increasing the dimension budget. The proof works with the infimum over menus.
- [claim_iff_cubic](Lean/LogRank/Quarter.lean) allows a much larger tolerance. At rank $r$ fix $q=\lfloor(r+1)/2\rfloor$. The claim is equivalent to the existence of uniform $A,p$ such that one side of every table admits at most $2^{A H(r)^p}$ arbitrary $q$-dimensional or smaller spaces approximating every actual vector to sup error strictly below $(4r+5)^{-3}$. [rank_round](Lean/LogRank/Round.lean) converts their assignments into an exact cover of rank at most $\lfloor(3r+1)/4\rfloor$ on the same side. Three successive reductions halve the rank surplus above one. This is still a **conditional protocol**. A uniform construction of those spaces is missing.

For the last rounding step, a hypothetical nonsingular $n$-row Boolean minor has determinant of magnitude at least one. In the [multilinear expansion](Lean/LogRank/Splice.lean) of the approximation plus its error, any nonzero term needs at least $n-q$ error rows. This gives $(4n)^n\varepsilon^{n-q}$ as an upper bound. Taking $n=\lfloor(3r+1)/4\rfloor+1$ makes $n\le 3(n-q)$, leading to the stated radius.


### Inverse-linear tolerance

[claim_iff_linear_approx](Lean/LogRank/LinearApprox.lean) further relaxes the free half-dimension menu hypothesis to **strictly less than $1/[4(r+1)]$**. The same constants $A,p$ work across all tables in the hypothesis, and the converse protocol may use different constants. The approximation covers the actual 0/1 rows or columns with all coordinates present.

For an $n$ by $n$ Boolean minor and an approximating matrix of rank at most $q$, a [squared determinant bound](Lean/LogRank/Hadamard.lean) gives $|\det M|^2\le(2n)^n\varepsilon^{2(n-q)}$. For $r\ge4H(r)+2$, selecting $n=r-\lfloor(r-2)/(4H(r))\rfloor$ forces the rank of every assigned set below $n$. The loss of a fraction of order $1/H(r)$ suffices by the [density criterion](Lean/LogRank/StableDrop.lean). The small ranks use a direct protocol. The new bound does not round to exactly half rank.

### Approximation tests on a subtable

These are **equivalences**. None proves that every table admits the required approximation.

| Lemma | What the proposed certificate needs to supply |
| --- | --- |
| [claim_iff_sparse_edits](Lean/LogRank/SparseCriterion.lean) | On a sufficiently large subtable, an exact real fit of rank at most $(1-1/g)r$ except on a fraction at most $b/r$ of the entries. The inverse density in bits, $b$ and $g$ have a common polylogarithmic bound. |
| [claim_iff_local_basis](Lean/LogRank/LocalApprox.lean) | On a subtable of area at least $2^{-D}$ of the original, a list of at most $r$ actual rows spanning the subtable. Only this list needs a fit of rank at most $\lfloor(r+1)/2\rfloor-\lfloor r/4\rfloor$ at the strict cubic tolerance. Up to $b$ entries per column **on average** may be corrected arbitrarily, where $b\le D$ and $16b\le r$. |
| [claim_iff_tube](Lean/LogRank/TubeCriterion.lean) | For $r\ge32$, a subtable of area at least $2^{-D}$ and $e\le r$ actual columns spanning it. On those coordinates a rank-$q$ fit has squared Euclidean error at most $b$ on every row, where $1\le b\le D$ and the expression below is at most $\lfloor(r+1)/2\rfloor$. |

Here $D=A H(r)^p$ with universal natural constants. For the last test the rank bound is

$$
256b\left\lfloor\frac{q(H(e)+4)}{3}\right\rfloor+
16b\left(\left\lfloor\frac{e}{256b}\right\rfloor+1\right).
$$

The proof groups the $e$ coordinates into $256b$ parts and keeps rows with one common set of parts where squared error exceeds $1/16$. At most $16b$ parts can be exceptional. A [minor estimate](Lean/LogRank/TubeRank.lean) controls the true rank of the remaining parts. [EuclideanFit.menu](Lean/LogRank/TubeCriterion.lean) converts the resulting family to a zero-error menu of actual real subspaces under the sufficient inequality $256b(q(H(e)+4)+1)\le e$. Its budget is $\lfloor e/2\rfloor$, half the length of the chosen list, which is half the rank when the list is a basis. The [energy estimate](Lean/LogRank/EnergyBasis.lean) is a separate projection lemma. Its general upper bound alone does not establish this sufficient inequality.

### Counting surviving columns

[Greedy.select](Lean/LogRank/GreedyBasis.lean) uses per-entry acceptance weights $0\le w_{xy}\le1$ on $S\times T$ with average loss $\mathbb E(1-w)\le b/r\le1/4$, for positive $r$. If every subset of at least half of $S$ has rank at least $k$ against all original columns, where $k\le r$, one can choose a subset $I$ of rank at least $k$ with

$$
\sum_{y\in T}\prod_{x\in I} w_{xy}\ \ge\ 2^{-4b}|T|.
$$

At each step at least half of $S$ lies outside the current span. The score of column $y$ is multiplied by its acceptance weight on the next selected row. Its guaranteed rate, averaged over the available choices, is at least $\max(0,1-2\mathbb E_{x\in S}(1-w_{xy}))$. The potential incorporates the remaining powers of the individual rates. Jensen's inequality gives the starting bound.

For exact agreement with an arbitrary real matrix $L$, [Greedy.strip_of_edits](Lean/LogRank/GreedyClean.lean) yields one of two full strips, with at least half of $S$ or at least $2^{-4b}$ of $T$. Each alternative has rank at most $\lfloor(r+\operatorname{rank} L)/2\rfloor$ in the ambient table of rank at most $r$.

For the uniform [Sparse.Rule](Lean/LogRank/SparseCriterion.lean), fix integers $R,a,b,g$ with $g\ge2$. For **every** table of rank $2\le u\le R$ suppose some submatrix retains at least a $2^{-a}$ fraction on each side and agrees, up to a $b/u$ fraction of the submatrix entries, with a real matrix of rank at most $(1-1/g)u$. Then [Sparse.Rule.greedy_protocol](Lean/LogRank/GreedyProtocol.lean) gives an actual deterministic binary protocol for every table of rank at most $R$, at cost at most

$$
2g H(R)\big(a+8b+1+H(R)\big)+8b+3.
$$

[Sparse.Edits.greedy_menu](Lean/LogRank/GreedyRigidity.lean) gives the corresponding one-step zero-error subspace menu, choosing the sending side before the inputs. [Stable.greedy_rigidity](Lean/LogRank/GreedyRigidity.lean) rules out the stated fit for rank $r\ge2$ when $4b\le r$ and the stability exponent is at least $2g(a+4b+2)$. These results give no universal choice of the three parameters with polylogarithmic growth.

### Exact zero rectangles and agreement

For a real matrix $E$ of rank $t$, take arbitrary row and column probability laws and let $\delta$ be the probability of a nonzero entry under their product. For $0<\theta<1$ and $\delta\le 1-\theta$, [ZeroBlock.of_density](Lean/LogRank/ZeroWeight.lean) yields an all-zero rectangle with row mass at least $\theta$ and column mass at least

$$
\left(1-\frac{\delta}{1-\theta}\right)^t.
$$

The proof stops when the span of the selected rows contains enough of the original row mass. The [weighted version](Lean/LogRank/ZeroWeight.lean) uses each column's own nonzero mass before taking the power. For uniform weights with $\theta=1/2$, the bound is $(1-2\delta)^t$. This is an **asymmetric** guarantee. It does not give the balanced square-root exponent in [Hunter, Milojević, Sudakov and Tomon, Conjecture 1.8](https://arxiv.org/abs/2411.13510).

Apply this to $E=M-L$, with both ranks at most $u$ and at most a $b/u\le 1/4$ fraction of disagreements, $b$ a nonnegative integer. [ZeroBlock.agreement](Lean/LogRank/ZeroUniform.lean) retains at least $2^{-4b}$ on each side with **exact** agreement and no bound on the changed entries. It uses $\theta=1/8$ when $b>0$.

This improves the preceding protocol under exactly the same uniform hypothesis. [Sparse.Rule.zero_protocol](Lean/LogRank/ZeroProtocol.lean) gives

$$
2g H(R)\big(a+4b+H(R)\big)+8b+3.
$$

The corresponding [Sparse.Edits.zero_menu](Lean/LogRank/ZeroProtocol.lean) invokes the finite-cover theorem through the real subspace formulation.

### Clipped loss

Separately, [clipped_block](Lean/LogRank/Clipped.lean) accepts arbitrary real fits $L$ of rank $q$ with mean $\min(1,|M_{xy}-L_{xy}|^2)$ at most $b/(4r)$ over a Boolean matrix $M$ of rank at most $r$, for positive integers $r,b$. It yields an exact submatrix of relative area at least $2^{-256b-2}$ and rank at most the tube bound above with $e=r$. Selecting the lightest half (or more) of the columns before choosing an actual basis ensures that enough rows have bounded total clipped loss. On a bucket of total clipped loss at most $1/16$, no clipping was active. [Stable.clipped_barrier](Lean/LogRank/Clipped.lean) applies this to every sufficiently large submatrix.

### Sharing real parameters across a sample

Fix a list of $r$ actual columns spanning the table. The coded rows are the vectors $u(x)$ of their $r$ bits. Choose a batch length $n>0$, a dimension $q\le \lceil r/2\rceil$, and one polynomial matrix $B_i(z)$ of shape $r$ by $q$ and degree at most $d$ for each position $i$. The $p$ real parameters $z$ are shared across all positions. The dictionaries are fixed before observing the sample.

[BatchFit](Lean/LogRank/BatchBasis.lean) permits a **new** $z$ for each successful tuple. At each position the equation $B_i(z)a_i=u(x_i)$ uses its own arbitrary real readout $a_i$. The protocol need not transmit any of these real numbers. For a bit budget $h$, set

$$
m=(2h+2)(r+1)(4r+5)^6,\qquad B=1+2n m r d.
$$

The test asks for $B^p\le 2^{hn}$ and a proportion at least $2^{-hn}$ of successful ordered tuples, sampled uniformly with replacement. The following are separate conclusions.

- [polynomial_strip](Lean/LogRank/BatchBasis.lean) gives a subset of rows of relative size at least $2^{-2h-2}$ and true rank at most $\lfloor(3r+1)/4\rfloor$ against *every* column. This is one subset, with a relaxed rank bound.
- [AllBatches.menu](Lean/LogRank/BatchMenu.lean) assumes every tuple succeeds. It gives a fixed zero-error menu of at most $2^{2h+2}(r+1)$ actual row spans at the relaxed dimension, via the Chapter 7 theorem.
- [claim_iff_batch](Lean/LogRank/BatchCriterion.lean) proves equivalence with the first test for rank $r\ge 2$ in either orientation, with $h=A H(r)^j$ for some uniform natural constants $A,j$. The necessity proof already works with a fixed subspace, batch length one and no real parameters. The converse handles the full stated adaptive test.

[ScoreSpan](Lean/LogRank/ScoreSpan.lean) uses a largest minor on fixed basis columns to dominate all absolute scores by the sum on as many rows as the rank. [ScoreBatch](Lean/LogRank/ScoreBatch.lean) applies this to products, whose row sums factor. [RidgeGram](Lean/LogRank/RidgeGram.lean) controls the residual via the invertible matrix $I+BB^\top$ even if the dictionary loses rank. A common scale exists for the finite set of chosen fits. [RidgePolynomial](Lean/LogRank/RidgePolynomial.lean) clears the determinant denominator and bounds the product-score rank by counting monomials. [Ridge.batch_descent](Lean/LogRank/RidgeBatch.lean) extracts one position and one parameter value. Inverse-cubic rounding on the coded columns and equality of ranks on a spanning list give the claimed strip. No bound on coefficient magnitudes, number of possible settings, or numerical precision is assumed.

These are quantifier and cost reductions. The missing existence proof must construct the required dictionaries for **every** Boolean table, or prove a different uniform bound.

## A finite square test for the two directions

Fix **any** nonnegative integers $b,j$. Use $L=r b H(r)^j$, and $q=\lceil r/2\rceil$. The theorem [claim_iff_exact_square](Lean/LogRank/SquareExact.lean) proves that the following statement is **equivalent** to the original log-rank conjecture.

There are uniform natural constants $A,p$ such that for every $r\ge 2$ and $N\ge\max(r,2^{A H(r)^p})$, each $N$ by $N$ Boolean table of real rank exactly $r$ contains an $r$ by $r$ submatrix agreeing with some real matrix of rank at most $q$ except at at most $L$ positions.

- Choose $r$ distinct row indices and independently $r$ distinct column indices. Row profiles and column profiles may repeat. The square need not be principal. Replacement values may be **arbitrary reals**. The list of exceptions need not be chosen before seeing the square.
- The budget is relative to the host rank, regardless of the rank of the selected square. For $b=0$ no changes are permitted.
- The negation [not_claim_iff_rigid](Lean/LogRank/SquareExact.lean) requires, for every $A,p$ and every starting rank, a larger rank and such a host where **every** selected square disagrees with **every** real rank-$\le q$ fit in **more than** $L$ entries. Finding a single example cannot refute the conjecture. For an individual rigid host [Rigid.communication](Lean/LogRank/SampleHost.lean) proves cost greater than $d$ whenever $2^{d+1} r\le N$.
- [claim_iff_fixed_square](Lean/LogRank/SquareCriterion.lean) permits the single size $N=2^{A H(r)^p}$ when testing hosts of rank **at most** $r$. Passing from a cap to exact rank at fixed size uses [one Boolean toggle per added rank](Lean/LogRank/SquareToggle.lean), which consumes one unit of the local edit allowance at each step. The proof of the reverse implication for exact rank therefore applies the cap argument with an enlarged budget.

**Why the converse works.** From a putative highly stable table, sample host positions with replacement. [host_to_pairs](Lean/LogRank/SampleFreeze.lean) charges all choices of positions in a successful host. If many sampled row lists have low rank, [frequent_drop](Lean/LogRank/SampleRank.lean) already gives a dense low-rank strip. Otherwise [validation](Lean/LogRank/SampleFrequent.lean) fixes a list of high rank, the pivot positions, masks and observed training columns. [SampleEncode](Lean/LogRank/SampleEncode.lean) represents the unknown edited entries of the training columns by shared real parameters. Each fresh column can have its own mask and readout. The score bound from the preceding section applies. [Unmasking and cross rank](Lean/LogRank/SampleMask.lean) recover a strip measured on the full table. Both alternatives contradict the high stability assumption. The [explicit estimate](Lean/LogRank/SampleHost.lean) then supplies a rigid host. In the forward direction, a sufficiently large monochromatic protocol rectangle gives an unedited witness.

The universal assertion and its negation are both unresolved here. The checked results are the equivalences, the quantitative reductions, and the conditional lower bound.

## A product-space sufficient condition

[ProductCriterion.lean](Lean/LogRank/ProductCriterion.lean) proves $ \mathrm{PolyProduct}\Rightarrow\mathrm{Claim} $. The following condition is still unproved in general.

* For each table of rank $r\ge2$, choose an orientation and $r$ spanning columns. Subtract a real matrix $B$ of rank at most $\lceil r/2\rceil-1$ on those columns, with squared residual row norms at most $r+1$.
* Choose a function space $V$ containing the residual columns and $1$, and a nonzero space $S$ in the span of degree-at-most-$m$ row features. The pointwise product span must satisfy $\dim(VS)\le K\dim S$, with $K\ge1$ and both $m,K$ bounded by a common polynomial in $H(r)$.

The [linear growth argument](Lean/LogRank/ProductGrowth.lean) uses a Petridis-type minimization with a shifted dimension. It produces one nonzero $U\subseteq S$ with $\dim(V^jU)\le K^j\dim S$ simultaneously for every $j$. Functions may vanish. The proof accounts for the kernel of multiplication by each function.

Take any nonzero $a\in U$. On its support every translated Gram matrix of the residual vectors, raised entrywise to a positive power $d$ with $2^d\ge\dim S$, has rank at most $(2K)^d$. This follows by [multiplying by $a$ and dividing on its support](Lean/LogRank/ProductMoment.lean). The [ball refinement](Lean/LogRank/CapStep.lean) uses a maximum-minor spanning family to shrink the squared radius by a factor $1-1/(4L^2)$ with at most $1+2L^d$ choices per step, where $L=2K$. Iteration gives the precision required for exact rank rounding. [ProductMenu.lean](Lean/LogRank/ProductMenu.lean) obtains an actual rank menu on this support. A lower bound on the support fraction uses stability at the appropriate feature degree. No unconditional support fraction is assumed.

## Linear relations in the product space

[claim_iff_relations](Lean/LogRank/RelationCriterion.lean) gives another equivalent formulation. Let $h$ be a fixed polynomial budget in the bit length of $r$. For each table of rank $r\ge2$, choose the side, let $V$ be the full column space viewed as functions on that side, and choose $1\le g\le h$ and a nonzero space $S$ of real functions. The requirements are

* $\dim(VS)\le(1-1/g)r\dim S$ for the span of pointwise products.
* All members of $S$ are polynomials of degree at most $2^h$ in at most $h$ common real functions, with arbitrary real coefficients. This holds in particular if $\dim S\le h$. The joint values can all be distinct.
* Either $S$ lies in the span of degree-at-most-$h$ row features, or every nonzero member of $S$ has support fraction at least $2^{-h}$.

Here $h=A H(r)^p$ with fixed natural $A,p$. In the forward direction one large half-rank strip suffices. Take $S$ to be the line through its indicator and $g=3$. The reverse implication works for the full class. [claim_iff_product_choice](Lean/LogRank/RelationCriterion.lean) allows choosing either this criterion or the preceding small-product test separately on each instance.

**From relations to a fixed menu.** Take $h\ge H(r)$. [RelationSpace.lean](Lean/LogRank/RelationSpace.lean) treats the kernel of multiplication as equations with coefficients in $S$. At the points where the specialized equations have rank below $r/g$, the evaluation functionals cannot span the dual of $S$. Otherwise at most $\dim S$ such points would detect every equation, contradicting the size of the kernel. A nonzero $w\in S$ therefore vanishes on all those points.

On the support of $w$, every row satisfies a homogeneous system of rank at least $r/g$. [KernelScore.lean](Lean/LogRank/KernelScore.lean) gives a rational score equal to one on the kernel. A common regularization scale works for the entire finite list. [KernelNet.lean](Lean/LogRank/KernelNet.lean) selects representatives using the score rank. The number of equations has no effect on the degree bound. [FractionalRound.lean](Lean/LogRank/FractionalRound.lean) uses tolerance $(4r+5)^{-2g}$ to recover Boolean rank. [Deficit.menu](Lean/LogRank/RelationMenu.lean) concludes zero error in the monograph's fixed-menu model, using at most $2^{64h^3}$ subspaces of dimension at most $r-\lceil r/(2g)\rceil$ on this support. The support can be tiny without the third requirement above.

In particular [Stable.expands](Lean/LogRank/RelationStable.lean) proves strict expansion $\dim(VS)>(1-1/g)r\dim S$ simultaneously for every such parameterized space inside the degree-$h$ features on a table stable at that degree with exponent at least $132h^4$. Transposition gives the same statement on the other side. The existence of suitable witnesses for arbitrary tables remains open.

## Product increments after a choice of control functions

This test keeps the full original rank on the side under study. Write $V$ for the column space on the row domain, $r=\dim V$, and $h$ for a positive integer parameter. Call a function space encoded at $h$ if it has a common polynomial description by at most $h$ real functions and total degree at most $2^h$, as above. In particular **every** space of dimension at most $h$ is encoded.

Fix any encoded control space $P$ containing $1$. Put $O=(V+\mathbb R1)P$ and
$$
z(U)=\dim(O+VU)-\dim O.
$$
[Outside](Lean/LogRank/ExceptionalCriterion.lean) means there exists a single $B\subseteq V$ of dimension strictly less than $r/h$ such that
$$
 z(U)>(1-1/h)r\dim U
$$
for **all** nonzero encoded $U\subseteq V$ with $U\cap B=0$. The space $B$ may depend on $P$. The bound applies to a whole block of directions at once.

[Locked.outside](Lean/LogRank/ExceptionalCriterion.lean) proves this for every such $P$ if $H(r)\le h$, $K=64h^2\le r$, and every row strip of relative size at least $2^{-(64K^3+512h^2)}$ has rank strictly above $r-\lceil r/(2K)\rceil$. The hypothesis concerns just one orientation.

* First make [one common restriction](Lean/LogRank/ThickRestriction.lean) for the space $(V+\mathbb R1)P^{2^{20h}}$. Every nonzero restricted member then has an absolute support fraction at least the reciprocal of the unrestricted space dimension. This gives [simultaneous expansion](Lean/LogRank/UniformExpansion.lean).
* On this restriction choose $S=P^j$ with $\dim(PS)\le(1+1/K)\dim S$ by [comparing consecutive powers](Lean/LogRank/SlowPower.lean). All the spaces $S+US$ stay in the specified ambient space.
* Maximize $\dim B$ subject to $\dim(S+BS)\le\dim S+(1-1/(4h))\dim B\dim S$. [Accounting modulo the common space](Lean/LogRank/ExceptionalSpace.lean) bounds $\dim B$ and rules out the same saving for any nonzero disjoint block. Finally $V(S+US)$ has dimension at most $(r+1)\dim(PS)+z(U)\dim S$ by [lifting the quotient](Lean/LogRank/ProductIncrement.lean). Comparison with uniform expansion proves the displayed strict bound. Dimensions of $B,U$ in this step are taken before the common restriction.

**Equivalent target.** [claim_iff_exceptional](Lean/LogRank/ExceptionalExact.lean) asks for uniform natural $A,p$. Put $h=(A+3)H(r)^{p+1}$. For each table with $r\ge64h^2$, it must be possible to choose a side and retain at least a $2^{-h}$ fraction of it, **still of rank $r$**, on which some encoded $P$ containing $1$ violates Outside. Explicitly, for each proposed exceptional space, an offending disjoint block may be chosen afresh. The reverse implication uses the strip bound, and handles smaller ranks by the elementary protocol. For the forward implication, [pad_thin](Lean/LogRank/ExceptionalPad.lean) augments a large half-rank strip by an information set for the missing directions. Those directions are then closed under multiplication by the columns, so constant controls already suffice. Existence of such restrictions and witnesses on all tables has not been proved.

## Simultaneous growth on the two sides

[not_claim_iff_joint](Lean/LogRank/JointGrowth.lean) keeps the same table for both orientations. The conjecture fails if and only if for every pair of natural numbers $A,p$ there are a nonempty finite Boolean table of rank $r\ge2$ and an integer $h$ with
$$
 h\ge \max(H(r), A H(r)^p),\qquad h^8\le r,
$$
having **all** the following properties on both sides.

1. Every subspace $U\subseteq V$ of dimension at least $1+\lceil r/h\rceil$ satisfies $\dim(US)>h\dim S$ for every nonzero space $S$ in the span of the degree-at-most-$h$ row features. These are arbitrary real subspaces. Neither needs a basis of labels.
2. No restriction at density $2^{-h}$ or greater retaining rank $r$ admits a control space violating Outside at $h$.
3. Neither the parameterized deficit test nor the small-product test in [ProductChoice](Lean/LogRank/RelationCriterion.lean) succeeds at budget $h$.

The first property implies strict [mixed growth](Lean/LogRank/MixedProducts.lean). For a nonempty list of allowed spaces $U_i$ and a nonzero starting space $S$ in degree at most $d$, if $d+t\le h+1$ then
$$
 \dim(U_1\cdots U_t S)>h^t\dim S .
$$
Each factor is freely chosen and repetitions are allowed. The last multiplication only needs its input to be in degree at most $h$. The reverse direction of the equivalence already follows from item 3. The extra restrictions in items 1 and 2 are obtained in the forward direction by passing to one stable table.

**Why projection works.** If $S\ne0$, $\dim(US)\le K\dim S$ with $K\ge1$ and $\dim(US)<2^n$, then [short_saturation](Lean/LogRank/Saturation.lean) selects $0\ne T\subseteq S$ and $W\subseteq U$ of dimension at most $Kn$ with $W^jT=U^jT$ simultaneously for every $j\ge0$. A [maximal-rank pencil](Lean/LogRank/MaxPencil.lean) controls the remaining dimension after each new direction. Multiplication by one nonzero element of $T$ gives a bound of $(j+1)^{Kn}\dim S$ on the dimension of the $j$th power of $U$ on its support.

[ProjectedExpansion.lean](Lean/LogRank/ProjectedExpansion.lean) applies saturation after adjoining constants. The [measurement equations](Lean/LogRank/MeasuredEquations.lean) fix ratios of real linear measurements and have a separate case for the all-zero profile. [HilbertKernel.lean](Lean/LogRank/HilbertKernel.lean) charges the score rank to the actual power dimension. For $H(r)\le h$, $1\le g\le h$, $U\subseteq V$, $\dim U\ge1+\lceil r/g\rceil$, $0<\dim S\le2^{h^2}$ and $\dim(US)\le h\dim S$, some nonzero member of $S$ has a support with zero fixed-menu error at dimension $r-\lceil r/(2g)\rceil$ and budget $2^{256h^5+h}$. Turning this into a large strip requires control on the size of the support. A stable table of feature degree $h$ and exponent at least $518h^6$ supplies that control for seeds in those features.

This places joint restrictions on a hypothetical counterexample. It does not determine whether such tables exist at unbounded scales.

## Coupled quadratic bounds

Let $V$ and $W$ be the column and row spaces of the same $0/1$ matrix $M$, both of dimension $r$. For $P\le V$ define
$$
 C(P)=M^\top(P^\perp)\subseteq W,\qquad
 \Delta(A,B)=\dim(A+B)-\dim A .
$$
All products of function spaces below are spans of pointwise products. [DualCut.lean](Lean/LogRank/DualCut.lean) proves $\dim C(P)=r-\dim P$. With $c(V,P)=\Delta(P+P^2,VP)$ it gives
$$
 c(V,P)+c(W,C(P))\le\dim P\,\dim C(P).
$$
In a split $M=A+B$ adapted to $P$, the identity $2AB=(A-A^2)+(B-B^2)$ makes the two changes compete for the same mixed pairs. [PairedRank.lean](Lean/LogRank/PairedRank.lean) proves the requisite quotient rank estimate with independent error spaces on the two sides. [SquareCut.lean](Lean/LogRank/SquareCut.lean) counts the pure pairs with multiplicities as well.

The [nested bound](Lean/LogRank/FlagBound.lean) holds for any disjoint $P,U\le V$ of dimensions $p,k$ and **any** $L\supseteq V+VP$. It states
$$
 \Delta(L,VU)+\dim C(P)^2-\dim C(P+U)^2
 \le (r-p)k-\binom{k}{2},
$$
where $\dim C(P)^2$ denotes the dimension of the square space. The proof removes the contribution of $P$ before squaring the remaining matrix. Its square has columns in $L$, allowing the remaining pure and mixed pairs to be counted directly. Two separate upper bounds on initial segments would not justify the subtraction. Along a nested sequence with minimal $L$, the left sides telescope. Taking the entire space in one step gives $2(\dim V^2+\dim W^2)\le r(r+3)$. The [joint lower bounds](Lean/LogRank/LocalSlots.lean) at $h\ge2$ give $\min(\dim V^2,\dim W^2)>hr$. Both estimates are compatible when $r$ is large compared with $h$.

Here is a test for those same joint obstructions, on either side and on **every** strip of relative size at least $2^{-h}$ retaining the original rank. Recompute $M,V,W,C$ on the strip, and fix an encoded control space $S$ at budget $h$ containing the constants. For each $w\in V$, allow a separate choice of $P\le V\cap S$. Collect all $w$ for which some such $P$ satisfies
$$
 h\big(\dim P +\dim C(P)^2-\dim C(P+\mathbb Rw)^2\big)\ge r .
$$
[strip_bound](Lean/LogRank/LocalSlots.lean) proves that the span of the entire collection has dimension strictly below $r/h$. The [higher-dimensional statement](Lean/LogRank/LightFlags.lean) puts a single exceptional space before the choices of $U$ and $P$. For any nonzero encoded $U\le V$ disjoint from that space,
$$
 h\left(pk+\binom{k}{2}+\dim C(P)^2-\dim C(P+U)^2\right)< rk .
$$
The proof uses the Outside lower bound on new products after the controls in $S$ have been allowed for free. These tests give additional restrictions on a hypothetical obstruction. The estimates do not establish that a violating direction must exist.

## Simultaneous generation at every degree

For every finite Boolean table there is a choice of $C\subseteq V$ of **minimum dimension** subject to $V^2=V+CV$, such that with $Z=M^\top(C^\perp)$,
$$
 \dim C+\dim Z=r,\qquad ZW=W^2.
$$
[CoupledFill.lean](Lean/LogRank/CoupledFill.lean) proves the selection, allowing any background space containing $V$ in the left-hand quotient. The choice matters. For the displayed version, adjoining the constants on the left gives $\dim(C+\mathbb R1)+\dim Z\le r+1$. By [PairedPowers.lean](Lean/LogRank/PairedPowers.lean) the same pair works for all real seed spaces $S,T$ and all $i,j\ge0$,
$$
 (C+\mathbb R1)^i (VS)=V^{i+1}S,\qquad Z^j(WT)=W^{j+1}T.
$$
Generation persists under arbitrary pullback. Minimality and the dimension identity refer to the original table.

**Selection.** The case $C=0$ is immediate. In positive minimum dimension, take a hyperplane $P$ maximizing $\dim(V+PV)$ among those extendible to an optimal space. [SquarePivot.lean](Lean/LogRank/SquarePivot.lean) chooses an extension $C=P+\mathbb Ru$ with $u^2\notin V+PV$. If all nearby extending vectors had squares in $V+PV$, second differences and polarization would put the entire square there. [SpaceLifts.lean](Lean/LogRank/SpaceLifts.lean) supplies the required rank semicontinuity. For each real linear functional $\ell$, move $p\in P$ to $(1+t\ell(u))p-t\ell(p)u$. The same square stays out for all sufficiently small $t$ by [maximality](Lean/LogRank/TiltPivot.lean).

Write $M=D+B$ with columns of $D$ in $C$ and rows of $B$ in $Z$. The entrywise square of $D$ equals $M$ modulo a matrix with rows in $ZW$. If $D_y=p_y+c_yu$ is a column, the distinguished coordinate in the moving presentation of $(1+t\ell(u))D_y$ is $c_y+t\ell(D_y)$. The [quotient rank estimate](Lean/LogRank/CoordinateLaw.lean) forces its square as a function of $y$ into $ZW$. Second differences imply $(\ell(D_y))^2\in ZW$ for every $\ell$. Polarization now puts all products of rows of $D$ into $ZW$, proving the claimed equality.

**Growth rates.** For $a_i=\dim(V^iS)$ and $b_j=\dim(W^jT)$, [paired_rate](Lean/LogRank/JointRate.lean) proves for $i,j\ge1$ and positive denominators
$$
 i\left(\frac{a_{i+1}}{a_i}-1\right)+
 j\left(\frac{b_{j+1}}{b_j}-1\right)\le r-1 .
$$
The checked statement is cross-multiplied and also holds at zero dimensions. The [one-sided estimate](Lean/LogRank/GradedRate.lean) holds even in successive quotients. For $UD\subseteq E$,
$$
 (n+1)\Delta(E,U^{n+1}S)\le (\dim U+n)\Delta(D,U^nS).
$$
The proof filters by the number of factors from a codimension-one subspace. [HilbertSlice.lean](Lean/LogRank/HilbertSlice.lean) bounds the contribution from the additional line at each step. Applying the estimate in the two smaller generating spaces gives the joint bound. This excludes simultaneous growth close to the separate maximal rates. It still allows both rates to be much larger than a power of the logarithm at the degrees tested by the current joint obstruction.

## Symmetric tables with restricted growth

For **each fixed** natural number $t$, [claim_iff_test](Lean/LogRank/DiluteCriterion.lean) proves an equivalence with the original conjecture. Write $H(s)=\lfloor\log_2 s\rfloor+1$ for positive ranks. The remaining assertion in this formulation is as follows.

There are natural numbers $A,p$ such that every symmetric Boolean table $G$ of rank $s\ge3$ satisfying the following growth condition has a set of rows of relative size at least $2^{-A H(s)^p}$ and rank at most $\lceil s/2\rceil$ against all columns.

The growth condition asks for an integer $k$ with $H(s)^t\le k^{t+1}$. On **every** pullback of the column space along a map from a finite set, write $U$ for the resulting space. For all real function subspaces $S,D,E$ on that set with $UD\subseteq E$ and every $i\ge1$ it requires
$$
 2^k\Delta(E,U^{i+1}S)\le s\,\Delta(D,U^iS).
$$
The right side uses the original rank $s$. Taking zero backgrounds and constant seed already gives $\dim U^2\le s^2/2^k$. For example, $t=9$ gives $k\ge H(s)^{9/10}$. The saving is subpolynomial in rank for each fixed positive $t$. The theorem does not allow the exponent of the test to vary with rank.

**Why this test is enough.** In the forward direction the [real menu](Lean/LogRank/RealMenuCriterion.lean) yields a large strip. Symmetry removes the choice of side. The dependency audit traces this use to Chapter 7. In the reverse direction, start with a stable table $F$ of rank $r\ge3$ and form the [symmetric lift](Lean/LogRank/MirrorRate.lean)
$$
 G((x,y),(x',y'))=F(x,y') F(x',y).
$$
This has rank $r^2$. The single-factor quotient estimate gives a multiplier at most $2r/3$ for each pulled-back factor above degree one. [ProductRate.lean](Lean/LogRank/ProductRate.lean) multiplies the bounds, using the intermediate quotient by one factor times $D$. A tensor product of $k$ copies of $G$ therefore satisfies the required saving with rank $s=r^{2k}$.

The rows under test may depend on all the coordinates. [TensorFibers.lean](Lean/LogRank/TensorFibers.lean) proves linear independence for varying lists of rows in the fibers of independent first rows. [RankRetention.lean](Lean/LogRank/RankRetention.lean) uses this and dense sections to add the fractional rank losses, spending one bit of density at each step. With losses at most $1/(8k)$ per original factor, every tested row set retains at least $3s/4$ of rank. For $s\ge3$ this contradicts rank at most $\lceil s/2\rceil$. Choosing $k=(2H(R))^t$ for an initial rank bound $R\ge r$ keeps the required stability exponent polynomial in $H(R)$. [SymmetricPower.lean](Lean/LogRank/SymmetricPower.lean) constructs the common table. The proof covers ranks below three separately.

This reduction does not show that restricted growth supplies the desired large row set. Proving that statement for even one fixed $t$ would settle the original conjecture.

## A common generating space

There is also a formulation of the symmetric test involving only degree two. For any finite real function space $V$, [common](Lean/LogRank/CommonGenerators.lean) selects $C\subseteq V$ of minimum dimension $q$ with $CV=V^2$. One can require
$$
 2\dim C^2=q(q+1)\le2\dim V^2 .
$$
More generally, minimizing subject to $V^2\subseteq L+CV$ for a fixed background $L$, one can arrange $2\Delta(L,C^2)=q(q+1)$. [PivotRecovery.lean](Lean/LogRank/PivotRecovery.lean) and [PivotSquare.lean](Lean/LogRank/PivotSquare.lean) use the moving hyperplane argument on the sums of all pairs of basis vectors, including diagonal pairs. In the resulting table the row products isolate every unordered pair. The quotient must retain all of these directions.

A common list of $q$ directions satisfying $CV=V^2$ bounds the growth in every pullback and every compatible quotient above degree one by $q$. Conversely the quotient bound at degree one and seed $1$ gives the [minimality inequality](Lean/LogRank/CommonGenerators.lean) without shrinking the seed. The earlier maximal-rank iteration then gives a common list of length at most $2K H(s)$ for integer growth bound $K\ge1$ and $s=\dim V$.

For each fixed $t$, [claim_iff_list](Lean/LogRank/GeneratorCriterion.lean) shows that the original conjecture is equivalent to the preceding symmetric strip assertion with this alternative hypothesis. For some $k$ with $H(s)^t\le k^{t+1}$ there exists $C\subseteq V$ such that
$$
 CV=V^2,\qquad 2\dim C^2=q(q+1),\qquad 2^k q\le 4 H(s)s,\qquad q=\dim C.
$$
The proof of sufficiency passes through the uniform quotient test. Necessity uses the real menu theorem. The two growth hypotheses are not asserted equivalent at the same constants on a single table.

There are two cautions about these choices.

* For a [joint obstruction](Lean/LogRank/GeneratorLower.lean) with $h\ge2$ and rank $r\ge2$, the minimum $q$ for the background $L=V$ satisfies $h(h-1)<q<r-h(h-1)-1$. One choice attaining that dimension simultaneously has full quadratic increment and generates the opposite square by its annihilator. This follows by comparing the consecutive bounds to actual expansion at degree $h$.
* [CoordinateExclusion.lean](Lean/LogRank/CoordinateExclusion.lean) proves that a simultaneous choice cannot contain **any** nonzero actual column. Its opposite cut would vanish on the index of that column. Consequently one cannot in general replace the chosen linear combinations by a subset of the original columns.

## Positive rectangle costs and signed cancellation

[claim_iff_signed](Lean/LogRank/SignedCost.lean) gives a test in terms of the sign table while keeping $r$ equal to the real rank of the original $0/1$ matrix. Suppose
$$
 2F(x,y)-1=\sum_{i=1}^{m} a_i(x)b_i(y),\qquad
 \sum_i |a_i(x)b_i(y)|\le B
$$
for all entries, with $B\ge1$ an integer. Choose $k$ with $4mB\le 2^k$. For $r\ge4$ [signed_drop](Lean/LogRank/SignedCost.lean) gives a strip on one side with relative size at least $2^{-kB(H(r)+1)-6}$ and rank at most $\lceil r/2\rceil$ against **all** the inputs on the other side. The uniform assertion that every table admits such a decomposition with $kB$ bounded by a fixed polynomial in $H(r)$ is equivalent to the conjecture. Each table or restriction may use its own factors. A deterministic protocol gives variation one by subtracting the two nonnegative color factorizations.

A more general [aggregate criterion](Lean/LogRank/ScoreMenus.lean) uses two real scores $G_0,G_1$. A function has [positive rectangle cost](Lean/LogRank/RectangleCost.lean) at most $L$ if for every signed test $w$ whose sum on every rectangle is at most some $D\ge0$, the sum of the function times $w$ on every rectangle is at most $LD$. This definition makes costs subadditive under addition and submultiplicative under pointwise multiplication for nonnegative cost bounds. A nonnegative separable term has cost at most its maximum entry. For each color the cost is bounded by $2^k$. If the sum $Z$ of the correct scores to power $t$ is at least the area, and the sum of incorrect scores to the same power lies in $[0,Z/(2r)]$, the strip bound holds with $kt+6$ in the exponent.

[MomentScore.lean](Lean/LogRank/MomentScore.lean) uses the signed test $1-r\,1_{\text{wrong}}$ for each color. One rectangle of relative area at least $2^{-kt-2}$ has minority fraction at most $1/r$. [MomentDrop.lean](Lean/LogRank/MomentDrop.lean) uses the earlier sparse-edit argument. Counting successful strategies in a Chapter 7 menu supplies one direction of the aggregate equivalence. For the signed version, write $A(x,y)$ for the absolute sum. The correct and incorrect scores are $A+1$ and $A-1$. [PositivePieces.lean](Lean/LogRank/PositivePieces.lean) bounds their costs and [ScoreBoost.lean](Lean/LogRank/ScoreBoost.lean) takes $t=B(H(r)+1)$.

The benefit of allowing cancellation is a concrete intermediate goal. Ordinary rank alone supplies no variation bound of the required size in these arguments.

## Relative balance under a joint law

The [symmetric obstruction](Lean/LogRank/SymmetricBalance.lean) is an exact alternative. Fix any $t\ge0$. The conjecture fails if and only if for every $A,p\in\mathbb N$ one can find a nonempty symmetric table $G$ of rank $s\ge3$ satisfying the **common-list** hypothesis above and a symmetric probability array $\mu$ on its input pairs with both of the following properties. Here $S=2G-1$, $H=(A+1)\ell(s)^{p+1}$, $r=\max(4,s)$, $u=H(\ell(2r)+1)$ and $L=8\cdot 2^H H$, with $\ell$ denoting bit length.

* The density relative to uniform on all pairs is at most $32r L^u(1+2^H(H+1))^2$ at every entry.
* **Every** rectangle $Q$ satisfies
  $$
    \left|\sum_{(x,y)\in Q} S(x,y)\mu(x,y)\right|
      <\frac{\mu(Q)+2^{1-H}}{2H+1}.
  $$

The law need not be a product or have uniform marginals. [RelativeBalance.lean](Lean/LogRank/RelativeBalance.lean) takes both colors into account, including the empty rectangle. Symmetrization adds the law to its transpose before normalization. No assertion of the earlier Stable or Joint properties for this same witness is needed in the proof.

**How weak bias suffices.** At a given rank, let $B,h$ be positive integers. Under any tested joint probability, a vote for color $b$ on a rectangle receives $B$ on correct cells, $-(B+1)$ on incorrect cells and zero outside. [EdgeCriterion.lean](Lean/LogRank/EdgeCriterion.lean) uses $B=h=H$. If some vote always has expectation at least $2^{-h}$, it suffices to find such a vote for weights up to the density cap. The reverse implication from a protocol uses the [finite menu for each color](Lean/LogRank/MenuEdge.lean).

After $n$ votes $v_i$, use the shortfall $[n-2^h\sum_i v_i]_+$ as the next weight function. If it is too concentrated, use the empty rectangle and charge the error explicitly. [VoteEnergy.lean](Lean/LogRank/VoteEnergy.lean) bounds the sum of squared shortfalls at the cap number $n$ of steps by $2N(1+2^h(B+1))^2n$ with $N$ the number of cells. [VoteScale.lean](Lean/LogRank/VoteScale.lean) rescales both counts together. [VotePenalty.lean](Lean/LogRank/VotePenalty.lean) retains the cost of every exceptional cell, and [EdgeScores.lean](Lean/LogRank/EdgeScores.lean) obtains the aggregate power test and a large half-rank strip. The argument is finite and does not bound the running time of finding a vote.

The unresolved issue is whether ordinary real rank and the exact Boolean constraints exclude this family of weighted tables at some uniform scale.

## Simultaneous constraints on a single table

[CombinedCriterion.lean](Lean/LogRank/CombinedCriterion.lean) gives a stronger version of the alternative. Fix $t\ge0$. Failure of the conjecture is equivalent to existence, **for each** $A,p$, of one symmetric table of rank $s$, one symmetric joint probability and integers $H\ge(A+1)\ell(s)^{p+1}$ and $k$ with all the [following properties](Lean/LogRank/CombinedTable.lean) at once.

* $H^8\le s$, $\ell(s)^t\le k^{t+1}$, and the universal product bound with factor $2^k$ holds. The table satisfies the earlier joint growth tests in both orientations by symmetry.
* For $V$ the column space, there is a common list $D\le V$ as in the previous test. There is also a least-dimensional $C\le V$ giving $V^2=V+CV$. It satisfies $H(H-1)<\dim C\le\dim D$, $\dim C+H(H-1)+1<s$ and the quadratic independence test modulo $V$. Its annihilator generates the opposite square. It contains no nonzero individual column.
* Every nonzero function in the full degree-at-most-$H$ column feature space has support fraction at least $2^{-H^2}$ under the uniform row law. The same holds on the column side.
* Each strip of uniform density at least $2^{-2^{26}H^6}$ retains at least $1-1/(256H^2)$ of rank $s$. Every rectangle of **joint probability** at least $2^{-H^2}$ has rank at least $(1-1/(128H^2))s$. The probability has the preceding density bound with $r=s$, and the preceding balance inequality holds at this $H$ on **all** rectangles. At very small mass the additive error in that inequality can dominate.

The proof first constructs a stable base table. [ProductSupport.lean](Lean/LogRank/ProductSupport.lean) transfers minimum support by taking two kinds of fibers of an arbitrary feature combination. [GuardedPower.lean](Lean/LogRank/GuardedPower.lean) tracks this bound together with strip ranks under repeated products. [GuardGrowth.lean](Lean/LogRank/GuardGrowth.lean) derives the growth conditions from these two bounds. It does not presume that stability itself survives taking powers. Finally [WeightedRank.lean](Lean/LogRank/WeightedRank.lean) converts mass into uniform area and combines the two strip bounds with the cross-rank inequality.

There is no assertion that the family exists. To prove the conjecture using this version, it suffices to exclude the simultaneous conditions for one fixed triple $t,A,p$.

## Prescribed marginal probabilities

[CouplingCriterion.lean](Lean/LogRank/CouplingCriterion.lean) moves the choice of both marginal laws **after** the choice of table. Write $N$ for the side length, $B=2^{4H}$ and $J=2^{512H^3}$. Under the same negative alternative the table can be chosen to satisfy all the preceding algebraic tests and the following requirement.

For **every pair** of probabilities $p,q$ on its index set with $Np(x),Nq(y)\le B$, there exists a joint probability $w$ with exactly those marginals. It satisfies the same strict relative balance inequality on every rectangle, the same rank conclusion for rectangles of mass at least $2^{-H^2}$, and the new density bound
$$
 w(x,y)\le (JB^2+B)p(x)q(y).
$$
The weights may depend on both inputs to this choice. They need not form a product or be symmetric. Zero marginal entries are allowed. The density constant is larger than in the previous test and refers to a different reference measure.

Conversely, even if both prescribed laws are just uniform, existence of such tables for all scales already contradicts the conjecture. [The uniform version](Lean/LogRank/CouplingCriterion.lean) only needs the relative balance and density conditions with exact uniform marginals. It requires neither symmetry nor the auxiliary algebraic tests.

For the forward proof, [BlockEdge.lean](Lean/LogRank/BlockEdge.lean) runs the weak-edge argument on each large subrectangle with parameter $2H$. [SupplySteps.lean](Lean/LogRank/SupplySteps.lean) adds $(B-2)J$ unit laws, always on row and column sets with remaining capacity. Their row and column totals never exceed $BJp$ and $BJq$. [CompleteWeights.lean](Lean/LogRank/CompleteWeights.lean) adds the product of the two deficit vectors divided by $2J$. This has total mass $2J$. [FillVotes.lean](Lean/LogRank/FillVotes.lean) charges that mass on every test and proves strict balance at parameter $H$ after normalization. [LawRank.lean](Lean/LogRank/LawRank.lean) uses only the marginal upper bounds to transfer rank retention.

## Rank of entrywise products after deletions

Write $K(h)=64h^2$, $T(h)=2048h^3$ and $D(h)=2^{(K(h)+1)K(h)}$. A space is encoded at $K$ when every member is a polynomial of degree at most $2^K$ in at most $K$ common real functions. The parameter functions on opposite sides can differ. In particular a space of dimension at most $K$ qualifies.

[MaskCriterion.lean](Lean/LogRank/MaskCriterion.lean) gives a test equivalent to the original claim. The constants $A,p$ in $h=(A+1)\ell(s)^{p+1}$ must work on every nonempty symmetric table $G$ of real rank $s\ge3$. For each table the required choices, in order, are as follows.

1. Choose an ambient space of functions on each side of dimension at most $D(h)$.
2. Allow **arbitrary** deletions of at most a $2^{-T(h)}$ fraction of the rows and of the columns. Write $G'$ for the remaining submatrix.
3. For each such pair of deletions find a real matrix $N$ of rank $m>0$ on the remaining cells. Its column and row spaces must lie in the restrictions of the chosen spaces and be encoded at $K(h)$. Require
   $$
   \operatorname{rank}(G'\circ N)\le (1-4/K(h))s m,
   $$
   where $\circ$ is entrywise multiplication.

The forward proof uses the earlier real menu to obtain a strip, then a [rank-one mask](Lean/LogRank/TagDiscount.lean). For the reverse implication, failure of the conjecture yields a table with the following stronger property at the larger scale $H\ge h$. For **any** two ambient spaces within the bounds at $H$, [one restriction](Lean/LogRank/MaskAmplification.lean) excludes *all* the indicated savings at once. The proof controls the space of products on each side on a [large restriction](Lean/LogRank/LargeThick.lean), then applies a [paired rank inequality](Lean/LogRank/ProductRankBound.lean). No bound on the magnitudes of entries of $N$ is used.

[MaskAvoidance.lean](Lean/LogRank/MaskAvoidance.lean) connects this conclusion to the coupling test. Choose the two ambient spaces. There is a balanced law with marginals uniform on the surviving sides and with the same heavy-rectangle rank guarantee. Every encoded full-size mask $N$ in those spaces that permits **any** real matrix $L$ with
$$
 \operatorname{rank}L+\operatorname{rank}((L-G)\circ N)
 \le (1-4/K(H))s
$$
vanishes on the support of that law. In fact it vanishes on the entire surviving rectangle. This includes agreement of $L$ and $G$ wherever $N$ is nonzero. The choices of exceptional strips and law can depend on the two ambient spaces.

This leaves open the construction of masks meeting the uniform rank saving, or a proof that the full obstruction occurs at every scale.

## A bit bound from generators and from inertia

These estimates apply directly to a given table. They do not assume the conjecture or its failure.

For a rectangular Boolean table $G$ of rank $r$, let $V$ be its column space. If $V^2\subseteq V+PV$ for a real space $P$ of dimension $m$, then [generated_bits](Lean/LogRank/GramProtocol.lean) gives a protocol costing at most
$$
 2(1+m+\ell(1+r))+1
$$
bits. The products in the hypothesis are pointwise products of functions. The generators may be arbitrary real directions.

For a real symmetric Boolean table let $m$ be the smaller of the numbers of positive and negative eigenvalues, counted with multiplicity. Zero eigenvalues do not enter either count. [InertiaProtocol.lean](Lean/LogRank/InertiaProtocol.lean) proves
$$
 \#\{\text{distinct rows}\}\le [2^{1+m}(1+r+m)]^2,\qquad
 D(G)\le 2(1+m+\ell(1+r+m))+1 .
$$
In particular this yields a polylogarithmic protocol when the smaller index is polylogarithmic. The bound can be weak for nearly equal positive and negative counts.

Here is the counting argument. For a space $U$ containing the constants and separating $n$ row profiles by binary functions, put $a_i=\dim U^i$. The integer sum $W_k=\sum_{i=0}^k 2^{k-i}a_i$ satisfies $W_k^2\ge4^k n$ when $n\le k+1$. [The split](Lean/LogRank/BooleanDimension.lean) restricts to a larger half first. Multiplication by its complementary indicator supplies an independent contribution from the other half one degree later. [BinaryCardinality.lean](Lean/LogRank/BinaryCardinality.lean) iterates this inequality. If $U^2\subseteq(1+P)U$, every degree is bounded by the corresponding layer of $(1+P)^iU$. [Adjoining one line](Lean/LogRank/MultiplierLine.lean) at most doubles the estimate on the weighted sum. [FiniteGrowth.lean](Lean/LogRank/FiniteGrowth.lean) gives $n\le (2^{1+m}\dim U)^2$.

For the spectral application the [smaller spectral part](Lean/LogRank/SpectralCorrection.lean) yields a rank-at-most-$m$ correction $L$ for which $G-L$ or $L-G$ is a Gram matrix. Take $P$ to be the column space of $L$ and $U=1+V+P$. The [column space of the entrywise square](Lean/LogRank/GramSquare.lean) of a real Gram matrix is the full square of its column space. The identity $G\circ G=G$ then yields [the required inclusion](Lean/LogRank/GramGenerate.lean). The same proof applies to any stated Gram correction. No novelty claim for the individual estimates is intended.

## Rectangular correction with a quadratic defect

Let $G$ now be any rectangular Boolean table of rank $r$. For **any** real matrix $L$ of the same shape put $m=\operatorname{rank}L$, $A=G-L$ and
$$
 d=\dim((\operatorname{col} A)^2)-\operatorname{rank}(A\circ A).
$$
The first square denotes a product space. The second term counts actual independent columns of an entrywise square. It cannot exceed the first. For every integer $b\ge1$, [rectangular](Lean/LogRank/CorrectionCost.lean) gives
$$
 D(G)\le m+3+\left\lfloor\frac{m+d+2}{b}\right\rfloor
             +2b\,\ell(1+r+m).
$$
Thus the leading term can be $m$ with an additional cost of order $\sqrt{(m+d+2)\ell(1+r+m)}+\ell(1+r+m)$ by choosing $b$ near the positive square-root optimum or using one. For symmetric $G$, [inertia](Lean/LogRank/CorrectionCost.lean) uses the smaller strict inertia index as $m$ and sets $d=0$. This gives the polylogarithmic target for that case when $m$ is polylogarithmic. The estimate need not be small in general.

The [real correction](Lean/LogRank/RealCorrection.lean) gives $V^2\subseteq(1+P)V+E$ with $V$ spanned by the constants and the columns of $G,L$, $P=\operatorname{col}L$, and $\dim E=d$. At the parameter $z$ satisfying $(1+z)^{2b}=2$, each linear generator contributes a factor $(1-z)^{-1}$ to the weighted sum. [QuadraticSeries.lean](Lean/LogRank/QuadraticSeries.lean) charges the remainder directions at $(1-z^2)^{-1}$. The [variable split](Lean/LogRank/VariableCardinality.lean) and [rate estimates](Lean/LogRank/BinaryRates.lean) give the stated integer count without taking limits.

## A finite sign test for local vector representations

For a Boolean table $G$ suppose there are real vectors $u_x,v_y$ of Euclidean norm at most one with $(2G_{xy}-1)\langle u_x,v_y\rangle\ge1/B$ for a positive integer $B$. The vector dimension is arbitrary. In the local version, allow every nonempty input restriction, including repetitions, to choose its own subrectangle of relative area at least $2^{-a}$ where such a representation exists. For $n=\ell(r)$, [MarginProtocol.lean](Lean/LogRank/MarginProtocol.lean) gives
$$
 D(G) \le n(a+128B(n+3)+n+8)+4.
$$
One global representation gives the special case $a=0$.

The key estimate is an elementary finite form of Grothendieck rounding. Both $1+\langle u_x,v_y\rangle/128$ and $1-\langle u_x,v_y\rangle/128$ have [positive rectangle cost at most four](Lean/LogRank/GrothendieckCost.lean). Average the projections against all sign vectors, keeping projections of magnitude at most eight. The [fourth moment](Lean/LogRank/SignMoments.lean) controls the two discarded terms, each a scaled feasible vector test. Take a supremum for a fixed linear objective over all finite dimensions. This avoids any dimension cost in repeating the tests.

[MarginDirection.lean](Lean/LogRank/MarginDirection.lean) uses the aggregate score bounds on all restrictions. If one row set fails extraction, every column set then passes against the full row domain. The protocol can therefore select a speaker before seeing either private input.

## An unconditional calibration at root rank times a logarithm

[RootRankBound.lean](Lean/LogRank/RootRankBound.lean) proves the following bound in the original worst-case model, with $r$ the real rank of the 0/1 communication matrix.
$$
 D(G)\le 8192(\lfloor\sqrt r\rfloor+1)(\ell(r)+1).
$$
The order of growth is the one established by [Lovett](https://arxiv.org/abs/1306.1877). The displayed constant is coarse. This serves as an end-to-end check of the method and leaves the polylogarithmic goal open.

Project the row coordinate axes onto the column space of $2G-1$. The [total squared length](Lean/LogRank/ProjectionTrace.lean) is its rank, at most $r+1$. On at least half the rows the projection is short enough for a [unit vector representation](Lean/LogRank/ProjectionPiece.lean) with reciprocal margin $B$ whenever $B^2\ge2(r+1)$. This uses all columns. Take a fresh projection inside each current subtable, use the finite sign test, and [charge two halvings at a time](Lean/LogRank/GeometricCharges.lean). No bound on a later subtable is inferred from the behavior of a fixed initial projection.

## Removing the logarithm by tracking an error color

[SquareRootProtocol.lean](Lean/LogRank/SquareRootProtocol.lean) sharpens the previous estimate to
$$
 D(G)\le 400064(\lfloor\sqrt r\rfloor+1).
$$
This is the known square-root order of Sudakov and Tomon, not the strongest general bound in the literature. The formalization uses no assumed communication theorem.

Fix the less frequent output and write $E$ for its 0/1 incidence matrix. At scale $d$, at most a $1/(2d)$ fraction of cells are errors. Keep the original rank cap $R$ across all rounds of this phase. An [orthogonal projection and two truncations](Lean/LogRank/SparseCost.lean) give positive rectangle cost at most four for $1-E/(128B)$ on a retained block of relative area at least $3/4$, provided $dB^2\ge64(R+1)$.

[Raising the score](Lean/LogRank/ErrorPenalty.lean) to $768B$ leaves the majority entries at one and the other entries at most $1/64$. [SparseRound.lean](Lean/LogRank/SparseRound.lean) selects a subrectangle of relative area at least $2^{-1536B-3}$ with error fraction at most $1/(8d)$. Thus $d$ quadruples. [The next value of $B$ can be halved](Lean/LogRank/SparseIteration.lean). The area costs sum geometrically before the low-error rectangle is converted to an actual rank drop. A second geometric sum covers the successive rank ranges. The number of transmitted bits includes the final output.

## Powers of the column space

Write $H_\ell=\dim(1+\operatorname{col}M)^\ell$ for the dimension of the span of pointwise products of up to $\ell$ columns, including the empty product. For any positive integers $\ell,B$ and nonnegative integers $j,t$, [Correlation.power_protocol](Lean/LogRank/HilbertProtocol.lean) gives

$$
H_\ell\le B^{2\ell},\quad B\ell\le 2^j,\quad r\le 4^{j+t}+1
\quad\Longrightarrow\quad
D(f)\le 200032(t+1)^2\,2^j.
$$

This is useful at a scale $B\ell$ below $\sqrt r$. [Correlation.All.protocol](Lean/LogRank/HilbertProtocol.lean) permits every nonempty finite pullback, including repetitions, to keep a rectangle of relative area at least $2^{-2^j}$ and choose its own orientation, $\ell$ and $B$ there, under the same budget $2^j$. No claim that every table satisfies this test at a polylogarithmic scale is made.

* [HilbertSparse](Lean/LogRank/HilbertSparse.lean) fixes a majority value. For $d\ge1$ it finds a rectangle of relative area at least $(4d)^{-2048 B\ell}$ with error rate at most $1/(2d)$. It maximizes area divided by the $2048 B\ell$-th power of the error rate with floor $1/(4d)$.
* If the maximizing rectangle still has error density $e>1/(2d)$, measure the deficit of errors on a column set $T$ in row $x$ by $z_T(x)=256B\,(|T|-\#\text{errors in }T/e)/n$ using the current column count $n$. [CalibratedTail](Lean/LogRank/CalibratedTail.lean) bounds every positive-part moment through order $2\ell$ by two under the uniform row law. [WeakMoment](Lean/LogRank/WeakMoment.lean) handles the finite tail by induction with ties.
* [DeficitCap](Lean/LogRank/DeficitCap.lean) uses the complementary set to bound both signs on a common half of the rows. For each such row take its own agreement set $T$. The matrix of these deficits raised to power $\ell$ has diagonal at least $(64B)^\ell$, mean square at most $32^{2\ell}$, and rank at most $H_\ell$. The [trace test](Lean/LogRank/TraceMoment.lean) gives a contradiction.
* [HilbertPatch](Lean/LogRank/HilbertPatch.lean) takes $d=4^t$ and finishes by the finite sign argument at the smaller scale. Two rank halvings decrease $t$ by one before using the unconditional terminal protocol. The protocols are exact on all cells.

## Sublinear rates for a correction and a quadratic defect

[CorrectionPower.result](Lean/LogRank/CorrectionResult.lean) is an alternative to the earlier row count. With $r,m,d$ defined by the [rectangular correction](#rectangular-correction-with-a-quadratic-defect), put
$$
  s=H(1+r+m),\quad
  b=1+\max\{\lfloor\sqrt{m/s}\rfloor,\lfloor(d/s)^{1/4}\rfloor\},
  \quad j=H(4bs).
$$
The checked bit bound is
$$
  1600256\, bs\big(1+\max(0,\lceil H(r)/2\rceil-j)\big)^2.
$$
In particular $bs\le s+\sqrt{ms}+d^{1/4}s^{3/4}$. [CorrectionPower.spectral](Lean/LogRank/CorrectionResult.lean) uses $d=0$ and $m$ the smaller count of positive and negative eigenvalues for a real symmetric Boolean matrix. It does not require a nonnegative factorization.

The [dimension estimate](Lean/LogRank/WeightedPower.lean) uses any real function space $V$ containing the constants and columns and satisfying $V^2\subseteq(1+P)V+E$. If $\dim V\le2^s$, $\dim P+1\le b^2s$ and $\dim E+1\le b^4s$, the Hilbert sum at $z=1/(2b^2)$ gives $H_s\le(4b)^{2s}$. This feeds the power protocol directly. The spaces for the real correction are computed on the original rectangle. The defect need not stay small under restrictions.

## Simultaneous control of density and product growth

[Correlation.not_claim_iff_packed](Lean/LogRank/PackedCriterion.lean) characterizes **failure** of the conjecture. For every two natural numbers $A,p$ one would need a finite table $f$ and an integer $h\ge\max(H(r), A H(r)^p)$ with $2\le r$, $h^8\le r$ and **all** the following properties on that table.

1. It is stable at feature degree $h$ and exponent $2^{33}h^8$, and satisfies both earlier [joint obstructions](#simultaneous-growth-on-the-two-sides).
2. Fix one color to predict on the entire table, with error fraction $0<e\le1/2$. Put $K=256h$, $p_0=2h(h^2+1)$ and $a=4Kp_0$. For every nonempty rectangle $R$ with error rate $e_R$ for this **same** color,
$$
   \frac{|R|}{|X||Y|}\le \max(1/2,e_R/e)^a.
$$
3. In either orientation, write $V=1+\operatorname{col}M$. For **every** real nonzero subspace $S$ of the degree-at-most-$h$ features, for every $1\le d\le h$,
$$
    \dim(V^d S)> h^{2d}\dim S .
$$

The [selection](Lean/LogRank/JointMaximum.lean) maximizes relative area divided by the product of the floored error to power $a$ and the three-rank cost to power $(a+1)2^{33}h^8$. The color is also optimized. On smaller rectangles the three ranks do not increase. In the other direction, the floored error times the area does not increase for the fixed color. Clearing this factor recovers exactly the desired [stability exponent](Lean/LogRank/PenaltyStability.lean). A small-rank winner or one hitting twice the floor gives a sparse edit witness instead.

The [growth argument](Lean/LogRank/CalibratedGrowth.lean) uses the whole selected table. Deleting one row in the rate comparison bounds its excess without losing any anchor. On the support of each nonzero seed function the [trace bound](Lean/LogRank/SeedMass.lean) can now be applied after division by that function. If growth failed, the linear Plünnecke argument applied to $V^d$ would supply a common seed whose growth remains small for $h^2+1$ iterations. The support lower bound provided by stability contradicts the trace estimate at that order. In the converse direction the earlier joint obstruction suffices and the Chapter 7 cover theorem occurs on that path.

These conditions place the analytic and algebraic estimates on a common restriction. No contradiction between them has been proved.

## Public labels and information under product inputs

[Signal.claim_iff_signal](Lean/LogRank/SignalCriterion.lean) gives a different equivalent test. For a rank cap $R$ and any nonempty total Boolean table of rank at most $R$, start with independent uniform inputs. Let $W$ be an arbitrary finite public label. Require that, conditional on $W=i$, the inputs are still independent. Write $w_i$ for its probability and $u_i,v_i$ for the two marginal likelihood ratios relative to uniform. The exact normalization is
$$
 \sum_i w_i u_i(x)v_i(y)=1,\qquad
 \mathbb E_x u_i(x)=\mathbb E_y v_i(y)=1 .
$$
The [information](Lean/LogRank/SignalScheme.lean) is $I(XY;W)=\sum_i w_i(\mathbb E u_i\ln u_i+\mathbb E v_i\ln v_i)$ in nats, with $0\ln0=0$. The label need not be the transcript of an implementable protocol.

After each label, for each proposed output bit $b$, allow a test $z_{ib}(x,y)\in[0,1]$ of [positive rectangle cost](Lean/LogRank/RectangleCost.lean) at most $2^L$. The two tests can be chosen independently. For each bit, the resulting acceptance $A_b(x,y)=\sum_i w_i u_i(x)v_i(y)z_{ib}(x,y)$ must average at least $2/3$ on its color and at most $1/3$ on the other. An empty color contributes no constraint. Require information at most $L$, with no bound on the number of labels.

If **all** such tables satisfy these conditions, [Signal.Rule.protocol](Lean/LogRank/SignalProtocol.lean) gives worst-case deterministic communication at most
$$
 H(R)\left[(2+H(R))\,2048(L+2) +4+H(R)\right]+4 .
$$
In particular $L=A H(R)^p$ with uniform natural $A,p$ suffices. In the other direction one public label with constant likelihoods and the two acceptance tests of a depth-$L$ deterministic tree suffice. No information is charged for the constant label.

The proof uses [a one-rectangle estimate](Lean/LogRank/SignalBox.lean), truncation of marginal likelihoods and the [information lower bound](Lean/LogRank/SignalInformation.lean) on a calibrated subtable. The final protocol computes every cell correctly. A bound on a single table under a single prior does not supply the hypothesis on all restrictions.

## Two marginal perturbations and an exact entropy criterion

[Signal.claim_iff_entropy](Lean/LogRank/EntropyCriterion.lean) is an equivalence with a statement about **two alternative marginal laws**. It does not prove that statement.

Fix any nonempty finite Boolean table $f$ of real bit rank $r$, and either bit $b$. Write $E(x,y)=1[f(x,y)\ne b]$. Take any full-support product law $P Q$ for which
$$
 D(P\Vert\mathsf{unif}_X)+D(Q\Vert\mathsf{unif}_Y)\le 5/2,
$$
using natural logarithms. Write $e_{UV}=\mathbb E_{U V}E$. Set
$$
 R(x,y)=\mathbb E_Q E(x,Y)+\mathbb E_P E(X,y)-e_{PQ}-E(x,y),\qquad
 s=\mathbb E_{P Q} R^2 .
$$
In the code $s$ is written as the Bernoulli variance less the two marginal variances. Since $R$ has zero conditional means, $s=\mathbb E_{PQ}(1-E)R$ as checked in [SignalEnergy](Lean/LogRank/SignalEnergy.lean).

The open target is the existence of uniform natural numbers $A,t$ such that, whenever $s>0$, some probability laws $U,V$ on the respective domains satisfy
$$
 A H(r)^t\big(e_{UQ}+e_{PV}-e_{PQ}-e_{UV}\big)
   > s\big(D(U\Vert P)+D(V\Vert Q)\big).
$$
The direction of the inequality matters. The alternatives can depend on the input table, the bit and the priors. They may have zero coordinates. Fixing only one marginal leaves the mixed difference zero. The model does not charge the cardinality of a menu or constrain the sizes of the changes.

* **Necessity.** Suppose every pair satisfies the opposite weak inequality for a coefficient $H$. Conditional priors on a rectangle of probability $w>0$ cost exactly $-\ln w$. Applying the resulting [rectangle bound](Lean/LogRank/EntropyDiscount.lean) to the leaf test gives $H\le 1+D(f)\ln2$. This direction works for all strictly positive priors, with no $5/2$ restriction.
* **Sufficiency.** If log-rank fails, use the calibrated table from the joint selection above, with uniform error $e$ and exponent $a=2048h^2(h^2+1)$. For likelihoods $u,v$ relative to uniform, optimize the mean of $G=(a/2)(1-E/e)$ less four times their total relative entropy. At the maximizing product the total relative entropy is at most $5/2$. The new error probability is between $e/2$ and $e$. Each marginal is a strictly positive [Gibbs distribution](Lean/LogRank/GibbsSignal.lean). Subtracting its two separate optimality identities gives
$$
 a\big(e_{UQ}+e_{PV}-e_{PQ}-e_{UV}\big)
 \le 8e\big(D(U\Vert P)+D(V\Vert Q)\big)
$$
for every pair, with no additive term. The [variance calculation](Lean/LogRank/GibbsInteraction.lean) gives $e\le8s$. These bounds contradict the target at the appropriate polynomial scale.

The finite estimate needed in the optimization also applies to arbitrary bounded positive tests. For $0\le z\le1$ with positive rectangle cost at most $C\ge1$, [Signal.tilted](Lean/LogRank/SignalTilt.lean) proves
$$
 \mathbb E_{U V} zG\le 5 +2\big(D(U\Vert\mathsf{unif}_X)+D(V\Vert\mathsf{unif}_Y)\big)
    +(\mathbb E_{U V}z)\ln C .
$$
Its proof uses a finite induction on likelihood levels, with a reciprocal bound on each successive tail. No regularity of the likelihoods is assumed.

The entropy equivalence uses the forward obstruction construction from [PackedCriterion](Lean/LogRank/PackedCriterion.lean). The proof of this equivalence by itself has no dependency on the monograph's finite-cover theorem. The converse direction of the earlier packed-table equivalence and the real menu criteria do have that dependency.

## A single marginal search and simultaneous optimality

[Signal.interaction_square](Lean/LogRank/InteractionSquare.lean) checks the squared residual identity explicitly. Let $H$ be a proposed coefficient, $s>0$ the interaction energy above and $W=HR/s$. For an alternative row law $U$, put
$$
 V_U(y)=\frac{Q(y)\exp(\mathbb E_U W(X,y))}
 {\mathbb E_Q\exp(\mathbb E_U W(X,Y))}.
$$
Define $U_V$ in the other direction by interchanging the sides. These formulas here use probabilities. The implementation uses their densities relative to uniform on each side.

There are two ways to test the **same coefficient**.

* [One alternative](Lean/LogRank/ReverseCriterion.lean) suffices. Find $U$ with $D(Q\Vert V_U)>D(U\Vert P)$. The direction of the first divergence is reversed. Indeed $\mathbb E_{UQ} W=0$, so $D(Q\Vert V_U)$ is the logarithm of the denominator. The [finite variational identity](Lean/LogRank/SignalTransform.lean) shows that the best column response pays exactly this amount back after its own entropy cost.
* One may require $U=U_V$ and $V=V_U$ simultaneously, with $D(Q\Vert V)>D(U\Vert P)$ and $D(P\Vert U)>D(V\Vert Q)$. Both laws then have full support. The [proof](Lean/LogRank/ReciprocalLaws.lean) uses a global maximum of $\mathbb E_{UV}W-D(U\Vert P)-D(V\Vert Q)$. It asserts neither joint concavity nor convergence from a prescribed starting pair. The original pair is always a fixed point with zero gain.

At coefficient $A H(r)^t$ under the prior conditions of the entropy test, these are [two equivalent forms of the conjecture](Lean/LogRank/ReverseCriterion.lean). The existence of uniform constants is open.

## Positive sums charged by their marginal information

[Signal.Pays](Lean/LogRank/EntropyTerms.lean) allows any finite representation
$$
 Z(x,y)=a(x)+b(y)+\sum_i c_i\frac{U_i(x)}{P(x)}\frac{V_i(y)}{Q(y)},
 \qquad c_i\ge0 .
$$
The one-input terms may have either sign. The two reference laws have full support. Each $U_i,V_i$ is a probability law. The only charge is
$$
 \sum_i c_i\left(D(U_i\Vert P)+D(V_i\Vert Q)\right).
$$
There is no bound on the number or the total weight of the terms. Under the reverse weak inequality for every pair at coefficient $H$, [Signal.Restrained.test](Lean/LogRank/EntropyLower.lean) gives $H\mathbb E_{PQ}(ZR)\le s$ times the charge. Thus if $s>0$, every representation of the indicator of the predicted color costs at least $H$.

A deterministic tree of depth $d$ [pays at most](Lean/LogRank/EntropyTree.lean) $d\ln 2$ for each indicator under any such priors. A nonempty rectangle of probability $w$ pays $-w\ln w$. Splitting a rectangle increases the sum of these charges by at most $w\ln 2$. In particular the protocol bound on $H$ above improves to $d\ln 2$.

[Signal.claim_iff_charge](Lean/LogRank/ChargeCriterion.lean) proves that a uniform polylogarithmic charge bound for both color indicators and all positive product priors is equivalent to the original conjecture. The decomposition may change with the priors and with the color. Its existence at this cost has not been established for arbitrary low-rank tables.

## Rank, residual error and a single-table bound

Let $R,s$ be the centered residual and its mean square from the entropy test. If every alternative pair satisfies the reverse weak inequality at coefficient $H$ and $s>0$, [Signal.Restrained.proxy_bound](Lean/LogRank/EntropyRank.lean) gives, for every real matrix $Z$,
$$
 (H\mathbb E_{PQ} ZR)^2 \le s^2\operatorname{rank}(Z)\mathbb E_{PQ} Z^2.
$$
The [rank](Lean/LogRank/ResidualRank.lean) of $R$ is at most $r$ even for the opposite bit, since centering kills the constant matrix. Taking $Z=R$ gives $H^2\le r s$. The proof uses [two opposite perturbations](Lean/LogRank/EntropyPair.lean) with an arbitrarily small positive slack and a [weighted orthogonal projector](Lean/LogRank/RootProjection.lean). It never assumes attainment at the limiting charge.

If $A$ has charge at most $c\le H$, write $Z=1[f=b]-A$. The same witness [forces](Lean/LogRank/ChargeRigidity.lean)
$$
 \operatorname{rank}(Z)\mathbb E_{PQ} Z^2 \ge (H-c)^2 .
$$
The residual entries are unrestricted real numbers. The squared error cannot in general be replaced by the fraction of changed entries.

For one nonempty finite table $f$, let $B(f)$ be the [least integer](Lean/LogRank/ApproximationBudget.lean) $L$ with the following property. For each color and every full-support independent prior $P Q$ on **this table**, some $A$ has charge at most $L$ under that prior and the corresponding $Z$ has $\operatorname{rank}(Z)\mathbb E_{PQ} Z^2\le L^2$. Both the expansion and its residual may change with the color and the prior. Write $h=H(r)$. Then
$$
 B(f)\le D(f)\le T(r,B(f)),\qquad
 T(r,L)=h\big(512(h+2)(L+1)+4+h\big)+4 .
$$
[Signal.Fits.protocol](Lean/LogRank/AllPriorsProtocol.lean) proves the upper bound. The assumption imposes no condition on other tables. To handle arbitrary local input maps, mix each pushed-forward prior equally with the uniform law. On pulling back a density, its mass can increase by a factor of two. Its mass times its divergence after renormalization can also increase by at most two, by the [perspective identity](Lean/LogRank/ScaledEntropy.lean). The resulting [charge and error estimates](Lean/LogRank/ChargeTransfer.lean) both lose at most four. The loss occurs once, since even repeated restrictions are maps to the original inputs. The proof excludes calibrated errors on those restrictions, chooses a direction at each step and recurses to an exact protocol.

**Chapter 7.** [ChargeMenus](Lean/LogRank/ChargeMenus.lean) and [ApproximationBudget](Lean/LogRank/ApproximationBudget.lean) connect this same $B(f)$ to the finite-menu width of the monograph. For each color a fixed list of $2^{T(r,B(f))}$ legal rectangles has zero menu error. Conversely zero error for both colors with $2^d$ strategies gives $B(f)\le(d+1)(h+1)$. The proof-dependency audit includes `StructureCompetition.W_le_iff_closed_nbhd_cover` for both comparisons. Under the hypotheses of [MenuObservation](Lean/LogRank/MenuStable.lean) with displacement $\delta$, the first bound gives observed width at most $2\delta$. Failure of the latter budget bound gives a color with observed width at least $1-2\delta$ and gap from the adaptive optimum at least $1-4\delta$. The protocol bound and the equivalence with polynomial growth of $B$ have separate proofs independent of the menu theorem.

The unresolved step is a uniform polylogarithmic upper bound for $B(f)$, or a family violating every such bound.

## A separating score is enough

[Signal.Separates](Lean/LogRank/SeparationCost.lean) strengthens the approximation result. At every positive product prior, for either bit $b$, choose **both** a real score $S$ and an approximant $A$. They only have to satisfy
$$
 S(x,y)\ge1\ \text{if }f(x,y)=b,\qquad S(x,y)\le0\ \text{otherwise},
$$
$$
 \mathrm{Pays}_{P,Q}(A,L),\qquad
 \operatorname{rank}(S-A)\mathbb E_{PQ}(S-A)^2\le L^2 .
$$
There is no upper bound on the correct scores or lower bound on the incorrect scores. This implies the exact [deterministic protocol](Lean/LogRank/SeparationProtocol.lean)
$$
 D(f)\le T(r,4L+2(h+15)).
$$
The quantification over full-support priors is essential in this proof. The two certificates for the two bits may differ.

A centered residual for a general input law need not have the right sign everywhere. The proof first finds a submatrix where the sign is correct. At the optimizing priors each [squared likelihood](Lean/LogRank/GibbsSquare.lean) has uniform mean at most $\exp(5/2)$. Discarding the points with $|\ln p|$ or $|\ln q|$ exceeding $h+12$ removes at most $e/128$ on either side, using the [rank floor](Lean/LogRank/ChargeFloor.lean) $re\ge1$. The Gibbs identities then control every [conditional error](Lean/LogRank/RegularError.lean) on the retained product. A quarter of each change of law there can be [moved back](Lean/LogRank/MoveEntropy.lean) to the original table for at most a quarter of the divergence. The mixed gain scales by $1/16$. Thus a single [aligned witness](Lean/LogRank/AlignedBlock.lean) tests all separating scores at once, even if their finite entries have arbitrarily large magnitude.

This argument needs a bound on charge and residual error for a separating score. A small sign rank alone does not supply the required error bound.

## A single finite size for each rank cap

Write $h=H(R)$. Each of the following conditions is equivalent to the original conjecture. In each condition one must first choose **fixed** $A,t\in\mathbb N$. Then for every integer $R\ge0$ one may choose one positive integer $n\le A h^t$. It is the same $n$ for all the tables in the corresponding test.

* [Bipartite test](Lean/LogRank/GridCriterion.lean). Every $2^n\times 2^n$ Boolean matrix of real rank at most $R$ has a constant square with $32Rn$ distinct row positions and $32Rn$ distinct column positions. No ordering or contiguity of the positions is required.
* [Graph test](Lean/LogRank/RankRamseyCriterion.lean). Every simple graph on $2^n$ vertices with $\operatorname{rank}_{\mathbb R}(A_G+I)\le(R+1)^2$ has a clique on $32R(n+1)$ vertices. The code uses a symmetric Boolean table with all diagonal entries true. This is the adjacency-plus-identity convention of [Beniamini, Linial and Shraibman](https://arxiv.org/abs/2405.07337). The clique threshold here depends on the rank cap. It is neither a constant-clique test nor a test solely at clique size proportional to the logarithm of the order.

For a fixed table $f$ of rank at most $R$, it suffices for the bipartite test to hold on lists of $2^n$ inputs per side taken from $f$ with replacement. The [resulting protocol](Lean/LogRank/GridProtocol.lean) has depth at most
$$
 h\big(16n(2+h)+4+h\big)+4.
$$
The distinction between positions and labels matters. The monochromatic square uses distinct positions in the sampled table, even though their labels may coincide.

**Sampling proof.** [Optimize](Lean/LogRank/GridPatch.lean) the area divided by the $16n$-th power of the error rate floored at $1/(4R)$, comparing both choices of the predicted bit. For positive $R$, either the maximizing block has error rate at most $1/(2R)$, or every rectangle with error rate at most $1/(4R)$ for either color has relative area at most $2^{-16n}$ inside that block. In the second case draw two lists independently and uniformly from the block.

Put $m=32Rn$ and $u=2^{-4n}$. After $k$ sampled rows let $z_k$ be the fraction of columns giving a specified bit on all those rows. If $z_k>u^2$, the proportion of next rows with $z_{k+1}\ge(1-1/(4R))z_k$ is at most $u^2$. The [one-row estimate](Lean/LogRank/GridStep.lean) and [iteration](Lean/LogRank/GridMoment.lean) give
$$
 \mathbb E z_{k+1}^m\le u\mathbb E z_k^m+u^{2m},
 \qquad \mathbb E z_m^m\le 2u^m.
$$
The last quantity is the probability of the specified bit on a fixed square of positions. A [union bound](Lean/LogRank/GridSampling.lean) over two colors and at most $2^{2nm}$ pairs of injections leaves a pair of lists with no such square, a contradiction. Thus the first case must hold on every local restriction. A sparse rank-reduction step and recursion give the displayed depth.

**Graph conversion.** In a matrix of side $2^{n+1}$ at least $2^n$ diagonal positions have a common bit $b$. On that many positions keep an entry precisely when both cross entries have color $b$. This [symmetric table](Lean/LogRank/RankRamsey.lean) has rank at most $(R+1)^2$, and every clique supplies a constant square. The square-rank symmetrization is also used in Lemma 2.10(2) of Beniamini, Linial and Shraibman. See their Section 3.2 for the relation to chromatic number. The specific converse proved here uses the uniform choice of a single order per rank cap and the finite sampling lemma above. Conversely a fixed menu covering the diagonal of a reflexive table contains a rectangle whose diagonal class has at least the order divided by the menu size. [DiagonalClique](Lean/LogRank/DiagonalClique.lean) implements this step. The dependency audit traces the implication from log-rank to the two menu tests to Chapter 7. The implication back to a protocol uses the finite sampling calculation.

These are reductions. Neither universal finite-size bound has been established.

## Smaller clique targets

The [refined criterion](Lean/LogRank/GraphScale.lean) allows **any fixed** integer $k\ge0$. For this $k$, the original conjecture is equivalent to the following test. There exist fixed $A,t\in\mathbb N$ such that, for each $R\ge1$, some $1\le n\le A H(R)^t$ works for all graphs of order $2^n$ and adjacency-plus-identity rank at most $(R+1)^2$. The required clique size is
$$
 16(n+1)\left(1+\left\lfloor\frac{R}{(n+1)^{2k}}\right\rfloor\right).
$$
In particular $k=1$ gives a size at most $16(R/(n+1)+n+1)$. The statement for each fixed $k$ gives no uniformity in a growing $k$.

**Quantitative bound.** For any $L\ge1$, suppose the same graph hypothesis at $R,n$ holds with $L^2$ replacing $(n+1)^{2k}$ in the denominator. [CliqueAt.sharp](Lean/LogRank/GridSharp.lean) gives every Boolean table of rank at most $R$ a protocol of depth at most
$$
 5H(R)(16(n+1)+4+H(R)) + 400000L+4.
$$
The proof [inverts sampling directly](Lean/LogRank/GridInversion.lean). Set $D=1+\lfloor R/L^2\rfloor$. Every subtable has a rectangle of relative area at least $2^{-16(n+1)}$ with error fraction at most $1/(2D)$. Sparse cleanup costs $O(1+\sqrt{s/D})$ at current rank cap $s$. [Two successive halvings](Lean/LogRank/GridSchedule.lean) reduce the excess geometrically. This puts $L$ outside the factor $H(R)$ in the final bound. With the earlier threshold $32R(n+1)$ no cleanup is needed and [GraphAt.direct](Lean/LogRank/CliqueTrade.lean) gives depth $H(R)(16(n+1)+4+H(R))+4$ for positive $R$.

This calculation leaves open whether a fixed logarithmic clique threshold suffices in the Boolean graph formulation. A choice $L$ of order $\sqrt R$ would incur a term of that order in this estimate.

## A logarithmic common clique

[LogClique.lean](Lean/LogRank/LogClique.lean) proves the following equivalence for **each fixed positive integer** $C$. There exist uniform $A,p\in\mathbb N$ such that, for every $R\ge1$, one can choose $1\le n\le A H(R)^p$ with the following property. Put
$$
 t=16CR,\qquad N=2^{tn}.
$$
Given any $t$ simple graphs on the same $N$ labeled vertices, each satisfying $\operatorname{rank}_{\mathbb R}(A_i+I)\le(R+1)^2$, some **one set** of $(\log_2 N)/C$ vertices is a clique in every graph. The graphs can depend on one another in arbitrary ways. The rank cap applies separately to each layer.

* **Menus to a common clique.** [SharedMenus](Lean/LogRank/SharedMenus.lean) converts a true-color menu in each layer to a diagonal cover and assigns a tuple of cover indices to every vertex. If the menu size is at most $2^d$, the largest class has at least $N/2^{td}$ vertices. Taking $n=2(d+1)$ works for every layer count $t$ simultaneously and gives a common clique of size $tn$. This direction uses the finite-cover theorem from Chapter 7.
* **A common clique to a protocol.** If both colors pass the dense-error obstruction on a table of rank at most $R$, sample $t$ independent pairs of lists, each of length $2^{t(n+1)}$. On any fixed injection of $m=16Rn$ positions, the probability of a constant principal square in every coordinate, with possibly different colors, is at most $(4\cdot2^{-4nm})^t$. The [union estimate](Lean/LogRank/ParallelSampling.lean) over all injections is strictly below one. On the other hand at least $2^{tn}$ positions have the same tuple of diagonal colors. The [mirror construction](Lean/LogRank/SharedClique.lean) on those positions gives $t$ graphs meeting the individual rank cap. Any common clique supplies just such an injection. This contradiction yields the [protocol](Lean/LogRank/SharedProtocol.lean) of depth at most $H(R)(16n+4+H(R))+4$.

The condition concerns an intersection with a prescribed number of low-rank factors. A bound on the rank of an arbitrary single graph does not assert the existence of such a factorization. Neither direction proves the required uniform common-clique bound.

## A failed strengthening and a Rank-Ramsey upper bound

For a simple graph $G$ put $r(G)=\operatorname{rank}_{\mathbb R}(A_G+I)$. Let $\nu_d(N)$ be its minimum on $N$-vertex graphs of clique number at most $d$, following [Beniamini, Linial and Shraibman](https://arxiv.org/abs/2405.07337). The threshold in the code is the **forbidden** size, one greater than the allowed size. The ranks below are of the actual zero-one matrices. All the constructions here are existential.

**Individual graphs.** Set $t=(n+1)3^n$. For every $n\ge1$ and **every** $N\ge 2^t$,
$$
 \nu_{2t-1}(N)^{3^n}\le N^{112\cdot2^n}.
$$
[FourTree.rank_ramsey](Lean/LogRank/RankRamseyUpper.lean) gives this integer inequality. In particular, for any fixed rational $u/v\ge0$ with $v>0$ and $2^v3^u<3^v$, for all sufficiently large $d$ and every $N\ge2^d$,
$$
 \nu_{d-1}(N)\le N^{d^{-u/v}}.
$$
[FourTree.power_bound](Lean/LogRank/RankRamseyPower.lean) exhibits an integer $p$ with $p^v\ge d^u$ and a graph with $r(G)^p\le N$. Its proof [selects a depth](Lean/LogRank/ForbiddenDepth.lean) and [compares the integer powers](Lean/LogRank/GraphExponent.lean). For example $369/1000$ is allowed. The endpoint $\log_3(3/2)$ is excluded. [FourTree.logarithmic](Lean/LogRank/LogCliqueUpper.lean) also treats forbidden size $\lfloor(\log_2 N)/C\rfloor$ for each fixed integer $C\ge1$. At that size the exponent of $N$ in the rank upper bound eventually falls below $1/(a H(\lfloor\log_2 N\rfloor)^k)$ for every fixed $a\ge1,k\ge0$.

**Why this arose.** An attempted simplification of the common-clique test only kept a bound on the [rank of the intersection](Lean/LogRank/GraphMeet.lean). One sufficient condition would be to find fixed $a\ge1,k\ge0$ such that, for every sufficiently large fixed $d$, there are arbitrarily large $N$ on which all graphs with $r(G)^{aH(d)^k}\le N$ contain a clique of size $d$. This would imply log-rank by [FixedClique.claim](Lean/LogRank/FixedClique.lean). Indeed one can take arbitrarily many layers while keeping the required clique size $16Rn$ fixed and restrict to a suitable graph order. [FrequentRank](Lean/LogRank/FrequentRank.lean) and [CliqueWindow](Lean/LogRank/CliqueWindow.lean) quantify these two steps. However, [FourTree.not_fixed](Lean/LogRank/FixedCliqueFailure.lean) disproves that sufficient condition. The construction does not disprove the log-rank conjecture or the equivalent assertion about common cliques. It makes no claim to determine the full growth of $\nu_d(N)$.

### Checks behind the construction

1. The [gate](Lean/LogRank/GateSign.lean) on signs is $F(a,b,c,d)=(ab+bc+cd-da)/2$. On the entire real cube $[-1,1]^4$, [three times its absolute value](Lean/LogRank/GateContraction.lean) is at most $|a|+|b|+|c|+|d|$. Compose on disjoint leaves for $n$ levels. On matrices the [rank recurrence](Lean/LogRank/GateRank.lean) for the ordinary real rank is $r'\le7r^2$. With independent fair bits and $j$ arbitrary fixed leaves the [mean sign](Lean/LogRank/GateInfluence.lean) has absolute value at most $j/3^n$.
2. Write $u=n+1$, $q=4t\cdot4^u\cdot4^n$. Each vertex draws an independent label in $[q]$ at each leaf, and a private dictionary of independent fair bits indexed by leaf and label. The [directed leaf](Lean/LogRank/LabelGraph.lean) accepts equal labels. Otherwise the row uses its own dictionary at the column's label. There are at most $q$ distinct columns per leaf. At the root require acceptance in both directions for an undirected edge. The auxiliary diagonal is always true.
3. A $2t$-clique requires a directed all-one panel from the first $t$ positions to the last $t$. Fix the row labels. On a new column let $j$ count leaves whose label occurs among the row labels or earlier column labels at that leaf. The [dictionary exchange](Lean/LogRank/DictionaryExchange.lean) swaps unused entries with independent fair bits and fixes every previous answer. Averaging the new bits bounds the [joint acceptance](Lean/LogRank/ColumnExchange.lean) by $2^{-t}4^{uj}$. The [label moment](Lean/LogRank/LabelMoment.lean) gives $\mathbb E4^{uj}\le2$. Hence [one layer](Lean/LogRank/PanelProbability.lean) costs at most $(2^{1-t})^t$ in probability. Dependencies due to reused entries are included in this calculation.
4. Intersect $4(\lfloor(\log_2 N)/t\rfloor+1)$ independent layers. A [union bound](Lean/LogRank/LabelSampling.lean) covers at most $N^{2t}$ ordered injections. [LabelLayers](Lean/LogRank/LabelLayers.lean) proves the strict inequality needed for existence. The product rank bound gives the stated power of $N$.

The lift and product ideas have precedents in Sections 4 and 5 of the Rank-Ramsey paper above. The calculations here use a recursive four-input gate and row dictionaries. We make no priority claim. The graph upper bounds do not require the monograph's menu theorem. Its role is in the implication from log-rank to the factored tests above.

## Both color classes, arbitrary factors and adaptive questions

Write $h=H(N)$ and $m=2(h+5-H(h))$. For positive $N$ this is $2\log_2 N-2\log_2\log_2 N+O(1)$ as $N$ grows. [FourTree.ramsey_graph](Lean/LogRank/RamseyUpper.lean) gives a graph $G$ on $N$ vertices with **neither a clique nor an independent set of size $m$**. For some $n\ge1$ it satisfies
$$
 m\le (n+1)3^n\le 6m,\qquad
 r(G) \le 2^{17(n+1)2^n}.
$$
Here again $r(G)=\operatorname{rank}_{\mathbb R}(A_G+I)$. The diagonal is excluded from both monochromatic tests. The distinction matters because subtracting the identity can change the rank by as much as $N$.

Equivalently for the asymptotic upper estimate, $\log_2 r(G)=O(h^{\log_3 2}(\log h)^{1-\log_3 2})$ follows by eliminating $n$. [FourTree.ramsey_power](Lean/LogRank/RamseyPower.lean) checks an integer version with any fixed $v>0$ and $2^v3^u<3^v$. For every sufficiently large $N$ there are such a graph and an integer $p$ with $h^u\le p^v$ and $r(G)^p\le N$. In particular one may take $u/v=369/1000$. This remains compatible with a polylogarithmic communication bound.

**Pattern calculation.** [AgreementGraph](Lean/LogRank/AgreementGraph.lean) now makes an edge when the two directed answers agree. On adding a vertex, its own dictionary can specify any desired vector of answers for the older rows on the new label. The [exchange of unused bits](Lean/LogRank/PatternExposure.lean) leaves the old pattern fixed. For each $s\le3^n u$ with $q\ge4s\cdot4^u\cdot4^n$, any particular pattern on the unordered pairs of $s$ distinct positions has probability at most
$$
 2^s 2^{-\binom{s}{2}}.
$$
[PatternProbability](Lean/LogRank/PatternProbability.lean) gives this upper estimate without a lower estimate for general patterns. For the two constant patterns, one enumeration of each subset suffices. [RamseyCount](Lean/LogRank/RamseyCount.lean) uses $s^s\le4^s s!$ to retain the second logarithmic term in the union bound.

**Cost on the same graph.** Take the full communication table $g=A_G+I$. [FourTree.near_index](Lean/LogRank/RamseyMenu.lean) shows
$$
 h-H(h)-4\le D(g)\le h+1.
$$
Every all-one rectangle covers fewer than $m$ diagonal entries. At any positive budget $b$ with $bm\le N$, the adaptive rectangle error is zero while the best $b$-element menu has error at least one in the separated cell encoding of this repository. Under [MenuObservation](Lean/LogRank/MenuStable.lean) with tolerance $\delta$, the observed menu error exceeds the adaptive error by at least $1-4\delta$.

For arbitrary component tables $f_i$ on the same labels and any Boolean operation $\Phi$, suppose $g(x,y)=\Phi((f_i(x,y))_i)$. Give each component positive menu budgets $K_{i,0},K_{i,1}$. If
$$
 m\prod_i(K_{i,0}+K_{i,1})\le N,
$$
some component and some color have the same unit gap and the same observed lower bound. [FactorMenus](Lean/LogRank/FactorMenus.lean) chooses one cover index per component on each diagonal cell and looks at the resulting tuple. [FourTree.competition](Lean/LogRank/FactorPrices.lean) packages the graph and both kinds of menu lower bounds. The dependency check reaches the finite-cover theorem of Chapter 7 through the menu comparison. The sampling estimates are independent of that theorem.

**Adaptive joint tests.** [Queries.Via](Lean/LogRank/RankQuestions.lean) allows a decision tree to ask a total Boolean question of the pair $(x,y)$ at every node. The question can depend on all previous answers. Its rank cap applies to its full table. The depth counts joint questions. A joint question need not be a one-bit communication message. [QueryGraft](Lean/LogRank/QueryGraft.lean) explicitly simulates each question by substituting binary protocols.

For every sufficiently large $k$, [Queries.separation](Lean/LogRank/AdaptiveGap.lean) gives a table of order $2^{k^{12}}$ with the preceding properties. A single question of rank at most $2^{k^8}$ computes it. Questions of rank at most $k^6$ require depth $d$ satisfying
$$
 k^9 \le 3200512d .
$$
Rank-one questions always suffice at depth $k^{12}+2$ here. The lower bound follows from the checked square-root protocol for the individual questions and the near-index cost of the whole graph. It quantifies a restriction on the rank per question. It does not impose a restriction of this kind on the original conjecture.

## Address words and the rank of a full dictionary table

The four-input construction forces a fixed bit at any leaf where the two endpoint addresses agree. Here is an upper bound valid for **arbitrary** gates with that type of forcing, even with correlations among addresses. The rank charged in this bound is important.

Take a finite vertex set $X$, finite coordinate set $I$, finite alphabet $Q$ and address words $a(x)\in Q^I$. Normalize the reference word of bits to all false. A Boolean gate $f$ takes a subset of $I$ as its input, with $f(\varnothing)=1$. The [rule](Lean/LogRank/AddressTrigger.lean) for a directed table $g$ is
$$
 g(x,y)=0\ \Longrightarrow\quad
 \exists S\subseteq\{i:a_i(x)\ne a_i(y)\},\quad f(S)=0 .
$$
The sets witnessing nonedges can depend arbitrarily on both endpoints. Define the **full dictionary table**
$$
 B(x,D)=f(\{i:D(i,a_i(x))=1\}),\qquad
 D:I\times Q\longrightarrow\{0,1\}.
$$
Every dictionary is present, including all independent choices at different addresses. Write $r=\operatorname{rank}_{\mathbb R}B$.

* [Address.Rule.clusters](Lean/LogRank/AddressClasses.lean) partitions $X$ into at most $2^{30 H(r)^4}$ classes, each all true for $g$ in both directions.
* [Address.shared](Lean/LogRank/AddressModels.lean) supplies the common clique from the logarithmic test on an arbitrary number of layers satisfying this rule, with possibly different descriptions and full ranks at most $r$.
* [Address.claim_iff_addresses](Lean/LogRank/AddressCriterion.lean) identifies what is missing. The conjecture is equivalent to the existence of such descriptions with full ranks at most $2^{A H(R)^k}$ for all reflexive symmetric tables of rank at most $(R+1)^2$, with uniform $A,k$. In the forward implication use the Chapter 7 menu correspondence to label the diagonal and take one address coordinate. In the other direction use the partition theorem and the common-clique criterion. No general transfer from the rank of the observed table to a low full rank has been proved.

**Proof checks.** An inclusion-minimal failing input $S$ can be recognized by one column of $1-B$: query the prescribed symbols on $S$ and return false elsewhere. Two disjoint such patterns separate a pair differing throughout $S$. All these tests on pairs come from a tensor of rank at most $(r+1)^2$. A [basis of actual tests](Lean/LogRank/AddressCuts.lean) detects every nonedge by comparison with a diagonal row, which vanishes on all the tests.

Each vertex now has a partial binary word, with an unspecified coordinate if neither pattern holds. If $t$ tests realize all binary assignments without unspecified coordinates, [Address.Free.rank](Lean/LogRank/AddressCube.lean) finds a submatrix of $B^\top$ consisting of all one-bit substitutions of the gate on unions of the selected minimal failing inputs. At the all-false word, flipping any single input changes the value. [Taking one difference](Lean/LogRank/OrbitRank.lean) at least halves the rank under substitutions. The [bias polynomial](Lean/LogRank/OrbitCurve.lean) consequently has degree at most $H(r)$. Its normalization to signs has derivative $t$ at one and absolute value at most one on the interval. [Chebyshev extremality](Lean/LogRank/OrbitSensitivity.lean) gives $t\le H(r)^2$.

Finally [Profile.split_count](Lean/LogRank/ProfileSum.lean) bounds the sum of the numbers of shattered coordinate sets on the two specified sides of a test by the original count. Recursively record one index on the smaller side, if present. Vertices avoiding all smaller sides are compatible. The [resulting code](Lean/LogRank/ProfileColors.lean) and the [subset count](Lean/LogRank/ProfileSize.lean) give the stated partition bound.

## Variable reference words and the price of separate tests

Let $g$ be a Boolean table on one vertex set. A [local gate](Lean/LogRank/VariableGates.lean) $F_x$ has $F_x(\varnothing)=1$. Use one family of sets $H_k$ of coordinates. For every $g(x,y)=0$ at least one endpoint, say $x$, must have $F_x(H_k)=0$ for some $k$ such that $a_i(x)\ne a_i(y)$ throughout $H_k$. The other endpoint may use a different rule. The two auxiliary tables are
$$
 W(x,k)=1-F_x(H_k),\qquad
 B(x,(k,z))=\mathbf 1[a(x)|_{H_k}=a(z)|_{H_k}].
$$
Write $d,s$ for their respective real ranks. Let $r$ bound the full dictionary rank of each individual gate on **all** the address words. With $M=ds^2$ and $c=H(M+1)$, [Contexts.Describes.clusters](Lean/LogRank/ContextDimension.lean) gives at most
$$
  2^{c(c H(r)^2+1)}
$$
all-true classes. A [product space](Lean/LogRank/ContextCompression.lean) selects at most $M$ two-sided tests, each carrying a failure check on its first side only. In any shattered list the all-first word supplies one vertex whose gate fails on **every** selected set in the list. Shrink those sets to minimal failures for this one gate. All the prescribed address agreements and differences survive. The preceding orbit bound and partial-word coloring apply.

For [shifted gates](Lean/LogRank/AddressShift.lean) $F_x(S)=f(\theta_x\oplus\mathbf 1_S)$ the full rank $r$ of $f$ suffices. With all inclusion-minimal failures from all references, [Contexts.match_rank](Lean/LogRank/ReferenceColumns.lean) gives $s\le r+1$. The same dictionary, toggled by **the reference where a test is minimal**, computes a column on the entire vertex set. If each vertex can select its own reference by reading its own addresses through one of $p$ public dictionaries, [Contexts.Supplied.response_bound](Lean/LogRank/PublicReferences.lean) gives $d\le p(r+1)$ by splitting the rows by that selection. Neither argument bounds the cost of an arbitrary private reference by the rank of the observed table.

### A selector that realizes every reflexive table

[Contexts.Selector.selector](Lean/LogRank/SelectorRank.lean) uses fixed false addresses on the control bits and addresses $a_i(v)=g(i,v)$ on the data bits. The control word encodes a vertex and the gate reads its data bit. At vertex $x$ take the private control for $x$ and set all data reference bits to true. A nonedge out of $x$ can be certified by changing data bit $x$. The observed rows of $g$ occur as columns of the full table. Each full column is a unary Boolean function of just one row, so the rank is between $\operatorname{rank}g$ and $\operatorname{rank}g+1$.

* The response table on the minimal tests contains an identity of order $|X|$. Even if **any** subfamily of minimal tests is used, [Selector.unavoidable](Lean/LogRank/SelectorCover.lean) gives $|X|\le d+\omega$, where $\omega$ is the largest principal all-true square side length. A test detecting an actual nonedge cannot contain control bits, so a usable minimal test must be a data singleton. The uncovered vertices are a clique.
* [Selector.gap](Lean/LogRank/MinimalGap.lean) fixes the very same addresses, controls and gate on two disjoint cliques of size $n$ each. The observed rank is at most two, the full rank at most three, and all adequate minimal families have $d\ge n$. Testing all data bits together gives $d\le1,s\le2$.
* For arbitrary families of tests on this selector, [Selector.prices](Lean/LogRank/SelectorClasses.lean) improves the partition bound to $1+ds$. For a pure data test the response column is the membership vector. A [basis](Lean/LogRank/SelectorBill.lean) of at most $d$ such columns preserves their union. Its complement induces an all-true square. On each selected set the [pattern count](Lean/LogRank/SelectorPatterns.lean) is at most $s$, since representatives of distinct patterns distinguish an identity submatrix in $B$. Members with the same pattern are adjacent by reflexivity.

### An obstruction even with nonminimal tests

For every $n\ge1$, [Probes.barrier](Lean/LogRank/SelectorBarrier.lean) gives a symmetric reflexive graph of rank at most $8n^2+3$ that splits into two cliques. Its [ordinary interactive protocol](Lean/LogRank/ProbeProtocol.lean) has depth at most $2H(2(n+1))+H(2n)+1$. The selector has full rank at most $8n^2+4$, yet **every** valid finite test family in this representation satisfies
$$
  d\ge2^n\quad\text{or}\quad s\ge 2^{n+1}.
$$
In particular the restriction to this selector can lose exponentially even with full freedom to choose the tests. This is a limitation of the representation. The graph itself has the short protocol just described.

Each clique contains a copy of the words $[q]^n$ and all probes $(i,z)$ with $z:[q]\to\{0,1\}$. Across the two cliques, pairs of words are nonedges, pairs of probes are edges, and a word $w$ and a probe have value $z(w_i)$. The [rank bound](Lean/LogRank/ProbeRank.lean) factors the missing edges by side, index and symbol. In the protocol both parties send their side and an optional probe index, then the word holder can return the symbol and the probe holder can output the bit.

One of the two copies of the words must be covered completely by the basis tests. If a selected test contains words realizing $h$ symbols at one coordinate, opposite probes realize all $2^h$ patterns there. By [Probes.capacity](Lean/LogRank/ProbePatterns.lean), if $s<2^{u+1}$ then each test contains at most $u^n$ words on each side. Hence [Probes.tradeoff](Lean/LogRank/ProbeVolume.lean) gives $q^n\le d u^n$. Taking $q=2n$ and $u=n$ proves the stated alternative.

## Paired tests on cells of one color

For $f:X\times Y\to\{0,1\}$ and a chosen bit $b$, assign $m$ binary tests $U_i$ to the row party and $m$ binary tests $V_i$ to the column party. At a cell $(x,y)$ of color $b$, write a **partial word**. Position $i$ specifies $t$ precisely when $U_i(x)=V_i(y)=t$. The dimension $d$ bounds the number of positions on which these partial words realize every binary pattern with all selected positions specified. The ordinary dimension of either party alone can be much larger.

Call the tests valid for color $b$ if any two compatible words from cells $(x,y),(x',y')$ force $f(x,y')=b$. Compatibility means no position is specified with opposite values. [Literals.covers](Lean/LogRank/CellTests.lean) and [Literals.Fit.guards](Lean/LogRank/PairedTests.lean) give the following implications.

1. Valid tests of dimension at most $d$ yield a monochromatic cover of the chosen color with at most $2^{H(m+1)(H(m+1)d+1)}$ rectangles. Color the partial words by the earlier lemma and take Cartesian hulls.
2. A sufficient condition for validity is that $a(x)+c(y)+\sum_i w_i U_i(x)V_i(y)$ approximate the indicator of color $b$ entrywise with error **strictly** less than $1/4$, with real $w_i\ge0$ and unrestricted real offsets. For compatible cells each product term has nonpositive mixed difference. One wrong cross entry would make the mixed difference of the approximating score positive.
3. A [protocol of depth $h$](Lean/LogRank/UnitPartition.lean) gives exact unit-weight tests of length at most $2^h$ with dimension at most one. The rectangles of the desired leaves partition the color. The all-ones assignment already rules out any two shattered positions.

Thus [Literals.claim_iff_paired](Lean/LogRank/PairedCriterion.lean) gives an equivalence with finding such approximate representations for the two colors separately with $H(m),d$ bounded by a fixed polynomial in $H(r)$. It leaves the unrestricted existence question open.

### Short signed decompositions and a restriction on one party

We implemented the argument of [Hambardzumyan, Lovett and Shirley, Section 2](https://arxiv.org/abs/2510.02583) in [FreeSums](Lean/LogRank/FreeSums.lean), [FreeCounting](Lean/LogRank/FreeCounting.lean) and [SignedColumns](Lean/LogRank/SignedColumns.lean). For an indicator matrix of rank $r_b$, select a maximal set $S$ of columns with distinct subset sums. Its size $s$ satisfies $2^s\le(s+1)^{r_b}$, hence $s\le(2H(r_b)+4)r_b$. Every column is a difference of two subset sums from $S$. Reversing bits and adding offsets gives exact paired tests of length $2s$. This controls length alone.

Suppose any assignment on any at most $t$ distinct columns can be realized by a row. Require each $U_i(x)$ to have a certificate of at most $k$ actual column values at $x$, chosen freely for each $x,i$. The $V_i$ may be entirely arbitrary. Under just validity, [Literals.column_bound](Lean/LogRank/ColumnBound.lean) proves
$$
 k(H(m+1)d+1)+2\le t\quad\Longrightarrow\quad
 |Y|\le t\,2^{H(m+1)(H(m+1)d+1)}.
$$
On the current row restriction keep the tests still taking both values. For each such test choose the specified side halving the number of shattered sets. At most one column outside the pinned list avoids all those choices. Two such columns would be indistinguishable on every live test, contradicting [two-column separation](Lean/LogRank/ColumnPins.lean). Split the remaining columns by those choices and [pin the corresponding bit](Lean/LogRank/ColumnBuckets.lean) on the row side. Recurring for the indicated number of steps gives the count.

For every $t>0$ there is a table with $2^t$ columns having the assignment property, rank at most $(t^2+1)2t^2$ and an ordinary protocol of cost $O(\log(2t))$. A row consists of a projection index and an arbitrary binary dictionary on $2t^2$ symbols. A [counting argument](Lean/LogRank/ColumnProjections.lean) produces $t^2+1$ projections such that any length-$t$ list of columns can be separated by some projection. Repeated column names are allowed. The [protocol](Lean/LogRank/ProjectionCost.lean) sends the index, one symbol and one bit.

* [Literals.examples_gap](Lean/LogRank/ProbeObstruction.lean) shows that imposing $\log_2 m,k,d\le h$ forces $t\le2(h+2)^3+2$. It includes the short unrestricted protocol and the resulting unrestricted paired representations for the same table.
* [Literals.every_signed](Lean/LogRank/SignedObstruction.lean) applies to **every** choice of the signed column representation above. The first party's individual tests have one-column certificates.
* [Literals.not_pinned](Lean/LogRank/NoPinnedCriterion.lean) rules out every uniform polylogarithmic bound for the restricted tests, even on a single fixed color. Only the first party is restricted. This is not a lower bound on unrestricted communication.

## Approximate affine tests and one-color protocols

An [auxiliary Boolean query](Lean/LogRank/AffinePins.lean) may be within strictly less than $1/4$ at every row of an arbitrary affine combination of all the actual column functions. Each first-party test can use its own list of such queries as a certificate. The list may vary with the input as well as the test. No restriction is placed on the other party.

[Literals.scale](Lean/LogRank/AffineBarrier.lean) strengthens the earlier negative result. For every $t\ge1$ there is one table with $2^t$ columns, rank at most $16t^5$, and depth
$$
 H((t^2+1)(t+1))+H(4t^2)+1 .
$$
On this same table, for either chosen color, valid tests with $\log_2 m$, certificate length and simultaneous dimension all at most $k$ must satisfy $t\le2(k+2)^3+2$. [Literals.not_affine](Lean/LogRank/AffineBarrier.lean) excludes every fixed polynomial in the bit length of rank in this restricted model. Taking the sign of an arbitrary affine score does not imply uniform approximation of its Boolean output within the stated tolerance.

**Construction and rigidity.** Columns are binary words of length $t$. A [family of subset sums](Lean/LogRank/LookupCounting.lean) modulo $2t^2$ separates any list of $t$ words at one of the $t^2+1$ indices. To count failed families, record the colliding pair at each index and overwrite a summand where its words differ. The [collision equation](Lean/LogRank/LookupSums.lean) recovers that summand without division. Each row now asks for a [running sum and the next bit](Lean/LogRank/SymbolSteps.lean) at an index and a time of its choice, then applies an arbitrary binary dictionary. The [last time](Lean/LogRank/SymbolGlue.lean) gives the required assignment property. The [protocol](Lean/LogRank/SymbolCost.lean) sends the index and time, the symbol, and one final answer bit.

A query of the indicated accuracy [preserves row parallelograms](Lean/LogRank/AffineTests.lean), since an integer difference of two sums of two bits has absolute value less than one. On each full dictionary cube the query is [constant or reads one symbol](Lean/LogRank/CubeDictator.lean), up to bit reversal. The two constant dictionaries synchronize the orientation across all indices. Agreement on identical rows forces the [selected symbols to agree](Lean/LogRank/ConsistentSymbols.lean) on every shared coordinate. Checking the start and the transitions of the running sums yields one actual word explaining all these choices. Consequently every such query needs at most one actual column. The proof of rigidity even works directly for queries preserving all row parallelograms.

### Recovering both colors from one

For a prescribed color let $2^h$ rectangles cover its cells. Allow the rectangles to include other cells and require only that each restricted matrix have real rank at most $k$. If $r<k+2^n$, [Panels.Family.rounds](Lean/LogRank/PanelProtocol.lean) gives the original table an exact protocol of depth at most
$$
 (h+2)n+k+1 .
$$
The [rank cross inequality](Lean/LogRank/RankDrop.lean) puts the full row strip or full column strip through each rectangle at rank at most $\lfloor(r+k)/2\rfloor$. The [speakers](Lean/LogRank/PanelFlags.lean) can send two flags and just one rectangle index. If neither has a qualifying strip, the answer is the opposite color. The same family restricts to each continuation. The rank excess over $k$ halves at every step.

The familiar one-color monochromatic version is a Lovász–Saks bound, see [Buhrman and de Wolf, Theorem 5 and Appendix B](https://arxiv.org/abs/cs/9910010). [Panels.claim_iff_either](Lean/LogRank/EitherMenu.lean) permits choosing the cheaper color separately on each table. A zero-error fixed menu of $2^h$ legal rectangles for that color gives depth at most $B=(h+2)H(r)+2$, hence a possibly different fixed menu of size $2^B$ for the other color. In [MenuObservation](Lean/LogRank/MenuStable.lean), a single observed menu with error $e$ and $e+2\delta<1$ suffices. If $D(f)>B$, **each** color has observed width at least $1-2\delta$ and gap at least $1-4\delta$ from the adaptive optimum. On nonempty domains a zero-error menu of either color also suffices for the earlier all-priors approximation budget at $B$. The menu arguments call the Chapter 7 cover theorem. The mixed-rank rectangle recursion is independent of it.

## Orthogonal paths and binary prediction

At step $i$ replace letter $y_i$ of an input word by letter $x_i$ of an output word. The context is the strict prefix $x_{<i}$ and strict suffix $y_{>i}$. Use an arbitrary real orthogonal matrix at each step and context. [Paths.isometry](Lean/LogRank/CausalIsometry.lean) proves orthonormality of the columns of the resulting matrix, whose entries are the products of the local entries along each path. This holds for any finite common alphabet.

For binary labels $x,y$ let $\chi(x,y)=(-1)^{\sum_i x_i y_i}$. Let $\mu$ be **any** joint law on pairs of binary words of equal length and write $P,Q$ for its marginals. Map the two words into row and column inputs of a Boolean table $f$. Assume $1-2f=\chi$ on the product of the two marginal supports under these maps. With natural logarithms and $r=\operatorname{rank} f$ for the original bit table, [Paths.transfer](Lean/LogRank/PredictionTransfer.lean) proves
$$
 H(X\mid Y)+H(Y\mid X)-
 \sum_i H(X_i\oplus Y_i\mid X_{<i},Y_{>i})\le \ln(r+1).
$$
Here $H$ with a conditioning bar denotes Shannon entropy in nats. The code writes the left side as an expected log score minus the loss of the actual [conditional predictor](Lean/LogRank/PathConditioning.lean). The labels need not be injective. The product-of-supports assumption is stronger than agreement on just the positive cells of the joint law.

At a context of equal-bit probability $p$, the [local matrix](Lean/LogRank/PredictorCoin.lean) is
$$
 \begin{pmatrix}\sqrt p & \sqrt{1-p}\\ \sqrt{1-p} & -\sqrt p\end{pmatrix}.
$$
Its signs align the whole path with the target character. [IsometricProbe](Lean/LogRank/IsometricProbe.lean) applies the trace inequality after weighting by the two square roots of the marginal masses. [PathEntropy](Lean/LogRank/PathEntropy.lean) uses the log-sum inequality on the actual support. [BinaryTransfer](Lean/LogRank/BinaryTransfer.lean) masks zero-marginal inputs without charging rank for any missing labels.

## A uniform function controlling correlated changes of priors

The next result applies to any finite real matrix $F$ with $|F_{xy}|\le1$. Set $r=\operatorname{rank} F$ and $D=H(r)$, the binary height. [Saddle.controls](Lean/LogRank/EqualBarycenters.lean) produces a **single** function $U$ with $0\le U\le16D^2$ on pairs of probability laws. For any finite joint list $(p_i,q_i)$ with weights $w_i\ge0$ summing to one, let $p=\sum_i w_i p_i$ and $q=\sum_i w_i q_i$. Then
$$
 \left|\sum_i w_i p_i^\top F q_i-p^\top Fq\right|
 \le\sum_i w_i U(p_i,q)-\sum_i w_i U(p,q_i).
$$
The absolute value is taken **after** summing. Taking one update constant gives convexity in the first argument and concavity in the second. Moreover $U(p,q)$ depends only on $p^\top F$ and $Fq$. Priors inducing the same two vectors of expected answers are interchangeable.

In the [finite flow bound](Lean/LogRank/BarycenterFlow.lean), each such list is a move. Its starting states are $(p_i,q)$ and its ending states are $(p,q_i)$ with their respective weights. Assign any nonnegative total weight to each move and route all states to a finite list of representatives having the two required vectors. If $b_z$ is the outgoing weight **from** representative $z$ minus the weight arriving there, the weighted sum of the absolute changes on the left is at most
$$
 16D^2\sum_z\max(b_z,0).
$$
The statement does not require a common time order, irreducibility or acyclicity. Matching just the scalar mean $p^\top Fq$ is insufficient for the stated rule.

### Proof ingredients

* A [coordinate representation](Lean/LogRank/BarycentricFactor.lean) of width exactly $r$ uses a maximum-determinant row basis. Both factors have all coordinates in $[-1,1]$. On this representation the two vectors of expected answers determine both coordinate means. The [proof of injectivity](Lean/LogRank/EqualBarycenters.lean) uses full column rank of each factor.
* In the coordinates of [Saddle.shift_bound](Lean/LogRank/SaddleShift.lean), fix an allowable set $L$ of dual vectors. For row mean $a$ take any polynomial curve $g$ with $g(0)=a$ whose pairing with every member of $L$ stays in $[-1,1]$ for $0\le t\le1/2$. The energy $E(g)$ is the sum of the squares of **all** coefficients of all coordinates. At a column mean $v\in L$ with $|v_j|\le1$, take the [supremum](Lean/LogRank/CurvePotential.lean) of
$$
 \sigma\langle g_1,v\rangle-2D^2 2^{-D} E(g),\qquad \sigma\in\{-1,1\},
$$
where $g_j$ denotes a coefficient, not an evaluation. There is no degree cap. Each coefficient of $\langle g,v\rangle$ has absolute value at most $(E(g)+r)/2$. After [truncation](Lean/LogRank/TruncatedFit.lean) at $D$, the [endpoint derivative estimate](Lean/LogRank/SlopeBound.lean) gives an upper bound $6D^2$ for the penalized expression. The constant curve gives at least $-2D^2$.
* Select near-optimal curves $g_i$ for the incoming states and let $\bar g$ be their weighted mean. At outgoing index $i$ use
$$
 h_i(t)=\bar g(t)+t(g_i(t)-\bar g(t)).
$$
These curves are admissible by convexity. [Saddle.conserve](Lean/LogRank/TransportEnergy.lean) proves exact equality of the **averaged** energies, since every mean-zero component shifts one degree to the right. The [first coefficient](Lean/LogRank/CurveProfit.lean) earns the signed change in the inequality. Choosing the same mean curve at every output instead guarantees no loss for either sign. Taking both suprema off $12D^2$ gives $U$ and the absolute value. This proof requires no optimizer and uses no entropy inequality about labels.

This is a necessary estimate on all controlled moves. There is no proof here that a hard Boolean table must supply a family exceeding the bound. In particular a general communication protocol need not match states in the required direction.

## Relative payment, positive matrices and Boolean mixtures

### Estimating a decrease

For a matrix $0\le F\le1$, put $e=p^\top Fq$. In the notation of the preceding section, [Saddle.Relative](Lean/LogRank/RelativePotential.lean) requires a single function $T$ with
$$
 |T(p,q)|\le 2e(\ln n-\ln e),\qquad
 \left[e-\sum_iw_i p_i^\top Fq_i\right]_+
 \le \sum_iw_i T(p_i,q)-\sum_iw_i T(p,q_i).
$$
The right side of the range bound at $e=0$ is zero. This inequality prices only a decrease. The parameter $n$ measures the allowed range and need not count terms in any specific representation.

* [Saddle.relative](Lean/LogRank/RelativePotential.lean) gives this property from any nonnegative factorization of width $n$ on a nonempty row domain. After normalizing the factors into $[0,1]$, take $T=\sum_j2a_jb_j(\ln a_j-\ln b_j)$ where $a_j,b_j$ are their two means. The [one-product calculation](Lean/LogRank/ProductDrop.lean) uses the affine remainders of $u\ln u$ and a [sum of two squares](Lean/LogRank/RelativeAtom.lean). The [entropy estimate](Lean/LogRank/RelativePrice.lean) applies also when some means vanish.
* [Saddle.width_flow](Lean/LogRank/RelativeFlow.lean) sums these decreases on a finite network. Its endpoint budget is $\sum_z |b_z|\,2e_z(\ln n-\ln e_z)$ for signed net weights $b_z$. Here one matches the actual pairs of probability laws. [RelativeMenus](Lean/LogRank/RelativeMenus.lean) turns a violation into a protocol lower bound and deficits in both menus. The menu implications use the closed-neighborhood cover theorem of Chapter 7.
* An [arbitrary finite convex combination](Lean/LogRank/SharedMixture.lean) of nonnegative tables satisfying this relative inequality with the same $n$ again satisfies it with that $n$. Average the potentials. Concavity gives the bound on their size and convexity of the positive part gives payment. This also handles [mixtures selected by public randomness](Lean/LogRank/PublicPrice.lean). There is no price for the number of branches in this estimate. No statement about the nonnegative rank of the mixture follows from this argument.

### A linear test and a robust obstruction

Let $x,y$ be independent uniform sign words of length $d$ and put $Z=\sum_i x_i y_i$. For a nonnegative table $G$ on these words admitting a relative potential at $n$, write $e=\mathbf E G$. Then [Saddle.score_bound](Lean/LogRank/UniformWordCriterion.lean) gives
$$ -\mathbf E[ZG]\le 4e(\ln n-\ln e). $$
To see how this test arises, start with a fully specified row and an independent random column. Average out one row letter while specifying the corresponding column letter. The [step decomposition](Lean/LogRank/BitTransfer.lean) and [linear score identity](Lean/LogRank/WordScore.lean) sum all contributions without charging an error per letter. The two endpoints cost at most $2e(\ln n-\ln e)$ each by concavity. In particular a Boolean table of deterministic cost $h$ satisfies this inequality at $n=2^h$. Violating the uniform polylogarithmic version in [Saddle.word_criterion](Lean/LogRank/UniformWordCriterion.lean) would refute the conjecture.

For $m\ge1$, take $d=m^2$, $b=1/(4m^2(1+m)^2)$ and
$$ F_m(x,y)=b\big(m^2+(m-Z)^2\big),\qquad e_m=\frac{3}{4(1+m)^2}. $$
[PositiveSquare](Lean/LogRank/PositiveSquare.lean) gives $0<F_m\le1/2$ and ordinary rank at most $(m^2+1)^2+1$. All its row and column means are $e_m$. In particular the support is the entire square. Its score is $2bm^3$. Direct [letter transfer](Lean/LogRank/SquareTransfer.lean) forces $m\le6(\ln n-\ln e_m)$ for every relative potential. [Saddle.real_barrier](Lean/LogRank/RealBarrier.lean) verifies that the absolute control theorem applies but no fixed polynomial in the binary rank height can bound the logarithm of the required relative price throughout this family.

All entries may even be perturbed independently within a quarter of their value. For $4|G-F_m|\le F_m$ entrywise, [reflection](Lean/LogRank/ReflectedScore.lean) and the second and fourth moments of $Z$ give [score at least](Lean/LogRank/PerturbedScore.lean) $bm^3$. Thus [Saddle.robust_constraint](Lean/LogRank/RelativeApproximation.lean) gives
$$ m\le12\big(2(\ln n-\ln e_m)+1\big). $$
The [uniform consequence](Lean/LogRank/RobustBarrier.lean) prices the approximant using the **original** rank. No low-rank hypothesis is imposed on the approximant.

Finally, suppose a public draw selects one of finitely many Boolean functions and its acceptance probability $G$ meets that relative tolerance on every input. [Saddle.Samples.cost](Lean/LogRank/SamplerBarrier.lean) lower bounds the maximum deterministic branch cost by $m/24+\ln e_m-1/2$. If log-rank holds, then for $m=2^k$ sufficiently large some branch must have rank height larger than any prescribed polynomial in $H(\operatorname{rank}F_m)$, with the threshold allowed to depend on the polynomial. No construction of samplers with uniformly small branch ranks is given here. The positive real family alone is **not a Boolean counterexample**.

### How much accepting mass must the expensive branches carry?

Let the same perturbed table be $G=L+V$ with both terms entrywise nonnegative. Suppose $L$ has a relative potential with
$$24\big(2(\ln n-\ln e_m)+1\big)\le m.$$
[Saddle.retained_mass](Lean/LogRank/RetainedMass.lean) gives $2 e_m\le256\mathbf E V$. Indeed $L$ can contribute at most half the required score. For $V$, use $2c(-Z)\le c^2+Z^2$ with $c=16m$ and a [second-moment bound](Lean/LogRank/ScoreMoment.lean) under the weighted law. For a public lottery, retain in $L$ only the labels whose branches have a protocol of depth at most $h$. If $24(2(h-\ln e_m)+1)\le m$, [Saddle.Samples.high_cost](Lean/LogRank/ExpensiveBranches.lean) shows that branches costing more than $h$ account for at least $1/256$ of all accepting mass under independent uniform inputs. This is a conditional fraction given acceptance. Under the log-rank conjecture the same fraction would have to come from branches above every fixed polynomial threshold in the original rank height for all sufficiently large $k$ in the preceding construction.

## Directional tests at a Boolean corner

Fix the indicator $F$ of one output color. Write $p_t=(1-t)\delta_x+t\delta_{x'}$ and $q_t=(1-t)\delta_y+t\delta_{y'}$. For a real function $T$ on pairs of priors define
$$
 J^X_y(x,x')=(1-t)T(\delta_x,\delta_y)+tT(\delta_{x'},\delta_y)-T(p_t,\delta_y),
$$
$$
 J^Y_x(y,y')=T(\delta_x,q_t)-(1-t)T(\delta_x,\delta_y)-tT(\delta_x,\delta_{y'}).
$$
For brevity write $J^X_y,J^Y_x$ for these directed quantities. Choose one $0<t<1/2$ and require
$$
 t(1-t)(F_{xy'}+F_{x'y}-F_{xy}-F_{x'y'})
 \le (1-t)(J^X_y+J^Y_x)+t(J^X_{y'}+J^Y_{x'}).
$$
[CornerCharge](Lean/LogRank/CornerCharge.lean) obtains this by testing either absolute or relative payment on just two outcomes. Require also that each one-axis difference from a true entry to a false entry is at most $1/8$. [Corners.Test.cross](Lean/LogRank/CornerSquare.lean) then forces $F_{x'y'}=1$ whenever the other three entries are one and $J^X_y,J^Y_x\le t/4$.

In each fixed row and column, take any subset of its true entries on which the corresponding difference exceeds $t/4$ for **every ordered pair of distinct members**. Bound its cardinality by $k$. This requires no partition, symmetry or triangle inequality. By [directed packing](Lean/LogRank/DirectedPacking.lean) and [counting the exceptions](Lean/LogRank/LimitedDirections.lean), if both colors admit such functions, an $N$ by $N$ table with $N>8km$ contains a [constant square](Lean/LogRank/CornerGrid.lean) of side $m$.

[Corners.claim_iff_uniform](Lean/LogRank/CornerMenus.lean) states the equivalence of log-rank with $k=2^{A H(r)^p}$ uniformly over tables. The [sufficiency proof](Lean/LogRank/CornerCriterion.lean) uses the finite grid criterion. For necessity, take the active leaves of a [protocol](Lean/LogRank/BranchMarks.lean). Its binary factors give a single relative potential for each color, valid for all $0<t\le1/16$. [The one-axis differences](Lean/LogRank/JensenMarks.lean) vanish inside a common leaf and are at most $2t$ on an exit. A single-color menu also suffices via Chapter 7 and the one-color protocol. The open step is to obtain short packings uniformly from ordinary real rank.

## One potential for both colors

Write $t_r=1/(1536 H(r)^2)$. The predicate [Corners.Ready](Lean/LogRank/UniversalTests.lean) requires absolute payment for every joint experiment, a specified range $[0,c]$, and both color tests above for every $0<t\le t_r$.

* **Unconditional.** [Corners.ready](Lean/LogRank/UniversalTests.lean) supplies this with $c=64H(r)^2$ and dependence only on the two vectors of expected answers. Apply the polynomial-curve construction at **half** of each input center and multiply its value by four. This preserves payment by bilinearity. To estimate an endpoint difference, extrapolate from $p/2$ to $(3p-p')/4$. This stays admissible. Convexity or concavity along the line and the range bound give [both one-sided inequalities](Lean/LogRank/EndDifference.lean). The resulting [Jensen differences](Lean/LogRank/AllCornerTests.lean) are at most $192tH(r)^2$ even with no condition on the endpoint colors.
* **Equivalent to the conjecture.** [Corners.claim_iff_together](Lean/LogRank/TogetherTests.lean) requires $c=8(h+1)$ and packing at most $2^h$ for both colors at $t_r$, where $h=A H(r)^p$ for fixed natural numbers $A,p$. In this equivalence the dependence on only the two mean vectors is **not** imposed. Combine the two relative potentials of the protocol using [complementary decreases](Lean/LogRank/BothPayments.lean). A change of color contributes twice the binary entropy in nats. Inside a color the other contribution vanishes.
* **Failure would require universal separation.** By [Corners.obstruction_iff](Lean/LogRank/DirectionObstruction.lean), for each such budget there would be a table and one color, selected before any test, on which every passing test has a packing larger than $2^h$. The row or column, direction and subset can depend on the test.

### A failed choice on a logarithmic-cost table

The rank construction does not automatically minimize the packing. Let $r=8m+1$, $m\ge3$, and let the table return bit $j$ of an arbitrary $r$-bit row. The ordinary rank is $r$, and sending $j$ and returning the answer costs at most $H(r)+1$ bits. [Corners.contrast](Lean/LogRank/LookupContrast.lean) gives two functions satisfying the same range, payment, mean invariance and endpoint conditions on this very table.

1. [Corners.raw](Lean/LogRank/LookupValue.lean) uses the interior construction with the actual bit vectors for rows and the coordinate vectors for columns. This is a factorization in rank dimensions. It is not assumed to maximize an absolute minor. Averaging the constant coefficients of the curves leaves an [extra variance term](Lean/LogRank/VariancePayment.lean). In particular $J^X_j(x,x')\ge 2\lambda t(1-t)\operatorname{dist}_{\rm Ham}(x,x')$ with $\lambda=2H(r)^2/2^{H(r)}$. On either color a [binary packing](Lean/LogRank/RowPacking.lean) in a single column gives more than $2^m$ separated entries, for all $0<t\le t_r$. [Corners.no_uniform_raw](Lean/LogRank/RawPacking.lean) excludes every fixed polynomial in the rank height as a bound on the logarithm of these packings.
2. [Corners.localValue](Lean/LogRank/LookupPolicy.lean) uses the frequencies of the answer at each index. On laws it agrees with the potential of the index-and-answer leaves. It has packing at most $2^{H(r)}\le2r$ in both directions and for every one of the same tests.

This example rules out deducing short packings just from these uniform inequalities for an arbitrary chosen potential. It does not exclude a better rule for choosing coordinates or constructing potentials. The actual finite strategy menus are small by the Chapter 7 cover correspondence.

## Packing after a change of basis

[Charts.chart](Lean/LogRank/VolumeChart.lean) takes a maximal absolute determinant pivot of full rank $r$. The row coordinates relative to the pivot have all square minors bounded in absolute value by one. A shattered set of $m$ coordinate thresholds with margin $1/k$ allows row replacements realizing any matrix of entry size at most $1/k$ for the determinant comparison. A [Walsh matrix](Lean/LogRank/WalshMinor.lean) of the largest dyadic order at most $m$ gives $m\le2k^2$. Coding the resulting partial threshold words at $k=24H(r)$ yields [classes](Lean/LogRank/EnergyClasses.lean) using at most $100000H(r)^4$ bits. In one class all row coordinates differ by at most $1/(8H(r))$.

In the interior curve construction this makes the [constant coefficient contribution](Lean/LogRank/ChartRemainder.lean) to the first Jensen difference at most $t/16$. Subtracting the constant energy defines the remainder, with nonnegative row differences and unchanged column differences. No payment assertion is made for that remainder alone. If the conjecture fails, [Charts.necessary](Lean/LogRank/VolumeObstruction.lean) forces, for every $h=A H(r)^p$, a single table and color with the following property. For every chart $D$ of the table, chart $E$ of its transpose, and $0<t\le t_r$, at least one of these events occurs on the specified color.

* One column has more than $2^h$ entries with pairwise close row coordinates in $D$ and all ordered distinct row differences for the remainder of $D$ greater than $3t/16$.
* One row has more than $2^h$ entries with pairwise close column coordinates measured using $E$ and all ordered distinct column differences for the remainder of $D$ greater than $t/4$.

## A logarithmic correlation estimate for XOR tables

For $h:\{0,1\}^n\to\{0,1\}$ let $S=h^{-1}(1)$, and use $r$ for the ordinary real rank of $h(x\oplus y)$. Then [Walsh.bias_rank](Lean/LogRank/WalshBias.lean) proves

$$\sum_{i=1}^n\left|\sum_{x\in S}(-1)^{x_i}\right|\le |S|\lfloor\log_2 r\rfloor.$$

Use zero on the right for the empty set. Fixing any $d$ coordinate bits attains equality for $r=2^d$. The formal upper bound uses two separate facts.

1. [Walsh.xor_rank](Lean/LogRank/XorRank.lean) diagonalizes the $0/1$ matrix. The least common denominator of normalized Walsh coefficients is $2^d$ with $d\le\lfloor\log_2 r\rfloor$. Compare Gopalan, O'Donnell, Servedio, Shpilka and Wimmer, [Theorem 8.1](https://www.cs.columbia.edu/~rocco/Public/4-27-2011-gossw.pdf#page=21), for the sign convention. The [direct proof](Lean/LogRank/DyadicRank.lean) splits two odd coefficients on a separating coordinate, retaining one fewer power of two on each side.
2. For $b$ the left side and $k=|S|$, [Walsh.selected](Lean/LogRank/SelectedVolume.lean) chooses $k$ characters whose evaluations $M$ on $S$ satisfy $|\det M|=2^s$ with $b+2s\le nk$. Split the first-bit fibers by union and intersection and [subtract paired rows](Lean/LogRank/WalshShear.lean). The matrix $2^{d-n} M^\top M$ has integer entries and nonzero determinant. Hence $nk\le dk+2s$.

In particular the uniform score of $h(u(x)\oplus y)$ is at most its density times $\lfloor\log_2 r\rfloor$ for [any row preprocessing](Lean/LogRank/WalshScores.lean) $u$. For a sampler of the quadratic example with pointwise relative error at most $1/4$, [Walsh.xor_sampler](Lean/LogRank/XorSampler.lean) forces a positive-weight branch with $4\lfloor\log_2 r\rfloor>m$ if every branch has that form. The ranks here are of the full translate tables before preprocessing. In arbitrary samplers the bound holds for the translate family of some branch row at each fixed input row. These results do not bound the complexity of a deterministic protocol, even for XOR.

## Moment estimates for arbitrary Boolean tables

[Angle.sign_transport](Lean/LogRank/GaussianTable.lean) starts with the actual $0/1$ table of real rank $r$. Write $s$ for the ordinary real rank of its $\{\pm1\}$ encoding, so $s\le r+1$. There are fixed row vectors $z_i$ and column vectors $v_y$ in $\mathbb R^s$ with squared lengths at most $r+1$ and $\langle z_i,v_y\rangle=(-1)^{f(i,y)}$. These vectors precede all choices of priors and scales. For $t>0$ set
$$
K_t(i,j)=\exp(-t\|z_i-z_j\|^2/2),\qquad
K_t A_{t,x}=\operatorname{diag}(K_t(\cdot,x))Z,\qquad
M_{t,x}=A_{t,x}^{\mathsf T}K_t A_{t,x},
$$
where $Z$ has rows $z_i$. The [fit exists](Lean/LogRank/GaussianReadout.lean) and the [cost matrix is unique](Lean/LogRank/GaussianMatch.lean) even for repeated data. Put $U_t(x,y)=(v_y^{\mathsf T}M_{t,x}v_y)^d$ and $m_t=\mathbb E_{p\times q} U_t$.

For any row and column priors $p,q$, moment order $d\in\mathbb N$, $u>0$ and $e\ge0$, take $n\in\mathbb N$ such that
$$
(1+(r+1)/u)^d < (1+e)^n.
$$
There are adjacent points $b<a$ on the $n$ equal subdivisions of $[u,2u]$ with $1\le U_a\le U_b$ entrywise and $m_b\le(1+e)m_a$. At $\lambda=dab/(a-b)\le4dnu$ use
$$
L=\sqrt{\operatorname{diag}(\sqrt p)K_\lambda\operatorname{diag}(\sqrt p)}.
$$
The weights $L_{xj}^2$ have both marginals $p$. The following absolute errors are summed before squaring.
$$
\left(\sum_{x,y}q_y\left|p_x U_a(x,y)-\sum_j L_{xj}^2 U_a(j,y)\right|\right)^2
\le 9 e\,m_a^2.
$$

The matrix version [Angle.Bridge.test](Lean/LogRank/GaussianBridge.lean) works at any two positive scales with arbitrary common compression $B_{t,x}=T^{\mathsf T}M_{t,x}^{\otimes d}T$. It replaces the absolute errors by traces against any family of operator contractions, and the right side by $9f_a(f_b-f_a)$ where $f_t=\mathbb E_p\operatorname{tr} B_{t,x}$. The proof uses the Gaussian change of scale and adapts the rank-one decomposition in [Jason Luo, §6, (6.4)–(6.5)](https://hexagonmath.org/pdf/2612.02635v1). The intermediate [trace estimate](Lean/LogRank/TraceVariation.lean) controls $\operatorname{tr}(D(BH-CBC))$ for positive semidefinite $B,H=C^2,C$ using any factorization of $HB$ and any operator contraction $D$. No positive lower bound on nonzero eigenvalues is imposed.

This controls change under a specified coupling. It does not bound the distance to the unconditional mean, guarantee a small absolute cost $m_a$, or yield a polylogarithmic protocol.

## Opposite answers and finite protocols

For a kernel $K=K_t$ on row points, a sign column $s$ and an anchor $x$, let $k=K(\cdot,x)$. In [Angle.Separates](Lean/LogRank/OppositeSpan.lean) a number $c\ge0$ is admissible when
$$
 (1+4c)(v^\mathsf T k)^2\le v^\mathsf T K v
$$
for every $v$ supported on answers opposite to $s(x)$. Zero is always admissible. For $c>0$ this is [equivalent](Lean/LogRank/OppositeWitness.lean) to a readout worth one at $x$, zero on opposite answers and of squared kernel norm at most $1+1/(4c)$. All other values are unrestricted. A full-column Gaussian fit of squared cost $1+E$ suffices when $c E\le1$. The more general condition can also be checked by a [polynomial on differences](Lean/LogRank/WitnessWords.lean) with ordered coefficients in the basis $\sqrt{t^\ell/\ell!}\,(z_i-z_x)^{\otimes\ell}$.

* The entrywise product of two kernels on the same labels admits $c+c'+4cc'$. In particular $1+4c$ compounds multiplicatively. This statement allows singular kernels.
* Let $L$ be the positive square root of the Gaussian Gram matrix at scale $nt$ weighted by $\sqrt p$ on both sides. Under the probability weights $L_{ij}^2$ the [disagreement probability](Lean/LogRank/PartialPrediction.lean) is at most $\sum_x p_x(1+4c_x)^{-n}$. Twice the sum over just one side of the cut is also a bound, for either side. These probabilities for different labels refer to the same coupling. The proof compares a symmetric projection to a diagonal prediction. A separate [commutator estimate](Lean/LogRank/CreditMeter.lean) gives a second bound for full fits.

* If $d\ge1$ and $8nt\,\mathbb E_p\|z_x\|^2\le d$, Taylor truncation through degree $d-1$ omits trace at most $1/8$ and uses rank at most $(a+1)^d$ in $a$ coordinates. For uniform $p$, [any event](Lean/LogRank/CoupledEvent.lean) of coupling probability at least $1/2$ has a fibre containing at least $1/(8(a+1)^d)$ of the rows. This uses the truncation idea of [Luo §6.1](https://hexagonmath.org/pdf/2612.02635v1).
* [Angle.fit_messages](Lean/LogRank/CreditProtocol.lean) gives a one-way row description followed by one answer bit under a total-error condition on a separating column list. This criterion alone is too strong for the conjecture.
* [Angle.masked_protocol](Lean/LogRank/MaskedProtocol.lean) allows either orientation independently on every pair of sampled lists of length $2^h$. Set $m=32Rh$ for rank cap $R>0$ and $h>0$. Take a subtable of $r'$ row positions and at least $4m$ column positions. It suffices that the sum of the disagreement bounds is at most $(k+1)/2$, with $2k\le m$ and $8(a+1)^d16^k m\le r'$. The row mean in the condition on $d$ uses this subtable. The proof finds a Hamming ball, keeps a monochromatic square of side $m$ and calls the existing rank recursion. The resulting cost is at most $H(R)((2+H(R))16h+4+H(R))+4$ bits.

The last two claims are sufficient conditions. A uniform low-cost family of witnesses has not been established for general tables.

## Sparse one-sided polynomial witnesses

[Angle.claim_iff_masks](Lean/LogRank/LocalMaskCriterion.lean) is an equivalence with the original conjecture. The hard direction of the new criterion remains open. Here is the exact target.

Choose universal integers $A\ge32$ and $p\ge1$. At every rank cap $r$ put $u=A H(r)^p$, $h=32768u^5$ and $N=2^h$. On **every** $N$ by $N$ Boolean table of real bit rank at most $r$, one orientation must have the following property, called [Rich](Lean/LogRank/LocalMaskCost.lean).

* Give each row $i$ a shared point $z_i$ in dimension $a\le2^u$, with $\|z_i\|^2\le u$.
* On at least the fraction $2^{-u}$ of the cells $(x,y)$ there must be some finite polynomial $P$ with $P(0)=1$ and $P(z_i-z_x)=0$ whenever $f(i,y)\ne f(x,y)$. There is no condition at any other row. Different cells can use different columns, degrees and coefficient arrays. Only the row data are common.
* Use ordered coefficients $P(w)=\sum_{\ell<D}\langle v_\ell,w^{\otimes\ell}\rangle/\sqrt{\ell!}$ with $\sum_\ell\|v_\ell\|_2^2\le1+u$. The degree budget $D$ can depend on the cell. No constant success probability, common successful column set or bound on an unmasked full-column interpolant is assumed.

[Angle.rich_lists_protocol](Lean/LogRank/LocalMaskCost.lean) applies whenever this holds on all pairs of lists of length $N$ pulled back from a single table and $u\ge\max(32,H(r))$. It gives a deterministic protocol of at most $2^{21}u^7$ bits on the original table, including the leaf-output bit. In the converse direction a protocol of depth $<u$ gives a large monochromatic rectangle. A single linear polynomial on the membership coordinate of its row set works everywhere on that rectangle.

### Why sparse coverage suffices

1. Choose the more frequent certified bit and call it one. In each row specify every actual zero and every marked one. Leave all other positions unspecified. If the partial words shatter $8m$ columns, restrict to the rows realizing the cube. A certificate for a one is tested against **all** zeros of that column. The square-root coupling on this cube makes fewer than $m$ mistakes with probability at least one half at the stated parameters. A large fibre would violate the [Hamming ball count](Lean/LogRank/RowPacking.lean). [Angle.partial_vc](Lean/LogRank/PartialReadout.lean) bounds the dimension by $D=8(dH(a+1)+3)$ with $d=40u^2$.
2. On $g$ positions a total prediction word covers every row agreeing with it on the specified entries. The [finite menu calculation](Lean/LogRank/WordMenu.lean) uses the closed-neighborhood theorem of [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336). It gives zero error with at most $(g+1)^{H(g+1)D+1}$ words. If a specified zero and a marked one conflict in a coordinate, [Angle.competing_words](Lean/LogRank/WordCompetition.lean) gives adaptive error zero and single-word error at least one for the integer encoding of the rows. This separation concerns the family of fixed total words. The dimension estimate uses the coupling argument and a partial-word counting bound.
3. [Select](Lean/LogRank/HeavyReadouts.lean) $g=2^{8u}$ distinct column positions without losing density. There are many rows with at least $32rh$ marked ones. A large class covered by a single word agrees on every marked one of any member. This gives the [square](Lean/LogRank/SparseMaskSquare.lean) required by the grid protocol. The size inequalities are in [MaskScale](Lean/LogRank/MaskScale.lean).

## A trace norm test for the full conjecture

[Angle.claim_iff_no_expansion](Lean/LogRank/MixingCriterion.lean) uses the same $r,u,N$ and outer quantifiers as the sparse witness criterion. On every such square table, in **at least one** orientation, find

* a probability law $\nu$ on columns and a positive semidefinite matrix $A$ on rows with $d=\operatorname{tr} A>0$,
* $(1+\operatorname{rank}_{\mathbb R} f)\operatorname{rank}_{\mathbb R}A\le 2^u$, using the actual bit rank of the oriented table, and $2|X||Y|A_{xx}\nu_y\le 2^u d$ for every cell,
* the strict inequality
$$
    2\operatorname{tr}\sqrt{\sum_y \nu_y D_y A^2 D_y}<u d,\qquad D_y=\operatorname{diag}_x((-1)^{f(x,y)}).
$$

This is equivalent to the original conjecture. The unknown step is uniform existence of $A,\nu$ with these properties. [Mixes](Lean/LogRank/MixingProtocol.lean) is the opposite inequality for all admissible inputs, including the harmless zero input. Lean uses real amplitudes $q_y$ with $\sum q_y^2=1$ and the nuclear norm of the horizontal concatenation $[q_y D_y A D_y]_y$. Squaring each amplitude gives $\nu_y$. The [Gram formula](Lean/LogRank/TwistNorm.lean) gives the displayed square root. Each individual conjugation preserves trace norm. The test concerns all blocks together.

Here is the quantitative obstruction. For any real matrix $A$ meeting the rank condition, there is a set $E$ of fewer than $2^{-u}|X||Y|$ cells such that
$$
    u\sum_{(x,y)\notin E}|A_{xx}|\nu_y\ \le\ \big\|[q_y D_y A D_y]_y\big\|_*
$$
whenever $u>0$ and the oriented table fails the sparse witness test. Form the restricted blocks $M_y=q_y(A+D_y A D_y)/2$. Their concatenation costs at most the right side and has rank at most $(1+\operatorname{rank} f)\operatorname{rank} A$. Each column indexed by $(x,y)$ vanishes at every row opposite to $x$ in column $y$.

* [Angle.charge_outside](Lean/LogRank/DiagonalCharge.lean) applies to **any** concatenation with these zeros of rank at most $2^u$. Factor it as $BC$ in true rank with $\|B\|_F^2,\|C\|_F^2\le\|M\|_*$. Normalize the rows of $B$ to length $\sqrt u$, keeping zero rows zero. Take $E$ to be the cells with cheap witnesses for that dictionary. Elsewhere $u|M_{x,(x,y)}|\le\|B_{x,:}\|_2\|C_{:,(x,y)}\|_2$. Weighting by any array of row norms at most one and summing gives the bound. The same exceptional set works for all those weights once the factorization is chosen.
* [Angle.twist_obstruction](Lean/LogRank/TwistCharge.lean) uses the weights $|q_y|$. The pointwise diffuseness condition loses at most half the diagonal mass on $E$. [Angle.subspace_progress](Lean/LogRank/TwistExpansion.lean) gives a separate version for every matrix whose rows lie in a fixed subspace of sufficiently small dimension and maximum leverage, using $\sum_y\nu_y^2$.
* In the other direction a short protocol supplies a monochromatic rectangle $U\times V$. The [rank-one input](Lean/LogRank/FixedPanel.lean) $\mathbf 1_U\mathbf 1_U^\mathsf T$ and the uniform law on $V$ have ratio exactly one. The exponent and coefficient slack in the theorem allow for its area.

## Growth at every step

[Angle.two_sided_growth](Lean/LogRank/GrowthProtocol.lean) gives another necessary condition on a hard grid. Start with constants. At step $j$ choose an arbitrary pool $S_j$ of at least $|Y|/k$ columns, keep the current span, and adjoin its pointwise products with any one bit from this pool. Let $d_m$ be the resulting dimension after $m$ steps. For $d_m\le 2^u$ one must have
$$
    (2^u-mk)u^{2m}\le 2^u d_m .
$$
If the conjecture fails, at every proposed polynomial scale there is a **single** grid on which this holds on both sides for every sequence of pools. [The rowwise result](Lean/LogRank/GrowthRows.lean) applies even to larger spaces closed under the indicated restrictions. Outside a fraction $mk/2^u$ of the rows the final diagonal of the orthogonal projection is at least $u^{2m}/|X|$. At one step the old projection column cut to an agreeing bit supplies a cheap witness unless the diagonal grows by a factor exceeding $u^2$. The small exceptional set can change at every step.

## Comparing independent and repeated labels

[Compression.crossed_contraction](Lean/LogRank/DetectorDescent.lean) is a finite real estimate for use on a list of coefficient matrices. This part of the investigation targets a general upper bound. The estimate by itself gives no new bound on communication.

Let $n\ge8$ be an integer. Put $K=n^{64}$. Given a nonempty finite set $T$ of labels with matrices $A_i:H\leftarrow I$ of squared Frobenius norm at most one, there are a nonempty subset $U$ and a matrix $R:H\leftarrow H$ satisfying
$$
 \log(|T|/|U|)\le K\log(1+|H||I|),\quad \|R\|_F^2\le1 .
$$
The [preparation](Lean/LogRank/CrossPreparation.lean) uses $RR^\mathsf T=\mathbb E_U A_i A_i^\mathsf T$. After both choices one may choose any further spaces $L,Z$ with $(|H||L|)^{256}\le n^{9k}$ for **some** positive integer $k$ with $2^k\le n$. Choose any two operator contractions $S:L\leftarrow I$, $Q:Z\leftarrow H\otimes L$. Suppose

* $A_i S^\mathsf T$ flattened as a vector equals $Q^\mathsf T b_i$ with $\|b_i\|\le1$ for all $i\in U$,
* for every unit $w\in L$, $\sum_j\|Q(R_{:j}\otimes w)\|^2\le 1/K$.

Then $\|A_i S^\mathsf T\|_{\rm op}\le1/n$ on at least half of $U$. This version charges ambient dimensions. A bound only on the span of the original list is not assumed to control these dimensions.

**Proof structure and sources.** The [entropy restriction](Lean/LogRank/SampleRegular.lean) and [independent-pair tail](Lean/LogRank/SampleTail.lean) specialize [Luo §5.1](https://hexagonmath.org/pdf/2612.02635v1) to finite uniform samples. The crossed test and many-copy idea draw on [Song and Zhang §§4.2–4.9](https://www.microsoft.com/en-us/research/wp-content/uploads/2026/12/log_rank_o_1_bound_2026.pdf) and Luo §5.2–5.5. [CrossChoice](Lean/LogRank/CrossChoice.lean) extracts singular directions if more than half the labels fail. On the resulting list, independent labels have a small crossed response. For identical labels the [symmetrized test](Lean/LogRank/MatchEqual.lean) uses $2p$ potential matches among $256p$ positions. Its adjoint reconstructs a pure tensor with squared error at most $4^{-2p}\exp(n^2)$ and coefficient cost at most $(2n^2)^{2p}$ in squared norm. [MatchOrbit](Lean/LogRank/MatchOrbit.lean) bounds the remainder by counting residual positions.

[Dimension descent](Lean/LogRank/DyadicDescent.lean) uses real-valued squared Frobenius costs. A linear approximation of cost $d$ and mean squared error $e$ can be [doubled](Lean/LogRank/ShrinkPair.lean) to cost $(d/a)^2 r'$ and error $2\epsilon+8(e+a)$ when the test satisfies [Recovery](Lean/LogRank/PairRecovery.lean) with parameters $r',\epsilon$. The proof solves two quadratic minimization problems. At $p=n^3 2^j$ use $a=n^{-p}$, $r'=n^{-22p}$ and $\epsilon=2^{1-p}$. At the last scale the cost and error would both be at most $1/8$, which is impossible for unit vectors.

## Low-degree tests and the remaining obstruction

[features](Lean/LogRank/Features.lean) evaluates all products of at most $d$ row bits, including the empty product. Its rank $H_X$ is at most $\sum_{j=0}^d \binom{r}{j}$. The transposed construction has rank $H_Y$. By [features_exposes_iff](Lean/LogRank/FeaturesExposure.lean), deleting a set lowers feature rank precisely when a linear combination of those products is nonzero somewhere and zero off that set.

- [claim_iff_patch](Lean/LogRank/Masks.lean) allows both players to select nonempty polynomial supports. For every nonempty table of rank at most $R$, it asks for degree at most $D=A H(R)^p$ and a cover of their product by at most $2^D$ rectangles of ordinary rank at most one. Rank one here permits both bit values. The supports need no specified minimum size. Selecting one rectangle would suffice, but that stronger assertion has not been established.
- [Detectable.library](Lean/LogRank/Exposure.lean) shows why small supports are useful. Each deletion reduces feature rank, so a list of at most $H_X$ selections covers the whole row side if every nonempty remaining set permits such a selection. [detectable_of_patches](Lean/LogRank/Patch.lean) handles the choice between the two sides.
- [claim_iff_dense_drop](Lean/LogRank/StableDrop.lean) gives an equivalent inequality without polynomials. For some universal natural $A,p$, every table of rank $r\ge2$ must have a subtable of rank $s$ whose relative area strictly exceeds $(\max(1,s)/r)^{A H(r)^p}$. The existence of such a subtable at a uniform exponent is unresolved.
- [stable_block](Lean/LogRank/StableSelection.lean) selects a subtable maximizing area divided by a power of $\max(1,r)H_XH_Y$. [Stable.patch_one_lower](Lean/LogRank/StableTiles.lean) gives a lower bound on the number of rank-one blocks any such test must use there. [Stable.patch_no_loss](Lean/LogRank/PatchPower.lean) sharpens it to at least $r^a$ tiles, for exponent $a\ge 2$ and rank $r\ge2$ of the selected stable table, at every degree. This optimization is separate from topological stable-core refinement.

## A structural tradeoff and a direction test

Let $N$ and $M$ count distinct rows and columns. [twin_tradeoff](Lean/LogRank/Tradeoff.lean) gives one integer $0\le 2k\le r$ such that

$$
N^2 4^k \le 4^r 3^k,\qquad M\le (r+1)2^{2k+1}.
$$

For this same $k$, at most $r-2k+1$ subsets of the columns cover the column domain, each of rank at most $2k+1$ against all rows. The parameter is the largest order of two disjoint invertible column minors on the same selected rows of a coefficient matrix in a basis of actual input columns. One part of the proof uses [additive energy](Lean/LogRank/CubeEnergy.lean), the other uses [elimination](Lean/LogRank/TwinMinorExtend.lean).

For $N\ge 2^{r-t}$, [rich_rows](Lean/LogRank/Tradeoff.lean) gives at most $r+1$ subsets of rank at most $10t+1$. The point here is the low-rank structure of the subsets. For bit cost alone the [Kupavskii–Weltge product bound](https://doi.org/10.1016/j.jctb.2022.04.001) $NM\le(r+1)2^r$ already implies the stronger bound $t+H(r)+1$ by transmitting a column index and the answer. That external result is not used in the Lean proofs.

For the index table $f(x,i)=x_i$ with $2q$ bits and $q>0$, the [index lemmas](Lean/LogRank/StripLibraryIndex.lean) prove that the coordinate side needs exactly two rank-$\le q$ sets while the string side needs at least $2^q+1$. This illustrates the effect of choosing the direction. A predetermined choice can lose exponentially.

## Provenance and checks

The collision estimate also has an interpretation via the anti-concentration results of [Ferber, Jain and Zhao](https://doi.org/10.1017/S0963548321000377). The Lean proof uses direct counting and Cauchy–Schwarz.

The two-cover simulation follows Aho, Ullman and Yannakakis. The rank reduction is related to Nisan and Wigderson, as presented in [Lovett](https://arxiv.org/abs/1306.1877). In particular [Song and Zhang, Lemmas 4.37–4.38](https://www.microsoft.com/en-us/research/wp-content/uploads/2026/12/log_rank_o_1_bound_2026.pdf) already use a choice of one side and a cover by lower-rank strips. The Lean statements here concern 0/1 rank and include a symmetric potential using both colors. The subpolynomial estimates in that work and in [Luo](https://hexagonmath.org/2612.02635v1) are distinct from the polylogarithmic target. The formal results above include the qualitative subpolynomial conclusion with a separate quantitative estimate.

The [pinned toolchain](Lean/lean-toolchain) is Lean 4.37.1. Run the commands from `LogRank/Lean` with the relative paths of the sibling projects preserved.

```sh
lake exe cache get
lake build LogRank
python3 verify.py --fresh
```

[verify.py](Lean/verify.py) rebuilds all local modules reachable from the root in an empty output directory, checks pinned dependency revisions, and enables `--trust=0` and fatal warnings. [Audit.lean](Lean/Audit.lean) checks the transitive axiom sets of every local declaration against `propext`, `Classical.choice` and `Quot.sound`, and traces selected proof dependencies. The script replays the local modules and, with `--fresh`, invokes the Lean checker from an empty kernel environment on the complete import chain. See the [verification log](Verification/replay.txt). The checker still relies on Lean's kernel and the stated foundations.
