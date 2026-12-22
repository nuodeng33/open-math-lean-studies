# 第八章 · 临界剖面、最优分配与积分常数

本页对照原稿 [CUBIC-TRANSITION.md](../../CUBIC-TRANSITION.md) 的式 (2)–(5)，以提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 中的公式为准。下文所有声明都在 `StructureCompetition.CubicTransition` 中，实指数满足 \(t\ge1\)，谱位置满足 \(0\le x\le1\)。

## 临界剖面

* `ProfilesBase.lean` 给出 \(r=t/(t+1)\)、\(M=x^r+(1-x)^r\)、\(A=c^{1/(t+1)}M\)、\(G_c\) 和 \(L\)。由凹性得 \(1\le M^{t+1}\le2\)，上界在中点达到，端点 \(M=1\)。
* `ProfilesGauge.lean` 在 \(A=-\alpha\) 处核对两支相接，证明 \(G_c\) 的连续性和对 \(c\) 的严格递增性。`ProfilesInverse.lean` 的 `critical_thresholds` 对 \(c>0\)、\(v\ge0\) 同时证明 \(L(v,x)\le c\iff v\le G_c(x)\) 和严格不等式版本。\(L\) 可能在初始区间恒为零。
* `ProfilesMaximum.lean` 的 `criticalL_isGreatest` 把式 (4) 作为闭区间 \(0\le s\le v\) 上的最大值证明。若 \(v<-\alpha\)，最大值在 \(s=v\) 取得。`criticalL_slack` 允许严格低于最大值的正目标保留未使用长度。
* `ProfilesLimits.lean` 与 `ProfilesIntegral.lean` 证明 \(c\mapsto\int_0^1 G_c^{-1}\) 连续、严格递减、在无穷远趋零。在 \(c\downarrow0\) 时，正漂移的极限为 \(1/(t\alpha)\)，其余漂移对应发散。`critical_level_iff` 和 `critical_level_unique` 分别给出正解存在的充要条件 \(\alpha<1/t\) 及该范围内的唯一性。`critical_spacing` 将有限问题的网格、序列极限与长间隙条件作为输入，给出最优值极限和经验分布。
* `ProfilesConstants.lean` 给出 \(I_t=\int_0^1 M^{-t-1}\) 及其正性。`critical_zero_drift` 确定零漂移的解。`critical_negative_drift` 在 \(\alpha\le-2I_t\) 下给出 \(c=(-\alpha)^tI_t\)，包含等号。

## 式 (5) 的定义和边界

`ProfilesFixedBasic.lean` 在 \(0\le\zeta<1\) 使用同一个可行高度集合定义 `fixedH`。可行指 \(h\ge0\) 且存在 \(0<s<1\) 使式 (5) 的加权和至多为一。`ProfilesFixedBounds.lean` 由等分和单项界得到
\[
\frac{(1-\zeta)^t}{2}\le H(x)\le(1-\zeta)^t,\qquad H(0)=H(1)=(1-\zeta)^t.
\]
`fixedH_slack` 给出严格低于 \(H(x)\) 的非负高度所需的严格质量余量。`ProfilesFixedMinimum.lean` 用 \(xh\le s\)、\((1-x)h\le1-s\) 使正高度可行分配在内点极限下远离两端。`fixedH_minimum`、`fixedH_unique` 证明式 (5) 的最小值在 \(0<x<1\) 时达到，并且使最小值等于一的非负高度唯一。谱端点只用上确界，不要求最优分配在开区间内达到。

`ProfilesFixed.lean` 的 `fixedH_joint` 给出 \([0,1)\times[0,1]\) 上的联合连续性。`fixed_spacing` 通过线性间距定理导出 \(J_t(\zeta)=\int_0^1 H\) 和密度 \(H/J_t\) 的分布函数。有限判据如何给出所需假设见 [固定折叠高度核对](FIXED_HEIGHT.zh.md)。

## 分配和积分

`Allocation.lean` 的 `critical_weight_lower` 以 \(u/(u+v)\)、\(v/(u+v)\) 为权，对 \(z^{1+1/t}\) 使用凸性。对 \(x,y\ge0\) 以及 \(u,v>0\) 得到
\[
(x^r+y^r)^{1+1/t}(u+v)^{-1/t}\le x u^{-1/t}+y v^{-1/t}.
\]
`critical_weight_optimal` 在 \(0<x<1\) 和 \(y=1-x\) 时取 \(u:v=x^r:y^r\)。`critical_weight_slack` 对零权重也保留精确的总长，给出达到任意严格放宽目标的两个正长度。

* `IntegralsOne.lean` 的 `criticalI_one` 取 \(x=(1-\cos\theta)/2\)，在 \([0,\pi]\) 上验证原函数 \((\theta+\cos\theta/(1+\sin\theta))/2\)，得到 \(I_1=\pi/2-1\)。
* `IntegralsTwo.lean` 的 `criticalI_two` 取 \(x=u^{3/2}/(u^{3/2}+(1-u)^{3/2})\)。导数与 \(M^{-3}\) 相乘后化为 \((3/2)\sqrt{u(1-u)}\)。通过半圆面积得到 \(I_2=3\pi/16\)。两次换元均核对了闭区间两端。
* `IntegralsConvergence.lean` 的 `unit_integral_limit` 封装单位区间上有共同常数界的控制收敛。`IntegralsMoment.lean` 给出 \(\int_0^1M=2(t+1)/(2t+1)\)。在 \(\alpha\ge0\) 且 \(c\) 为正解时，令 \(u=c^{1/(t+1)}\)，由 \(G_c=(t+1)uM+t\alpha\) 得到精确恒等式
  \[
  (t+1)u\int_0^1\frac{M(x)}{G_c(x)}\,dx=1-t\alpha.
  \]
* `IntegralsExpansion.lean` 用 \(u\le(1-t\alpha)/(t+1)\) 和最终成立的 \(G_c\ge t\alpha>1/2\) 证明上述积分趋于 \(\int_0^1M\)。`critical_drift_first_order` 给出 \(u/(1-t\alpha)\to(2t+1)/(2(t+1)^2)\)，`critical_drift_asymptotic` 给出对应比值趋一。`critical_levels_first_order` 由式 (3) 的唯一性直接构造所需解函数，结论只使用 \(\alpha<1/t\) 上的值。

## 复核范围

以下 17 个模块共 109 条公开定理和引理，含原有 11 个 `Profiles*` 模块的 90 条。表内 SHA-256 对应实测源文件。合并构建、逐源检查、公开声明公理清单及内核重放的范围与命令见 [固定折叠高度核对](FIXED_HEIGHT.zh.md#复核记录)。

| 源文件 | 公开定理及引理 | SHA-256 |
|---|---:|---|
| `Allocation.lean` | 4 | `78f5efb79be825a7c0f53f9d31e94e60708d0a9ca8e851f005f93d309e6a692d` |
| `IntegralsConvergence.lean` | 1 | `f18f353dc60786baccdd0ff343385f8cddb356382aaeb0a81aec80d71dc27689` |
| `IntegralsExpansion.lean` | 5 | `031ecfdce294ac337af8e229923614288eb87e266183235cde949bce6dd4da7b` |
| `IntegralsMoment.lean` | 5 | `06ea9fd0706a197941f5daac67809091cb2cd1da045059ff27036184ff5de962` |
| `IntegralsOne.lean` | 2 | `c8b158ea4e309e238773b6038378b887e718b9db6f17f689e1cd2d01a4d92a31` |
| `IntegralsTwo.lean` | 2 | `413b5385f5cb3cd8cfd9115b7f72276b02fd1a7ace11bb7c8c9cfbe6f27b12c8` |
| `ProfilesBase.lean` | 14 | `86b821bd2920fa7a3a8f335dc636a4a927bb2f2c022c07a45465e5aea20465fd` |
| `ProfilesConstants.lean` | 7 | `28c3530d29e87e4fd22322924871d13e9b0f2f427db4647378b9f464a7f8ac76` |
| `ProfilesFixed.lean` | 6 | `0b27b65307554ac4c09480dacb97a6d26ac991ddc8e1267bf0ca62d3c2ae5636` |
| `ProfilesFixedBasic.lean` | 7 | `a8c27d73172e3e944cba00c3d81875c4352f0afd5ebadf1f06ddf155bd28c678` |
| `ProfilesFixedBounds.lean` | 10 | `7a09308b4606c0edf76a6a923e25980fdfab3e37eb65f98ad3b63a693a2834d5` |
| `ProfilesFixedMinimum.lean` | 5 | `574d63cc14cf38548eb7962286e9276a0bef0d3092db319c7447f6e02b815860` |
| `ProfilesGauge.lean` | 13 | `fb7963be75a1d7a0aa534c3b24f0c1b207c9263b98a80c7b8f1a4cb840873ffd` |
| `ProfilesIntegral.lean` | 6 | `3862ac9ff426bac51b4f55751885ce051e9e6c0bbc627e8d6018512ca180f2ef` |
| `ProfilesInverse.lean` | 7 | `13ed9ad7cbdd950311e1ed375a07812aafbeb5a01d6ab9b2109c88de50a2e67c` |
| `ProfilesLimits.lean` | 9 | `8a670975aab35e773c66ef50d1226a78ad29c2c472e9709bb721deca08fec7d2` |
| `ProfilesMaximum.lean` | 6 | `0e9532c25e2d8051645b67660a91d36c6454c61bad491571f3ecce85fec3fdd0` |
