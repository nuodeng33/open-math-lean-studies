# §2　切分的极限和零参数的误差跳跃

对应 `084c682f` 的 `CUBIC-MENUS.md` §2 末段与 `MATRIX-POLYNOMIAL.md` §4。导入 `StructureCompetition.CubicMenus.LimitTransition` 即可，命名空间为 `StructureCompetition.CubicMenus`。结论对实对称和复 Hermitian 矩阵、有限实指数 $1\le t<\infty$ 成立。

## 一致估计

写 $B_p(b)$ 为 `normCut ht b p`。固定 $n,t$，取 $b\ge0$。`LimitBound.lean` 的 `normCut_approx_zero` 给出 $B_p(0)\subseteq B_p(b)$ 的反向近似。对任意 $X\in B_p(b)$，沿同一特征基截到零高度，得到 $Z\in B_p(0)$，满足
\[
\|X-Z\|_t\le n^{1/t}b,\qquad \|Z\|_t\le \|X\|_t .
\]
每个特征值至多移动 $b$，第二个不等式保证原球半径不变。`hausdorffDist_normCut_ball_le` 与 `tendstoUniformly_hausdorffDist_normCut` 同时控制所有闭球半径及切分位置。对任意目标 $Y$，
\[
0\le d_t(Y,B_p(0))-d_t(Y,B_p(b))\le n^{1/t}b .
\]
`normCut_error_diff`、`tendstoUniformly_normCut_error` 不要求目标有界。`menuErr_normCut_diff`、`W_normCut_diff`、`tendstoUniformly_W_normCut` 把同一界传给固定非空菜单及任意非空紧测试集上所有正菜单容量。

## 单位球与单位球面

`LimitRadial.lean` 对 $n>0$ 证明所有切分对 $[0,1]$ 倍缩放封闭。对同一闭单位球目标，可选一个球面目标同时支配全部切分误差。非零目标按半径归一，零目标可任选球面点。对任意满足 $S_t\subseteq K\subseteq D_t$ 的紧集，其中 $S_t,D_t$ 是单位球面及闭单位球，`menuErr_normCut_eq_sphere` 对每个给定的非空有限菜单给出数值相等，`W_normCut_eq_sphere` 对优化后误差给出相等。这里使用单个同时支配的目标，没有将按切分单独取得的最坏目标合并。

## 极限的对象

`LimitSignature.lean` 用指标逆序识别正负惯性指数。`normCut_zero_eq_sigFamily` 在同一 Schatten 目标空间中逐标签证明集合相等。`squareEffective` 是 $m=n$ 的有效原子映射 `RankOneAtom.effMap`，其输出带同一 Schatten 范数。$n\ge2$ 时，`normCut_zero_eq_squareEffective` 将零高度切分的菜单误差识别为该映射的真实 $W_R$。该步利用真实分量输出与签名集合的对应。另由 `squareEffective_stable_zero` 得此映射的 $W_M$ 对正容量恒为零，因此须明确比较对象。

`LimitCubic.lean` 的 `cubic_zero_one_strategy`、`cubic_zero_errors` 和 `cubic_zero_presentation_isLeast` 表明直接令 $a=0$ 后，矩阵立方在真实 Schatten 目标中一项足够，恒等表示达到两类最小值。算子范数到 Schatten 范数的 `schattenEquiv` 用作同胚以传递分量，未假设两种范数等距。零高度签名模型与正参数三次模型的误差已经在完全相同的 Schatten 度量中比较。

记 $L_j(K)=W_R(\mathrm{squareEffective},K,j)$。对所有 $a>0$、$n\ge2$、非空紧 $K$ 和 $j\ge1$，`cubic_square_error_bound` 证明
\[
W_R(F_a,K,j)=W_M(F_a,K,j),\qquad
0\le L_j(K)-W_R(F_a,K,j)\le 2n^{1/t}a^3 .
\]
`cubic_uniform_limit` 对所有这些 $K,j$ 共用一个右邻域，允许依赖 $n,t$ 和精度。`cubic_full_capacity` 直接证明 $j\ge n+1$ 时所有正参数上的误差都为零。`cubic_tendsto_squareEffective` 给出两个实际误差的右极限。

## 非交换恰在短菜单发生

`LimitTransition.lean` 的 `cubic_noncommutation`、`cubic_noncommutation_ball_sphere` 适用于 $n\ge2$ 的两个标准测试。前者也适用于其间任意紧集。对每个 $j\ge1$，直接取 $a=0$ 得 $W_R=W_M=0$，先取正参数再趋零得 $L_j$。当且仅当 $j\le n$ 有 $L_j>0$，当且仅当 $j\ge n+1$ 两种次序一致。`cubic_one_limit_rpow` 还给出
\[
\lim_{a\downarrow0} W_R(F_a,K,1)^t
=\lim_{a\downarrow0} W_M(F_a,K,1)^t
=1-\frac{\lfloor n/2\rfloor}{n}.
\]
$d_t$ 的切分估计本身不使用 $n\ge2$。该维数条件在 P2 的实际分量识别及由它推得的非交换定理中保留。

## 核验记录

私有 WSL 副本，Lean 4.37.1，mathlib 提交 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。五个新增模块依次执行 `lean --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false`，无诊断。独立导入后核对 38 个公开定理和 1 个定义的 `#print axioms`，39 项均只依赖 `propext`、`Classical.choice`、`Quot.sound` 的子集。`lake env leanchecker -v` 对这五个模块从导入重放通过。

额外在私有副本独立导入最终模块，以相同严格选项核对三例。$n=2$、实对称、$t=2$、单位球面时，单策略误差平方趋于 $1/2$。$n=2$、复 Hermitian、$t=1$、闭单位球时，容量 2 的 $W_R$ 不趋于零参数值，容量 3 的 $W_M$ 趋于零参数值。此次核验范围为本组模块，整包集成另计。

| 文件 | SHA-256 |
| --- | --- |
| `LimitBound.lean` | `52d9fd1f8435d7a5980309beb5fdaac181e8dd07e0b712e1c2001a8183a09694` |
| `LimitRadial.lean` | `dc42512e97e9566c3c5f3dcf1c39ad4b6d1661bc5460240594d84738635d3a57` |
| `LimitSignature.lean` | `6d0b7b3d763da14e0e97ebe8cd936474a7e916f3bfa0cd6cc24838e367f0b58f` |
| `LimitCubic.lean` | `b597bd2d79c980cc0288d106d32918056b1cf23ec05a75c1ffc6e22a950fe47f` |
| `LimitTransition.lean` | `6c97905cd019f1e1d935cd719ceb7de0bb41afa2fc62ade0e49e05b1e0c3db48` |
