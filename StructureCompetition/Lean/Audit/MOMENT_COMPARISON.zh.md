# 第十章 · 二阶矩比较

固定研究版本 [MOMENT-COMPARISON.md](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/StructureCompetition/MOMENT-COMPARISON.md)，Git 对象 `6e046d9509581fb28924bce3affaa05cb0970406`。命名空间 `StructureCompetition.MomentComparison`。接收与发送空间只要求各自是有限维实内积空间，允许维数不同。要求有单位目标的结果注明空间非平凡。

## 第一批 · 原稿 §1 极值与 §2 的矩阵空间

[Directions](../StructureCompetition/MomentComparison/Directions.lean) 把 K 定义成真实空间内的闭集，要求全实数伸缩不变且张成全空间。联合误差 E 取单位球面到 K 的实际距离的上确界。每条可用直线上的最短距离给出
\[
 d(x,K)^2+\langle x,u\rangle^2\le1 .
\]
张成性排除单位向量整体正交，故 $E<1$。等号定义最近单位方向，允许两种符号。紧性给出最坏方向及相应的最近方向。

[Rayleigh](../StructureCompetition/MomentComparison/Rayleigh.lean) 与 [DualBound](../StructureCompetition/MomentComparison/DualBound.lean) 处理自伴算子。设 $R=E^2/(1-E^2)$。在 K 上非负、在整个空间上由 $bI$ 控制的 Q 满足 $\lambda_{\min}(Q)\ge -bR$，其中 $b\ge0$。选最小本征向量 x，将最近方向正交分解再作估计即可。也可以取 $b=\max(0,\lambda_{\max}(Q))$。

[Extremal](../StructureCompetition/MomentComparison/Extremal.lean) 的 `dual_max` 构造 $Q_p=I-pp^t/(1-E^2)$，在任意最坏方向 p 处达到 $-\lambda_{\min}(Q_p)=R$。当 $E^2\le1/2$，`dual_max_unit` 再加算子范数至多一。一般情形可用 $(1-E^2)Q_p$ 得到算子范数至多一的检验矩阵。`dual_compact` 给出可行集紧性。[Contacts](../StructureCompetition/MomentComparison/Contacts.lean) 的 `dual_equality` 覆盖最小本征空间的每个单位向量和它的每个最近方向，后一方向的正交分量由 Q 固定，且该方向上的二次型值为零。

[TracePair](../StructureCompetition/MomentComparison/TracePair.lean) 先在所有对称算子中用迹配对，再由单射和维数相等构造到实对偶的线性等价。任意线性映射的拉回由此得到，`quad_pull` 对真实外积直接成立。[Spectral](../StructureCompetition/MomentComparison/Spectral.lean) 用实特征基还原任意对称算子。[Nuclear](../StructureCompetition/MomentComparison/Nuclear.lean) 将核范数定义为全部特征值绝对值之和，`nuclear_attained` 和 `nuclear_max` 给出达到对偶上界的符号算子。正半定时此范数等于迹。

本批 8 个模块与 94 条具名证明有[独立数学审查](MOMENT_DUAL_REFEREE.zh.md)和[独立复现](MOMENT_DUAL_BLIND.zh.md)。本批范围止于核范数，矩锥闭性、映射比较和采样问题另列。
