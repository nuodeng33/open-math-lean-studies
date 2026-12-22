# 第十章二阶矩比较的独立复现 · 误差对偶与核范数

**结论**　冻结批次的 8 个源通过独立复现。所证对象是原稿 §1 的最坏误差精确对偶、最优方向等号情形和 §2 所用的迹配对、核范数。二阶矩锥的几何与概率表征、映射的诱导范数以及比较定理仍需后续批次核对。

## 重述原稿

在打开本批代码之前先读 `084c682fdabdd61b3dacb44b6bfecb195a22f322:StructureCompetition/MOMENT-COMPARISON.md`（SHA-256 `9385cbc744d4168cfe00c41f678ea6d81714011524c97bec18949e0ad7941f25`）的 §1 和 §2，分别列出下列目标。

1. 在非零有限维实内积空间中，闭集 \(K\) 对所有实数倍封闭并张成全空间。定义 \(E=\max_{\|x\|=1}\operatorname{dist}(x,K)\)，应有 \(E<1\)。令 \(R=E^2/(1-E^2)\)。在 \(K\) 上二次型非负的所有自伴算子中，限制 \(Q\preceq I\) 后的 \(-\lambda_{\min}(Q)\) 的最大值应为 \(R\)。当 \(E^2\le 1/2\) 时，再限 \(\|Q\|_{\rm op}\le1\) 也达到相同值。无上界约束时需核对 \(\lambda_{\min}(Q)\ge -R\max(0,\lambda_{\max}(Q))\)。
2. 最坏单位方向 \(p\) 给出 \(I-pp^{\mathsf T}/(1-E^2)\)。正误差时，每个对偶最优算子的每个单位最小特征向量 \(x\) 都最坏。任一最近单位方向 \(u\) 都满足 \(u^\mathsf T Qu=0\)，并且 \(Q\) 在 \(u-\langle x,u\rangle x\) 上作用为恒等。不能只给出存在一对匹配向量。
3. 对称算子上的配对为 \(\operatorname{tr}(QZ)\)，核范数是全体特征值绝对值的和，半正定时为迹。配对的绝对值由算子范数与核范数乘积控制，对每个 \(Z\) 都有单位球内的配对极大者。两个实内积空间的维数可不同。

## 对照结果

* `Directions` 的 `Cone` 只含集合、闭性、任意实数倍封闭、张成四项，未加凸性、历史配对或有限最优集约束。\(\|x\|=\|u\|=1\) 时，\(\|x-au\|^2=1-\langle x,u\rangle^2+(a-\langle x,u\rangle)^2\)。因此 `Near` 中的平方等式确指最近直线，两个符号皆可。张成排除单位方向与全锥正交，紧性给出达到上确界的单位向量。`Dual` 的非负条件只施加于锥上，二次型上界作用于整个空间。
* `Rayleigh` 从球面上下确界与自伴性得到极小方向的特征方程。`DualBound` 用正交分解给出 \(0\le a(1-\operatorname{dist}(x,K)^2)+b\operatorname{dist}(x,K)^2\)，其中 \(a\) 是对应特征值，\(b\) 是二次型上界。代入最小特征向量得到 `pointwise`，也得到可行集的统一算子范数界。闭且有界给出 `Cone.dual_compact`。
* `Extremal` 的 `dual_max`、`dual_max_unit` 是带达到性的 `IsGreatest`。零误差时同一个候选算子仍可行且最小特征值为零。非平凡性用于保证非空单位球面和最小特征向量存在。`Contacts` 中的 `Cone.dual_equality`对任意最小单位特征向量和全部最近方向成立。正交部分为零时，结论按算子等式解释，未断言零向量是特征向量。
* `TracePair` 由实际线性算子的迹定义 `observe`。秩一算子的配对还原二次型，故对称算子上的迹配对非退化。借有限维对偶同维得到 `traceEquiv`，`observe_pull` 给任意线性映射的迹伴随恒等式。`Spectral` 按含重数的正交特征基展开。`Nuclear` 在该基上取特征值符号构造等号见证，零特征值允许取正号。核范数的齐次性、正定性、三角不等式和连续性均已证明。Lean 的 \(\|Z\|\) 在这里仍是算子范数，核范数另写为 `nuclear Z`。

## 独立构建

冻结 Git 树 `89e5b0bea47593aa04753232b1dab0bf5b33e01d`，其中 `StructureCompetition/Lean` 子树为 `eaa69850a150ea64dae5ca464ba21b8d45bde90a`。从归档解出，逐份核对 Git blob。以 Lean 项目根为起点，按相对路径升序拼接小写 SHA-256、两个空格、相对路径和 LF，8 源清单 SHA-256 为 `476e3173e761d8efcbc3861ecf9f2833abe7155b900ce8315904d57b945f7134`。

在私有空目录从 `StructureCompetition.MomentComparison.Nuclear` 递归枚举依赖，仅得到 `Directions, Rayleigh, DualBound, Extremal, Contacts, TracePair, Spectral, Nuclear`。使用 Lean 4.37.1（`6be762c4573d467cf3159beda61a8e74cc269a36`）及 mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，核对清单内 9 个依赖版本和已跟踪文件状态。单线程逐个 `lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 构建，无诊断。独立生成 94 条具名 `#print axioms`，与冻结审计入口的目标集合相同。环境全扫 200 个常量，其中 158 个定理常量，全部公理均为 `propext`、`Classical.choice`、`Quot.sound`。单模块加锁，8 次 `leanchecker -v` 逐一成功，复核源码清单未漂移。

只导入 `Nuclear` 的外部文件另用原始距离、球面下确界、秩一算子和迹重述 9 个目标。误差严格界、两个最大值、候选及其最小特征值、全称等号情形、迹配对估计、半正定核范数、核范数极值和跨空间伴随恒等式均严格编译通过。

本报告不将 `dual_compact` 记为二阶矩锥的闭性，也不将对单个对称算子的核范数估计记为映射的 \(1\to1\) 范数结果。原稿 §1 首段的有限项数、概率积分表征，以及 §2 式 (3)–(6) 均超出这个冻结范围。
