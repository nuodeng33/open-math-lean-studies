# 二元型至 Classification 的独立数学审查

**第三关通过，限下表各项。** 研究稿为 `084c682fdabdd61b3dacb44b6bfecb195a22f322:StructureCompetition/` 中的 `BINARY-FORMS.md`、`BINARY-BALANCE.md` 和 `BINARY-CLASSIFICATION.md`。审查从三份原稿核对量词、局部极值的定义和关键证明。单入口 `StructureCompetition.BinaryForms.Classification` 的本包导入闭包是 81 个模块，覆盖该次冻结的全部 81 源，静态检出 481 条具名证明。按文件名排序、逐个取 SHA-256、每行用两空格连接文件名并加 LF 后再散列，得到 `d594d8b915bd3200653e67a5c6749549e552e332ecd036f6de451adab7889edd`。本记录只记独立数学审查，不计作内核重放。

|原文|本批已核陈述|范围|
|---|---|---|
|BINARY-FORMS 主定理与第 1–4 节|`binary_forms`、`binary_ratio`|所有 \(d\ge3\) 的实对称二元型。非常定谱球局部极大点有 \(d\) 条不同实临界线，各临界角非退化，接触数从 \(\lceil(d+1)/2\rceil\) 到 \(d\)。后续饱和论证还将接触数确定为 \(d\)。|
|BINARY-BALANCE 式 (1) 与第 1–2 节|`LocalMaximum.balanced`、`Support.mass`、`Support.unique`、`Support.small_all`、`sign_variation_of_order`、`Support.alternatives`|非常定平衡的正权支集及其上权值唯一。一、二线支集完整刻画。三线以上得到同号、交替及相应整数限制。|
|BINARY-BALANCE 定理 2、BINARY-CLASSIFICATION 第 1–5 节的极值分类|`local_iff`、`global_iff`、`local_nonglobal_iff`、`ratio_classification`、`sharp_ratio`|任意相位的顶谐波恰为全局极大点，偶次另有正、负径向型两个严格局部极大点。比值分类对所有非零型成立。|
|BINARY-CLASSIFICATION 开头和第 5 节的附加陈述|`projection_nearest`、`wave_contacts`、`radial_ratio`、`cubic_improvement`|给出接触对应的一个最近纯幂、误差等式和双轴三次型的显式改进下界。仍有下文列出的量化和对象连接问题。|

## 对象、量词和边界

`Form d P` 允许去齐次多项式的次数小于 \(d\)。`hom d P` 的第 \(j\) 项为 \(c_jx^{d-j}y^j\)，`hom_vertical` 保留 \(x=0\) 的值。固定 \(d\) 后各系数没有附加对称以外的约束。`pair` 使用 \(\binom dj^{-1}\) 加权，`energy` 为平方范数。`LocalMinimum` 在全部非零同次实二元型中量化，`LocalMaximum` 在整个谱单位球内量化。邻域条件用平方范数小于某个正半径，与通常范数邻域等价。`normalized_equivalence` 需谱范数为一，`normalize_iff` 先对任意非零型实施归一化。`normalize_distance` 明确控制归一化后扰动，避免只证明沿射线的必要条件。

谱最大值取自闭区间，而临界、接触和支撑线均用半开周期 \((-\pi/2,\pi/2]\)。反足符号为 \((-1)^d\)，`compact_bound` 将缺失端点平移到另一端，故局部估计有共同的正时间范围。`Nonconstant` 判定圆周迹，偶次径向型不落在实根定理的非常定假设内。

## 证明链复核

1. **二阶比较。** `RotationAt.bound` 将旋转比较差控制到任意 \(\varepsilon t^2\)，只需旋转倍数在接触点连续、邻域内匹配一次项及点上匹配二次项。`Compares.bound` 同时容许个别点直接单侧向内。`LocalMaximum.first` 对消去全部接触值的方向施用两种符号。`LocalMaximum.second` 在一阶项为零后得到 \(\|Q\|_B^2+2\langle P,H\rangle_B\le0\)。单侧情形没有越过这一额外要求。
2. **严格间隙和重根。** `product_gap` 通过相邻二项系数的严格对数凹性和实际非零首项取得严格不等式。`determinant_identity` 把一般线性因子问题归到这一间隙乘以行列式平方。独立性、剩余因子非零和次数上限都在实际调用处得到核实。这提供了原稿两处复高斯积分比较的代数证明。非实根由实二次因子排除；重实根由角导数、`flat_inward` 与同一间隙排除，包括平坦接触。`vertical_simple` 另给 \(d\le\deg G+1\)，当仿射次数为 \(d-1\) 时补入且只补一条竖直线。`critical_simple` 单独检查竖直点，`LocalMaximum.non_degenerate` 量化到任意临界角。
3. **平衡与符号。** `Support` 只要求正权支集包含于接触集。`LocalMaximum.representation` 以全接触集的有符号插值基读取非负权，删除零权才得支集。`Support.unique` 只对非常定型比较两个支集，不声称所有权先验相等。`RootMass.sweep` 在极点保留全部角重数，其他点各损失至多一重，在相邻内点间用商函数的 Rolle 定理补根。因此循环符号变化上界计入重数与跨端点符号。删除一条支撑线后，余下各系数与相应方向导数值同号，被删端点仍为额外根，迫使首尾有符号变化。`Lift.skip` 与 `Lift.wrap` 同时控制内部和跨界的相邻符号。
4. **饱和与谐波。** 单、双轴有独立排除，其中三次情形用可行路径。三线及以上非常定局部极大点只能交替。迭代垂直方向导数后，下降阶乘在 \(k\le d\) 时非零，交替符号与正弦乘积在各支撑点的导数符号抵消。若 \(k<d\)，余下偶次型定号，`RootMass.remaining` 又给至少 \(d-k>0\) 的实根重数。于是 `Support.full` 得 \(k=d\)。`LocalMaximum.constraint` 选择 \(G\ne0\) 的额外点确定 \(c>0\)，\(d\) 个二重根加一个不同根使 \(2d\) 次恒等式成立。`oscillator_poly` 不在临界线除以 \(G\)。由含首尾间距的频率下界及半周期 \(d+1\) 个不同根的反证得到频率恰为 \(d\)。
5. **全局性与例外。** `global_exists` 用 \(d+1\) 个插值点表示所有可行型，紧数据上的极大值覆盖整个谱球。`radial_strict` 以有限网格恒等式和插值界证明严格性，`radial_exception` 用实际谐波作更优见证。二者都不依赖待证的谐波全局性。归一化后谐波平方比为 \(2^{1-d}\)，径向平方比为 \(\binom{2n}{n}/2^{2n}\)。在 \(d=4\) 分别为 \(1/8,3/8\)，在 \(d=3\) 不存在径向例外。

## 不应扩大验收的地方

- `Support.all_contacts` 与 `Support.full` 要求局部极大。一般平衡的等距、等权及完整接触集尚需 BINARY-BALANCE 第 3–4 节的比较或等效证明。例如 \(d=5\) 的圆周迹 \(\cos 3t\) 可由三条等距线的交替五次幂和乘以 \(16/15\) 得到，正权支集只有三条线。这个平衡例说明不能删去 `Support.full` 的局部极大前提。第 6 节的全体临界轨道、计数、二项式剩余类求和及对偶等号也不在本批结论内。
- `cubic_improvement` 对 \(0<\delta\le1\) 证明存在 Bombieri 距离至多 \(\delta\) 的谱球可行型，使平方范数至少增加 \(\delta^3/256\)。它没有量化任意扰动的最佳比值下降上界。其他所有非极小点的二次量化改善也须单独证明。单凭排除局部极值不足以推出统一的幂次。
- `StrictMaximum` 的严格性在谱球表述。比值沿非零缩放不变，若要以特定商空间表述严格性仍须连接该对象。`RankOne` 允许比例系数为零。`projection_nearest` 证明每个谱接触提供最近点及平方误差 \(\mathrm{energy}-\mathrm{spectral}^2\)。全部最近点的逆向刻画、去重计数和具体对称张量空间的等距同构须另核。展开到非对称张量扰动不属于这里的量词。
