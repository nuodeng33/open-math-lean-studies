# 第一章旧工程的 Lean 4.37.1 独立迁移

已覆盖 [七项出口](../LEGACY_IMPORTS.md) 的全部 114 个历史依赖模块，另补 6 个历史模块、6 个新模块、导入根和审计模块。合计 128 个模块从空目录构建并按各自导入环境重放。1102 条具名证明与 4086 条含生成项的声明逐项核验。五门、一般预算、渐近表述及第六章条件的额外结果另见 [Connections](Connections/README.zh.md)。两组均未完成独立数学审计和独立盲审。

**已知边界仍有区别。** 六门同次实欧氏边界为 30 或 32，恰同次的有理恒等式边界为 32。把全部输出放进同一个 65 维空间后，欧氏闭包至少覆盖到 31 次，实 Zariski 闭包至少覆盖到 32 次。这里没有给出两个全输出边界的精确值。

## 主要结果

以下研究稿和原始 Lean 证明均取固定提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322`，原 `MatrixFormal` 树为 `6e996dd0fe31e449994d1fc7e078f471beb252dc`。下表声明名均从 `MultiplicationBudget` 起算。题述中的实数多项式取完整系数，计算从 1 和 X 开始，所有实线性组合免费，每次相乘计一门。

|编号|研究稿定位|Lean 结果与准确范围|
|---|---|---|
|01-M|[degree30/manuscript.tex 第 40–55、128–163 行](../../MultiplicationBudget/degree30/manuscript.tex#L40-L55)|[Computes](MatrixCertificates/MultiplicationDegree.lean#L20) 每门仅扩张线性空间，允许冗余、中间升次和多次首项抵消。[degree_allowed_at_most_six](MatrixCertificates/MultiplicationDegree.lean#L205) 对任意域、任意初始一次以下空间成立。零多项式的自然次数记 0。最多六门的次数落在 0 至 28 或 30、32、33、34、36、40、48、64 中。这里只证明必要条件。|
|01-30-Q|[degree30/manuscript.tex 第 74–120 行](../../MultiplicationBudget/degree30/manuscript.tex#L74-L120) 与 [原始证书](../../MultiplicationBudget/degree30/certificate.json)|[Degree30.Paper](MatrixCertificates/Degree30Manuscript.lean) 逐项给出预条件器单射、中心误差、收缩、位移上界和闭立方内的解，见下文。|
|01-30|[degree30/manuscript.tex 第 56–59、121–167 行](../../MultiplicationBudget/degree30/manuscript.tex#L121-L167)|[minimal_cost_degree_thirty](MatrixCertificates/Degree30Result.lean#L19) 对每个实系数、恰 30 次的多项式给出六门程序及所有程序至少六门。由 [局部覆盖](MatrixCertificates/MultiplicationThirtyCertified.lean)、[图的六门许可](MatrixCertificates/Degree30Membership.lean)、[缩放](MatrixCertificates/MultiplicationScaling.lean) 和 [次数排除](MatrixCertificates/MultiplicationLower.lean) 连接到原始模型。|
|01-31-exact|[degree30/manuscript.tex 第 162–167 行](../../MultiplicationBudget/degree30/manuscript.tex#L162-L167)|[minimal_cost_degree_thirty_one](MatrixCertificates/Degree31Result.lean#L22) 对每个实系数、恰 31 次的多项式给出七门程序及所有程序至少七门。上界先计算除以 X 的 30 次商，再乘回 X 并加常数。|
|01-D|[degree30/manuscript.tex 第 61–72 行](../../MultiplicationBudget/degree30/manuscript.tex#L61-L72)|[dSix_eq_thirty_or_thirty_two](MatrixCertificates/MultiplicationDichotomy.lean#L58) 和 [dSix_eq_thirty_two_iff](MatrixCertificates/MultiplicationDichotomy.lean#L68) 使用恰好同次输出在实系数空间的欧氏闭包。[高次非稠密](MatrixCertificates/MultiplicationUpper.lean#L194) 对一切 r 大于 32 成立。31 次被排除，32 次是否稠密仍未决。|
|01-ABC|[degree32/classification.md 第 15–61 行](../../MultiplicationBudget/degree32/classification.md#exhaustion-of-circuits)|[cover_with_hypersurface](MatrixCertificates/MultiplicationClassifyResult.lean#L42) 给出单个非零多项式，三族以外的每个六门以下恰 32 次输出均是其零点。[six_dense_iff_three_charts](MatrixCertificates/MultiplicationClassifyResult.lean#L65) 和 [dSix_eq_32_iff_three_charts](MatrixCertificates/MultiplicationClassifyResult.lean#L78) 保留了三类图各自全部 35 个实权重。这是等价判据，未判定联合稠密性。|
|01-31|[degree30/manuscript.tex 第 222–254 行](../../MultiplicationBudget/degree30/manuscript.tex#L222-L254) 与 [证书说明](../../MultiplicationBudget/degree32/degree31_boundary/README.md)|[degree31_neighborhood_exact](MatrixCertificates/MultiplicationDegree31Border.lean#L231) 在任意恰 31 次目标附近，所有最高次系数非零的 32 次邻点都能以六门精确计算。[degree31_comparison](MatrixCertificates/ClosureModels.lean#L22) 对同一目标给出精确七门、不能同次六门逼近、可用 32 次输出逼近、两种全输出闭包成员性。|
|01-E/Z|[degree30/manuscript.tex 第 255–308 行](../../MultiplicationBudget/degree30/manuscript.tex#L255-L308)|[degree_le31_mem_euclidean](MatrixCertificates/Degree31AmbientClosure.lean#L67) 与 [degree_le32_mem_zariski](MatrixCertificates/Degree31AmbientClosure.lean#L112) 包括所有更低次数及零多项式。[real_conjecture_5_2_fails](MatrixCertificates/Degree31AmbientClosure.lean#L146) 排除全输出两种解释下的 30，保留同次欧氏问题。研究稿注明此前已有复数全输出结果及其蕴含的实 Zariski 结论。|
|01-J|[classification.md 第 5–13、49–61 行](../../MultiplicationBudget/degree32/classification.md#lean-verification-of-the-classification)|三个 33 阶模 101 逆矩阵逐行连接到实际采样雅可比。[coefficient_derivative_rank](MatrixCertificates/Degree32RankWitness.lean#L33) 经可逆 Vandermonde 变换得 33 个活动权重的实系数导数秩 33。[exact_degree_open_image](MatrixCertificates/Degree32RankWitness.lean#L61) 对每族保留非零最高次和实际程序。[完整 35 个权重的秩](Connections/FullJacobian.lean#L52) 在连接层。这里核验可逆性，未把采样矩阵的行列式等同于稿中的系数子式数值。|
|01-T|[Taylor 稿第 32 行起](../../MultiplicationBudget/degree32/taylor_exp/manuscript.tex#L32)|[Taylor32.exact_cost](MatrixCertificates/Taylor32Cost.lean#L23) 给出截至 32 次的实指数 Taylor 多项式最小成本为六。上界来自实际归一化、33 维区间证书和仿射逆变换，下界来自五门中心化约束及无穷远平方根的 15 次系数矛盾。|
|01-32-E|[degree30/manuscript.tex 第 169–221 行](../../MultiplicationBudget/degree30/manuscript.tex#L169-L221)|[Degree32EvenResult](MatrixCertificates/Degree32EvenResult.lean) 给出所有实恰 16 次多项式的五门上界，及所有实恰 32 次偶多项式的六门上界。保留复合形式和奇次系数逐项消失两种陈述。|
|01-32-C|[degree30/manuscript.tex 第 309–347 行](../../MultiplicationBudget/degree30/manuscript.tex#L309-L347) 与 [三次项证书](../../MultiplicationBudget/degree32/cubic/README.md)|[six_products_match_non_cubic_coefficients](MatrixCertificates/MultiplicationCubicTail.lean#L323) 固定所有非三次系数，最高次非零，两个充分远的三次项尾部都能精确六门计算。|
|01-32-7|[MultiplicationBudget/README 第 29–36 行](../../MultiplicationBudget/README.md#L29-L36)|[Degree32SevenCost](MatrixCertificates/Degree32SevenCost.lean#L39) 对每个实恰 32 次目标给出七门上界。同次边界为 30 当且仅当存在非空开集上最小成本恒为七。[ClosureModels](MatrixCertificates/ClosureModels.lean#L34) 进一步证明可要求有理中心、正有理半径的闭立方，并与六门实代数差距为 2 等价。未给出实际缺口。|
|05-A6|[BELLMAN 第 3–13 行](../../MultiplicationBudget/general-degree/BELLMAN.md#L3-L13) 与 [同次模型](../../MultiplicationBudget/general-degree/SECOND-TERM.md#L3)|[DegreeSixAlgebraic](MatrixCertificates/DegreeSixAlgebraic.lean) 定义每个自然数预算的 d 与 D，证明两个最大值实际取得且 d ≤ D ≤ 2ᵐ，d(6) 与旧 dSix 一致，D(6) = 32。gap(6) 为 0 或 2。零次恰同次目标排除零多项式，并单独证明稠密。|

### 有理系数障碍

原高次实关系足以反驳欧氏稠密。BELLMAN 对代数最大值要求**有理系数**多项式恒等式。[RationalSixCharts](MatrixCertificates/RationalSixCharts.lean) 将符号参数图定义在有理数上，允许在任意实权重处求值。[high_obstruction](MatrixCertificates/RationalHighObstruction.lean#L177) 证明对任意 m 加一门且目标次数严格超过 2ᵐ 的情形，若达到该次数的每条严格增长路径的参数数目少于输出坐标数，就存在单个非零有理关系。非增长门的后续最大次数由翻倍界控制。代入 m = 5，六门的有限检查给出所有高于 32 的次数的有理关系。下界用三族之一的实开像和有理数到实数的单射。[五门与一般上界](Connections/README.zh.md) 另有稀疏参数论证。

## 数值证书的数学连接

`Degree30` 的输入偏移有 31 个坐标，另 4 个权重固定。系统 `F` 输出 31 个完整系数，目标 `e` 为 X 的 30 次幂。定义 `H_y(x) = x − R(F(x) − y)`，范数均为坐标最大绝对值。原 Lean 使用较宽上界证明存在性。本批用 [四组逐行核验证明](MatrixCertificates/MultiplicationThirtyBounds0.lean) 导出原有数值不等式，同时补齐研究稿中更紧的三项实数上界。每行的 31 个割线坐标由 [内核等式](MatrixCertificates/MultiplicationThirtyRows/R00.lean) 验证。[区间乘法](MatrixCertificates/Interval.lean) 和 [两点割线的实数估计](MatrixCertificates/IntervalBounds.lean) 处理有向舍入与任意两点，不需要假设浮点运算正确。

|Lean 声明|结论|
|---|---|
|[injective_preconditioner](MatrixCertificates/Degree30Manuscript.lean#L81)|预条件器对应的 31 维实线性映射单射。证明用同一行误差界，不依赖单独的模判定。|
|[center_error](MatrixCertificates/Degree30Manuscript.lean#L87)|中心误差 ‖R(F(0) − e)‖ 至多为 3066595643 / 2⁸⁰。|
|[contraction](MatrixCertificates/Degree30Manuscript.lean#L97)|任意 y、立方内任意 x 和 z，更新后的距离至多为原距离乘 150535536026752455641 / 2⁸⁰。|
|[displacement](MatrixCertificates/Degree30Manuscript.lean#L120)|若每个目标坐标与 e 相差至多 2⁻⁵⁶，输入偏移范数至多 2⁻³¹，则 ‖H_y(x)‖ 至多为 75482991212 / 2⁸⁰。|
|[solution](MatrixCertificates/Degree30Manuscript.lean#L139)|每个上述目标实际都有 ‖x‖ ≤ 2⁻³¹ 且 F(x) = y 的解。两个立方均含边界。|

## 迁移审查与证据

- [逐声明台账](DECLARATIONS.tsv) 列出每条具名证明的完整 Lean 名、原件和移植版声明行、公理、直接引用的本地常量。以表中编号加完整 Lean 名作标识。原路径为 `MatrixFormal/` 后接模块名改点为斜线并加 `.lean`。精确量词见相应源码行。[审计快照](AUDIT.json) 包含原件 Git blob、移植文件哈希、内核及逐模块重放范围。
- 原件行记作 `-` 的 75 项是新增证明。包括 01-30-Q 的 31 个逐行界及 11 条实数和组装证明，01-J 的实矩阵秩与开集，01-31、01-32-7 的闭包比较与有理闭立方，05-A6 的有理参数图、计数障碍及一般边界证明。新增表述按上述稿件论点推导，不代表首创归属。
- 1027 条原有具名证明中，忽略空白与行末注释后，1018 条声明文本一致。8 条只在未使用的形参名前加下划线，涉及 `MultiplicationSmallTrees` 的 7 个 `size` 和 `MultiplicationUpper.recursive` 的 5 个绑定名。命名实参调用者需要使用新名字。另 1 条 `CubicTail.affine_input` 改为公开，供两个 Taylor 模块直接引用。脚本逐项检查这些变化。文本比较不涵盖隐式上下文中未写出的类型类参数，也不能替代独立数学审查。
- 使用新版模块系统。需要内核归约的数表改成可展开定义，未改表值。乘法排除中的内部检查将因子按次数排序，反序分支用交换律证明扩张的线性空间相同，再重建有序历史见证，见 [safe_sound](MatrixCertificates/MultiplicationDegree.lean#L181)。每个实际程序仍受覆盖，不假设输入已经排序。行等式采用内核判定和函数外延。

## 从干净目录重建

在完整仓库的本目录下使用 Lean 4.37.1、Git 和 Python 3.10+。Mathlib 固定提交为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，依赖锁与主工程相同。若依赖已在主工程准备好，可跳过首行并在第二行增加 `--packages ../../StructureCompetition/Lean/.lake/packages`。第三行只复用此次获得的核验目录。

~~~sh
lake exe cache get
python3 verify.py --build-dir .lake/clean-core
python3 Connections/check.py --core-build .lake/clean-core
~~~

`--build-dir` 需指向空目录或尚未创建的目录。省略该选项时使用临时目录。单独执行 `python3 Connections/check.py` 会先从空目录重建和核验核心。两个脚本均可附加 `--report` 和一个 JSON 路径，取得含自动生成项的全声明按名依赖记录。

脚本只链接已固定的依赖包，不读取旧版本地工程构建对象。分批编译大型数值证明，每批至多两项。Lake 给本地证明库和根模块传入 `--trust=0`，审计模块以相同参数独立编译。通过 `import all` 取得每个模块含私有定义在内的声明，逐项执行 `#print axioms` 并核对名称、集合和条数。仅允许 `propext`、`Classical.choice`、`Quot.sound`。最后按各自导入环境用 `leanchecker -v` 重放全部本地模块，包含根和审计模块。未重新验证整个 Mathlib。
