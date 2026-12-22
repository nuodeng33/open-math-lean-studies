# 第一章旧工程的 Lean 4.37.1 独立迁移

本批重建了 90 个历史模块，新增 1 个定量证明模块，另有导入根与审计模块。共 529 条具名证明，含私有和自动生成内容在内共有 2182 条声明接受公理检查。[七项出口](../LEGACY_IMPORTS.md) 中已核验 01-30、01-D、01-ABC。31 次精确成本已核验，01-31 还包含全输出边界，不能合并计为已完成。01-J、01-E/Z 和 01-T 尚待证书组装。独立数学审计和独立盲审均待办。

## 主要结果

以下研究稿和原始 Lean 证明均取固定提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322`，原 `MatrixFormal` 树为 `6e996dd0fe31e449994d1fc7e078f471beb252dc`。下表声明名均从 `MultiplicationBudget` 起算。题述中的实数多项式取完整系数，计算从 1 和 X 开始，所有实线性组合免费，每次相乘计一门。

|编号|研究稿定位|Lean 结果与准确范围|
|---|---|---|
|01-M|[degree30/manuscript.tex 第 40–55、128–163 行](../../MultiplicationBudget/degree30/manuscript.tex#L40-L55)|[Computes](MatrixCertificates/MultiplicationDegree.lean#L20) 每门仅扩张线性空间，允许冗余、中间升次和多次首项抵消。[degree_allowed_at_most_six](MatrixCertificates/MultiplicationDegree.lean#L205) 对任意域、任意初始一次以下空间成立。零多项式的自然次数记 0。最多六门的次数落在 0 至 28 或 30、32、33、34、36、40、48、64 中。这里只证明必要条件。|
|01-30-Q|[同稿第 74–120 行](../../MultiplicationBudget/degree30/manuscript.tex#L74-L120) 与 [原始证书](../../MultiplicationBudget/degree30/certificate.json)|[Degree30.Paper](MatrixCertificates/Degree30Manuscript.lean) 逐项给出预条件器单射、中心误差、收缩、位移上界和闭立方内的解，见下文。|
|01-30|[同稿第 56–59、121–167 行](../../MultiplicationBudget/degree30/manuscript.tex#L121-L167)|[minimal_cost_degree_thirty](MatrixCertificates/Degree30Result.lean#L19) 对每个实系数、恰 30 次的多项式给出六门程序及所有程序至少六门。由 [局部覆盖](MatrixCertificates/MultiplicationThirtyCertified.lean)、[图的六门许可](MatrixCertificates/Degree30Membership.lean)、[缩放](MatrixCertificates/MultiplicationScaling.lean) 和 [次数排除](MatrixCertificates/MultiplicationLower.lean) 连接到原始模型。|
|01-31-exact|[同稿第 162–167 行](../../MultiplicationBudget/degree30/manuscript.tex#L162-L167)|[minimal_cost_degree_thirty_one](MatrixCertificates/Degree31Result.lean#L22) 对每个实系数、恰 31 次的多项式给出七门程序及所有程序至少七门。上界先计算除以 X 的 30 次商，再乘回 X 并加常数。|
|01-D|[同稿第 61–72 行](../../MultiplicationBudget/degree30/manuscript.tex#L61-L72)|[dSix_eq_thirty_or_thirty_two](MatrixCertificates/MultiplicationDichotomy.lean#L58) 和 [dSix_eq_thirty_two_iff](MatrixCertificates/MultiplicationDichotomy.lean#L68) 使用恰好同次输出在实系数空间的欧氏闭包。[高次非稠密](MatrixCertificates/MultiplicationUpper.lean#L194) 对一切 r 大于 32 成立。31 次被排除，32 次是否稠密仍未决。|
|01-ABC|[degree32/classification.md 第 15–61 行](../../MultiplicationBudget/degree32/classification.md#exhaustion-of-circuits)|[cover_with_hypersurface](MatrixCertificates/MultiplicationClassifyResult.lean#L42) 给出单个非零多项式，三族以外的每个六门以下恰 32 次输出均是其零点。[six_dense_iff_three_charts](MatrixCertificates/MultiplicationClassifyResult.lean#L65) 和 [dSix_eq_32_iff_three_charts](MatrixCertificates/MultiplicationClassifyResult.lean#L78) 保留了三类图各自全部 35 个实权重。这是等价判据，未判定联合稠密性。|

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

- [逐声明台账](DECLARATIONS.tsv) 列出每条具名定理的完整 Lean 名、原件和移植版声明行、公理、直接引用的本地常量。每条以“01 加完整 Lean 名”区分。原路径为 `MatrixFormal/` 后接模块名改点为斜线并加 `.lean`。原件行记作 `-` 的 42 项是新增的 31 行定量界和 11 条组装、实数证明，均对应上述 01-30-Q。精确量词见相应源码行。[审计快照](AUDIT.json) 记录原件 blob、移植文件哈希、内核及逐模块重放范围。
- 将各定理声明从行首至证明体之前逐条比较，忽略空白和行末注释。487 条历史具名证明中 479 条声明文本一致，另外 8 条只在未使用的形参名前加下划线，涉及 `MultiplicationSmallTrees` 的 7 个 `size` 和 `MultiplicationUpper.recursive` 的 5 个绑定名。命名实参调用者需要使用新名字。此比较不涵盖上下文中隐式的类型类参数。
- 迁移使用新版 Lean 模块系统。需要内核归约的数表改成可展开定义，未改表值。乘法排除中的内部检查将一对因子按次数排序。反序分支用交换律在原线性空间内证明加入的乘积相同，再重建有序历史见证，见 [safe_sound](MatrixCertificates/MultiplicationDegree.lean#L181)。每个实际程序仍受覆盖，不假设因子已经排序。行等式采用内核判定和函数外延。
- [32 次模逆到实开集](MatrixCertificates/MultiplicationRank32Coefficients.lean#L100) 仍以可逆性为前提。[Taylor32 的平方障碍](MatrixCertificates/Taylor32Root.lean#L54) 与 [五门中心化约束](MatrixCertificates/Taylor32Five.lean) 对应 [Taylor 稿第 83 行起](../../MultiplicationBudget/degree32/taylor_exp/manuscript.tex#L83)，尚未据此声称完整成本。三个 33 维 [边界](../../MultiplicationBudget/degree32/degree31_boundary/README.md)、[三次项](../../MultiplicationBudget/degree32/cubic/README.md)、[Taylor](../../MultiplicationBudget/degree32/taylor_exp/manuscript.tex#L46) 数据表已导入，仍需逐个完成数值核验及上下游连接。

## 从干净目录重建

在完整仓库的本目录下使用 Lean 4.37.1、Git 和 Python 3.10+。Mathlib 固定提交为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，依赖锁与主工程相同。以下命令使用新的临时目录，只链接已有包，不读取任何旧本地构建对象。若主工程已有对应依赖，可直接运行第三行，省去前两行。

~~~sh
lake exe cache get
python3 verify.py
python3 verify.py --packages ../../StructureCompetition/Lean/.lake/packages --report /tmp/legacy4371-full.json
~~~

复现脚本会逐批编译计算量较大的证明，避免同时加载多份大型证书。可用 `--build-dir` 指定一个空目录保留构建物。Lake 给本地证明库和根模块传入 `--trust=0`，审计模块以相同参数独立编译。通过 `import all` 读取含私有定义的每个本地声明，逐项执行 `#print axioms`，核对名称、公理集合和条数。仅允许 `propext`、`Classical.choice`、`Quot.sound`。随后 `leanchecker -v` 按各自导入环境重放全部本地模块，含根和审计模块。这里未重新验证整个 Mathlib。具名清单和哈希检查不能替代独立数学审查。
