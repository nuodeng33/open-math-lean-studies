# 第十章源码交接 · 2026-12-23

从专著分支基线 `007c733a0a9856c7d72ffee72de107f2c1611596` 另建工作树，将本目录的 [StructureCompetition](StructureCompetition) 按相对路径覆盖到新树的仓库根。四组源和缺少的上游模块均在其中。请在独立环境使用 Lean 4.37.1，沿用基线的 lake-manifest.json。本包未改动已验收的全书入口和验收报告。

|目录|已核对源码|继续位置|
|---|---:|---|
|[Physical45](StructureCompetition/Lean/StructureCompetition/Physical45)|71|AllRawWeights、RadialCounts。单纤维与径向速度的两项输入仍待在实数例上同时落实|
|[Transition45](StructureCompetition/Lean/StructureCompetition/Transition45)|87|ThreeToTen。补实际中心的七点条件、混合二阶项、法向和分离见证|
|[SevenMarks](StructureCompetition/Lean/StructureCompetition/SevenMarks)|59|两例的实际位置与 21 对可用性已核。还须验证样例的全秩和腔室|
|[PrefixFamilies](StructureCompetition/Lean/StructureCompetition/PrefixFamilies)|32|仿射平面最大值及有限菜单上界已核。继续 22 次图及反例|

[逐模块账本](ledger.json) 覆盖 249 份源码，列有 SHA-256、原始或独立重放证据和 907 项传递导入清单。上游差量另含 Marks45、SignedGluing 和 PencilSelection。[原记录](evidence) 与[审查说明](StructureCompetition/Lean/Audit) 分列。这里汇总已有验收，未把四组当作全章完结。使用完整基线并覆盖源后，进入 `StructureCompetition/Lean`，用 Lake 按模块名构建；最终整合还要生成汇总入口及更新公理清单。

[pending/Physical45](pending/Physical45) 另有 20 份严格编译至 SolveCubic 的源码，未做整组重放。可将它们放入上述 Physical45 目录并构建 `StructureCompetition.Physical45.SolveCubic`。这批证明已推出共同十一参数唯一及 k 非零，尚未完成实根穷尽和微分证书。数值辅助脚本在 [pending/tools](pending/tools)。`realrate.py` 使用 python-flint 0.9.0，复算五标记例在改变常数项时的速度分离。

[drafts](drafts) 仅供续写。FiveFrame 和 Derivative22 还有编译错误，其余草稿也未作为一组验收。请勿整目录并入构建。包内不含 .lake、缓存和编译产物。
