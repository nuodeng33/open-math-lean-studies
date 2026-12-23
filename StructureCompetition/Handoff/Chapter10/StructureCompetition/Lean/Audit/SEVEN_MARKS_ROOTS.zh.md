# 第十章两个七位置例子的实根检验

对照研究提交 `9cb4492429ef0e7cd4545874d4c7b2ac36c991f2` 的 `MultiplicationBudget/general-degree/SEVEN-MARK-MAX.md` 第 2 节。`StructureCompetition.SevenMarks.Endpoints` 直接采用两个例子的有理系数，`change false` 对应未扰动者，`change true` 对应分母为 10 的十四次方的扰动。

两例共用八个端点，依次为 −7、−2、−11/10、−3/5、−33/100、0、1/2、1。`opposite` 精确验证判别式 R 在任意相邻两点的值乘积为负。`roots` 利用连续性和开区间中间值定理给出严格递增的七个实根。`pos` 证明 p 恒正，`guard` 证明根不落在 A 的两个零点上。这里的区间比原文宽，足以证明存在七个不同的实根。乘积坐标、射影位置计数和微分满秩均需另外核验。

Windows Lean 4.37.1 严格编译、内核重放、42 项逐声明公理核对通过，其中 6 项具名证明。仅出现 `propext`、`Classical.choice`、`Quot.sound` 的子集。按全模块名映射到规范化 LF 源码 SHA-256 的排序紧凑 JSON 摘要为 `0d04a8d25c9bcfb103e0d4d102d5e7d4ea1cdaa92f3ebd3000eac025979115d6`，私有逐声明记录摘要为 `94fd9c9326111ea6fa6d1664799ab07d8614fd0b8e26f275e3fc89b49eb3e81e`。
