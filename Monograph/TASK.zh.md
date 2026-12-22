# MF-25 与高维竞态理论专著——全书 Lean 端到端形式化任务

从现在开始，你负责我们整部数学专著的 Lean 4 形式化工作，接手 Grokbot 尚未完成的部分，并全面覆盖此前积累的所有数学成果。

**这是一个长期、持续执行的独立工程。最终目标是让整部专著中所有已经成立的数学结果拥有可复现、可审计、端到端的 Lean 证明。**

当前另有研究 Agent 持续推进数学研究。你专职负责形式化、证明审计、数学漏洞发现和已有成果的严格固化，不干扰研究主线。

## 一、仓库与完整资料来源

GitHub 仓库：

https://github.com/nuodeng33/open-math-lean-studies

必须完整检查以下四个分支，不能只看默认分支或者当前形式化分支。

### 1. 最新数学研究主分支

`research/mf25-function-field-abc`

重点目录：

- `StructureCompetition/`
- `MultiplicationBudget/`
- `MultiplicationBudget/general-degree/`
- `MultiplicationBudget/degree32/`
- `MultiplicationBudget/degree32/function-field-abc/`
- `MatrixFormal/`
- `MatrixFormal/MatrixCertificates/`

研究进度总入口：

`MultiplicationBudget/degree32/function-field-abc/JOINT-MONODROMY-15/CHECKPOINT.zh.md`

一般预算理论入口：

`MultiplicationBudget/general-degree/README.md`

高维竞态理论入口：

`StructureCompetition/README.md`

`StructureCompetition/AUDIT.md`

### 2. Grokbot 已经完成的形式化分支

`formalization/structure-competition-lean`

接手检查点：

`ef46547192ec4ab98e44eccaa0b099f2951e1455`

主要工程目录：

`StructureCompetition/Lean/`

已有成果：

| 工作包 | 来源 | 提交 |
|---|---|---|
| P0 | INTRINSIC.md | 780aaab |
| P1 | STABLE-CORE.md | d875228 |
| P3 | MATRIX-POLYNOMIAL.md | 1460491 |
| P2 部分 | SYMMETRIC.md | ef465471 |

首先阅读：

- `FORMALIZATION_STATUS.md`
- `AUDIT_NOTES.md`
- `Audit/STATUS_STABLE_CORE.md`
- `Audit/STATUS_MATRIX_POLYNOMIAL.md`
- `Audit/STATUS_SYMMETRIC_WIP.md`

已有证明优先复用，逐项确认其真实数学覆盖范围。

### 3. 早期 ABC 综合研究分支

`codex/mf25-four-report-synthesis`

参考提交：

`ebd7f53001554bc0566b20fc881f3adabeaf2797`

重点目录：

`MultiplicationBudget/degree32/synthesis/`

这里有 **291 个历史 Lean 文件**，包含大量早期 ABC 研究、代数消元、奇偶性、反射、无穷远、实几何和局部证明。

必须完整清查并纳入迁移和复用计划。

### 4. 更早期的 AC 与 B 奇偶性研究

`research/mf25-ac-real-image-chatgpt`

参考提交：

`5d1e22d24a15cfa5b03854568dc8e5289ecc464f`

其中 synthesis 目录的 196 个 Lean 文件已包含于上一综合分支，但必须保留原始研究记录、证明依赖、勘误与历史版本的追溯关系。

## 二、立即接续 Grokbot 未完成的工作

优先完成 `SYMMETRIC.md`。

已经推送的三个模块：

- `StructureCompetition/Symmetric/Spectral.lean`
- `StructureCompetition/Symmetric/Atoms.lean`
- `StructureCompetition/Symmetric/SchattenNorm.lean`

尚需完成：

- `StructureCompetition/Symmetric/Theorem1.lean`
- `StructureCompetition/Symmetric/RawAndQuotient.lean`
- `StructureCompetition/Symmetric.lean`
- `Audit/AxiomsSymmetric.lean`
- `Audit/STATUS_SYMMETRIC.md`

完整处理：

1. \(m=1\)。
2. \(2\le m\le n\)。
3. \(m>n\)。
4. 实对称与复 Hermitian 两种情况。
5. 鲁棒开集与连通分量。
6. 签名分类及闭像。
7. 原始二次网络参数。
8. 商映射反例。
9. 最大开放限制。
10. Schatten 范数与算子范数的精确误差定理。

交接包中另有 7 条 P2 候选声明、4 条 ABC 接口候选声明及审计脚本。这些尚未通过 Lean 编译，必须自行验证、修正，不得直接计入完成成果。

完成 P2 后继续后续章节，不等待我再次下达命令。

## 三、全书形式化范围

以下十章暂定为工程验收结构，可以根据实际数学依赖重新组织。所有既有成果都要纳入审计。

### 第一章：原始模型与基础理论

- 实系数多项式乘法复杂度。
- 任意中间升次与抵消。
- 同次欧氏闭包。
- 全输出欧氏闭包。
- 实 Zariski 闭包。
- 30 次精确六乘法。
- 31 次精确七乘法。
- 32 次相关构造。
- Taylor32 特例。
- \(d(6)\in\{30,32\}\)。
- 三类主导历史穷尽定理。
- Jacobian 满秩与实开集。
- 原始猜想及其不同闭包模型的严格区分。

重点复用 `MatrixFormal/MatrixCertificates/` 已有证明。

### 第二章：六门 A 类理论

完整覆盖此前 A 类研究，包括：

- 参数规范化与交换对称。
- 泛型纤维与实提升。
- 双曲面与二次曲面驻点。
- 22 个复驻点及相应实指数结果。
- 负根支。
- \(U^4=0\) 简化模型。
- 共同实根与结式。
- 低次系数匹配。
- 极限实直线与开带。
- 折叠与临界值。
- 无穷远分类。
- 五门 16、12 次双读出完整闭包。
- A 类单侧边界与联合距离公式。

必须严格保留简化模型和真实电路之间的区别。

### 第三章：六门 B 类理论

这是重点章节之一。

完整覆盖：

- B 类有序参数化。
- 泛型次数与函数域。
- 实纤维及奇偶性。
- 模素数与特征零提升。
- 交换对合。
- 反射方法。
- 两次反射计数。
- 有限固定点。
- 稳定组与非稳定组。
- 全部相关无穷远分类。
- 下降阶、退化与抵消。
- 相对计数、绝对计数及转交度。
- B 类五门联合闭包。
- 真实双读出及误差控制。

尤其核查：

- `b-parity.md`
- `current-parity.md`
- `ReflectionParityAssembly.lean`
- `B-GLOBAL-15/`
- `reflection-pencil/`
- `B-EXCHANGE.md`
- `REFLECTION-RANK.md`

**这里存在潜在的历史结论冲突。**

旧稿声称有序 B 泛型次数为偶数，最新稿仍有相应未决问题。必须独立核对数学对象、参数规范化、商映射、反射变形及无穷远贡献是否相同。

若存在未证明步骤，明确记录第一处逻辑断点。

严禁将条件性奇偶算术引理当成完整的几何奇偶性定理。

### 第四章：C 类与 ABC 联合理论

- C 类乘积结构。
- 第五、第六乘积的恢复。
- 商与余式理论。
- 真实标记及实分解。
- 紧性与逃逸。
- 实提升与符号障碍。
- 24、8 次五门联合闭包。
- ABC 三类联合稠密性判据。
- 共用目标与共同缺口。
- Grassmann 空间及其闭包。
- 降次旗、球面填充、正交补丛。
- 三类联合竞争与共同标签。

重点检查：

`PAIR-CHARTS.md`、`PAIR-B-BOUND.md`、`MEAN-PAIR.md`、`DROP-FLAG.md`、`DROP-B.md`、`DROP-UNION.md`。

### 第五章：一般乘法预算与渐近理论

完整形式化：

- 一般 \(d(m)\) 的定义。
- 统一递推和有限判定。
- 代数边界与实边界。
- 参数计数与 Jacobian 秩约束。
- 任意中间高次项与抵消。
- 极值历史与调度结构。
- 实数构造及精确乘法预算。
- 阻碍定理。
- 渐近增长阶、精确首项及第二项。
- 已证明的第三项上下界。
- 有限预算验证。
- 代数实差距与额外乘法预算。

严格区分两个量：

\[
\Delta(m)=m^2-d(m)
\]

以及

\[
g(m)=D(m)-d(m).
\]

重点包括已经建立的渐近结果，令 \(t=\log_2m\)，

\[
\Delta(m)=
\frac{m^2}{t}
-\frac{m^2\log_2t}{t^2}
+O\left(\frac{m^2}{t^2}\right).
\]

重点入口：

- `SECOND-TERM.md`
- `GENERAL-TAPERED.md`
- `SEGMENT-TRANSFER.md`
- `LOCAL-RIGIDITY.md`
- `ROBUST-GROWTH.md`
- `ENERGY.md`
- `KHAN-SIEVE.md`

严格区分他人已有结果、我们独立复验的内容以及我们的新增加强。

### 第六章：678 与跨预算局部凸性

完整覆盖已经获得的六、七、八门以及更高预算的全部有效结论。

包括：

- 42、44、55、56 次相关定理。
- 各预算的主导历史分类。
- 七门真实分支与乘积标记。
- 八门全部 32 种主导历史。
- 最坏误差与典型成本。
- 七维误差与真实乘积匹配。
- 多接触平衡。
- 零方差与协方差判据。
- 跨预算误差比较。
- 标签传递。
- 21 个水平族与 11 个变斜率族。
- 区间重叠充要判据。
- 已建立的局部凸性等价命题。

我的局部凸性猜想为

\[
2d(6)\le d(5)+d(7),
\]

\[
2d(7)\le d(6)+d(8).
\]

若研究主线尚未证明，则先形式化所有已证明的等价关系、必要条件、充分条件和条件性推论。

禁止将猜想本身写为公理或者伪装成已经完成的定理。

### 第七章：高维竞态与内在竞争理论

重点覆盖：

- `INTRINSIC.md`
- `STABLE-CORE.md`
- `PROPER-CORE.md`

包括：

- 固定策略与自适应策略。
- 有限策略集合。
- 最坏误差。
- 严格竞争优势。
- 表示不变性。
- 连续满射与商映射。
- Glaeser refinement。
- 最小表示与稳定核心。
- 范数无关性。
- 扰动稳定性。
- 拓扑实现与同伦性质。

重新检查 Grokbot 已完成部分，特别是 Hardt 平凡化、半代数维数下降、有限连通分量等被拆为前提的内容。

凡是原定理无条件而 Lean 版本仍依赖额外假设的，必须继续补齐。

### 第八章：矩阵多项式与对称分解

- `SYMMETRIC.md`
- `MATRIX-POLYNOMIAL.md`
- `CUBIC-MENUS.md`
- `CUBIC-TRANSITION.md`
- `SPACING.md`

包括精确策略数

\[
K(n,\tau)=\binom{n+\tau-1}{n},
\]

以及：

- 对称秩一项。
- Hermitian 矩阵。
- 谱分解。
- Schatten 范数。
- 算子范数。
- 精确误差曲线。
- 最优整数分布。
- 渐近相变。
- 系数空间稳定性。
- 分块组合的完整解析映射。

特别注意 P3 状态表中尚未完成的 §3 系数空间稳定性及 §5 分块组合解析映射。

### 第九章：张量、二元型与高维覆盖

- `BINARY-MODE.md`
- `BINARY-FORMS.md`
- `BINARY-BALANCE.md`
- `BINARY-CLASSIFICATION.md`
- `BINARY-CODIM-ONE.md`
- `BINARY-ASYMPTOTIC.md`
- `BINARY-EFFECTIVE.md`
- `ANGULAR.md`
- `WEIGHTED-CUBE.md`

覆盖所有局部极值分类、尖锐界、例外情形、渐近构造、六次齐次映射最低次数、指数级策略必要性及加权覆盖结果。

### 第十章：跨领域应用及一般竞争障碍

- `SHARED-READOUT.md`
- `MOMENT-COMPARISON.md`
- `TRANSLATED-MATRICES.md`
- `ISOLATED-GAPS.md`
- `THREE-SHARED.md`
- `PENCIL-SELECTION.md`
- `PAIR-OBSTRUCTION.md`
- `SIGNED-GLUING.md`
- `COMMON-LABEL.md`
- `SCALED-INDEX-67.md`
- `SECOND-JET.md`

尤其是对任意 \(m\ge6\) 的严格竞争优势实例：

\[
\dim X_m=m+2,
\]

\[
\sup_{f\in X_m}\operatorname{cost}(f)\le m,
\]

\[
\operatorname{SharedCost}(X_m)
=\operatorname{SharedClosureCost}(X_m)=m+1.
\]

同时覆盖有限策略库的误差下界、共享计算障碍、最优误差分布、统一反例及原问题与放宽模型之间的区别。

## 四、形式化硬性标准

统一使用：

- Lean 4.37.1。
- 对应固定版本 Mathlib。
- 旧版 4.24.0 工程保留原始版本，在隔离工作树逐步迁移。

所有正式验收成果必须满足：

1. 零 `sorry`。
2. 零 `admit`。
3. 零自定义公理。
4. 禁止 `native_decide` 等非目标信任模式下的证明捷径。
5. 所有目标定理执行 `#print axioms`。
6. 仅允许标准公理 `propext`、`Classical.choice`、`Quot.sound` 的子集。
7. 每个模块通过 `--trust=0`。
8. 全部根模块能够从干净环境重建。
9. 不削弱原命题量词。
10. 不通过增加未证明的关键假设制造形式化完成假象。
11. 数值证书必须有严格的正确性证明及原问题连接定理。
12. 每条最终定理都能够追溯到原始研究稿的具体位置和 Git 版本。

## 五、四关验收制度

每个工作包至少经过以下四关。

**第一关，数学语义审查。**

核对原始数学定义、适用条件、量词、结论和全部依赖。

**第二关，Lean 内核验证。**

完整编译、严格信任模式、公理检查及依赖检查。

**第三关，独立数学审计。**

主动寻找隐藏假设、循环论证、遗漏边界和伪等价。

**第四关，独立盲审与复现。**

从原始研究稿重新判断 Lean 陈述是否完整对应，进行干净构建与证书重放。没有实际完成独立审查时，不得宣称通过。

## 六、建立全书形式化总台账

建议在专用形式化分支建立：

- `MONOGRAPH_PLAN.md`
- `THEOREM_LEDGER.md`
- `DEPENDENCY_GRAPH.md`
- `FORMALIZATION_STATUS.md`
- `AUDIT_NOTES.md`
- `OPEN_PROBLEMS.md`
- `MIGRATION_STATUS.md`
- `CHECKPOINT.zh.md`

每个数学命题至少记录：

| 字段 | 要求 |
|---|---|
| 唯一编号 | 可跨章节追踪 |
| 原始来源 | 文件、章节及提交 SHA |
| 数学陈述 | 完整假设与结论 |
| Lean 声明 | 完整命名空间 |
| 依赖 | 所有关键上游定理 |
| 完成状态 | 未开始、进行中、条件完成、端到端完成 |
| 公理检查 | 实际检查结果 |
| 独立审计 | 真实审查记录 |
| 剩余问题 | 精确到尚未证明的引理 |

已经撤回、被替代、发现错误的历史成果必须单独记录。

不要根据文件数量、代码行数或已消耗额度估算全书完成百分比。

## 七、执行与灾备要求

1. 立即开始实际形式化，不要停留在规划和资料整理。
2. 优先接好 P2，同时建立 ABC 历史成果的复用与迁移清单。
3. 按数学依赖安排证明顺序，允许跨章节优先完成公共基础引理。
4. 遇到单个困难引理时，记录精确阻塞条件，继续推进其他独立部分。
5. 在专用形式化分支持续保存阶段成果并按授权推送，保留灾备检查点。
6. 不覆盖正在运行的研究 Agent 的工作。
7. 定期读取最新研究分支，将新增的成熟定理纳入台账。
8. 发现原始数学证明存在漏洞时，明确定位、记录并尝试修复。不得默默修改命题掩盖漏洞。
9. 上下文压缩、额度中断或换号前，保存完整的续作信息、构建状态、当前证明及下一条待证引理。
10. 未完成全部任务期间，在当前执行条件允许的范围内持续推进，不必每完成一章就等待我确认。

**最终交付标准是整部专著的数学成果能够脱离原来的 AI 对话、临时环境和人工记忆，依靠公开的数学陈述、Lean 源码、严格证书和固定依赖独立重建。**

**从现在开始执行。Grokbot 的 P0、P1、P2、P3 只是整个工程的起点。此前所有 ABC 研究、一般渐近理论、高维竞态理论、跨领域应用和未来新增的已证明成果，全部属于你的形式化责任范围。**
