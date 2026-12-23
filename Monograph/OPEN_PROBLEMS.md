# 未决问题、历史更正与语义风险

来源代号与命题编号见 [台账](THEOREM_LEDGER.md)。以下区分数学未决、已有手稿但证明迁移未结、旧稿更正三种情况。

## 原稿尚未解决

|编号|固定证据|待解决的问题|
|---|---|---|
|O-1|R `MultiplicationBudget/degree32/function-field-abc/JOINT-MONODROMY-15/CHECKPOINT.zh.md` 导言|$d(6)=30$ 还是 32。需同一实目标下三图共同缺口或联合稠密证明。|
|O-2|R/G B-EXCHANGE §4，S/A b-parity、current-parity|[修订稿复核](ABC/ReviewB/README.zh.md) 支持原有序复次数 $N$ 偶的计算机辅助论证。[原门 Lean](OrderedB/README.zh.md) 已证明 $N$ 有限且正、奇数蕴涵 $d(6)=32$、旧切片遗漏一般解。仍缺反射分区、局部长度与总偶性的端到端核验。交换铅笔的独立计数也未闭合。|
|O-3|R/G TYPICAL-COST §3、QUARTIC-COMPETITION §2、PROJECTED-LOW-ENDS-56|七门 42 或 44，八门 55 或 56。06-I 仅作条件分类，$G₇⇒G₆$、$G₆⇒G₇$、$G₈⇒G₇$ 均缺一般证明。变斜率族遗漏分量的三次投影与水平遗漏区间实际能否重叠仍未定。|
|O-4|R/G SECOND-TERM、SEGMENT-TRANSFER、README|$m²/Δ(m)−log₂m−log₂log₂m$ 有界及已有单侧加强不决定其极限、精确余项或 $g(m)$。另需清查第三项可用上界。|
|O-5|R/C WEIGHTED-CUBE 式 (1)|$0<D<1/2$ 固定时，一阶指数与对数项的上下估计不决定最优对数修正。|

## 已定位的形式化缺口

- `07-C` 和 `07-G` 的额外几何前提已由[第二十一轮半代数证明](../StructureCompetition/Lean/Audit/SEMI_GEOMETRY.zh.md)消去。[第七章验收](../StructureCompetition/Lean/Audit/CHAPTER7.zh.md) 已完成一般适当实现及三种半代数同伦等价。任意闭目标的最大开放限制按给定目标取相对邻域。
- F `SchattenNorm.lean:1402,1450` 的单槽结论以单一秩轨迹为策略族，多槽结论甚至不带 $m$，使用单一全空间族。本分支已由 08-L 和菜单一致性补齐有效模型衔接，冗余槽和追加声明的覆盖范围见 [P2 盲审](../StructureCompetition/Lean/Audit/P2_BLIND_FINAL.zh.md)。$m=n$ 时原始参数一个零权与两个零权的开放性不同，不能从有效模型直接搬用。
- R/C MATRIX-POLYNOMIAL §3 说的是给定构造的固定次数邻域和统一误差下界。F `Audit/STATUS_MATRIX_POLYNOMIAL.md:39` 的简写不能直接升级为任意多项式的双向局部常值定理。本分支由 08-P3-C1 至 C4 完成原稿的统一稳定性，08-P3-B1 至 B4 接通分块映射和两类误差。首轮盲审列出的 §4 全部可行词、式 (3)、矩阵立方同胚和保参适当性，以及 §5 全空间可能无穷的容差曲线和三次阈值已在第七轮单独机验。第八轮已机验有限临界值穷尽和三次族紧测试集上所有满表示的扩展误差。第十二轮已完成[平稳拐点的微分对照、两种首项符号和分块解析性](../StructureCompetition/Lean/Audit/MATRIX_SUPPLEMENT.zh.md)。任意半代数表示的分量像稠密性已由通用定理 07-C 给出，使用时须核对相应映射图的半代数性。
- R/G AFTER-678.zh 明示为后续研究提纲。离散凹性、接触传播或一般闭式公式不能由此直接入账。R/C ISOLATED-GAPS 的限制模型也不能据以否定原问题。

## 纠错和替换记录

|编号|源与位置|旧论证问题|处置|
|---|---|---|---|
|E-1|S/A reflection-finite-d:34 起、reflection-free-rows:28–48,67–85|高槽对齐不能锁定额外两个低次自由度。|排除该切片的无条件外推。[修订稿](ABC/ReviewB/README.zh.md) 已恢复两列并重新分区。|
|E-5|S/A reflection-second-shift.md:71|第三行应加上第一行的 $5b$ 倍。误作减法会留下 $10xbs$。|[改正并复算](ABC/ReviewB/README.zh.md)。后续对 $u$ 的界仍成立。|
|E-2|R/C AUDIT:31–36|早期尖锐性例子假定整条接缝都会消失。|以单个带标记提升的修订构造为对象，分别检查消失与余下纤维。|
|E-3|R/C AUDIT:72–82|三次相变的试算常数在零漂移处漏因子。|不沿用该常数，按两长度约束重新极值化，零带与有符号模型比较限制为 $n≥2$。|

索引的 `review-candidate` 行还包括文中讨论其他方法的例句。只有核实修订对象、适用范围和替代关系后才进入此表。

## E-4 · 网格引理的序列判据

固定研究稿 R/C [SPACING.md 第 51–57 行](../StructureCompetition/SPACING.md#L51-L57)，Git blob 7831a99f34c2686063ae9a011d4fb8e57d5eb09c。末段把序列条件称作等价判据。它足以推出条件 2，反向在原文假设下失效。

取正整数 k、步长 1/k²、c₀=1，记 dₖ 在偶数处为 0、奇数处为 1。区间代价取 max(2k|J|, dₖ)，G_c(x)=c/2。菜单成本控制所有 k|J|。当 c>1 时，代价≤c 与 k|J|≤G_c(x) 完全等价。积分 I(c)=2/c 在两端的极限为 2 和 0。对 k≥2，取菜单 {1/k²}∪{i/k | 1≤i<k}，恰有 k 个网格点且成本≤2。第一个区间左端点为零，缩放长度 1/k 趋零，其代价在偶数和奇数子列上分别趋于 0 与 1。因此不存在所说的同一极限 L(0,0)。这一反例不影响引理主结论，也不影响仅使用充分方向的应用。保留研究原件。[主定理、充分性与反例](../StructureCompetition/Lean/Audit/SPACING.zh.md) 已由 Lean 严格机验。还证出对上述每个 k≥2 该菜单都恰为最优，误差为 2。
