# 第八章 P2 新增九项的独立复现

**结论**　`Corollaries` 的四项和 `RawSquareAnalytic` 的五项通过原稿对照、空目录严格重建、逐项公理核验、导入重放和外部类型测试。公开入口 `StructureCompetition.Symmetric` 共核到 498 个公开具名证明。

先阅读 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `StructureCompetition/SYMMETRIC.md`。原稿 SHA-256 为 `308b6130317cb563eb5a8844afd37a70fe03a6d7df0d3f209f857aaddd773fbb`。本次预读不采用其他审查报告。复现的两份新增源码位于 `StructureCompetition/Symmetric/`。

|文件|源码 SHA-256|
|---|---|
|`Corollaries.lean`|`5966de2b9a9bd25720d73028efb509ab6fdb5d367a9afee505b781c645f42060`|
|`RawSquareAnalytic.lean`|`96e9aa3eac2bd89b356f4f926ec5cad47626323454147cde83e5e705f13c887e`|

## 实际结论与边界

以下均在实数或复数自伴矩阵模型下，复数情形的光滑性与解析性同样取实数为标量域。

1. `attainable_nested` 对 $m\le k$ 证明有效模型的实际像包含关系。依据原稿开头的秩刻画，这一包含性并不要求误差差距也随预算单调。
2. `distinct_component_outputs` 对 $2\le m\le n$ 证明不同分量的**闭输出集合去重**后有 $m+1$ 种。使用原稿 §1 的每种符号计数都有私有见证，推出不同计数的闭集互异。这里计的是像的种类，而有序符号字的分量数是 $2^m$。
3. `spare_pathConnected` 对 $2\le n<m$ 得到有效输入的稳健开集道路连通。先从商映射得到局部道路连通，再在开集上使用既有连通性。这比原稿 §1 单独陈述的连通性更强。
4. `stable_universal_attainment` 对 $n\ge2$、任意预算、非空紧目标集和 $j\ge1$，在 `effMap ∘ universalProj` 这个指定表示上，稳健的 $j$ 项误差等于原有效表示的自适应误差。用 `universal_attains` 接合 `stable_menu_eq_adaptive`。此等式没有把所有表示都等同，也没有删除紧性或非空前提。
5. `contDiff_rankOne` 给出整个外积映射的实解析性，包括零向量。先将自伴矩阵实线性嵌入全部矩阵坐标，再取线性左逆。坐标为 $v_i\overline{v_j}$，共轭按实线性处理。
6. `contDiff_rawMap` 对任意项数的原始加权外积和证明整体实解析，不限制符号、列独立性或非零系数。
7. `contDiff_fixedWeightMap` 固定任意一组实权重后仍整体实解析，由取列及插入权重再合成得到。
8. `raw_square_submersion_chart` 对方阵原始表示的稳健开点 $P$，取微分的右逆及核投影。映射 $\phi(Q)=(f(Q),p(Q))$ 在 $P$ 的微分为连续线性等价，核方向明确是 $\ker(df_P)$。所得开部分同胚的正向映射整体实解析，逆向映射在 $\phi(P)$ 处实解析。上游 `raw_square_robust_iff` 对应原稿独立列及至多一个零权重的条件。外部测试直接从这两个条件调用结论。
9. `raw_square_analytic_section` 固定核坐标为 $(\phi(P))_2$，在 $f(P)$ 附近取得通过指定 $P$ 的右逆。该函数在基点实解析，充分邻近的自伴目标都由同一连通分量内的原始参数实现。使用分量开性和逆图目标开性。未把局部截面提升为整个空间上的解析选取。

## 机器复现

独立 WSL 工程只链接已固定版本的外部包。递归读取实际导入，重建 43 个 `Symmetric` 子模块、1 个导出入口和 9 个基础模块。按相对路径字符串升序连接小写 SHA-256、两个空格、从 `StructureCompetition/` 起的文件路径和 LF，53 个文件清单 SHA-256 为 `5489c188641da9d6d818ae63e2b7763b25b5ed96a18abe6de9491ee07bbe70bb`。构建结束再与工作树逐字节比对一致。

Lean 4.37.1 提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。依赖锁 SHA-256 为 `73f3652fd83cfbc77796adecb06d33d43b0cde2ef36cb9beff2ea9d7515b59c4`。使用单线程 `lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`，无警告。

- 498 个公开证明逐一打印公理，包含全部新增九项。每个新增证明均恰好使用 `propext`、`Classical.choice`、`Quot.sound`。另有一个由 `spare_pathConnected` 产生的私有辅助证明。
- `import all` 逐项审计 1458 条模块记录，含 1287 条定理记录。1457 个不同名字中有一对同名的 `rawOutputs.eq_1`，复核二者类型及值相同。初次收集脚本漏识别基础模块三个带尾撇号的字段名，修正私有解析器后重新核对全部打印行与 `collectAxioms`，结果一致，均属上述三公理子集。
- 52 个非入口模块逐个 `leanchecker -v` 重放。入口与子树同名，另由随 Lean 提供的 `LeanChecker` 模块以 `replayFromImports` 精确重放入口，全部通过。独立测试文件只导入 `StructureCompetition.Symmetric`，逐项重述上述九个目标，严格编译无警告。

此次为新增九项的数学复核和独立复现。此前其余 489 项随依赖重建和公理核验，未逐条重新撰写其数学审查。未改动待验源码。
