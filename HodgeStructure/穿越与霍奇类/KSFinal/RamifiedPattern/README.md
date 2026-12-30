# 同一组方程、任意长的共同初段与所有有限覆盖表

[几何构造](../PolarBridge/FIXED.md)把所有给定大小的零一表放进同一个二参数光滑射影三维簇族。本包自那些明确的多项式方程开始，处理不能当作整环的实际截断、全部表的共同插值，以及专著的两个内在最小值。几何构造及有符号费用的应用仍是手证。

## 最终定理

[universal](KSFinalRpUniversal.lean) 对任意特征零域 $K$、$n>0$、任意列数 $m$ 和预定初段阶数 $r$，构造同一份正整数 $N,H$，$H=2N$，以及两套单射，把表 $A$ 编号为 $l(A)\in K$，把列 $j$ 编号为 $\beta_j\in K$。选择的方程不依赖于待恢复的那张表。只把第二个底坐标限制到 $v=l(A)u^{r+1}$，所有这些弧模 $u^{r+1}$ 都相同。

对第 $i$ 个标签，选择 $u=t^e$ 并截到 $q$ 阶。检验要求 $e>0$，[指定四次式上的直线](../QuarticJet/KSFinalQjCriterion.lean) 没有提升，并且公共多项式的第 $i$ 个方程有解。对 $q\le2mH$，可用的标签恰好是下列各项同时满足时的 $A_j$
$$
                       e=m+j,\qquad eH\le q,\qquad 1\le j\le m .
$$
若无此列，输出空集。Lean 的列号从零开始，所以 `period j` 写成 $m+j+1$。

在对应坐标上允许任意复振幅，其余为零。测试所有单位坐标方向，用无穷范数。对 $k\ge1$，可选 $k$ 个参数的最小最坏误差、稳健分支与稳定核分支在全部连续满射表示下的两份最小值，三者均等于
$$
  \begin{cases}
    0 & \text{存在至多 } k \text{ 个满足 } (m+j)H\le q\text{ 的列覆盖全部标签},\\
    1 & \text{否则}.
  \end{cases}
$$
两种分支比较均要求相应策略空间非空。原关联空间中两套策略都有元素。这条定理允许任意表，包括空行或重复列。它没有断言有限窗口外的其他分歧仍保持这一表。

## 核心依赖

* [mismatch、product_divides](KSFinalRpProduct.lean) 通过幂级数阶数证明，若两个因子都不能消掉指定首项，它们的乘积没有足够阶数在截断环里成为零。
* [jet_local、apart](KSFinalRpLocal.lean) 与 [separate](KSFinalRpSeparate.lean) 从局部环中根的分离证明，不同中心的乘积只能在其中一个中心成为零。
* [good_order、period_exact](KSFinalRpPeriods.lean) 和 [piece_root](KSFinalRpPiece.lean) 区分活跃与不活跃的根。选 $N$ 时只需阶乘的一个倍数加一。
* [row_root、active_iff](KSFinalRpRow.lean) 在同一截断上合并所有中心与真正的四次式提升排除条件。[coverage](KSFinalRpSelect.lean) 从幂根检验双向恢复有限表的覆盖要求。
* [column、joint、on_curve](KSFinalRpInterpolate.lean) 用 Lagrange 插值及高阶的整数幂把全部参数写成同一组无分母多项式。[common_row](KSFinalRpCommon.lean) 按输入弧恢复每个多项式。
* [same_jet、read_cell](KSFinalRpRead.lean) 检查共同的前段与逐格读数。[read_support、intrinsic](KSFinalRpBook.lean) 处理全部列以及各个合法预算。其调用经 [TurnBook](../../Turn/TurnBook.lean) 和 [SupportMenu](../../Support/SupportMenu.lean)，实际到达 `StructureCompetition.theorem1_simultaneous_minimum`。

## 回放

在本目录运行 `python -B verify.py`。可指定 `--packages`、`--repo` 和 `--sources`。读专著仓库 `fe18309ba63388af480aa1ebd3190139ce9bdd05` 的九个 Lean 模块，Support 三个、Turn 一个、RamifiedJet 两个、QuarticJet 四个及本层十二个证明模块和一个审计模块，共 32 个模块。Lean 4.37.1 单线程 `--trust=0`，警告视为错误。检查 54 个声明，只允许 `propext`、`Classical.choice`、`Quot.sound`。[观察器](PATHS.txt) 检查 92 条证明项路径，再由 `leanchecker --fresh KSFinalRamifiedPatternCheck` 回放。见[核验记录](verified.txt)。
