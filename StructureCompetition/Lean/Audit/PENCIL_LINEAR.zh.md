# 第十章铅笔选择补篇九　主图与完整七门误差的线性比较

承接[七门筛选与固定目标罚项](PENCIL_FLAG.zh.md)。固定研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322`，对应 `SEVEN-COMPETITION.md` 第 1 节的锥比较及 `PAIR-OBSTRUCTION.md` 第 6 节式 (10) 后的上界。

## 与多项式无关的半径

`testSpace E d` 是仿射函数空间的 \(d\) 次乘积张成，允许常数一。它有限维，成员均为次数至多 \(d\) 的实多项式函数。每个多项式属于某个这样的空间，映射 \(x\mapsto a+t x\) 的拉回保持同一个空间。`radius_by_degree` 在固定有限维实赋范空间及固定次数上给出
\[
 \exists b\in(0,1/2]\quad
 \forall\,0\ne f\in\text{testSpace}(E,d)\quad\forall a\in E,\ t>0\quad
 \exists x,\quad \|x-a\|<t/2,\quad
  f(y)\ne0\quad(\|y-x\|<tb).
\]
在多项式**函数**空间取一组基，按该基坐标归一化。每个非零函数在半径 \(1/2\) 的开球中有非零点，因为其零集为零测集。求值对系数和点联合连续，故在该系数向量的邻域内共用一个非零球。对坐标单位球面作紧归纳，两个邻域的统一半径取较小者，得到正的共同半径。再拉回 \(x\mapsto a+t x\)。这条证明以紧性给出原稿所需的一致性，无需选择具体插值网格。

## 从例外集合到误差比较

`cone_estimate` 的量词次序是先给定空间与次数，再选 \(C>0\)，最后任取 \(B\subseteq A\)，其中 \(0\in\overline B\)，\(A\) 对非零倍乘封闭。设 \(e\ge0\) 在单位球面上逐点控制到 \(A\) 的距离，且 \(A\setminus B\) 位于某个上述非零 \(f\) 的零集中。则对任意单位 \(v\)，
\[
 \operatorname{dist}(v,A)\le\operatorname{dist}(v,B)\le C e.
\]
令 \(t=\operatorname{dist}(v,B)\le1\)。若 \(t>0\)，在 \(v\) 附近取上一节的 \(x\)。以 \(x\) 为心、半径 \(tb\) 的开球不交 \(B\)，也不交例外零集，故不交 \(A\)。又 \(0<\|x\|\le2\)，由归一化和锥性质得 \(tb\le\operatorname{dist}(x,A)\le2e\)。可取 \(C=2/b\)，与待比较的两个误差值无关。

`seven_test` 将上一批的例外多项式放入固定次数空间。`chart_bound` 对任何适用于该次数的常数给出
\[
 E_7\le E_*\le C E_7.
\]
此处 \(A\) 是七门同次实际输出，\(B\) 是双标记检验通过的实际输出，距离按 45 维目标空间计算。`full_distance` 与 `guarded_distance` 将它们分别等同于 65 行环境中的全模型闭包和主图闭包距离。

`pair_penalty` 汇总式 (8)–(10)。对所有保留通过检验的双标记对的限制 \(R\)，变动目标罚项下确界在球面上的最大值 `movingError R` 等于 \(E_*\)，且上述线性比较常数可共用。固定目标罚项取本质上确界，仅断言 \(E_7\) 是其下界及两者同时为零。没有把线性上界扩展到固定目标罚项，也没有判定 \(E_7\) 的值。

## 作者核验

以 236 源为基线，新目录只复用逐源匹配的旧制品。新增 `ChartEstimate ConeEstimate ConeGap PairPenalty ScaledHole TestCoordinates TestHole TestSpace` 八项逐源单线程严格编译及逐模块加锁重放。工具链沿用 Lean 4.37.1 及 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`，入口为 `FiniteCover`、`PairPenalty`。公共具名证明 1,457 项，增加 33 项。全导入 3,684 个互异常量含 2,482 条定理常量。逐条 `collectAxioms` 与 `#print axioms` 结果一致。159 项无公理、168 项仅 `propext`、18 项仅 `propext` 与 `Quot.sound`、2 项仅 `propext` 与 `Classical.choice`、3,337 项依赖三项标准公理。

从 `StructureCompetition/PencilSelection/` 起算，按相对完整路径排序，八份新增源的清单 SHA-256 为 `bea5d7628e9e572131c6746091cb06af6f59c3519cd94e4c33bb58c6be480832`，244 源合计为 `933b4da591052800832f16d4836b852021286c31715870609d1c3b9bb394736e`。
