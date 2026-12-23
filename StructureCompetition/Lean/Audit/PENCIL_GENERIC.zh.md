# 第十章铅笔选择补篇十三　一般目标的个体下界六

承接[唯一原标记和整片空间的共同代价](PENCIL_UNIQUE.zh.md)。对照研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `PENCIL-SELECTION.md` 第 4 节，入口 `GenericSelection`。

## 一、结论

`generic_selection` 给出 43 个目标系数上的一个实多项式函数 \(g\)，其非零集开、稠密且具有满测度。`centeredFrom_spec` 用前 43 行与固定的 43、44 两行 \(0,1\) 表示每个中心首一实 44 次型。只要 \(g(Y_0,\ldots,Y_{42})\ne0\)，满足 `TailData` 但第一因子落在同次五门闭包中的实 \(d\) 只有有限个。于是对所有充分负的 \(d\)，同一弱解保有全部选择、分离和共同代价结论，而且第一因子已在该闭包外。

`OptimalPlane.robust` 对任意固定实系数范数给出 \(\varepsilon>0\)，使每个至多五门程序和其中每个次数至多 24 的读出 \(q\) 都满足 \(\|F-q\|\ge\varepsilon\)。中间寄存器仍然可以升次。`generic_individual_and_shared` 得到这个八维空间上单独精确、单独同次逼近的最坏代价均为六，而共同精确与共同闭包代价均为七。`individuallyClosed` 对每个目标独立量化一列实际读出及其程序，要求逐项系数收敛，且终究不超过该目标次数。

## 二、五门筛选

`recorded_history` 去掉没有增加方向的乘法，保留全部旧读出。若次数恰 24，因 \(2^4<24\)，有效历史长度恰为五。每步由实际两输入次数 \(a,b\) 和消元后新增的枢轴 \(z\) 决定。只在 \(a+b\) 已有时允许低于它的候选。每个前缀只要求当前最高枢轴乘剩下门数对应的二次幂至少为 24。`five_checked` 用 `decide +kernel` 证明在所有可达到终点的历史上
\[
 \mathrm{gateSpent}+\#\{\text{全部枢轴}\}\le24 .
\]
连首项和下一项都按自由读出收费。`known_size` 由代数独立拟阵秩给 25 项独立系数至少需 25 个实生成元，故 `five_dependent` 排除了全部独立点。

`five_image_iff` 比较 0 至 128 行的读出。24 以上的行需为零，给定程序的自动次数上界是 32。`five_independent` 给独立点满测度。实际像是实半代数集，内部为空，故 `five_polynomial` 给一个在其闭包上取零的非平凡实多项式。`first_closure` 用开放条件“第 24 行非零”把次数至多 24 的逼近送回恰 24 次的闭包。

## 三、第一因子的实开像

固定规范参数 \(d=-1/2\)，在 43 维源空间上直接证明投影 `firstMap` 的像包含一个实开集。另取有理见证
\[
 H=X^8+\tfrac12X^4,\quad L=X^4-\tfrac12 X^2,\quad C=\tfrac12 X^3,\quad b=\tfrac12.
\]
除固定参数外，只有槽 3、19、30 非零。此点余量为零。它只用于证明整份多项式映射的开像，应用于真实弱分解的余量非零条件仍由原规范化盒给出。`seed_first_monic` 在整个源空间证明第一因子首一、恰为 24 次且第 23 行为零。

在见证处只变槽 \(0,\ldots,6\) 与 \(15,\ldots,30\)，读 \(F\) 的 0 至 22 行。记此 23 维映射为 \(J\)。`FirstWeights` 给出单位 \(1/16\) 的预条件矩阵 \(B\)。由 `minor_valid` 的整数核验、原系数卷积及两个参数点之间的二阶余项上界，在半径 \(2^{-100}\) 的最大范数闭球内证明
\[
 \|B J(x)-B J(y)-(x-y)\|\le \tfrac14\|x-y\|.
\]
`FirstError.fill` 对 \(x\mapsto x-B(J(x)-J(0))+u\) 作压缩映射，\(\|u\|\le2^{-101}\)。得到的像包含球，先推出 \(B\) 满射，进而单射。由连续性恢复 \(J(0)\) 的一个开邻域。此证不需要原稿另一见证的行列式值。

`normalFive` 对首项非零向量先首一化再平移居中，取前 23 行，在此域连续。因此实开像还原为 25 行空间内有内点的一族。可固定一组非零输出倍数及平移，使 `five_polynomial` 给出的多项式拉回 43 维参数后在某点非零。`changeFive_closed` 保证所有五门闭包内的第一因子在这些变换后仍在闭包。`first_exception` 因而给一个非平凡源多项式 \(L\)，把所有这类第一因子包含在其零集内。

## 四、从源例外到有限多个参数

令 \(B_0\) 为原单项式解参数开盒。`semi_exceptionalSeeds` 对集合
\[
 \{\,\mathrm{seedMap}(z)\mid z\in B_0,\ L(z)=0\,\}
\]
使用实存在量词消去。若此像有内点，由 `seedMap` 连续且在开盒单射，其开盒内原像含非空开集，强制 \(L\) 在上面恒为零。矛盾。再次应用 `thin_zero` 得非平凡目标多项式 \(g\)。

对 \(y=(Y_0,\ldots,Y_{42})\)，只要 \(g(y)\ne0\)，一元多项式
\[
   p(t)=g\big((y_i t^{44-i})_{0\le i\le42}\big)
\]
在 \(t=1\) 非零。若复原后的第一因子落入五门闭包，`scaleFive_closed` 对整个程序作反向缩放，规范化第一因子也在闭包内。于是 \(p((\sqrt{-2d})^{-1})=0\)。这个非零实多项式只有有限个根，按 \(d=-1/(2t^2)\) 还原即得有限例外。`five_exceptions_finite`、`exclude_five_tail` 保留对每个一般目标的整个充分负尾段。没有给所有一般目标共用一个数值阈值。

## 五、作者复验

以已核验 332 源为基线，分 7、10 两批，只对字节一致的先前源复用制品。新增 17 项以 Lean 4.37.1 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 单线程复编，逐项加锁 `leanchecker -v`。公共导入具名证明共 1,977 项，新增 76。全导入 5,408 个互异常量，含 3,518 个定理常量。`collectAxioms` 与 `#print axioms` 逐条核对。502 项无公理，269 项仅 `propext`，29 项仅 `propext` 与 `Quot.sound`，21 项仅 `propext` 与 `Classical.choice`，4,587 项依赖三项标准公理。

按 `StructureCompetition/PencilSelection/` 起算的相对完整路径排序，新增 17 源清单 SHA-256 为 `513202fd35f51ca45025eac5654d8548c3b8c7aae4af68e9cd86531157f33db0`，全部 349 源为 `1595631c77454fd4df4c86b85aacc3b8a4ddfdea8085959db89c85f2011502bc`。

```text
ExceptionalSeeds FirstDot FirstException FirstMatrix FirstSection FirstSlots FirstWeights
FiveFilter FiveImage FiveNormal FiveParameters FiveTail FiveTransform GenericSelection
IndividualCosts IndividualGap OpenFromError
```
