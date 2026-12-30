# 可动中心的一枚行列式

[数学证明及精度公式](EXACT.md)给出两条精确等价和一条离散凸性定理。这里用 Lean 4.37.1 在一般微分整环和实际的截断幂级数环上验证。

## 主要入口

* [principal、simultaneous](KSFinalHdPrincipal.lean) 在含有理数且每个主理想受导子保持的整环上，证明 Taylor 序列的任意同阶 Hankel 子式都被首个子式整除。证明不假定先有递推。
* [vertical_preserves](KSFinalHdSeries.lean) 实际构造幂级数上逐系数作用的导子，并证明导子保持全部主理想。[jet_equivalence](KSFinalHdTower.lean) 由任意系数域导子和任意幂级数生成 Taylor 列后，在真实的 $K[[t]]/(t^{n+1})$ 内证明一枚行列式为零等价于全部同行数的子式为零，不损失一阶。
* [fit_test、exact_order_step、convex](KSFinalHdGrowth.lean) 给出首一递推模任意主理想存在的充要条件以及相邻三枚首个行列式的整除关系。[jet_recurrence、recurrence_budget、valuation_convex](KSFinalHdShape.lean) 给出截断环上的实际首一关系、所有精度的共同临界值及行列式消失阶的离散凸性。包括行列式恒为零的情形。

## 证明链

[末行展开](KSFinalHdTable.lean)产生一份未归一化的多项式。[余子式整除](KSFinalHdPivot.lean)使它可在原环中化成首一。[微分与下标移位](KSFinalHdShift.lean)给出[降次余项](KSFinalHdRemainder.lean)，[二重和交换](KSFinalHdCompression.lean)同时控制全部较低位置。由[主理想的逐行传播](KSFinalHdPrecision.lean)得到真正的同余关系。最后[展开余子式](KSFinalHdColumns.lean)，按[列下标总和下降](KSFinalHdLower.lean)实现任意子式的整除。反向[首一关系与精度的配对](KSFinalHdRecursion.lean)允许在下一次选取不同的递推。

## 回放

保留相邻 [RamifiedJet](../RamifiedJet/KSFinalRjBasic.lean) 中的截断环定义。按锁定的依赖版本运行

~~~text
python verify.py --packages /path/to/project/.lake/packages
~~~

[脚本](verify.py)在空临时目录以 --trust=0、-j1、-DwarningAsError=true 重编十四个数学模块、一个上游模块与一个审计入口。对[六十五项声明](KSFinalOneDetCheck.lean)只允许 propext、Classical.choice、Quot.sound，验证[五十六条实际证明项路径](PATHS.txt)，再以 leanchecker --fresh 回放审计入口。回执为 verified.txt。

## 边界

[数学证明](EXACT.md)第五节的整列对角化和维数公式是手证推论。[几何检验](../PolarBridge/SINGLERANK.md)中的实际 Chow 形式、常系数微分方程、相对循环、单值传递均为另行手证。本包没有将这些几何应用或一般有理霍奇猜想标为 Lean 已证。
