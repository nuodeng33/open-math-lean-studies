# 四次曲面的直线提升方程和八档分歧的内在误差

[几何手证](../PolarBridge/QUARTIC-JET.md)从一张四次 K3 出发，构造同时检验 $D$ 个有效曲线标签和一枚变化的霍奇类的三维簇族。本包形式化其中可从多项式、整除和拓扑最小值直接核验的部分。全部结论均在 `KSFinal.QuarticJet` 下。

## 到底从哪一步开始

[原方程](KSFinalQjEquation.lean)为
$$
       F_H(u,X,Y,Z,W)=XZ^3+X^3Z+YW^3+Y^3W+uXYZW+u^H Z^2 W^2 .
$$
取直线图 $X=bZ+cW,Y=dZ+eW$。在交换环中，若 $b,c,d,e$ 都幂零，把这条直线代入后恒等于零的充要条件是 $u^H=0$，且这时直线上的四个系数都被迫为零。这里代入后核验的是多项式恒等式。没有用有限点测试冒充恒等式。

* [expand_line](KSFinalQjEquation.lean) 展开， [read_line 和 vanish_line](KSFinalQjRead.lean) 双向检查全部五个系数。
* [nil_cubic、nil_pair](KSFinalQjNil.lean) 在有零因子的交换环上使用幂零性。[unique_lift、exact_order](KSFinalQjCriterion.lean) 给出原图内完整充要条件。
* [smooth_block](KSFinalQjJacobian.lean) 检查特征零域上每一个二元块的两个偏导同时为零的唯一可能。[variation](KSFinalQjVariation.lean) 展开一阶变化。[no_change](KSFinalQjTransverse.lean) 中 $\epsilon\ne0,\epsilon^2=0,H\ge2$。沿 $(X,Y,Z,W)=(T,1,T,1)$ 代入，任何一阶线性坐标变换限制到此处都是四个一次式修正。改变后的 $T^2$ 系数恒为 $\epsilon$，未变方程的任意标量倍在此处仍为零。
* [vertical、horizontal](KSFinalQjJet.lean) 在 $K[[t]]/(t^{q+1})$ 中检验 $u=t^e$。排除原图直线的提升恰要求 $eH\le q$。在此条件下，另一方程 $(z-\beta)^a=u$ 有解恰要求 $a\mid e$。

## 与专著的连接

[allowed、exact_table、intrinsic_gap](KSFinalQjReadout.lean) 直接以四次方程的直线提升和八份平移后的幂根方程定义覆盖。按[八阶表的读数方法](../RamifiedEight/README.md)允许复振幅，选择 $j$ 条分歧时两套内在最小误差均为零或一。零误差的最小截断阶数在 $j=1,2,3,\ge4$ 依次为 $840H,35H,24H,8H$。

[quartic_missed](KSFinalQjAll.lean) 回到 $H=64$，把能否达到零误差定义为存在连续满射表示、相应分支策略非空、最坏误差为零。稳健分支和稳定核两种定义都给出 $(3,1536)$ 这个不可能由非负线性权重选中的帕累托点。证明实调用专著的 `StructureCompetition.theorem1_simultaneous_minimum`，并从两侧读回[真实截断环](../RamifiedJet/README.md)上的方程。

## 尚需几何输入

没有形式化相对 Hilbert 概形、指数序列、GAGA、Hodge 滤过、沿图吹起、各标签全体曲线代表的分类，以及通过几何坐标变换把一般问题落到这些方程的论证。这些环节仍是[独立手证](../PolarBridge/QUARTIC-JET.md)。本包未假设一般的霍奇猜想，也没有证明它。

## 回放

在本目录运行 `python -B verify.py`。可指定 `--packages`、`--repo` 和 `--sources`。读专著仓库 `fe18309ba63388af480aa1ebd3190139ce9bdd05` 的九个 Lean 模块，Support 三个、Turn 一个、RamifiedJet 十个、RamifiedEight 十个以及本层十个证明模块和一个审计模块，共重编 44 个模块。Lean 4.37.1 单线程 `--trust=0`，警告视为错误。检查 43 个声明，允许公理仅 `propext`、`Classical.choice`、`Quot.sound`。[观察器](PATHS.txt) 验证 85 条证明项路径，再运行 `leanchecker --fresh KSFinalQuarticJetCheck`。见[核验记录](verified.txt)。
