# 从高维支撑直接取回原簇上的有界次数代数循环

固定任意光滑复射影簇 $X$，不预设任何霍奇猜想。取相对于 $X$ 非常一般的一条椭圆曲线 $E$，可在同一个 $E$ 的任意幂上使用下列结论。

设 $Z\subset X\times E^m$ 为一份纯余维 $c$ 的支撑。把全部被它支撑的 $j+m$ 次类投到 $H^j(X)\otimes\operatorname{Sym}^m H^1(E)$，取出右侧的全部系数。这些系数在 $X$ 上可用**同一份**纯余维 $c$ 支撑 $B$ 供给，$B$ 的次数不超过 $Z$ 在 $E^m$ 一般纤维上的次数。$j=2c$ 时，它们都由这份清单中的有理代数类生成。还可以保留一般纤维的有效上同调类。

* [有限方程如何控制所有环面相位](./01-limit.md)
* [特殊纤维的乘积结构与次数](./02-budget.md)
* [全部椭圆曲线幂的预算等式](./03-elliptic.md)
* [广义支撑缺失精确乘 $4^m$](./04-deficit.md)
* [从一份支撑取出全部系数](./05-trace.md)
* [非常一般的四次 K3 和高次超曲面](./06-hypersurfaces.md)
* [所有可共同承载的子空间与特殊周期反例](./07-menu.md)
* [保留有效类及极射线](./08-face.md)
* [单值群和超曲面对称无迹分量](./09-monodromy.md)
* [平滑特化，只需一份非零全纯方向](./10-specialize.md)
* [一般曲线、超椭圆曲线及雅可比和主极化阿贝尔簇](./11-jacobians.md)
* [没有固定分量的移动支撑及半数恢复](./12-moving.md)
* [普通与广义缺失的不同放大率](./13-growth.md)

本组构造从给定高维支撑出发，没有从抽象 Hodge 条件无条件造出每一个所需的初始支撑。几何过滤的函子性可与 [Arapura–Kang](https://arxiv.org/abs/math/0501347) 比较。未宣称已排查全部先行文献。

## Lean 边界

* [不同整数权](./KSFinalSlBase.lean)、[公共半径](./KSFinalSlRadius.lean)、[正则参数下的首项](./KSFinalSlInitial.lean)、[单项式代换](./KSFinalSlUniform.lean)和[环面](./KSFinalSlCubic.lean)处理一份有限代数关系表。对全部位置可取 $t=s^{B^m}$、$x_i=s^{B^i}z_i$，其中 $0\le i<m$。
* [超越次数](./KSFinalSlDimension.lean)、[单图](./KSFinalSlEndpoint.lean)与[公共投影端点](./KSFinalSlProjection.lean)证明在给定的有限关系、正则参数及特化映射条件下，同一幂次选择迫使投影函数域超越次数不超过指定值。特殊分量的更大函数域可任意扩张，未把环面自由度算进目标。
* [对角算子](./KSFinalSlDiagonal.lean)和[普通对称幂](./KSFinalSlSym.lean)处理特征坐标与升降算子的分离。[次数比较](./KSFinalSlFibers.lean)、[有理有效锥](./KSFinalSlFace.lean)及[共同有效分解](./KSFinalSlJoint.lean)核验相应的线性部分。
* 参数族的铺开、构造所需关系表、支撑的实际几何来源、平坦次数、周期积分、单值作用及上同调转移仍为手证。

运行 `python verify.py --packages /path/to/.lake/packages`。使用 Lean 4.37.1、`--trust=0 -j1 -DwarningAsError=true` 和 `leanchecker --fresh`。见[公理清单](./KSFinalSupportLimitCheck.lean)、[证明项路径](./PATHS.txt)及[回放记录](./verified.txt)。
