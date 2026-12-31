# 一般纤维不连通时的特征计算和三域立方体的内核核验

[Sheets](./Sheets/) 核验了[十二次不连通铅笔](./39-disconnected.md)中容易误计的次数。还检查了[三域拼合](./40-three-fields.md)的整数算式及[二十四次](./41-six.md)的分歧权。

## 一　限制到一张分支是同构

给任意域 $K$、向量空间 $V$、线性算子 $T$ 及正整数 $m$，令 $S$ 在 $V^m$ 上作用为
$$
                  S(x_0,\ldots,x_{m-1})=
                        (x_1,\ldots,x_{m-1},Tx_0).
$$
任取标量 $a$，限制到第一张分支给出
$$
                   \ker(S-a)\simeq\ker(T-a^m).
$$
逆为 $v\mapsto(v,av,\ldots,a^{m-1}v)$。这是[FullTurn](./Sheets/FullTurn.lean)中 **restrict** 的实际线性等价，不假设算子已对角化。若 $T=1$ 且 $a$ 为 $n$ 次本原根，$m<n$，则左边消失，见 **topZero**。这是连通分支的循环移位在零次、顶次上的情形。

[ResidueSheets](./Sheets/ResidueSheets.lean) 先证明由 $(2,0),(0,2),(1,11)$ 生成的模十二位置，恰为两个分量奇偶相同的位置。再核对合并后的五权除二、辅助标号、四个原始单位处的行列式和极端纯型。**transfer** 把 $m=2$ 的线性结论实际接到这些标号及三次读数上。几何中仍须先识别分支、甲板及 $T$，不能从线性定理反推曲线的拓扑。

## 二　立方体和辅助权表

[CubeParity](./Sheets/CubeParity.lean) 的十二条有向位置按三个方向分组，函数值允许任意整数。各顶点入射边总和为偶，且第一方向原点边为偶时，**decompose** 给出三张外侧面和一张原点面的具体系数。**outer、oneFace** 检查何时只用三张外侧面就足够。[QuadraticBridge](./Sheets/QuadraticBridge.lean) 检查翻面和整椭圆线变换的恒等式，以及二、三、五的相关模算式。立方体上的符号来源和哪些边能由几何配对，仍由手证负责。[五点族](./42-quintic.md) 另给了最后一张面所需的实际输入。

[TwentyFour](./Sheets/TwentyFour.lean) 核对权 $(1,5,3,15)$ 的双换位及第二份七次重标、余数和、极端型别和修正行列式的型别。没有以数表代替三处的整格论证。

本次[核验记录](./Sheets/AUDIT.txt)为 Lean 4.37.1 单线程零信任构建。六个本地模块、32 条声明的公理审计、25 条[证明项路径](./Sheets/PATHS.txt)、本地模块重放及 SheetsAudit 的 fresh 重放均通过。公理均限制在 propext、Classical.choice、Quot.sound。路径读取还经过线性等价 **restrict** 的定义体及内部证明。使用[脚本](./Sheets/verify.py)的 --packages 选项可指定固定版依赖目录。

本次没有将 Leray 过滤、杯积、实际曲线对应、辅助 CM 周期或霍奇结论接入 Lean。它是上列线性代数和算术命题的独立核验。
