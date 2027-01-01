# 一个不限定典范平方的结论。另附交换型与不交换型的曲线积商

**主要手证结论在[第 130 份](./130-all-albanese-double.zh.md)。** 对光滑复射影一般型曲面 $Y$，假设 $p_g=q=2$，阿尔巴内塞映射满且次数二。在所有这样的 $Y$ 上，给出新超越部分到一张 K3 曲面的代数对应同构，且每张 $Y$ 的各次自积满足全部余维的有理霍奇猜想。[第 128–129 份](./128-mixed-cover.zh.md)和[第 131 份](./131-unmixed-source.zh.md)在曲线积的有限商上去掉了次数二要求。

| 笔记 | 内容 |
|---|---|
| [115](./115-seven-centre.zh.md) | $K^2=7$ 时分支上相邻两处三重 |
| [116](./116-cubic-pencil.zh.md) | 铅笔上的相切约束与纯三次方 |
| [117](./117-seven-binomial.zh.md) | 从曲面参数直接分离两条椭圆方向 |
| [118](./118-seven-four-sheets.zh.md) | 一份额外等源使反号部分落入可计算的四个商 |
| [119](./119-seven-partner.zh.md) | 对合商和交型倍率给出两条椭圆曲线 |
| [120](./120-trope-centre.zh.md) | $K^2=4$ 不可分解主极化的实际 Kummer 投影 |
| [121](./121-trope-k3.zh.md) | 交换两个平方根得到 $(2,3)$ 完全交，用实际二形式排除坏奇点 |
| [122](./122-grid-lattice.zh.md) | 九个普通二重点和三次面交格，传到全部特殊参数 |
| [123](./123-product-theta.zh.md) | 可分解主极化的三份平方根 |
| [124](./124-small-goursat.zh.md) | 低维非复乘一次结构不与无同态的任意阿贝尔簇耦合 |
| [125](./125-weil-four-mixed.zh.md) | 判别式一 Weil 型四维簇与一张任意阿贝尔曲面的全部混合幂 |
| [126](./126-degree-two-four.zh.md) | Floccari 交型范围内的 K3 与阿贝尔曲面混合，及 $K^2=4$ 的全部幂 |
| [127](./127-nine-parity.zh.md) | 孤立固定点、互不交的例外对与交数奇偶，排尽其他典范平方 |
| [128](./128-mixed-cover.zh.md) | 不假设群作用自由，由仅一份新二形式压缩剩余表示 |
| [129](./129-mixed-source.zh.md) | 包含四元数 Prym 的所有交换型商，来源只用一张阿贝尔曲面 |
| [130](./130-all-albanese-double.zh.md) | 接回前面各组，解决所有阿尔巴内塞次数二输入 |
| [131](./131-unmixed-source.zh.md) | 以已发表分类处理不交换型，连不同曲面的混合积也只需椭圆曲线 |

### 数学范围

这些结论直接构造了目标方向的代数对应。各自所有幂和不同成员的任意混合积有区别，后者只在所列的椭圆来源等情形给出。没有由这里推出其余任意阿尔巴内塞次数的所有曲面、一般 K3 曲面幂或一般有理霍奇猜想。

### 实际形式化范围

[TangentProof](./TangentProof/AUDIT.txt) 的 Lean 4.37.1 单线程零信任重编覆盖八个模块，二十五条声明仅依赖标准三公理的子集，检查十九条证明项依赖。逐模块回放及 fresh 总入口回放均通过。峰值提交内存为 3004 MiB。

* [TangentExchange](./TangentProof/TangentExchange.lean) 与 [TangentGrid](./TangentProof/TangentGrid.lean) 核验二面体交换的非零性与两式消元、六线分解所需恒等式。
* [TangentBlow](./TangentProof/TangentBlow.lean) 及 [TangentCover](./TangentProof/TangentCover.lean) 接受 Noether、双覆盖数值公式、二次维数下界、例外交数配对和典范解消下界为输入，推出四种可能的典范平方。
* [TangentBlocks](./TangentProof/TangentBlocks.lean)、[TangentList](./TangentProof/TangentList.lean) 及 [TangentOrder](./TangentProof/TangentOrder.lean) 在每一不可约表示的全纯重数至少为其维数及交换轨道公式下，核验活跃轨道的唯一性、非线性表示的维数和群阶限制。

这些模块未形式化构造给定输入的全部代数几何、K3 伙伴和霍奇猜想。
