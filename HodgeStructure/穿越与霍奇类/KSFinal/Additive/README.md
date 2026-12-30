# 共同下界的误差恰是重复请求的最大平均节省上确界

**范围。** 本目录是交换群上的证明。分离部分是经典加法夹逼原理在可重复代价关系上的形式，参考 [Nikodem 等，第四节第一小节，推论 2、4 及 Kaufman 的结论](https://matwbn.icm.edu.pl/ksiazki/apm/apm72/apm7232.pdf#page=6)。不主张首次发现这一分离定理。这里直接给出不依赖有限维、有限策略或线性规划求解器的 Lean 证明，并标明如何把它用于具体的整数优化问题。

设 $G$ 为任意交换群，$C(x,c)$ 表示以实数费用 $c$ 可实现 $x$。假设零元可以免费实现、两次实现可以连同费用相加，且群中每个元素至少有一种实现。同一对象可以有很多种实现。给任意多的请求 $(x_i,b_i)$，其中 $b_i$ 是希望给出的下界值。一份全局证书是加法映射 $p:G\to\mathbb R$，对所有 $C(x,c)$ 都有 $p(x)\le c$。

## 存在性与最优值

一份全局证书满足 $p(x_i)\ge b_i-\varepsilon$ 对所有 $i$ 成立，充要条件为对每个允许重复的有限多重集 $I$ 和每个 $C(\sum_{i\in I}x_i,c)$ 都有
$$
                    \sum_{i\in I} b_i-c\le |I|\varepsilon .       \tag{1}
$$
包括空批次。若总有一份证书能在某个统一有限误差下完成全部非空请求族，最低误差便恰是
$$
              \min_p\sup_i(b_i-p(x_i))
                 =\sup_{I\ne\varnothing,\ C(\sum_{i\in I}x_i,c)}
                    \frac{\sum_{i\in I} b_i-c}{|I|}.               \tag{2}
$$
在请求非空、费用非负、$b_i$ 有统一上界时，零证书已给出所需起点。左侧最优值可以取到，右侧不保证由某个有限批次取到。这里允许统一误差为任意实数。若 $b_i$ 取实际最低费用且可达到，单次请求立即保证该值非负。Lean 将左侧写成可行误差集合中的最小元素，避免对某些没有统一有限误差的证书取实值上确界。

**重复不能漏掉。** 取 $G=\mathbb Z$，最低费用为 $\lceil |x|/2\rceil$，可用费用取所有不低于此值的整数。只有请求 $(1,1)$ 时，不允许重复就看不到节省。取两份便得到平均节省 $1/2$，而 $p(x)=x/2$ 实现最佳误差。更一般地，若最低费用在每个整数乘法上齐次，仍应单独检验不同请求之间的联合相容性。

## 证明思路

将同一批请求与任一实际实现比较。把所有
$$
          \left(\sum_{i\in I}x_i-y,\ \sum_{i\in I}(b_i-\varepsilon)-c\right),
           \qquad C(y,c)
$$
收集到 $G\times\mathbb R$ 中。所得集合闭于加法，每个群元素上都有点。式 (1) 正好排除了群坐标为零、费用坐标为正的点。

将这类安全集合扩到极大。若一点及其相反点都不能加入，各自添加非负整数倍后必能制造一个违例。将两个违例交叉整数倍相加，新增点全部抵消，于是原集合已有违例。故每一点与相反点中至少一个在极大集合中。

现在取每个群元素上费用坐标的上确界。相反元素上已有的任一点给出有限上界。加法封闭给出超可加性，正反两点至少取一保证相反元素处的读数正好变号，因而读数可加。空请求与单次请求分别给出全局有效性和所有要求的下界。将 $\varepsilon$ 取右侧的上确界就得式 (2)。

## 核验

`KSFinal.AdditiveCost` 中的 [additive_iff](KSFinalAdBound.lean)、[certificate](KSFinalAdExistence.lean)、[loss](KSFinalAdLoss.lean)、[optimum 和 auto_optimum](KSFinalAdOptimum.lean) 给出上述结论。Zorn 引理用于存在性，未声称能高效计算最佳证书。

在本目录运行 `python -B verify.py`，可用 `--packages` 指定预编译的固定依赖。Lean 4.37.1 单线程 `--trust=0`，警告视为错误。重编七个证明模块及一个公理审计模块，逐一检查 44 个声明，允许公理仅 `propext`、`Classical.choice`、`Quot.sound`。独立只读[观察器](PATHS.txt)核对 47 条证明路径，再由 `leanchecker --fresh KSFinalAdditiveCheck` 回放。见[核验记录](verified.txt)。
