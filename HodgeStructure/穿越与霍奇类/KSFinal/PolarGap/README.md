# 从局部通过的位置算出两侧端点和统一次数界

对应[逐阶线性比较的手证](../PolarBridge/WIDTH.md)。这里形式化的是整数位置、两条非降秩函数、消失区间和最优值的比较。前提中的投影秩、跨距足够时的劈裂，以及由向量丛和射影映射提供两向输入，仍由几何手证负责。这不是对一般霍奇猜想的形式化。

## 可复用的检验

设整数位置上有两个非降自然数值函数 $l(t),r(t)$。前者从零达到某个正数 $s$，后者受
$$
                           r(t)\le D l(t)\le r(t+c)
$$
控制。每段 $g+1$ 个连续整数中有一个通过位置。如果两个通过位置相隔至少 $w$ 且 $r$ 值相同，要求这个值只能是零或 $Ds$。那么从任何 $0<l(t)<s$ 的位置出发，向右移动 $c+w+2g$ 步后 $l$ 必严格增加。因而存在两个通过位置，分别达到 $r=0$ 和 $r=Ds$，其距离至多
$$
                          s(c+w+2g)+1.
$$
这个界不依赖放大倍数 $D$。对 $c=43,w=1848$，若由端点 $u,v$ 得到的次数为 $s(42+v-u)+1$，且 $s\le R$，便有 $2R^2g+1891R^2+43R+1$ 的上界。反向的两端消失给连续失败长度上界 $43b+41$。

## Lean 入口

均在 `KSFinal.PolarGap` 内。

* [Profile、sandwich、jumps](KSFinalPgProfile.lean) 给出局部假设与强制增长。
* [progress、span_upper](KSFinalPgReach.lean) 和 [bracket](KSFinalPgEnds.lean) 给出两端点。
* [degree、failure](KSFinalPgCost.lean) 导出次数上界和逆向所需的长区间。
* [sparse_of_tails、hidden_middle](KSFinalPgTails.lean) 检查生成端的两侧消失与中间次数占满的区别。
* [Comparison、minima、obstruction](KSFinalPgCompare.lean) 给出明确的两向几何接口与各阶的最优值比较。
* [bounded、long_runs、size_control](KSFinalPgUniform.lean) 分别导出统一有界性、无界增长时每份代表必须具备的长区间，以及秩允许变化时的代价控制。

## 回放

在本目录运行 `python -B verify.py`，可用 `--packages` 指定数学库依赖目录。Lean 4.37.1 单线程 `--trust=0`，警告视为错误。重编七个证明模块和一个审计模块，检查 39 个声明，允许公理仅 `propext`、`Classical.choice`、`Quot.sound`。[只读观察器](PATHS.txt)检查 72 条证明路径，再用 `leanchecker --fresh KSFinalPolarGapCheck` 回放。见[核验记录](verified.txt)。
