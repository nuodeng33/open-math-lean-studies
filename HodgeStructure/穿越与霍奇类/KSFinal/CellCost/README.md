# 同一组有向次数，同时实现所有单调代价的最小值

[二幂角色分拆](../Dyadic/README.md)判定一个多重集能否由相反对、标准四项及删除相反对得到。本页固定这组操作，求出每个四项正反两向的**全部可行使用次数**。一个静态读数给出它们的共同最小向量。允许任意多的辅助相反对，也无法避开其中任一正项。

这里用的是 Aoki 的二标准四项，合并和去配对沿用 Ran、Shioda 的角色运算。见 [Aoki，1987，定理 1-2、1-4 与注 2-2](https://projecteuclid.org/journals/journal-of-the-mathematical-society-of-japan/volume-39/issue-3/Some-new-algebraic-cycles-on-Fermat-varieties/10.2969/jmsj/03930385.pdf#page=4)。本页计的是各标准四项被用作输入的次数。几何上一次四项输入来自一个 Fermat 曲面上的代数类。若把该曲面上任意一条 Hodge 角色都算成一次输入，准许的操作会增多，本页的下界不自动适用于这种口径。若允许任意代数对应，更须另证下界。

## 1. 全部可行次数

设 $a\ge0,\ h=2^a,\ M=4h$。除唯一自对偶的 $M/2$ 外，所有非零剩余类唯一写成
$$
          \pm 2^{a-e}5^j,\qquad 0\le e\le a,\quad 0\le j<2^e.
$$
每个内部位置 $i=(e,j)$，其中 $e<a$，有一份正向四项。它取两个正向子节点 $(e+1,j),(e+1,j+2^e)$、一个负向父节点 $(e,j)$，以及 $M/2$。反向四项逐项变号。允许添加与删除相反对，允许合并及重排。阶四的两个子节点若合到阶二，只得到两份相反对，此时不另收四项费用。

给定一列合法字 $S$，长度偶数，指标和为零模 $M$。记 $y_{e,j}$ 为正向字数减负向字数，定义
$$
                   f_{e,j}=-\sum_{r=0}^e y_{r,\,j\bmod 2^r}.
$$
记 $f^+=\max(f,0), f^-=\max(-f,0)$，逐位置取值。若某个奇整数 $v$ 使 $\sum_{x\in S}\{vx/M\}\ne |S|/2$，则没有合法构造。若每个奇整数都通过，**正向和反向用量 $(p,q)$ 的全集**便是
$$
            \bigl\{(f^++r,f^-+r): r\in\mathbb N^{h-1}\bigr\}.             \tag{1}
$$

理由如下。

* 相反对在每个读数上都是零。一个正向四项在自身位置读为一，在更低级别尚不可见，在更高级别只有一条子分支与父项相消。故每条构造必有 $p-q=f$。任意多次辅助消去都保持这个结论。
* 把任意操作序列中所有被删的相反对收集到左边，所有自行补入的相反对收集到右边。这得到两边均为非负多重集的真正等式。反过来，先拼右边再删左边的辅助对，便得到逐步合法的构造。旧判据中的形式辅助字即使有越界项，也可在等式两边同时滤掉。新的构造每步只使用模 $M$ 的实际角色。
* 同一位置的正反四项配在一起恰是四份相反对。因而可以逐位置无损地删去或补入任意数量的这种冗余。结合[二幂情形的存在判据](../Dyadic/KSFinalDyHodge.lean)得式 (1)。

特别地，若只报总次数向量 $v=p+q$，它的全部可能恰为 $|f|+2r$。若 $v$ 是上限，存在合法构造当且仅当读数检验通过且 $|f|\le v$。最小向量不依赖于采用的费用函数。对任意取值于预序集的单调函数 $F$，同一个构造都取到最小值 $F(f^+,f^-)$。当每个位置两种方向同价且费用为非负有理数 $w_i$ 时，最小费用为 $\sum_i w_i|f_i|$。存在零价位置时，费用最小的用量向量可以不唯一。

## 2. 一个尖锐的长度约束

令 $C=\sum_{e<a,j}|f_{e,j}|$。把同一公式延续到叶层，所有合法构造在该层均给出 $f_{a,j}=0$。令 $u_{e,j}$ 为上一层父位置的 $f$，根处取零。每个节点均有
$$
       g_{e,j}=|f_{e,j}|+|y_{e,j}|-|u_{e,j}|\ge0,
       \qquad 2|f_{e,j}|\le2|u_{e,j}|+g_{e,j}.
$$
第一式来自 $f=u-y$。每个内部节点恰有两个孩子。对全树求和，再沿任一路径应用第二式，得到
$$
       \sum_{e\le a,j}|y_{e,j}|=C+\sum g_{e,j},\qquad
       C+2|f_i|\le\sum|y_{e,j}|\le |S|.
$$
特别地，$C>0$ 时 $C\le |S|-2$。把逐位置不等式相加又得
$$
                         (h+1)C\le(h-1)|S|.
$$
第二个系数不可提高。把下面一例取两份，删去唯一一对自对偶字，长度成为 $2(h+1)$，费用恰为 $2(h-1)$。

## 3. 逼出每个内部位置

当 $a\ge1$ 时取
$$
               S=(-2^a,\ 5^0,5^1,\ldots,5^{h-1},\ M/2).
$$
该列通过全部共轭检验，每个内部位置的 $f_i=1$。因此**每个**正向四项都必须用到，允许所有辅助相反对也不例外。共同最小向量是在每个位置正向用一次，反向用零次。长度为 $h+2$，最少使用 $h-1$ 份标准四项。上一节的两份相加只需用到 $f$ 的可加性及相反对读数为零。

## 4. Lean 入口与范围

全部入口在 `KSFinal.CellCost` 内。核心证明没有预设分拆程序。

| 结论 | Lean 入口 |
|---|---|
| 单四项正交读数 | [gate_flux](KSFinalCcFlux.lean) |
| 仅用合法辅助字，逐步操作与多重集等式等价 | [Run](KSFinalCcRun.lean)、[run_iff_plan、live_run](KSFinalCcRealize.lean) |
| 全部有向、无向次数及逐项预算 | [exact_runs](KSFinalCcCanonical.lean)、[unsigned、budget](KSFinalCcProfile.lean) |
| 同时实现每个单调费用的最小值 | [optimum、weighted](KSFinalCcMonotone.lean) |
| 按层求和，路径下界和长度约束 | [telescope](KSFinalCcLayer.lean)、[peak](KSFinalCcPeak.lean)、[ceiling、lower_card、four_bound](KSFinalCcCeiling.lean) |
| 每个内部位置都不可省 | [crown_makes、crown_size](KSFinalCcLeaves.lean)、[crown_cost、every_gate](KSFinalCcCrown.lean) |

两份相加达到等号是以上结果的手写推论。Lean 证明针对剩余类与正向操作，几何解释沿用[已标明范围的手证](../Dyadic/ORDER-TWO.md)。

在本目录运行 `python -B verify.py`。依赖 [Dyadic](../Dyadic) 和 [Chord](../../Chord)，包目录可用 `--packages` 或 `--chord` 指定。核验 56 个本地模块，其中本层 19 个证明模块及一个公理审计。Lean 4.37.1、`--trust=0`、单线程、警告视为错误，逐个核验本层 130 个声明，允许公理仅 `propext`、`Classical.choice`、`Quot.sound`。独立只读观察器检查 100 条证明依赖路径，再由 `leanchecker --fresh KSFinalCellCostCheck` 回放。见[回放记录](verified.txt)。
