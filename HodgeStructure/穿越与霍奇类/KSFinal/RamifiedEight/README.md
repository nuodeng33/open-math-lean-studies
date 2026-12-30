# 八个真实幂根条件，两个内在最小值和一档所有线性权重都错过的最优解

[光滑三维簇的曲线构造](../PolarBridge/THREEFOLD.md)在 $D=8$ 给出九枚线性无关的整曲线类。八组嵌入提升的局部方程是 $z^a=u$，$1\le a\le8$。第九组只能在 $u^{64}=0$ 上出现。泛纤维只能实现前八组。现在比较在同一最大截断阶数内，要取多少个分歧才能看见全部八个正确标签，同时排除第九个标签。

这一包从 **实际截断环上的方程** 到两个内在最小值。几何给出这些方程的部分仍为手证。没有把全部有理霍奇类或一般代数循环的实现成本代入这个模型。

## 一　精确表

令 $K$ 为任意域，$R_c=K[[t]]/(t^{c+1})$。在同一最大截断 $c$ 下，选 $u=t^e$。该次的第 $a$ 个读数可用，定义为三个条件同时成立
$$
             e>0,\qquad (t^e)^{64}\ne0,\qquad
                      \exists z\in R_c,\ z^a=t^e .
$$
允许若干次采用不同的 $e$。若先前给某次用较低的 $q\le c$，那次只要有效就已有 $q\ge64e$。提高到 $c$ 后根仍能取到，且不会引入错误的第九个标签。没有命中的行可以删去。若 $c<64$，所有行都只输出零。

|可选分歧数上限 $j$|最小的 $c$|达到此值的一组 $e$|
|---|---|---|
|1|53760|840|
|2|2240|35，24|
|3|1536|5，7，24|
|至少 4|512|5，6，7，8|

更一般，将 64 换成任意 $H\ge1$，右侧的 $e$ 不变，最小 $c$ 变为相应组内最大 $e$ 乘 $H$。在[分歧检验的一般接口](../RamifiedJet/README.md)中，要求取到至多八度分歧的全部真标签并排除 $u^H=0$ 的伪标签，普遍适用的最小上界仍是同一张表。

## 二　怎样调用专著

对给定的 $e$，把允许的整曲线方向作复线性展开，其他分量为零。由于[三维簇例子](../PolarBridge/THREEFOLD.md)中例外除子的交数直接给出单位阵，这八个系数正好由八次交数读出。在每个方向独立取任意复振幅，测试目标为八个坐标单位向量，距离取无穷范数。共同要求是同样的 $e,c$，并不要求不同方向由同一条嵌入曲线实现。若在没有实际根的项上也放开振幅，就会改变问题。

形式化取所有 $e\in\mathbb N$ 为离散参数，保留全部振幅。关联空间是
$$
         \{(e,w): w_a=0\ \text{当第 }a\text{ 组不通过时}\}
                       \longrightarrow \mathbb C^8,\qquad (e,w)\mapsto w.
$$
令 $b_j$ 为上表最小截断。原参数行的最坏误差、稳健分支误差、稳定核分支误差均等于
$$
                    \begin{cases}
                    1&c<b_j,\\
                    0&c\ge b_j.
                    \end{cases}
$$
这里的稳健分支和稳定核均按专著的定义。在任意新拓扑空间上通过连续满射重新表示上述关联空间，只要相应的策略空间非空，均不能低于原有误差。原关联空间的两套策略都非空，故其值确实是最小值。对于 $512\le c<53760$，自适应与单策略的误差差值恒为一。

因此，允许在每个 $(j,c)$ 单独换一次连续满射表示，再问能否做到零误差，所得可行集原样不动。两种策略下 $(3,1536)$ 都是帕累托最优点，同时对任何非平凡非负线性权重 $A,B$，都有另一个可行点使 $Aj+Bc$ 严格较低。

### 证明路径

以下定理均在 `KSFinal.RamifiedEight` 命名空间。

* [accepted、slots_cover](KSFinalReBasic.lean) 与 [slots_of_cover](KSFinalRePack.lean) 从真实幂根和非幂零条件得到整除覆盖，允许重复与零响应行。
* [coverage、all_inputs、intrinsic](KSFinalReBridge.lean) 把同一份覆盖表连到任意检验问题和复坐标响应上的两套最小值。实际调用链经过 [TurnBook](../../Turn/TurnBook.lean) 的 `intrinsic_of_iff` 和 [SupportMenu](../../Support/SupportMenu.lean) 的 `minimum`，到 `StructureCompetition.theorem1_simultaneous_minimum`。
* [one_lower、two_lower](KSFinalReLower.lean) 和 [three_lower、any_lower](KSFinalRePeak.lean) 给出峰值下界。[plan1 至 plan4、peak_exact、worst_peak](KSFinalReTable.lean) 核验逐档构造并合并成充要条件。
* [table、gap_one](KSFinalReIntrinsic.lean) 给出两套内在分支策略的完整表和差值。[unsupported](KSFinalRePareto.lean) 证明原可行集的第三档不可由标量化获得。
* [robust_iff、stable_iff](KSFinalRePresent.lean) 允许在每一档重新选择整个表示空间与连续满射。[missed_both、actual_eight](KSFinalReShadow.lean) 连接这些结论，证明任一选择都消不掉这份不可见性。

## 三　若把实际的根也保存在参数内

这是一个额外的手证。可让每次的参数包含 $e$ 以及每个坐标的一份实际根，允许选择空项。对给定 $e$，通过时每个坐标的参数空间取根集与一个孤立空项的拓扑不交并。其余坐标只有空项。取八份乘积，再按 $e$ 作拓扑不交并。复数底时根集可取系数的通常拓扑。只在填有根的坐标上允许振幅。

此时每个坐标可用的参数子集既开又闭。新参数的每一行都被原来相应的 $e$ 行包含。反向，每个 $e$ 的所有可用根可以同时选取，因此原来的每一行也能在新参数上取到。于是两份覆盖判据相同。对这份保留根的参数再用 [TurnBook](../../Turn/TurnBook.lean) 的一般 `intrinsic_of_iff`，两种内在最小值以及不可见点仍相同。它允许保留整个连续根空间，没有先从中挑选一个优先的根。

## 回放

从本目录运行 `python -B verify.py`，可指定 `--packages`、`--repo` 和 `--sources`。本次读取专著仓库固定版本 `fe18309ba63388af480aa1ebd3190139ce9bdd05` 的九个 Lean 模块，另读 Support 三个、Turn 一个、RamifiedJet 十个。本层含十个证明模块和一个审计模块，共重编 34 个模块。Lean 4.37.1，`--trust=0`，单线程，警告视为错误。检查本层 48 个声明，允许的公理仅 `propext`、`Classical.choice`、`Quot.sound`。[只读观察器](PATHS.txt) 核查 94 条证明项调用路径，再运行 `leanchecker --fresh KSFinalRamifiedEightCheck`。见[核验记录](verified.txt)。
