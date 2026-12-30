# 从 Fermat 曲面重新分组到专著的两种表示最小值

[Surface](../Surface/README.md)给出任意 $k\ge2$ 的 $k$ 份合法曲面输入 $W_0,\ldots,W_{k-1}$。在全部曲面四字均可使用且配对操作免费的规则下，允许重数时最低份数为
$$
                  B\left(\sum_i n_i W_i\right)=\sum_i n_i-\min_i n_i .
$$
本页改问证明这些最小值要多少种不同的下界。

**对每个 $i$，令 $Y_i=\sum_{j\ne i} W_j$。** 它们和全集的最小费用均为 $k-1$。一份实值可加下界要同时以误差 $\varepsilon$ 证明指定的 $s$ 个 $Y_i$ 的最小费用，充要条件是
$$
                              s(1-\varepsilon)\le1.                  \tag{1}
$$
例如两项共用一份下界时，临界误差正好是 $1/2$。三项变成 $2/3$。若允许选择 $j\ge1$ 份下界来覆盖全部 $k$ 项，充要条件是
$$
                       \exists s\in\mathbb N,\qquad
                       k\le js,\quad s(1-\varepsilon)\le1.          \tag{2}
$$
亦即最佳最坏误差为 $1-1/\lceil k/j\rceil$。这两个误差数值都以一份付费曲面输入为单位。缩放费用会同比缩放临界值。

## 用于其他问题的一般命题

固定一个可加交换幺半群 $A$，任取关系 $C(x,n)$ 表示可花 $n$ 份实现 $x$。下界空间取全部可加函数 $p:A\to\mathbb R$ 中满足
$$
                           C(x,n)\ \Longrightarrow\ p(x)\le n
$$
的那些。条件须对每个 $x,n$ 成立。没有事先限定在某个有限菜单内，也不要求 $p$ 非负。给 $k$ 个输入 $X_i$，以下条件足够推出式 (1)、(2)。

1. 单个 $X_i$ 各可用一份实现。全集及各缺一项的 $Y_i$ 都可以用 $k-1$ 份实现。
2. 对每个 $j$，存在一份全局有效的可加下界 $p_j$，它在 $X_j$ 上读为零，在其余 $X_i$ 上均读为一。

条件 2 立即保证 $Y_i$ 的最低价格为 $k-1$。任给一份下界 $p$，取
$$
           D_i=1-p(X_i)\ge0,\qquad
           q=k-1-p\left(\sum X_i\right)\ge0 .
$$
则 $\sum D_i=1+q$。若 $p$ 对指定的 $s$ 个 $Y_i$ 都达到误差 $\varepsilon$，这些位置均有 $D_i\ge1-\varepsilon+q$。因此 $s(1-\varepsilon)+(s-1)q\le1$。这给必要性。若式 (1) 成立，对指定位置的 $p_i$ 等权平均，所得下界在该批请求上精确达到误差 $1-1/s$。空批次直接取零。再以最大单份覆盖数计数，并把全部标签分成连续小组，即得式 (2)。

在二幂 Fermat 情形，条件 1 由[全标签实际重排](../Surface/KSFinalSfRepack.lean)及原始输入给出。条件 2 对应[跳过一个标签的有向读数](../Surface/KSFinalSfSkip.lean)，由[全部合法曲面的支撑限制](../Surface/KSFinalSfClassify.lean)保证在所有可实现目标上有效。这些条件从真实字符操作推出。形式化中的 `OK` 直接问是否存在一条实际构造，费用不超过所给下界值加 $\varepsilon$，并未把已知最优值作为定义的一部分。

## P0、P1 的确切作用

令 $P$ 为上述全部有效下界，取函数的逐点收敛拓扑。对 $p\in P$ 同时给 $k$ 个请求复振幅，只有通过请求的坐标可自由取值，其他坐标必须为零。令 $U(p)$ 为这组振幅构成的子空间，考虑整个关联空间
$$
              \{(p,z): p\in P,\ z\in U(p)\}\longrightarrow
                          \mathbb C^k,\quad(p,z)\longmapsto z .
$$
对每个请求，通过它的参数集合闭。目标取 $k$ 个标准单位向量，振幅使用最大范数。由[有限个坐标目标的定理](../../Turn/TurnBook.lean)与[支持关联的最小值](../../Support/SupportMenu.lean)，原关联空间上的 $W,W_R,W_M$ 在式 (2) 成立时均为零，不成立时均为一。对每个连续满射重表示，只要对应的稳健分支或稳定核心分支非空，$W_R$ 和 $W_M$ 各有同一个下界。原关联空间自身在两种口径下都有分支。特别 $\varepsilon=0$ 时竞争差为一。

这里有两种独立的误差。式 (1) 讨论真实下界与实际费用相差多少。表示最小值讨论固定该容差后，复振幅目标能否同时实现。后者取零或一，不把 $1/2$ 说成所有表述的表示误差。关联空间对全部有效实可加下界开放，不覆盖任意非可加证法或任意代数对应。

## 回放

Lean 总入口 [KSFinal.SurfaceBridge.full_transfer](KSFinalSbConclusion.lean)。形式化包括可加下界空间、共享阈值、全部预算的表示最小值，以及二幂 Fermat 字的全重数计算。几何解释沿用 [Surface 的手证](../Surface/GEOMETRY.md)。实际依赖包含

```text
KSFinal.SurfaceBridge.full_transfer
  → KSFinal.SurfaceBridge.Data.zero
  → SpectralMenu.intrinsic_of_iff
  → SupportChoice.minimum
  → StructureCompetition.theorem1_simultaneous_minimum
```

在本目录运行 `python -B verify.py --repo <含固定专著提交的本地仓库>`。使用 [专著固定提交](https://github.com/nuodeng33/open-math-lean-studies/tree/fe18309ba63388af480aa1ebd3190139ce9bdd05/StructureCompetition/Lean) 的九个模块及同仓其他已核验模块。`--sources` 可指定包含 Chord、Support、Turn 的目录，`--packages` 可指定固定 mathlib 依赖目录。脚本不联网。共 97 个本地模块，含本层八个证明模块和一个审计模块。采用 Lean 4.37.1，`--trust=0`，单线程，警告视为错误。逐一核验 44 个公开声明，允许公理仅 `propext`、`Classical.choice`、`Quot.sound`。只读[观察器](PATHS.txt)核查 94 条证明依赖路径，再用 `leanchecker --fresh KSFinalSurfaceBridgeCheck` 回放。见[核验记录](verified.txt)。
