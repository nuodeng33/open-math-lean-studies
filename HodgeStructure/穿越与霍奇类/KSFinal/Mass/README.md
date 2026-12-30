# 奇阶特殊正交不变量的逐次缩并

本包核验[外部行列式回取](../OddLie/EXTERNAL.md)中由非零奇阶正交不变量到指定顶次交替张量的线性代数步骤，另给出[缩并平方和](../OddLie/MASS.md)与[分支差异](../OddLie/CHAIN.md)的精确结果。证明使用任意有限指标集上的实际有理数组、逐位置导子、逐位置缩并及置换。

## 1. 从一份有理数组到整条行列式线

令 $d=|I|$ 为奇数，$u_i\in\mathbb Q^\times$ 为任意非零有理对角元，$A_{ij}$ 为矩阵单位在所有张量槽上的导子之和。这里的不变性是
$$
                A_{ij}x=(u_i/u_j)A_{ji}x\qquad (i,j\in I).
$$
即正交 Lie 代数的无穷小不变条件。成对缩并用 $\sum_i u_i x(\ldots,i,\ldots,i,\ldots)$，去掉两个位置。

* [all_lengths](KSFinalMsChain.lean) 对每份 $d+2r$ 阶非零不变量证明，只要某条路径在当前阶段非零，就仍有一条非零后续。所有存活到第 $r$ 步的终点都是非零交替数组。允许每次先任选位置置换，再缩并头两个槽。这覆盖全部选对和余槽重排。
* [recover_line](KSFinalMsRecover.lean) 进一步证明，任意逐阶有理线性子空间族，若在上述重排与缩并下封闭且含一份这样的输入，就含每份给定的顶次交替数组。此处无需把对角元换成平方长一，也无需先给任意一份行列式作为可用输入。
* [support](KSFinalMsInvariant.lean) 用实际导子关系和前层[有限权重证书](../OddLie/KSFinalOddDetect.lean)推出，每个非零系数中所有轴都出现奇数次。证明没有另加坐标符号约束。

## 2. 单步与后继的精确条件

定量结论以 $u_i=\pm1$ 为前提，并采用坐标平方和。记 $N=dm+2l$，$m$ 正奇，$0\le l<d$。对每个有序异槽对进行一次缩并，全部输出平方和相加得 $C(x)$。

[odd_cost](KSFinalMsInvariant.lean) 和 [optimal_iff](KSFinalMsStrict.lean) 给出
$$
   C(x)\ \ge\ B(d,m,l)\|x\|^2,\qquad
   B(d,m,l)=dm(m-1)+(4m+2)l+2l(d-l).
$$
当且仅当每个非零坐标中各轴次数都为 $m$ 或 $m+2$ 时取等。[law](KSFinalMsTransition.lean) 证明，若 $N>d$，一份非零取等输入具有**严格超过下一层下界的存活后继**，当且仅当 $m>1$ 且 $l>0$。这是对每份取等输入的充要条件。

[leakage_exact](KSFinalMsExactLoss.lean) 将所有后继中某轴次数低于 $m$ 的坐标单独统计，得到的平方和恰为 $(d-l)m(m-1)\|x\|^2$。当 $l=0$ 时下一层的较小次数已改为 $m-2$，所以这种坐标不再构成失去最优性的证据。代码使用一份固定填充值把降阶数组暂存为原阶坐标纤维，[contribution](KSFinalMsCompose.lean) 与 [relabel_first](KSFinalMsRelabel.lean) 分别核对计量及真实去槽操作。填充值不参与结论。

## 3. 秩二十一的首次严格转移

[rank21_both](KSFinalMsThreshold.lean) 对任意二十一条标号、任意对角签名证明以下事实。

* $63$ 阶和 $65$ 阶的下界分别是 $126,180$，两者均给出非零有理取等数组。前者取三份体积，后者再乘一份逆配对。
* 每份 $65$ 阶非零取等输入的输出总量 $180\|x\|^2$ 中恰有 $120\|x\|^2$ 位于下一层的次数不足坐标。至少有一个存活的 $63$ 阶后继 $y$ 满足 $C(y)>126\|y\|^2$。

[全程高斯计算](../OddLie/CHAIN.md)中的全程锐值、相邻锐值之商 $1100$、[外幂分块](../OddLie/BLOCKS.md)及每个参数组合的非零取等例属于手证。本包未核验这些额外结论。也未构造几何上的起始循环，未形式化 Kuga–Satake 或一般有理 Hodge 猜想。

## 4. 核验

在本目录运行 `python -X utf8 verify.py`。可指定 `--packages /path/to/.lake/packages`。使用 Lean 4.37.1，按 `--trust=0 -j1 -DwarningAsError=true` 重编 138 个本地模块，其中本层 31 个。检查本层 185 项声明的公理依赖，白名单为三项标准公理。用[只读观察器](PATHS.txt)核对 151 条证明项路径，运行 `leanchecker --fresh KSFinalMassCheck` 后再对编译产物核对散列。[记录](verified.txt)包含源码散列与审计输出。
