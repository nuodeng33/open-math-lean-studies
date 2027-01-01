# 两个正交矩阵能否留下共同子空间。内核检验覆盖的范围

以 [427](./427-all-ranks.md) 的共同不变子空间检验为目标。[AxesMain](./AxesMain.lean) 中 KSAxes.noCommon 的输入为任意特征零域 $K$、奇数阶对称非退化矩阵 $Q$、两张矩阵 $F,G$。没有要求它们彼此交换或在同一组坐标上分块。

## 一　入口

在 $K^I$ 上取 $W$ 为任意子空间，约定矩阵作用于列向量。除平常的正交条件外，入口还有四组输入。

1. 每张矩阵各有一枚检验行 $U,V$。若 $F^2 x=x$ 且 $Ux=0$，则 $x=0$。$G,V$ 同理。这一项名为 Detect。
2. 只对第一张给出 Clean，即任何 $F$ 不变子空间的 Gram 矩阵非退化。在 [427](./427-all-ranks.md) 的手证中，由 $F$ 的每枚根与其逆共轭保证。此处不在 Lean 中作域共轭的计算。
3. 对要检验的矩阵幂 $F^a,G^b$，各给出系数在 $K$ 的一份多项式，代入这些幂时取值为 $F,G$ 自身。名为 Restore。手证中的各次幂无特征根合并正好给这样的多项式，由分裂域内按特征值插值再唯一性下降，或直接对幂矩阵的张成求线性方程。入口按每个指定的 $a,b$ 检验，不要求把无限次幂放进有限列表。
4. 在每个正的真偶维 $m$，给出两张分别覆盖所有 $F,G$ 非退化不变限制的表。名为 Covers。具体对每份 $L$ 与方阵 $A$ 满足
$$
             FL=LA,\qquad \det(L^t QL)\ne0,
$$
表中须含 $\operatorname{gap}(A)=\det(I-A)\det(-I-A)$。$G$ 一侧同样。两表间任取 $x,y$，不得有 $x=yu^2,\ u\ne0$，名为 Separate。与 427 的手证相比，两边表项均多乘同一因子 $(-1)^{m/2}$，不改变两表平方类不交。数域、二进域里对具体表的覆盖性不是本包证明的一部分。

**输出。** 若 $F^a W\subseteq W$ 且 $G^b W\subseteq W$，则 $W=0$ 或 $W=K^I$。允许 $W$ 任意，未要求输入一枚偶维的 $W$ 或指定 $W$ 的正交补。

## 二　从矩阵得到平方类

[AxesBlock](./AxesBlock.lean)、[AxesPf](./AxesPf.lean) 在一般特征零域先证每个有限阶斜对称矩阵的行列式是一个平方。用一枚非零非对角元取二阶主块，按 Schur 补后仍斜对称，用基数强归纳。没有输入 Pfaffian 的等式。

[AxesGap](./AxesGap.lean)、[AxesClass](./AxesClass.lean) 对特殊正交矩阵 $A$ 用 $Q(A-A^{-1})$ 的斜对称性，推出
$$
                       \det Q\cdot\operatorname{gap}(A)=x^2.
$$
两枚矩阵共用同一份正交型便可消去 $\det Q$。

[AxesBorder](./AxesBorder.lean)、[AxesEven](./AxesEven.lean) 还会在偶维限制上证明两枚 $\operatorname{gap}$ 非零、两行列式均为一。具体地偶维斜对称阵 $A$ 若由一行 $U$ 在其核上逐个检测到非零向量，则 $A$ 可逆。把 $U$ 作为一行一列添进去得到奇阶斜对称阵，取一枚非零核向量，与任何原核向量相配立即排除原核。这项证明用于 $Q(A-A^{-1})$ 后，由 $A^2$ 不动子空间的单行检验即给非零。再由
$$
            (I+A)^t Q A=Q(I+A)
$$
及 $\det(I+A)\ne0$ 取行列式得 $\det A=1$。

[AxesChart](./AxesChart.lean)、[AxesTables](./AxesTables.lean) 把单行检验、正交公式和共同平方类计算都送到任意不变限制。对 $F^a,G^b$ 的不变性，先以 [AxesPower](./AxesPower.lean) 中的 Horner 多项式传回来。最后由 [AxesSpan](./AxesSpan.lean) 和 [AxesPerp](./AxesPerp.lean) 取任意基、求正交补的维数及其两份稳定性。正奇数维的非零真子空间若存在，其正交补即触发同一偶维检验。

本包未形式化最后由交换除环和一枚有理单根得到的绝对不可约性，也未形式化 [428](./428-seven-axes.md) 的二进分解、Frobenius 及霍奇推论。


## 三　核验记录

入口为 [KSAxes.noCommon](./AxesMain.lean)。本包共十二份定义与证明、[一份公理查询](./AxesAudit.lean)、[单列观察程序](./AXES-PATHS.txt) 以及 [重编与回放脚本](./axes-replay.py)。以 `python axes-replay.py --packages <本地固定版本依赖目录>` 从源码运行。Lean 4.37.1 以单线程、`--trust=0`、警告视为错误重编。四十一项声明的公理闭包均在 propext、Classical.choice、Quot.sound 的子集内。入口到其余二十八份定理均查得实际证明项依赖路径，十三份模块的本地内核重放及独立的 `leanchecker --fresh AxesAudit` 都通过。十三份源码与观察程序的十四枚 SHA256 已读回逐一核对，入口与手证的输入语义另有独立复核。见[原始核验记录](./AXES-VERIFIED.txt)。
