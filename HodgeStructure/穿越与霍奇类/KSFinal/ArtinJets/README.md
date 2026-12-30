# 不可由线性权重选出的十七个极大点

本包证明同一组一次与二次系数在两阶上能同时损失多少个配对位置。计算从任意域上的实际对称平方出发，允许任意相容的两条行映射、任意阶一修正及两边原始位置的任意换基。Lean 的输入止于这份有限维线性代数模型。几何上从 K3 变形到模型的提取、以及[极大值的丛构造](../../ArtinReview/NINETEEN.md)另有手证。本包不假定所有满足线性条件的行映射都来自实际的丛。

## 一　数值结论

给 $r$ 个形变参数、$a\ge r(r+1)$ 个配对位置，中间维数为一。设 $x,y$ 分别为一阶和二阶失去的位置数，两个数同时越大越好。置
$$
    T_r(j)=\binom{r+1}2+j+\binom{r-j+1}2.
$$
全部极大点恰为
$$
                 (j,T_r(j)),\qquad 0\le j\le r,\quad j+1\ne r .
$$
其中 $1\le j\le r-2$ 者无法使任何非负、不全为零的线性权重取到最大值，连并列最优都做不到。如果只要求第一阶损失至少为 $j$ 再最大化第二阶损失，它们却各自是唯一的最佳值对。

$r=19,a=380$ 时，两端为 $(0,380)$ 和 $(19,209)$，中间有十七个不受任何线性权重支持的极大点。若把数值改记为可同时配对的最大位置数，两侧均用 $380$ 减去上述损失，偏好方向相反。

## 二　检验对象与证明

令 $V$ 为一次参数空间，$B$ 为位置空间。二次项写作对称双线性型空间的对偶 $Q$，一次项的乘法定义为 $m(v,w)(b)=b(v,w)$。选基后对每个无序对独立指定 $b$ 的值，所以 $Q$ 有通常的二次单项式坐标。这个定义在特征二时也无需除以二。

一边给出 $f_1:B\to V,f_2:B\to Q$，另一边为相应的 $g_1,g_2$，定义于 $B^*$。相容性是全部 $m(f_1(x),g_1(y))=0$。一阶允许的向量为 $f_1(x)=0$，二阶还要有有限多个 $(x_i,v_i)$ 使
$$
                  f_2(x)+\sum_i m(f_1(x_i),v_i)=0 .
$$
两边均作此检验。每一阶问可以找到多少对都被允许、且互相配成单位矩阵的向量。这个最大值用[配对定理](../../Carry/CarryExact.lean)证明恰为相应配对秩。

相容性迫使一边的一次项为零。另一边的一次项若秩为 $j$，对一次项允许的空间，再检验二次项最多损失 $\binom{r-j+1}2$。这是因为被修正项消去的方向，其零化子正是经 $V/\operatorname{im} f_1$ 拉回的全部对称双线性型。另一边最多损失 $\binom{r+1}2$。于是得到同时上界 $(j,T_r(j))$。反向，先把位置空间满射到一次项的像与剩余二次项空间的直和，再在满射核中选出足够的位置作为另一边的二次项，便能让两边的损失完全相加。

## 三　Lean 入口

均在 `KSFinal.ArtinJets` 内。

| 步骤 | 文件与声明 |
|---|---|
| 实际二次乘积的零判据与维数 | [times_zero](KSFinalAjForms.lean)、[dim_forms](KSFinalAjBasis.lean) |
| 允许全部一次修正后的商维数 | [residue_rank](KSFinalAjQuotient.lean)、[lift_criterion](KSFinalAjAdjust.lean) |
| 联合上界与达到的行映射 | [loss_cap](KSFinalAjJoint.lean)、[build](KSFinalAjRealize.lean) |
| 直接按有限修正与单位配对定义的测量和最大值 | [measured](KSFinalAjSlots.lean)、[measured_iff、physical](KSFinalAjObserved.lean) |
| 一般可行集的极大值与非支撑判据 | [Classified.frontier](KSFinalAjPareto.lean)、[strict_bend](KSFinalAjWeights.lean)、[Classified.hidden、quota、forced](KSFinalAjTest.lean) |
| 十九个参数的具体值、配额与两次精确计数 | [nineteen_law、nineteen_quota](KSFinalAjNineteen.lean)、[count_values](KSFinalAjCount.lean) |

这里的通用部分只需一个对所有可行目标共用的逐对上界，以及在给定位置确实取到的见证。更弱的 `strict_bend` 只需左右各一份可行值对，就能排除中间点被任何非平凡非负权重选中的可能。它自身不保证中间点可行或极大。

## 四　回放

在本目录运行 `python -B verify.py`。可用 `--carry` 指定 [Carry](../../Carry) 目录、`--packages` 指定固定数学库依赖。Lean 4.37.1 单线程 `--trust=0`，警告视为错误。共重编 29 个本地模块，含 Carry 的八个模块和本层的二十个证明模块、一个审计模块。检查 109 个声明，公理只允许 `propext`、`Classical.choice`、`Quot.sound`。[只读观察器](PATHS.txt)核查 122 条证明路径，再以 `leanchecker --fresh KSFinalArtinJetsCheck` 回放。见[核验记录](verified.txt)。
