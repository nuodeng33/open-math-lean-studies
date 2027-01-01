# 原跳点恒等式到分布表，保留原层的次数与每个素数

接主册 1402、1429。形式化在 [JumpBudget](./JumpBudget/JpGeneral.lean)，入口 Jump.all_lengths。对每个 $N,d$ 及每个正整数列 $n_i$、$x_i\in\mathbb Q/\mathbb Z$、$\epsilon_i\in\{\pm1\}$，假设 $d x_i=0$ 且逐点有
$$
                 \sum_{i=1}^N \epsilon_i\mathbf1_{n_i t=x_i}=0 .
$$
输出一份有限列表。每项给出素数 $p\mid d,\ p<N$、$a\in\mathbb Q/\mathbb Z$ 使 $da=0$ 及正负号，表中各项
$$
                  \pm\bigl(\mathbf1_{t=pa}-\mathbf1_{pt=pa}\bigr)
$$
相加后**逐点等于** $\sum_i\epsilon_i\mathbf1_{t=x_i}$。所有分布项的右端标签，包括全部平移和 $pa$，都还被 $d$ 杀掉。每项费用 $p-1$，总费用至多 $\lfloor (N-1)^2/4\rfloor$，$N\le6$ 时还至多 $N-2$（自然数截减）。

这里连 $pa=0$ 时都保留该项，不先消掉零字、半字或相反对。因此上式是在整自由字母群的字面等式，传至主册的商时只会减少费用。表的存在是 Lean 中的存在命题，不是已提取的可运行求解器。

## 证明里实际如何找到一条轨道

[JpCircle](./JumpBudget/JpCircle.lean) 取 $G=\mathbb Q/\mathbb Z$ 的实际模型，用 $K_p=\{j/p:0\le j<p\}$ 表示 $p$ 挠点，证明大小和乘素于 $p$ 的整数后的置换。先按 $N$ 严格归纳，在不减项时按 $\sum n_i$ 严格归纳。若所有 $n_i$ 都被同一素数整除，利用乘此素数在 $G$ 上满射去掉一个公因子。如果有非空真子恒等式，则将它和补子式分开归纳。

剩余情形中，非全为一时先取一个整除某个 $n_i$ 的奇素数 $p$，若不存在才取二。记
$$
          I=\{i:p\nmid n_i\},\qquad M=\prod_{i\in I}n_i,\qquad
                 y_i=(M/n_i)x_i\quad(i\in I).
$$
[JpPivot](./JumpBudget/JpPivot.lean) 核对 $I$ 及其补集非空和 $p\nmid M$。这一步省去提取 $p$ 主分量。第 $i\in I$ 项只可能在 $Mt=y_i$ 非零。在出现的 $y_i$ 中取一份出现次数最少的 $y$，对每个 $u\in K_p$ 取行
$$
                         I_u=\{i\in I:y_i=y+Mu\}.
$$
由整份恒等式去掉 $p\mid n_i$ 的项后，余和仍在 $K_p$ 作用下不变。限制到 $Mt=y+Mu$，即得第 $u$ 行的和逐点等于第零行平移 $u$ 后的和。

[JpOrbit](./JumpBudget/JpOrbit.lean) 以零行不能单独为恒等式推出各行非空。[JpShift](./JumpBudget/JpShift.lean) 以 $dy_i=0$ 得出所有 $dMu=0$，再用 $p\nmid M$ 得 $du=0$。因 $|K_p|=p$，所以 $p\mid d$。所有行互不相交，而 $p\mid n_i$ 的项未入任一行，故 $p<N$。

## 从所有比较式恢复实际输出

按[JpAtoms](./JumpBudget/JpAtoms.lean)，将零行一枚 $\epsilon[n;a]$ 平移至每个 $u$，得到 $\epsilon[n;a+nu]$。这 $p$ 份之和逐点正好是 $\epsilon[pn;pa]$，而标签群中需付一份 $p-1$。对每个非零行以原表减去复制表，各得严格短于 $N$ 的真恒等式。合并后的表也严格更短。例外在 $p=2$，此时 $I$ 中全部 $n_i=1$，比较式在标签群已是字面相等，故**不付费**。因此不须在这个分支再证明零行只含一项。全部费用比较在 [JpCost](./JumpBudget/JpCost.lean) 和 [JpBudget](./JumpBudget/JpBudget.lean)。

[JpAssemble](./JumpBudget/JpAssemble.lean) 将这些较短恒等式的输出加到一起，含原表各行及余项，复制表及合并项恰好抵消。[JpList](./JumpBudget/JpList.lean) 把归纳证明里的加法、反号和预算放宽逐个换成实际列表操作。证明在有号形式字母和分布计价处结束，未形式化跳点假设从哪里产生及几何循环传送。
