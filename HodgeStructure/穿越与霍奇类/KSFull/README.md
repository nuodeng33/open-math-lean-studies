# 从两张有向行表到四次旋量张量

本目录验证第 612 至 614 份涉及的有限算术。主定理 [`KSFull.rawPacket`](./KSFullTransform.lean) 直接以两份旋转行表、带边行列式和六项交错和定义输出。该定理没有条件参数。几何到行表的推导，以及从李代数到全部周期上代数类的论证，都保留在手证层。

## 结论

令 $Q$ 和九张二式 $P_i$ 按第 613 份编号，前三个 $\epsilon_i$ 取正，后六个取负。置

$$
\Omega=\tfrac12\sum_{i=1}^9\epsilon_iP_i\wedge P_i,
\qquad \chi=\sum_{i,j} H_{ij}Q(X_i,Y_j),\qquad
H=\begin{pmatrix}
0&0&0&1\\0&0&-1&0\\0&1&0&0\\-1&0&0&0
\end{pmatrix}.
$$

两表各自加倍，$\ell^2=2$ 时的零、二、四次结果依次为

$$
4\cdot2^8\cdot29696,\quad 0,\quad
4096\,z,\qquad z=-5632\,\Omega - 768\,\chi\wedge\chi .
$$

[`square`](./KSFullSix.lean) 表示二式外平方的一半，所以代码中末项系数为 $-1536$。恒等式成立于任意四枚整数坐标输入，足以逐项读出张量。八个生成元的导子在 $z$ 和 $\chi$ 上为零，$DJ$ 的导子在 $z$ 的 $(9,21,22,23)$ 位给 $33792$。该读数沿两条路径核对，既直接代入全部四项，又将四项具体值交给原 [`NineTable.nonzeroProbe`](../Nine/NineMark.lean)。

## 行列式与外积的对应

以下说明几何公式如何给出 Lean 使用的有限定义。此段关于 Fourier 积分的解释本身属于手证。

1. [`KSFullRows`](./KSFullRows.lean) 从原 [`NineMinor`](../Nine/NineMinor.lean) 的 `sectionRows` 枚举两张表。每个点行按四个实槽给出一次因子，强制支撑方程也是点行。两边各自乘二后，选择 $n$ 个点行的权为 $(-8)^n$。每个槽在内部 $t$ 上的系数矩阵记作 $A$，在 $X$ 上记作 $B$。左边只取 $X$ 的首尾两列，右边只取中间两列。
2. 行顺序换到槽顺序产生 $6\binom n2$ 次换位，重排十六个内部字母产生 $6^2$ 次换位，均为偶数。每槽的指数项把外部 $Y$ 字母按 $(Y_1,-Y_0,-Y_3,Y_2)$ 代入，此处下标表示同一组内的四个实槽。若该槽留下 $s$ 枚 $X$、$v$ 枚 $Y$，列数要求 $n+v=4+s$。四槽合计外次数至多四时，[`admissible`](./KSFullTransform.lean) 证明仅有 $n=3,4,5$ 三类。
3. 在单槽先读全部 $X$、再读全部 $Y$ 的方向。对外部测试列 $x_1,\ldots,x_s$、$y_1,\ldots,y_v$，从指数中取 $v$ 项时，$v!$ 种次序抵消分母。把 $Y$ 移到对应线性因子之后得符号 $(-1)^{\binom v2}$。于是需算
$$
2^v(-1)^{\binom v2}\det
\begin{pmatrix} A&Bx\\ 2y^t&y^t x\end{pmatrix}.
$$
内部四列移过任意外部字母都不改符号。$n=3$ 时唯一的 $Y$ 行总系数为 $4$。$n=5$ 时外部唯一的 $X$ 列可移到第一列。两类的四槽组合分别为 [`KSFullOdd`](./KSFullOdd.lean) 中的两个四阶行列式。
4. 若 $n=4$，只可能有一个槽取一对，一个槽取两对，或两个不同槽各取一对，外加零次项。[`KSFullSlot`](./KSFullSlot.lean) 的 `border4` 列出同槽两对的六个外部交错号，[`KSFullSlots`](./KSFullSlots.lean) 的 `split4` 收集不同槽。[`schur`](./KSFullBorder.lean) 只在等式两端乘行列式幂，从不除以 $\det A$。故奇异矩阵同样被纳入 [`total4`](./KSFullTransform.lean)。
5. 因有十六个内部字母，第 $j$ 次的归一因子为 $4\ell^{16+j}$，在四次恰是 $4096$。

## 证明依赖

- [`count`](./KSFullRows.lean) 给出原始 $2500$ 对、三行和五行各 $576$ 对、四行非奇异 $374$ 对。[`KSFullRead`](./KSFullRead.lean) 与 [`KSFullTransform`](./KSFullTransform.lean) 证明带边行列式求和等于筛选后的矩求和。
- [`KSFullMoment`](./KSFullMoment.lean) 将五行和三行两类四阶矩分别化为 $1408$ 和 $352$ 倍的三配对和。混合项的二阶矩在 [`KSFullGauss`](./KSFullGauss.lean) 分解为四个秩一项与恒等矩阵的倍数。有限矩使用 `decide +kernel`。
- [`KSFullCross`](./KSFullCross.lean) 的 `integral` 将两种纯矩与混合矩合并，借 [`axesSix`](./KSFullSix.lean) 得到闭式。
- [`KSFullClosure`](./KSFullClosure.lean) 用原 [`NineSpin`](../Nine/NineSpin.lean) 的 Clifford 关系列出二式变换。导子输入使用转置列，见 [`actTranspose` 和 `sepTranspose`](./KSFullSigned.lean)。[`KSFullSpin`](./KSFullSpin.lean) 给出四式不变性及分离读数。

## 核验

保留同级目录 `../Nine`。若依赖另置，可显式传 `--nine 路径`。使用 Lean 4.37.1 和 [`verify.py`](./verify.py) 列出的固定依赖提交，在本目录执行

```text
python -B verify.py --packages /path/to/.lake/packages
```

脚本在临时目录用 `--trust=0 -j1 -DwarningAsError=true` 重编九个 Nine 模块、三十个 KSFull 证明模块和一个审计模块，核验 167 条声明的公理依赖只含标准三公理的子集。独立的 [`PATHS.txt`](./PATHS.txt) 读取证明项检查 82 条依赖路径，任何主证明都不导入这个观察器。最后调用 `leanchecker` 回放本地模块，再从 `KSFullAudit` 做 `--fresh` 回放。

这份证明不声明已在 Lean 中构造稳定丛、建立 Kuga–Satake 等源或证明任意周期的代数性。李代数矩阵系数的消失也不自动提供代数循环。
