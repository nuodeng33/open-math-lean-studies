# PoleRank

本包核验[周期与大球九](../period-growth-IX.zh.md)至[十一](../period-growth-XI.zh.md)中从整数约束、小频率分解和双平面矩界到相邻尺度秩上限的推导。Lean 4.37.1，主要入口 [Windows.price](./PoleRankMain.lean)。没有将一般有理霍奇猜想、周期域、复解析循环或上同调的几何定义输入 Lean。

## 各步的已证内容

* [Select](./PoleRankSelect.lean)、[Bound](./PoleRankBound.lean) 从任一整行集出发，取约束行最多的非奇异方阵以坐标行补足。每一条备选行替换坐标行后行列式必为零。对任意实右端向量，用带一列替换的 Leibniz 公式逐项给上界。
* [Extract](./PoleRankExtract.lean)、[Correct](./PoleRankCorrect.lean) 用转置 Cramer 恒等式证明校正后的解湮灭全部备选行。给定 $t$ 个实坐标、任意多整行，各项绝对值不超过 $H\ge1$，且在指定点 $x$ 处左式绝对值不超过 $e\ge0$，存在逐行精确解 $y$，满足 $|x_i-y_i|\le t!H^{t-1}e$。相邻批次取 $e=H/R$。此处无需原行集有限。
* [Counts](./PoleRankCounts.lean) 从 mathlib 的 Catalan 数定义证明 $\binom{2k}{k} C_k\le C_{2k}$。将左项放在偶位、奇位取零，与 $C_j$ 作任意有限非负整系数加权比较。
* [Spectrum](./PoleRankSpectrum.lean) 对给定分解中的每一实标量坐标，先由平移量模严格小于主频率模和档号为整数，证明所有非零档的系数为零。复数系数在实部与虚部各取一次。再用给定的零档读数识别精确固定。
* [Adjacent](./PoleRankAdjacent.lean)、[Main](./PoleRankMain.lean) 把相邻批的全部整行合并做一次校正。若每一档的秩超过双平面上限，沿相邻批的唯一性及投影的闭条件得到各批最终均由原面固定。由此推出若每批有至少 $r$ 个模霍奇独立类并加入 $g$ 个固定基向量，$r$ 不超过 Catalan 加权和减 $g$ 的自然数截断差。取 $g=0$ 也给一般独立数界。

## 使用手证的接口

[Chart](./PoleRankSpectrum.lean) 提供真实周期生成元 $x$ 的有理所在空间中的坐标、逐项的整行、邻域内的正面选择及其在 $x$ 的闭条件。正面选择只在邻域内使用，可在外面任意定义。两枚单特征值确定正面及连续性、导出作用的相对频率分解、整行的共同零与每个频率坐标的对应、全部非零档消去后是否等于该面固定，都是手证输入。没有把最终的跨尺度固定性作为输入。

[Windows](./PoleRankMain.lean) 取一列批次及按相邻两批给出的 $H,R$。档号可以在半径充分大后重新从零编号。输入 $t!H^t/R$ 趋于零，以及每批的整行界和代入余量界，几何上由 J588 及固定基导子给出。输入 covers 是两个**不同**的正面共同固定一批时，其秩不超过两张加权矩表中某一张给出的数。对应第九份的 $\mathfrak{so}_3$ 与 $\mathfrak u_2$ 两种情形，分类、紧群矩的特征标解释和各批真实有理秩均留在手证。取 $T^{\otimes l}$ 时权为 $\binom lj 17^{l-j}$，取全 $2p$ 次时权为 $\binom lj[x^{p-j}]\,(1+18x+x^2)^{l-j}$，负次数取零。最终应用到模霍奇独立数还输入合并后秩不小于 $r+g$ 及 $r>0$ 时每批至少有一项非霍奇。第十一份构造达到上界的实际周期和解析循环亦为手证。

## 重放

依赖提交号见 [verify.py](./verify.py) 的 PINS。使用保留断言的 Python，参数指向包含 mathlib 及其已编译固定依赖的 packages 目录。

```powershell
python -B verify.py --packages PATH/TO/.lake/packages
```

已按 `--trust=0 -j1 -DwarningAsError=true` 重编 9 模块。37 份声明的公理检查、23 条主入口实际证明路径、单独模块回放及 `leanchecker --fresh PoleRankAudit` 均通过。[记录](./AUDIT.txt) 的 SHA-256 为 `10807347AC6745F0ADCAA32EED774A4D01AFADA2C0FF56E5E469DFD923EE4767`。
