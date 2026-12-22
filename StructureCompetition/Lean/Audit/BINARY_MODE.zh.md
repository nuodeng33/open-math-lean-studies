# 第九章双实输入的全张量部分

按 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的
`StructureCompetition/BINARY-MODE.md`，取实线性连续映射
\(T:\mathbb R^2\otimes\mathbb R^n\to\mathbb R^m\)。使用内积张量积、单位产品上的范数上确界，以及
\(\operatorname{tr}(T^*T)=\|T\|_F^2\)。局部最小在非零全张量的相对邻域定义。本批不涉及 `BINARY-CLASSIFICATION.md` 的对称二元齐次型问题。

源码位于 `StructureCompetition/BinaryMode/`，公开名字的前缀为 `StructureCompetition.BinaryMode`。

## 第一批 21 个模块

| 模块 | 结论及原文对应 |
|---|---|
| Core, Saturation | 正交产品基能量公式，紧性取到谱范数，任意指定单位产品的亏损不超过总亏损。全等号由每个产品的亏损同时为零刻画。 |
| OddBound, Defect, Contacts | 奇方情形用圆周上行列式变号给出零产品，不用极小点单奇异值假设。总亏损取一份谱平方时，全部亏损恰为 \(\sigma^2\langle u,x\rangle^2\langle v,y\rangle^2\)。 |
| Frames, Even, OddModel, Sharp | 偶维空间两半间的四分之一转动。奇方取两半加一个实轴，转动在实轴上为零。奇数 \(n<m\) 先等距嵌入 \(n+1\) 维。`ratio_attained` 和 `lower_bound` 给出原文 (1) 的全局值及实现。 |
| Global | 对所有 \(m\ge n\ge2\)，全局等号的能量判据。除奇方外，在谱为一时恰为正交乘法。奇方给全体全局最小张量的接触充要条件，两类都存在共同第二因子与每个单位二元方向接触。 |
| Projection, Nearest | 秩一锥含零，任意纯张量可归一化其输入两因子。最近点当且仅当是某个接触乘积的正交投影。Frobenius 单位球上平方距离是 \(1-\sigma^2\)。用方向 \((1,t)\) 归一化，再以 \((-t,1)\) 测试，得到从实数到互异最近点的单射。 |
| SingularFrame, Interpolation, LargeOutput | 对 \(m\ge2n\) 的完整局部到全局。补齐奇异值为零的全部正交列，保持两个奇异框架不动，平方长度由原值线性插到 \(\sigma^2\)，在产品上可行，非全局时能量严格提高。包括奇异矩阵和重奇异值。 |
| Blocks, Quadratic, PolarRow, MixedBound, Augment, Completion | §1 的补行存在性与反向可行性，全部 \(m,n\)。下述构造直接给出正交乘法扩充所需的有限个输出行。 |

**补行构造。** 对 \(n>0\) 取接触 \((b_0,v)\)，将 \(b_0\) 延拓为二元正交基 \(b_0,b_1\)。亏损二次型
\[
 q_x(y)=\sigma^2\|x\|^2\|y\|^2-\|T(x\otimes y)\|^2
\]
在 \(v\) 的值是 \(\langle b_1,x\rangle^2 a\)，其中 \(a=q_{b_1}(v)\)。其对称极化 \(q_x(v,y)\) 精确分出因子 \(\langle b_1,x\rangle\)，另一因子 \(L(x\otimes y)\) 是域上的一个实线性行。Cauchy 不等式给
\(L^2\le a q_x(y)\)，在第一因子为零处由连续性补足。添行 \(L/\sqrt a\)，\(a=0\) 时取零。新亏损在 \(v\) 全饱和，因而只依赖于 \(y\) 在 \(v^\perp\) 的投影。第二输入维数减一后用归纳得到剩余各行。原始界常数高于谱平方时，再附缩放的恒等行块即可。`feasible_iff_completion` 给出任意 \(n>0\) 时的双向结论。该构造没有预设锥分离或引入补全公理。

**边界。** 本批的局部结论限于 \(m\ge 2n\)。在 \(n\le m<2n\) 尚需解决所补行块的压缩扰动。奇方模型的实现及接触亏损已经核验，单一正交轨道的共轭分类尚未由本批给出。§§5–6 的定量速率和稳定性也未计入此批。

**核验。** 以 Lean 4.37.1、固定 Mathlib、单线程逐源 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true`，每个公开 lemma 和 theorem 单列 `#print axioms`，仅容许 propext、Classical.choice、Quot.sound 的子集。两组分别为 15/103、6/24 个模块与公开定理。21 个模块逐个 `leanchecker -v` 重放。联合入口、合并后的环境扫描及独立重放由总验收另记。
