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

## 第二批 30 个模块

第一批保留。新增 `Normalize, ThirdOrder, ReplaceRow, Mix, Stationarity, Legs, Dimension, Gram, SkewBlock, Moment, Tangent, Squeeze, Ties, MetricPath, Supported, TieVariation, TieScalar, Area, Kernel, OtherColumn, HiddenLine, PartialComplex, Parity, Qualitative, ComplexFrame, Adapted, Orbit, OrbitLaw, RateBasics, CubicDescent`。入口为 `StructureCompetition.BinaryMode.CubicDescent`，共 51 个源模块，283 个公开定理或引理。按模块文件名排序、每行由 SHA256、两个空格、文件名和 LF 构成的清单 SHA256 为 `0df8040035638e8c115cfe685ff762b2b234073d16cda9f0dd2df014caab4e46`。

**原文结论。** `binary_mode` 在 \(m\ge n\ge2\) 给出局部蕴含全局、精确平方值 (1)、全方向接触及实参数互异最近点。`local_iff_global`、`local_iff_value` 也允许 \(n=1\)。`local_ordinary` 给谱为一时的正交乘法充要判据，`odd_orbit_iff` 在 \(n=2d+1\) 给与显式 `oddTensor` 同轨的充要判据，`model_contacts` 给 (2) 的乘积为零判据。`cubic_descent` 以输入非零、非全局及 \(m\ge n>0\) 为条件，给出
\[
 \exists c,\delta_0>0,\quad \forall\,0<\delta<\delta_0,\quad
 \exists U\ne0,\quad\|U\|_F=\|T\|_F,\ \|U-T\|_F\le\delta,\
 \mathcal R(U)\le\mathcal R(T)-c\delta^3 .
\]
因此同时实现原文 (6) 和固定球面版本。

**压缩与平局。** 取谱为一的 \(T\) 及补行 \(D\)，记 \(L=T^*T+D^*D-I\)。以下论证只用 `ThirdOrder`，即一条在零点可微且正向可行的曲线若有 \(t^p f(t)\) 作能量增益下界，\(p\le3\) 且 \(f\) 在零点连续，则 \(f(0)\le0\)。局部能量极大蕴含这条条件。反向否定这条条件直接产生下降曲线所需的正系数。

* 把 \(T\) 的任选单位行 \(x\) 换成 \((x+t y)/\sqrt{1+t^2}\)，\(y\) 为 \(D\) 的任选单位输出坐标对应行。一次、二次系数给行正交和 \(\|x\|\ge\|y\|\)。\(m+1>n\) 保证某个非平凡行组合在一条二元坐标腿上的分量为零，故是纯张量。用补行在纯张量的等式得 \(\|D^*\|\le1\)。
* 任取二元正交基，\(L\) 的对角块为零，非对角块为一对互反的斜对称算子。因此 \(L^3\) 在乘积方向的二次值也为零。令 \(B=L-L^2\)，则 \((I+L)B=L-L^3\)。以 \(I+tB\) 作输入变换后只需 \(1+O(t^2)\) 缩放即可保持可行，故相应能量一阶系数为零。总行块的一阶系数也是零。遗漏块逐列的一阶项等于 \(\|D^*Dz\|^2-\|Dz\|^2-\|DLz\|^2\)，总和为零迫使 \(DL=0\)。
* 若 \(D\ne0\)，两侧都有行长一的单位输出方向。取支撑在 \(\ker L\) 且在纯张量上二次值为零的自伴 \(B\)，用其正交特征基构造 \((I+tB)^{1/2}\)。平方根在零点逐列可微，能量恰为一次函数。在等长行转动后同时用这族变换和反号变换，能量差形如 \(\pm t^2(a+t b)/(1+t^2)\)，先看两侧二阶再看三阶，必有 \(a=b=0\)。这给整个平局空间上同一标量二次型。用由任意两个斜块核向量构造的对称有向面积算子，排除两个独立的核方向。
* 所有遗失行因而共用第二因子 \(v\)。取其中一条单位遗失行作 \(b_0\otimes v\)，则 \(T(b_0\otimes v)=0\)。另一腿的伴随单射，进而 \(m=n\)。该腿本身也单射，故每一条遗失行均平行于 \(b_0\otimes v\)，遗失能量恰一。余下的 \(v^\perp\) 上存在正交斜结构，故维数为偶数。按正交对 \((u,Ju)\) 逐步补基给出共轭及全体正规轨道。
* 最后把能量增益转为比值下降，在非零点做径向归一化。可微性给原点附近线性的位移界，有限维范数比较把它换成 Frobenius 预算。常数可依赖给定张量，预算的全称量词保留。

第二批逐源编译及公开定理公理检查均已通过。第三次方的最优性例子和 §6 的稳定性估计不属于这 51 个模块的结论。

## 第三批 7 个模块

第三批在前两批的基础上新增 `Entry, Diagonal, CubeProbe, StarBound, CubicSharp, CubeFamily, CubeWitness`。入口为 `StructureCompetition.BinaryMode.CubeWitness`。累计 58 份文件的上述清单 SHA256 为 `c36b0702f4f83b3eba6cbd2f2e7cdf137b82918b9e36844e8c1036d388c003c0`。前三批 58 次逐源严格编译、317 个公开定理或引理的 `#print axioms` 及 58 次逐模块 `leanchecker -v` 均通过。三标准公理之外无依赖。

**原文 §5 的锐性。** 取 \(T_0=e_0^{\otimes3}+e_1^{\otimes3}\)。Lean 的两个下标为 0 和 1。`exact_cubic_order` 在同一预算给 \(c\delta^3\) 的存在下界和 \(200\delta^3\) 的全称上界。后者允许所有实 \(2\times2\times2\) 张量，不要求对称、同范数或预先谱归一化。常数 200 无最优性主张。

设 \(\|A-T_0\|_F\le\delta\le1/2\)，\(\sigma=\|A\|_\sigma\)。每项坐标误差至多为 \(\delta\)，且 \(\sigma\le1+\delta\)。在任一对角项 \(a=A_{iii}\) 的三个单下标邻居 \(x,y,z\) 上作原稿的三向测试，记 \(S=x^2+y^2+z^2\)。三项双变项的绝对值各至多 \(\delta^3\)，三变项的绝对值至多 \(2\delta^3\)。三条测试向量长度的积 \(r\) 满足
\[
 r\le(1+r^2)/2\le1+S/2+2\delta^3,
 \qquad a+S-5\delta^3\le \sigma r.
\]
这给 \(\sigma-a\ge S/2-11\delta^3\)，配合 \(\sigma+a\ge2-2\delta\) 得 \(a^2+S\le\sigma^2+25\delta^3\)。两组共八个坐标恰好无重无漏。于是 \(\|A\|_F^2\le2\sigma^2+50\delta^3\)，而 \(\|A\|_F^2\ge1/4\)，推出所述比值上界。

`cube_witness` 另给出原文显式路径。令 \(P=x_0y_0+x_1y_1,\ Q=x_0y_0-x_1y_1,\ W=x_0y_1-x_1y_0\)。在原输出坐标取
\[
 \tfrac12\sqrt{1+t}\,P(e_0+e_1)
 +\tfrac12\frac{\sqrt{1-t}\,Q+t\sqrt{1+t}\,W}{\sqrt{1+t^2}}\,(e_0-e_1).
\]
路径在零点解析，零值为 \(T_0\)。对整个 \(|t|\le1\) 有谱范数至多一，平方 Frobenius 范数恰为 \(2+2t^3/(1+t^2)\)。

## 第四批 21 个模块

第四批新增 `Alignment, ScaleFrame, Compress, Retain, SkewMax, SkewSet, SkewBuild, SkewAxes, TwinFrame, TwinEigen, TwinClamp, Residual, ResidualFloor, FloorComparison, FrameEnergy, KernelFloor, OrdinaryStability, OddWitness, OddAxis, OddClamp, Stability`。入口为 `StructureCompetition.BinaryMode.Stability`。累计 79 份文件的清单 SHA256 为 `77d36b7bce2c69baa48e226a7db819c5046baafd547176d7247f5f7bcdc1ecf4`。79 次逐源严格编译、419 个公开定理或引理的公理检查和 79 次逐模块重放均通过。

**原文 §6 稳定性。** `stability` 对 \(m\ge n>0,\ \|T\|_\sigma=1\) 给出谱归一化的全局极小者 \(U\)，满足 (7) 的 \(5\eta\) 与 \(24\eta\)。`stability_nine` 将其中的 \(24\) 换为 \(9\)，未主张常数最优。这里给出另一条证明，无需正算子平方根的迹范数估计。

取补全 \(F=(T,D)\)，令 \(L=F^*F-I\)，取其标准二元坐标下的斜对称块 \(K\)。在正交补上逐次选 \(K\) 的最大奇异平面。即使最大奇异值为零也可补足一整对。每平面取正交单位向量 \(u,v\)，满足 \(Ku=sv,\ Kv=-su\)。在二元积空间每平面给两条高方向和两条低方向
\[
 h_i=(e_0\otimes a_i+e_1\otimes b_i)/\sqrt2,\qquad
 l_i=(e_0\otimes a_i-e_1\otimes b_i)/\sqrt2,
\quad (a_i,b_i)=(v,u),\,(-u,v).
\]
对应的 \(F^*F\) 特征值为 \(1+s_i,\ 1-s_i\)。记 \(d\) 为选中的平面数，\(C=\sum_{i=1}^{2d}(1-s_i)\)。删去低方向，高方向放大到 Gram 值二，余部保持不变。其 Gram 变化在所有乘积向量上为零，因为每平面的两项正负抵消。

* 设 \(\tau\) 为最后一个平面的奇异值，\(c=1-\tau\)。未选部分的 \(K\) 算子范数至多 \(\tau\)。在 \(\ker T\) 的一组 \(r\) 维正交基上求和，再用 Bessel 不等式，得 \(C+(r-2d)c\le\|D\|_F^2\)。普通情形按 \(d=\lceil(2n-m)_+/2\rceil\) 选择。若 \(d>0\)，则 \(r\ge2d-1\) 且 \(C\ge2c\)，故 \(C\le2\eta\)。\(d=0\) 时 \(C=0\)。奇方阵 \(n=2d+1\) 的剩余一维斜块为零，可取 \(c=1\)，得 \(C\le\|D\|_F^2-1=\eta\)。
* 设调整后补全为 \(Y\)，被删正交单位方向总集合为 \(J\)。当 \(\operatorname{rank}Y\le m\) 时，在 \(\operatorname{range}Y\) 上作奇异向量分解，选等距读出，内积至少达到原投影读出。因放大的都是正交方向，所得 \(U\) 满足
  \[
    \|T-U\|_F^2\le\|U\|_F^2-\|T\|_F^2+2\sum_{j\in J}\|Tj\|^2 .
  \]
  普通情形只删低方向，和至多 \(C\)，即得 \(5\eta\)。
* 奇方阵需从余部再删一个方向。取 \(x\in\ker T\) 单位且正交于全部低方向，维数保证可取。令 \(y\) 是 \(x\) 在余部上的投影。由 \(\|Dx\|^2=1+\sum s_i\langle h_i,x\rangle^2\le1+\eta\) 及 \(C\le\eta\) 得 \(\|y\|^2\ge1-2\eta\)。若 \(y\ne0\)，选 \(z=y/\|y\|\)，则 \(\langle Dz,Dx\rangle=\|y\|\)，所以 \(1-\|Dz\|^2=\|Tz\|^2\le3\eta\)。若 \(y=0\) 则 \(\eta\ge1/2\)，任意余部单位 \(z\) 都足够。再删 \(z\) 后秩至多 \(n\)，乘积上恰损失 \(\langle z,x_1\otimes x_2\rangle^2\)，所以可行且平方能量 \(2n-1\)。容量不等式强制谱为一。上述压缩距离因而至多 \(\eta+2(\eta+3\eta)=9\eta\)。

## 第五批 3 个模块

新增 `RankTwo, Tilted, SharpStability`。最终单入口 `StructureCompetition.BinaryMode.SharpStability`。82 个源文件的上述清单 SHA256 为 `cba856a602714ccf2ad2a5e72a7e5641ec3ec5a4a32f7915b2784d87376fcadd`。82 次严格编译、433 条具名定理或引理的 `#print axioms` 和 82 次逐模块 `leanchecker -v` 均通过。逐模块按原导入重放，每次锁定一个模块，私有构建目录使用固定 4.37.1 依赖。此处为作者逐批检查记录，独立全环境核验另计。

**原文 §6 的阶数。** `stability_example` 给出每个实角 \(\theta\) 的原稿例子。`sharp_stability` 对任意 \(0\le\eta\le1\) 取 \(s=\sqrt\eta,\ c=\sqrt{1-\eta}\)，给出谱为一且亏损恰为 \(\eta\) 的实 \(3\times2\times2\) 张量 \(T\)。任意谱归一化的全局极小者 \(U\) 都有 \(\|T-U\|_F^2\ge\eta/2\)。证明复用第四批的成对选择，在零亏损的 \(U\) 上整个低方向对都在核中，故其矩阵秩至多二。取任意垂直于它的输出空间的单位 \(w\)，有
\[
 \|T-U\|_F^2\ge\|T^*w\|^2 =
 w_0^2+w_1^2+(cw_1+sw_2)^2+(cw_0)^2\ge s^2/2.
\]
末步由 \((2cw_1+sw_2)^2\ge0\) 与 \(c^2+s^2=1\) 得到，无需限制为小角度。

至此已覆盖原稿全张量的局部与全局主结论、分类、接触、最近点、定量下降、统一稳定性和两个锐性例子。采用不同证明处按上述各批说明。未将原文的每个辅助矩阵分解陈述另立同名定理。实对称二元型问题的允许扰动不同，另包处理。
