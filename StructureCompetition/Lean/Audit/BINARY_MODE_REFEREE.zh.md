# 第九章第三关 · 二元模态首批 21 个证明模块

**本批数学审计通过。** 研究基准为提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [BINARY-MODE.md](../../BINARY-MODE.md)，审查对象为 `StructureCompetition/Lean/StructureCompetition/BinaryMode` 目录的 Git 子树 `df7c252fcc86fa64f385e81ec411ea99190e1b5b`。下表按原论断逐项区分已经得到的结论与其他义务。

| 原稿 | 本批覆盖 |
|---|---|
| 开篇谱比值与 (1) | 全部 \(m\ge n\ge2\) 的全局最小值及达到最小值的实例 |
| 等号与最近秩一张量 | 普通情形正交乘法的充要性，奇数方阵的乘积亏损公式和接触集，所有全局极小张量有连续统多个最近张量 |
| §1 补全 | 乘积范数上界等价于存在附加行，使所有乘积方向恰达到指定平方范数。显式斜对称交叉块及算子范数尚未作为独立 Lean 结论给出 |
| §2 大输出情形 | \(m\ge2n\) 时所有局部极小均为全局极小，允许零列和重奇异值 |
| §2–4 的其余分类 | \(n\le m<2n\) 的局部到全局结论和奇数方阵的唯一正交轨道仍需后续证明 |
| §5–6 | 本批未证明三阶下降、最优指数、稳定性常数和相应尖锐性 |

## 一、核对模型、分母与极值量词

[Core](../StructureCompetition/BinaryMode/Core.lean) 的张量是 \(\mathbb R^2\otimes\mathbb R^n\to\mathbb R^m\) 的任意连续线性映射。有限维时这一表示不会遗漏线性映射。谱范数是仅在单位乘积向量上取最大值，区别于在整个张量积单位球面上取算子范数。输出方向由欧氏范数实现。Frobenius 范数平方为 \(\mathrm{tr}(T^*T)\)，`energy_basis` 允许任意正交归一基。`spectral_isGreatest` 使用紧性和 \(n>0\)，使最大值可达。

[Global](../StructureCompetition/BinaryMode/Global.lean) 中极小定义都排除零张量。局部极小取非零集合的相对邻域。这里的拓扑来自连续线性映射空间，在有限维与 Frobenius 拓扑一致。[Saturation](../StructureCompetition/BinaryMode/Saturation.lean) 从任一乘积正交归一基给出总亏损
\[
  2n s^2-E=\sum_{i,j}\bigl(s^2-\|T(e_i\otimes f_j)\|^2\bigr),
  \qquad s=\|T\|_\sigma,\quad E=\|T\|_F^2.
\]
把任意一个单位乘积延拓为这样的基，就得到每个非负项都不超过总亏损。特别地 \(T\ne0\) 时 \(s>0\)，分母和等号判断均有依据。总亏损为零等价于所有单位乘积饱和。由齐次性恢复一般输入，两个零因子分支单独处理。

## 二、独立复算奇数方阵的界与接触集

[OddBound](../StructureCompetition/BinaryMode/OddBound.lean) 对方阵笔 \(T_x(v)=T(x\otimes v)\) 使用 \(\det T_{-x}=-\det T_x\) 和单位圆的连通性。无论行列式恒为零、在端点已经为零，还是中途变号，都得到单位 \(u,v\) 使 \(T_u v=0\)。于是至少有 \(s^2\) 的总亏损。这个论证需要输入输出维数相同且为奇数，未将奇数结论扩大到 \(m>n\)。

取等时，含 \(u,v\) 的任意乘积基除该点外都饱和。独立检查 [Defect](../StructureCompetition/BinaryMode/Defect.lean) 和 [Contacts](../StructureCompetition/BinaryMode/Contacts.lean) 的两次极化。若 \(c\|x\|^2-\|Ax\|^2=0\)，把 \(tx+y\) 代入非负二次型后，一次系数必须为零。因而只在基的一根轴上有亏损时，整个亏损二次型就是轴坐标平方乘轴亏损。先固定第二个基向量应用，再固定第一变量应用，得到
\[
  s^2\|x\|^2\|y\|^2-\|T_x y\|^2
     =s^2\langle u,x\rangle^2\langle v,y\rangle^2 .
\]
对非零张量，单位乘积接触恰在两个内积至少一个为零时发生。这给出 (2) 所需的接触几何。`odd_classification` 右边是 `OneLoss` 能量恒等式。它本身未构造从任意等号张量到 (2) 的正交基变换。

[Frames](../StructureCompetition/BinaryMode/Frames.lean)、[Even](../StructureCompetition/BinaryMode/Even.lean) 的等距嵌入与四分之一转动可在 \(n\) 为偶数时选 \(k=n\)，在 \(n\) 为奇数且 \(m>n\) 时选 \(k=n+1\)。[OddModel](../StructureCompetition/BinaryMode/OddModel.lean) 则把转动在剩余的一维上定义为零。直接展开输出范数可得亏损正好是原稿中的 \(y^2u^2\)。[Sharp](../StructureCompetition/BinaryMode/Sharp.lean) 实现两个容量 \(2n,2n-1\)，再以正比值平方比较得到全局极小值。该推导不依赖后续局部分类。

## 三、最近点的量词与区分

[Projection](../StructureCompetition/BinaryMode/Projection.lean) 的 `RankOneCone` 是完整三因子的秩一锥，含零。任一非零锥元可把前两个因子归一化，尺度移到输出因子。若任一输入为零，可令输出因子为零。对 \(z=u\otimes v\) 单位，沿 \(z\) 取正交归一基，得到
\[
  \|T-\langle z,\cdot\rangle w\|_F^2
    =E-\|Tz\|^2+\|Tz-w\|^2.
\]
达到下界的必要与充分条件正是乘积接触且 \(w=Tz\)。这同时给出单位范数版本的距离公式。

`common_contact_factor` 给出一个固定的单位第二因子，适用于所有单位二元方向。奇数方阵选 \(v^\perp\) 中的单位向量，这里确实要求 \(n\ge2\)。[Nearest](../StructureCompetition/BinaryMode/Nearest.lean) 用 \((1,t)\) 的单位化方向参数化。把两个候选投影同时作用在 \((-t,1)\otimes v_0\) 上，其中一个为零，另一个是非零接触输出的倍数，故参数必须相同。由此证明不同的最近张量本身有连续统多个，避免了正负号表示重复的问题。

## 四、补全的边界情形

[Quadratic](../StructureCompetition/BinaryMode/Quadratic.lean)、[PolarRow](../StructureCompetition/BinaryMode/PolarRow.lean)、[MixedBound](../StructureCompetition/BinaryMode/MixedBound.lean) 直接构造新的一行。令 \(b_0,v\) 为接触对，\(b_1\) 为正交方向，\(x=x_0b_0+x_1b_1\)。令
\[
 D_x(v,y)=s^2\|x\|^2\langle v,y\rangle-\langle T_xv,T_xy\rangle,\qquad
 \rho=s^2-\|T_{b_1}v\|^2.
\]
极化消去 \(x_0^2\) 项后 \(D_x(v,y)=x_1 L(x,y)\)，其中 \(L\) 对 \(x,y\) 分别线性。\(D_x(v,v)=x_1^2\rho\)。对非负二次型用判别式界得到 \(L(x,y)^2\le\rho D_x(y,y)\)，先在 \(x_1\ne0\) 约去平方，再沿 \(x+t b_1\) 连续延伸至 \(x_1=0\)。判别式的二次项为零时以一次函数在全实线非负处理。

[Augment](../StructureCompetition/BinaryMode/Augment.lean) 加上 \(L/\sqrt\rho\) 一行。若 \(\rho=0\)，原轴已全部饱和，Lean 的附加行取零。该分支没有约去零因子。若 \(\rho>0\)，新行恰填满 \(v\) 轴且保持整体上界。饱和后亏损对第二变量沿 \(v\) 的平移不变。[Blocks](../StructureCompetition/BinaryMode/Blocks.lean) 和 [Completion](../StructureCompetition/BinaryMode/Completion.lean) 因此可以移到 \(v^\perp\) 归纳，允许输出维数随归纳增加。零维起点的第二因子恒为零。上界取得宽于真实谱范数时，再叠加适当倍数的恒等映射补齐。

在数学上，若 `Completes T 1` 给出附加映射 \(D\)，把叠加图的两片记作 \(A,B\)，测试二元方向 \((1,0),(0,1),(1,1)\) 后极化，便有 \(A^*A=B^*B=I,\ A^*B+B^*A=0\)。于是 \(K=A^*B\) 斜对称且为压缩，叠加图的 Gram 矩阵即原稿的 \(H(K)\)。反向对正半定差取平方根可恢复附加行。本段解释与原稿 (3) 的关系，区分于这批已经在 Lean 中导出的乘积范数等式。

## 五、大输出情形与其余范围

[SingularFrame](../StructureCompetition/BinaryMode/SingularFrame.lean) 选 \(T^*T\) 的一组特征正交基，非零像归一化，零像借输出空间的剩余维数补齐。此处使用 \(m\ge2n\)，无简单谱假设。[Interpolation](../StructureCompetition/BinaryMode/Interpolation.lean) 把每个像长度 \(\lambda_i\) 变为
\(\sqrt{(1-t)\lambda_i^2+t s^2}\)。在 \(t=0\) 逐列恢复原映射，在 \(0<t\le1\) 每个单位乘积测试不超过 \(s\)，能量变为 \((1-t)E+2nts^2\)。若原张量不是全局极小点，此量严格增加，新张量仍非零。[LargeOutput](../StructureCompetition/BinaryMode/LargeOutput.lean) 由右邻域取得矛盾。零像列会产生平方根尺度的变化，该连续路径本身没有被用作小输出情形的三阶定量证明。

## 六、审计记录

本次第三关逐个对照 21 份证明源码及其导出，核验模型、外部量词、退化分支和上下游蕴涵。共 1790 行，按源码计 127 个公开引理或定理。[审计导入](AxiomsBinaryMode.lean)列有 127 个具名检查。本记录不替代内核重建和独立第四关。21 源摘要按纯文件名到文件 SHA-256 的字典排序、紧凑 JSON 再作 SHA-256。

| 对象 | 指纹 |
|---|---|
| 原研究稿 | `95acc221b974e66265ded360aa5e0435f561a73725a329ef1e9fb16dddcd149c` |
| 21 份源码目录树 | `df7c252fcc86fa64f385e81ec411ea99190e1b5b` |
| 21 份源码合计 | `d8b0709d381bc6983b293973adc170663f1dbf801a41ecf6f15f38ae50fea6e2` |
| [导出](../StructureCompetition/BinaryMode.lean) | `aa5a950ea90236774277038fb9816230e06e7660fd7a23f3b353079672d59445` |
| 审计导入 | `d7d3517765436a8658505be53ee697f6f77d23fe602a75b360e4f96373238fd2` |
