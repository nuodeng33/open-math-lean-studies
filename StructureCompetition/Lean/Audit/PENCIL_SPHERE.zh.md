# 第十章铅笔选择补篇七　主图坐标和固定目标罚项

承接[变动目标的距离等式](PENCIL_PENALTY.zh.md)。固定研究稿 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree/`，对照 `CUBIC-LINE.md` 第 1 节、`PAIR-OBSTRUCTION.md` 第 6 节、`WORST-ERROR.md` 第 1 节。命名空间为 `StructureCompetition.PencilSelection`。

## 一、实际主图

`polar_pair_iff` 和 `polar_output_iff` 证明双标记主图与原稿正参数极化坐标逐点相等，既包括自由旧读出，也包括最后整体非零缩放和输入平移。给定两个位置 \(s>r\)，去掉四个十二次操作数的常数，各项均可写成 \(T+u\)，其中 \(u\) 由 \(H,X^4,X^2,X\) 四个方向表示。去常数只改变一个旧向量。记两对偏移为 \((u,v),(w,z)\)，则 \(u_8+v_8-w_8-z_8=s-r\)。令 \(t=(s-r)/4>0\)。

先对 \(u,w\) 取半和与除以 \(2t\) 的差，对 \(v,z\) 同做。将两个半和再取半和、半差得到 \(M-T,N\)，对两个商同做得到 \(R,K\)。由第 8 行知 \(R\) 的首项为 \(H\)。于是
\[
 P_\pm=(M+N\pm t(R+K))(M-N\pm t(R-K))=A\pm 2t B,
\]
\[
 A=M^2-N^2+t^2(R^2-K^2),\qquad B=MR-NK.
\]
由相减得到 \(G-B\in V\)，再由第一标记得到 \(F-A-bB\in V\)，其中 \(b=2t-s\)。反向从这种极化式分别读出 \(2t-b,-2t-b\) 两个不同位置。\(t\) 直接是正平方根参数，避免把 \(\kappa=t^2\) 当成任意实数。

`Parameters44` 有 45 个实坐标。0–7 是前缀，8–23 是极化数据，24 是 \(b\)，25–42 是三个独立旧向量各六个系数，43、44 是倍数与平移。`active_iff` 的像恰为真实双标记、四项检验和 \(h\ne0\) 同时成立的输出。`semi_guarded_targets` 用实投影证明这一像在完整系数空间内半代数。平移的有限公式只在已证明基底输出恰 44 次的活动域上与物理输出相认。

## 二、固定目标与本质上确界

`Target44` 为 65 行环境中的次数至多 44 的线性子空间，继承欧氏系数范数。`Directions44` 为它的单位球面。`angleMeasure` 取该子空间自身体积诱导的球面测度。令 \(E_7\) 为全体七门、输出恰 44 次的闭包到单位球面上各点的最大距离，\(E_*\) 为双标记主图闭包的相应最大误差。`full_greatest`、`chart_greatest` 均证明达到。两者的单位目标都允许最高行等于零。

对弱对的任何附加条件 \(R\)，取
\[
 D_R(Y)=\inf\left(\{1\}\cup
 \{\Lambda(f,g)(1+\|z\|)\rho_{24}(f,g): R,\ z\in V_t,\ fg+z=Y\}\right).
\]
插入 1 使精确弱分解为空时的值也为 1。`spherical_bounds` 无条件证明
\[
 0\le E_7\le E_*\le\operatorname{ess\,sup} D_R\le1 .
\]
点上先用变动目标比较，再用距离的连续性把几乎处处的界推广到整个球面。无需连续选取最优弱分解。

若 \(R\) 至少包含所有通过完整检验的真实双标记对，`chart_price_iff` 进一步证明
\[
 E_*=0\quad\Longleftrightarrow\quad\operatorname{ess\,sup} D_R=0 .
\]
`chart_residual_price` 对应 \(h\ne0\) 的原始弱解，`chart_single_price` 还要求原弱对有至少一个真实乘积位置。证明的量词顺序如下。

1. `chart_dense_iff` 由非零缩放和上一批的闭包恒等式，把 \(E_*=0\) 换成真实受检验输出在整个系数空间稠密。
2. 对任意非恒零实多项式函数 \(p\)，取 \(p(a)\ne0\)。每条 \(a+t x\) 上至多有限个坏 \(t\)，由 Fubini 可固定一个 \(t\ne0\)，使几乎所有 \(x\) 都好。用可逆仿射变换的零集保持性得到 `polynomial_ae_ne`。有限个非平凡符号测试在几乎每点都局部不变，因此稠密半代数集的内部有满测度。
3. 内部的非零缩放不变性和球面测度的径向定义将零测例外传到球面。`chart_zero_ae` 于是给出几乎处处真实受检验输出，可取精确分解且罚项为零。

### 本批边界

`ExceptionalCover.price_iff` 对全部七门误差的反向蕴涵仍显式要求 `ExceptionalCover`，即主图闭包未覆盖的实际同次输出都落在某个闭的空内部集合内。该例外控制是另一项证明义务。本批的无条件结论为上式中的 \(E_*\) 版本和 \(E_7\le\operatorname{ess\,sup}D_R\)。没有判定七门是否稠密，也未从某个弱对的严格分离推断整预算的正误差。

## 三、作者核验

按上一批 190 源的固定版本和依赖，分两段增加 11、7 项，另由源重编 `RealProjection.Coordinates` 与 `RealProjection.AtZero`。在新目录只复用逐源匹配的不变制品。共 20 个新增项目模块全部单线程严格编译、逐模块加锁重放，采用 Lean 4.37.1 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`。入口 `FiniteCover`、`SevenReduction`。公共导入逐项核验 1,284 条具名证明，增量 108。全导入 3,294 个互异常量、2,201 条定理常量。`collectAxioms` 与 `#print axioms` 每项一致，139 项无公理、165 项仅 `propext`、4 项仅 `propext` 与 `Quot.sound`、2 项仅 `propext` 与 `Classical.choice`、2,984 项使用三项标准公理。

以 `StructureCompetition/PencilSelection/` 起算并按完整路径排序，新增 18 项的清单 SHA-256 为 `4421e83062fd18b69021b02d78c09897b343a927524018218d1b0afa839076b3`，合计 208 项为 `f7b54a9cb1b4ead4dcb692956c2a5fb770adeb0c1a4287ca3e25c8fd2ee2b18a`。

```text
ChartAlmostEverywhere ChartParameters ChartSphere ConicMeasure DenseSigns
ParameterCover ParameterImage PolarChart PolarFrame PolarInverse PolarPositions
PolarSplit PolynomialImage PolynomialNull PolynomialRows SevenReduction
SphericalBound TargetPenalty
```
