# 第九章　平面齐次映射与策略数

固定原稿为 [ANGULAR.md](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/StructureCompetition/ANGULAR.md)，SHA-256 为 `c72eab1ec2b2ed20b7d8ca2876a3ee864942c0965d004d7f884b05bb26445e19`。命名空间 `StructureCompetition.Angular`。沿用第七章 `StableCore.CoreEquivalence` 的最大开限制 `stableCore`、稳健点集 `robustLocus`、分量、输出闭包与菜单误差。

## 第一批　零点判据与有限乘积

`Cones, StableScales, UniformLifts, Vertex, Contraction, VertexMenus, Products, ProductCore, Components, ProductComponents` 共 10 个模块，入口 `ProductComponents`。按文件名排序的 `sha256sum` 行摘要 `98cf4dfef4d55511ac38e040bb49d4e2ca90e41b265f77400327042bcb72397b`。Lean 4.37.1 单线程 `--trust=0` 严格编译、36 项具名证明公理检查和 10 次逐模块重放通过。这里只记录作者核验。

**§5 的锥顶。** `Cone` 给出顶点、连续径向缩放和控制顶点邻域的连续大小函数。整个实赋范空间及任意含零、正伸缩不变的子集都有对应实例 `ambient`、`subcone`。设齐次次数为正整数，\(M\) 是最大开限制，目标取相对拓扑 \(L=\overline{f(P)}\)。正伸缩保持 \(M\)。`Homogeneous.vertex_iff` 在目标闭球紧的实赋范空间证明
\[
 0\in M \quad\Longleftrightarrow\quad f(M)=L.
\]
反向只须 \(L\) 中每个非零点在 \(M\) 有原像。`short_lifts` 在紧方向集上用有界开块的像给所有单位方向的原像取统一大小上界，齐次性再给任意小的目标选取小原像。因此 \(M\cup\{0\}\) 仍为开限制。这个证明也允许 \(L=\{0\}\)。若顶点在 \(M\)，显式同伦把整个 \(M\) 收缩至顶点。其唯一分量的像等于 \(L\)，对任意非空紧测试集、任意正菜单长度，`vertex_menu` 给 \(W_M=W_{\infty,\mathrm{target}}\)。

**§6 的一般乘积律。** 对任意有限指标集，各因子的输入和输出空间可以不同。`project_open` 证明任意开限制投影到因子后仍为开限制。`product_open` 由基本矩形处理反向。于是最大开限制、逐点开集和稳健点集分别与有限乘积交换。`stable_component_product`、`robust_component_product` 分别给出分量集之间的双射，同时证明对应分量的子集等式和输出闭包等式。

本批先给平面例子将使用的一般结果。§§1–4 的角度判据、最低次数、六次例子、扰动及 §6 的精确词数与误差留待后续。

## 第二批　齐次多项式、适当性与辐角提升

`Rays, Planar, Proper, Factors, SlitFactors, LinearLift, PhaseOrder, TurnCounts, AngularLift, LiftUniqueness` 共 10 个模块，入口 `LiftUniqueness`。累计 20 源清单摘要 `2151babb446fd804cfa5a6898d06706a7ab67b7bea1ba5e51710d721c0e7c67f`，新增 68 条具名证明，累计 104 条。本批严格编译、公理检查和各模块重放通过。

以 \(\mathbb C=\mathbb R^2\) 表示实平面。任意同次的两个齐次多项式把对应系数合成 \(p_j\in\mathbb C\)，即 `Planar` 使用的 \(\sum_{j=0}^d p_j x^{d-j}y^j\)。`Planar.proper_iff` 在正次数下证明适当映射恰为单位圆上无零点者。正向用零纤维紧性，反向在单位圆取模长下界，得到全平面的径向下界和趋于无穷性。

竖直方向不消失保证 \(p(t)=f(1,t)\) 恰有 \(d\) 次，且无实根。按重数分解 \(f=c\prod(y-a x)\)。对根 \(a\) 用虚部同号的参考根 \(\pm i\)。两线性因子的比在整个单位圆都避开非正实轴，故可取实解析主辐角，叠加参考因子辐角给 `linearPhase`。半周增量为 \(\operatorname{sign}(\operatorname{Im}a)\pi\)。任意开半周内两方向的像行列式为 \(\operatorname{Im}(a)\sin(t-s)\)，不为零。由连续单射及半周端值，每个因子严格按其朝向转动。

`Planar.lift` 将各因子角度相加，给正负朝向数 \(p,q\)，满足 \(p+q=d\)，绕数 \(\nu=p-q\)，\(\phi(t+\pi)=\phi(t)+\nu\pi\)。对 \(s<t<s+\pi\) 和 \(d>0\)，有 \(-q\pi<\phi(t)-\phi(s)<p\pi\)。`Lift.shift` 证明任意连续辐角仅差固定整圈，`Lift.unique` 和 `Lift.counts` 将绕数和半周估计转移给任意实解析提升。

## 第三批　局部开性、临界振幅和最低次数的下界

`Representatives, Sweep, Surjectivity, AnalyticAngles, LocalTurns, InteriorLevels, OpenDirections, AngleChart, PolarLift, PolarOpen, OpenRays, AngularCore, Adaptive` 共 13 个模块，入口 `Adaptive`。累计 33 源清单摘要 `550025166c710be2999c5f72413b70adcfef3e74c71f99ccff3d6b3d9ea03118`。本批严格编译、69 项具名证明公理检查、逐模块重放通过，累计 173 条具名证明。

**§§1–2。** `MapData` 指定实齐次多项式、正次数、满射和上一批的辐角提升。`Planar.map_data` 从原稿的适当满射假设直接构造这些数据。满射保证提升不恒定，实解析性保证各紧区间内临界角只有有限个，每个局部极值都严格。对实角，逐点开性 `Crossing` 等价于无局部极值。由连通性，每个内点水平都有开交点。若全为极值，两个闭半水平集的内部覆盖实线且都非空，交点附近提升会恒定。

在正半径点，`angleAt` 取以给定输入射线为中心的连续局部分支。目标角改变时，连续函数 `polarLift` 由新的输入角和目标模长反求半径。反方向把同模长目标弧拉回原像邻域，两角相差小于整周，故相等。这证明 `nonzero_open`，其中包括导数为零的非极值点。原点处用统一径向下界和满射证明逐点开。

若 \(\nu=0\)，提升以 \(\pi\) 为周期，值域为紧区间，振幅 \(A\) 是两端之差。满射等价于 \(A\ge2\pi\)。若 \(\nu\ne0\) 或 \(A>2\pi\)，所有方向都有开交点，最大开限制含零、可缩且像为全平面。若 \(\nu=0,A=2\pi\)，公共极值射线缺开原像，最大开限制恰为逐点开集去掉零，亦等于稳健点集。这给原稿式 (1)。`MapData.adaptive` 通过稳健开点的稠密性给出两种自适应误差均为零。

从最小值角出发，将最大值角移至紧接的半开半周。零绕数强迫正负朝向数相等，设均为 \(m\)，于是 \(d=2m\) 且 \(A<m\pi\)。`degree_six_necessary` 对平面上任意非空紧测试集证明，若单策略稳定误差为正，则次数为偶数且至少六。完整的单策略判据还需分量闭像的分析。

## 第四批　最大单调区间、闭扇形与任意范数

`Neighbors, Sectors, SectorCover, SectorComponents, StrictPieces, MaximalPieces, ClosedArcs, SectorOutputs, Equivalence, ShortArcs, OneMenu, ClosedOutputs, RadialDistance, BallSphere, AngularCriterion, Presentations` 共 16 模块，入口 `Presentations`。累计 49 源清单摘要 `17eeb2ce44c747c0186cc837016fcb171de1d675b90f12132364aca5e90cc4b0`。本批严格编译、72 项具名证明公理检查和逐模块重放通过，累计 245 条具名证明。

**式 (2) 的双向证明。** 在零绕数、振幅恰一整圈时，从一个最小值角起截取整周。两端都为极值角，内部极值角有限。相邻极值之间的开扇区连通且互不相交，每个开点恰属其中之一。`sector_equiv` 给出这些区间与最大开限制的连通分量的双射。只要某闭区间内部没有局部极值，端值便不相同且每个内点的角度严格介于两端之间。在所有子区间应用此事实，得到严格单调。左右端都是极值时，这个单调区间无法继续延长。

`sector_closure` 在极坐标中取闭包，给非负半径乘闭角区间的像，包括原点。每个最大单调区间若扫过至少一整周，其开扇区落入某个分量，该分量的闭输出是全平面。反向若所有最大单调区间角度变化都严格小于 \(2\pi\)，每个分量的闭输出都遗漏一条非零射线。这里用 `MaximalPiece` 量化全实线上的闭区间，既不依赖初始切口也不要求预先给定转折点表。

`MapData.criterion` 对任意同胚重标后的度量目标和与每条正射线相交的紧测试集给充要条件。沿用第七章有限策略的严格优势定理。对任意实范数，`angular_criterion` 用 `WithNorm` 同时改变测试球面和误差度量，结论为
\[
 W_1^M>0\quad\Longleftrightarrow\quad
 \nu=0,\quad A=2\pi,\quad
 \text{每个最大单调区间的角度变化严格小于 }2\pi.
\]
`component_scale` 用连续径向路径证明每个最大开限制分量在正伸缩下不变。由闭输出锥的距离齐次性，任一有限非空菜单在单位闭球和单位球面的最坏误差相同。`Planar.polynomial` 逐系数证明实多项式映射条件，再由第七章 `SemiGeometry.Minima` 的 `least_errors` 和 `strict_iff`，得到 `Planar.least` 以及 `MapData.presentations`。因此所有保留输入点的连续半代数呈示都受这一严格优势判据约束。

## 第五批　六次映射的阈值与转折角

第 50 至 62 源从 `CoordinateForms` 至 `ExactAngle`，新增 75 个具名声明，累计 320 个。按文件名排序的源清单摘要为 `ae86bf6b818addef03154713f57664dc2b4eb2ec71ac10acc2738951542ac1f3`。本批 13 源按前述选项编译、检查公理并逐模块重放通过。

`sextic η` 逐项定义原稿 §3 的实部与虚部。`six_exists` 对每个 \(\eta>0\) 选取起点为零的实解析辐角提升。先排除单位圆上的零点，再以虚部符号和中间值性质将第一象限分成两个开半圆。四分之一转的共轭关系给出 \(\varphi(t+\pi/2)=2\pi-\varphi(t)\)，故绕数为零，振幅恰 \(2\pi\)，由前批判据得到满射。

在斜率图上直接对 \(P\sin\varphi-\eta V\cos\varphi=0\) 求导。决定导数符号的多项式分解成
\(2t^5(u+1)(u^3+4u^2-2u+2)\)，其中 \(u=t-1/t\)。
以三次式在 \(u\le-4\) 上严格递增、在 \(u\ge-4\) 上为正证明唯一根在 \((-5,-4)\)。据此在正斜率一侧依次得到严格增、严格减、严格增三段，内部极小点 `bend` 的斜率为 \((\sqrt5-1)/2\)。`SixLift.cosine` 和 `SixLift.angle_bounds` 给
\[
\psi=\varphi(\mathrm{bend})\in(\pi/2,\pi),\qquad
\cos\psi=-10\sqrt5/\sqrt{500+\eta^2}.
\]
本批止于角度，下面另核分量的闭输出和欧氏误差。
