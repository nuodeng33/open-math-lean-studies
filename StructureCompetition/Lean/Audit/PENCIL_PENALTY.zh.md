# 第十章铅笔选择补篇六　二输出距离和主图的精确罚项

研究稿固定于 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree/PAIR-OBSTRUCTION.md` 第 5–6 节，承接 [四项首部检验](PENCIL_GUARDS.zh.md)。本批证明式 (8) 与式 (10) 的双标记图版本，包括平移、原始倍率、可变旧读出以及严格检验的稠密性。用到[实投影](REAL_PROJECTION_BLIND.zh.md)的有限维实量词消去。命名空间为 `StructureCompetition.PencilSelection`。

## 对象和结果

在同一前缀 \(P\) 上取标准弱对 \(F,G\in V^2\)，首一次数分别为 24、20，满足 \(A B\chi\det(6)\ne0\)。`RawPencil` 再取 \(a,b\in\mathbb R^\times,\ t\in\mathbb R\)，记
\[
 f(X)=aF(X+t),\qquad g(X)=bG(X+t),\qquad V_t=\{v(X+t):v\in V\}.
\]
\(\rho_{24}(f,g)\) 总取同一六门程序、两项分别不超过 24 次的实际读出。普通系数空间用 0 至 64 全部系数的欧氏范数，输入对取两个范数的最大值。对 44 次以下输出在尾部补零不影响距离。

`MarkedOutput` 取任意前缀及标准 \(F,G\)，存在**两个不同有限实位置** \(s,r\)，各有在该前缀上用首一十二次式相乘给出的真实标记。取任意 \(z\in V\)、整体非零倍数 \(a\) 和输入平移 \(t\)，输出
\[
 (aFG+z)(X+t).
\]
记其系数像为 \(M\)，闭包为 \(K\)。`MarkedOutput.actual` 逐次接门，给出同次真实七乘法程序。`marked_comparison` 给一个只依赖原始系数对的函数 \(\Lambda\)，其图是半代数集，在有守卫的点为正并在有守卫的任意紧子集有界。对每个这样的弱对和全部 \(z\in V_t\)，
\[
 \operatorname{dist}(fg+z,K)\le
 \Lambda(f,g)(1+\|z\|)\rho_{24}(f,g).
\]
旧读出 \(z\) 无须成为二输出距离中的第三个目标。此不等式用式 (7a) 恢复读出空间，故可以省略 \(h\ne0\)。`RawPencil.all_seven` 也把左边换成全部恰 44 次七门输出的闭包距离。

`penalty_identity` 对任意给定系数向量 \(Y\) 及原稿的全部守卫，包含 \(h\ne0\)，给出
\[
 \operatorname{dist}(Y,K)=
 \inf_{(f,g),\,z\in V_t}
 \left(\|Y-fg-z\|+\Lambda(f,g)(1+\|z\|)\rho_{24}(f,g)\right).
\]
`restricted_penalty` 允许进一步把弱解类任意限制，只需保留通过全部检验的真实双标记对。`penalty_one_mark` 给出要求一个真实乘积方向的版本。`weakPrice_eq` 则允许去掉 \(h\ne0\)。下确界中目标与弱解可同时变化。这一等式本身未把 \(K\) 换成全部七门闭包，也没有把变动的目标固定为 \(Y=fg+z\)。

## 由两项原始系数定义罚项

1. 对试验对 \((p,q)\)，先取 \(p_{24}\)，令 \(\bar p=p/p_{24}\)、\(q_*=q-q_{24}\bar p\)，再取 \((q_*)_{20}\)。这两个首项必须非零。用 \(\tau=-\bar p_{23}/24\) 平移 \(\bar p\) 与 \(q_* /(q_*)_{20}\)，得到 \(F',G'\)。`Usable` 只在 \(\deg p\le24,\ \deg q_*\le20\) 的条带内要求四项检验。其余位置仍定义映射。真实同时读出在两主元非零时按旧批秩证明必在条带内，归一化没有删行。`GuardedTrial.nearby` 从反例序列及条带内的标准对逐系数收敛得到可用邻域。
2. 用 \(F',G'\) 的十行恢复约化 \(H_*,T_*\)。这两个向量分别以 8、12 为首行，相互在对方首行处为零，且第 \(4,2,1,0\) 行全零。`retraction` 直接用第 \(12,8,4,2,1,0\) 行插值，映入旧空间且固定每一个旧向量。平移前后分别使用 \(\tau,-\tau\)，得到线性映射 \(L_{p,q}\)。这里选择固定行插值投影，无须求逆 Gram 矩阵。
3. `response` 记录 \(B=pq_*\) 及 \(L_{p,q}(X^i),0\le i\le64\) 的 65 行系数，取各列欧氏范数的最大值。此辅助映射 \(\mathcal A\) 对全试验空间有定义。用于真实同时输出时，`Joint24.ordinary_output` 保证 \(B+L_{p,q}z\) 是恰 44 次的真实输出，所有所需系数均已包含。输入较高次数的非可行试验只参与邻域和函数图的定义。对给定 \(z\)，由各系数不超过 \(\|z\|\)，两响应作用后的距离不超过 \((1+65\|z\|)\|\mathcal A(x)-\mathcal A(y)\|\)。
4. `ComparisonCost x c` 要求 \(c\ge1\)，且每个试验 \(y\) 满足以下至少一项
   \[
   \|\mathcal A(x)\|\le c\,d(x,y),\qquad
   \big(y\text{ 可用且 }\|\mathcal A(x)-\mathcal A(y)\|\le c\,d(x,y)\big).
   \]
   在可用邻域用有理映射的连续可微性取得局部 Lipschitz 界，邻域外以距离的正下界和响应局部有界性控制第一项。缩小半径后同一 \(c\) 对所有新中心仍适用。许可的 \(c\) 构成闭集，取最小值的 65 倍为 \(\Lambda\)。故其不依赖所选弱解代表、前缀见证或 \(z\)。`comparison_compact` 用有限子覆盖给紧集统一界。
5. 近处用上面的真实程序，远处用零属于普通输出闭包。后者由明确的可行例做非零缩放获得。对同一个 \(y\) 的两项读出代入后，再对 \(y\) 取下确界。半代数性由 `TrialScalar` 中有限加乘、实线性函数和总逆的图，配合 `RatioExtension` 中有限递推、实量词消去而得。`FactorGraph` 实际证明整个系数对空间上函数图半代数，空可行集按 Lean 实数空集下确界约定另行处理。

## 两个输出像的闭包与守卫稠密

`OrdinaryOutput` 允许第四峰为 12 且后两门均直接取前缀中的操作数。把真实第四门的八次、四次输入分别首一化并去常数，由维数六得到恰为某个 \(P.V\)。末两门的第 24、20 行小行列式非零。因此或已是两个不同有限位置，或是一处有限位置和一个直接二十次乘积。第二种情形设 \(F+sG\equiv pq,\ G\equiv uv\bmod V\)，其中 \(p,q,u\) 首一十二次，\(v\) 八次。令
\[
 D=uT-pq,\quad G_e=G+eD,\quad F_e=F-seD,\quad k=(G_e)_{20}.
\]
两个首一十二次输入相减至多八次，所以 \(\deg D\le20\)。当 \(ek\ne0\) 时，标准对 \(F_e,G_e/k\) 的标记位置 \(sk,(s+1/e)k\) 对应 \(pq,\ u(T+v/e)\)。把 \(k\) 并入整体倍率，令 \(e\to0\)，给出原普通输出属于 \(K\)。

`guarded_chart_path` 从任意双标记出发，在同一条前缀参数直线上把两标记的真实输入和旧项分别插值到 `genuineF`、`genuineF+genuineG`。每个十二次操作数以 \(T\) 加随前缀移动的 \(U\) 中向量表示。若两个标记值为 \(p(t),q(t)\)，令 \(\Delta(t)=(q(t)-p(t))_{20}\)，用 \((q-p)/\Delta\) 恢复下因子。沿该路径的两个端点 \(\Delta\ne0\)。在参数零处保持所求目标和连续性，参数一处有精确的全部非零检验。所有待检验量均在参数一处有合法的有理表达，因此分子、分母各只有有限个实根。`GuardPath` 在零的某个右邻域同时排除四项检验和 \(h\) 的零点。旧终读出沿同一前缀路径插值。故 \(M\) 中每个输出都在真实守卫输出闭包中。反向真实守卫输出已在普通图中。`marked_guarded_equal`、`ordinary_marked_equal` 从这三次包含取得相同闭包。真实守卫输出罚项严格等于零，结合三角不等式就给出式 (10)。

这一批以两个实际标记位置为主图定义。与 CUBIC-LINE 第 1 节的正参数坐标互换、全输出的非主图部分、式 (9) 的几乎处处固定目标罚项，以及任意给定 44 次目标上受检验的同一弱解都不在上述证明内。

## 作者侧复验

在上一批 150 源基础上分四段增加 14、7、9、10 个模块，逐源比对后在新目录复用已核验的不变制品。第二段另从源重建 `RealProjection` 至 `Quantifiers` 的 16 个文件。共 56 个新增项目模块全部以 Lean 4.37.1 单线程 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 严格编译，各自加锁执行 `leanchecker -v` 重放。公共导入对 1,176 个具名证明逐一打印公理，增量 247。`import all` 得 3,100 个互异常量，2,059 个定理常量，`collectAxioms` 与打印逐项相符。139 项无公理，161 项仅 `propext`，4 项仅 `propext` 和 `Quot.sound`，2 项仅 `propext` 和 `Classical.choice`，2,794 项用三项标准公理。

本包入口为 `FiniteCover` 和 `PenaltyIdentity`。按 `StructureCompetition/PencilSelection/` 开头的路径排序清单，新增 40 项 SHA-256 为 `5ef4a72784fa5a736ab28f82f129af517962492a3dc46b298c511d5aacb8f9b5`，全部 190 项为 `858725aabf219377b238890748c43c4298e094dd0537faf7ab6ae619ab51e508`。新增模块如下。

```text
ChartCase ChartMarks ChartPath ChartPrefix DistanceComparison FactorGraph
FunctionGraphs GraphNorm GuardPath GuardedDensity GuardedMarks LiftTwenty
MarkCoordinates MarkPath MarkedClosure MarkedComparison MarkedOutput NearbyTrials
OldRetraction OrdinaryOutput PathRows PathTests PenaltyIdentity PrefixPath Price
ProductPosition RatioExtension RationalBasis RationalPath RationalResidues RationalRows
RationalTrial RawPencil ResponseBound ResponseGraph ResponseSmooth TrialEstimate
TrialPair TrialSpace UsableGraph
```
