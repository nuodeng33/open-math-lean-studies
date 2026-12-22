# 第十章铅笔选择补篇三　有界解析规则和最小规则数

原稿固定为 `084c682fdabdd61b3dacb44b6bfecb195a22f322:MultiplicationBudget/general-degree/PENCIL-SELECTION.md` 第 3 节。前提、两种位置的含义和原始平方数据见 [任意方向](PENCIL_DIRECTIONS.zh.md) 及 [误差极限](PENCIL_ESCAPE.zh.md)。本篇使用命名空间 `StructureCompetition.PencilSelection`。

## 定理与适用范围

`two_rules` 和 `shifted_two_rules` 取同一前缀 \(P\)、铅笔 \(F,G\)、图 \(D\)，假定 `Realizes P F G D`，\(P.h\ne0\)，两个不同的 `GoodRoot` 和 `GoodInfinity`。对任意 \(b\in\mathbb R\)、\(v\in V\)，可以使用 \(F_0=F+bG+v\)。给定任意实下界 \(R\)，两条规则覆盖所有实射影方向。每条规则定义在非零平面中的开锥上，定义域与取值在所有非零实缩放下不变，故正负代表一致。`TwoRules.arcs` 给出有限闭弧覆盖，每段所在的同心双倍开弧上仍使用同一条实解析规则。

每个输出 `Selection` 含位置 \(x,y\)，误差 \(d,e\)，四个实际首一十二次操作数。`SelectsAt` 要求 \(x\ne y\)、\(|x-y|>R\) 以及
\[
 d,e\in\mathcal D,\quad a d+b' e=0,\quad
 F_0+d+x(G+e)-p\in V,\quad F_0+d+y(G+e)-q\in V ,
\]
其中 \((a,b')\) 为所选方向，\(p,q\) 为两对操作数的实际乘积。`SelectsAt.plane`、`program`、`combination` 和 `rows` 接入实际六门程序，保留 \(aF_0+b'G\) 的全部系数和两个因子的第 7 行及以上。规则内连续变化的所有多项式均逐系数实解析。`WithinBound` 给一个共同严格上界，控制两个位置、\(1/(x-y), x/(x-y), y/(x-y)\) 的绝对值，以及两个低误差、四个操作数和两个旧读出的任意行绝对值。`SelectsAt.interpolate` 核对这些系数复原的正是两个修正后因子。上界可以依赖固定铅笔和 \(R\)。

`exactly_two_rules` 和 `restored_rules` 另要求 \(F,G\) 首一、次数分别为 24、20，且原始铅笔的真实标记位置至多一个。此时仅要求全局两个连续有限位置和 `atPositions` 的实际乘积可行性就已经产生矛盾，故以上两条规则为最小数目。`IsMark.position_eq` 和 `SelectsAt.positions` 将所选程序接回这一必要性判据。单规则下界没有假定操作数有统一界。位置若无序，可以按大小连续排序。原始标记唯一性的适用条件、从任意 44 次目标取得带守卫弱解的数值盒和一般五门闭包下界仍须另证。

## 局部求解

有限方向的 `GoodRoot.branch` 把移位 \(\tau\) 和第一位置视为联合参数。极限最后方程关于待求量的斜率为 \(h\alpha_a^2/(2(a-\tau))\)，非零，`analytic_crossing` 通过偏导和实解析隐函数定理给出联合解析解。靠简单根正侧固定第一位置，使实际位置间距严格超过给定下界。`EndGuard.persistence` 保留所有分母、正性和间距，`GoodRoot.local_plan` 给出 \((-\tau e,e)\) 的解析修正。若一根等于 \(\tau\) 就使用另一根。

平行方向采用同时正则化。令 \(s=w^2u\)，位置 \(t_\pm=m\pm1/w\)，记原缩放条目为 \(M\pm wN\)，\(k=1-sm\)。在方向 \(sF+G\) 下所需修正为 \((d,-sd)\)。把两侧分别乘以对方的除数 \(1-st_\mp=k\pm wu\)，得到
\[
  (k\pm wu)(M\pm wN)=(kM+w^2uN)\pm w(kN+uM).
\]
`Tilt` 与 `TiltSystem` 因而可直接复用原来的二列线性解和最后标量方程。原点 \((w,u)=(0,0)\) 的最后方程关于 \(m\) 是斜率 \(h(\lambda-r)^2\) 的仿射函数。`GoodInfinity.tilt_branch` 得到联合解析中点。固定一个足够小的正 \(w\) 后令 \(u=s/w^2\)，取得原坐标 \(s\) 上的解析规则。`TiltGuard.conditions` 撤销交叉乘法和平方缩放并检验原始分母为正。整个推导没有从连续穿越擅推解析性。

`Realizes` 本身只对每个实参数给一个平方代表。为保证实际操作数也解析，`Realizes.center` 从代表中减去常数项。平方的第 13 行及以上由图唯一给出。一般引理 `analytic_monic` 对首一 \(d\) 次多项式，从平方第 \(d+n\) 行扣掉所有较高系数贡献后得到两倍的第 \(n\) 行，由高到低递推至 \(n=1\)。常数已固定，故 `Realizes.analytic_centers` 不需要原先见证有正则性。最后由 `IsCenter.realize` 将差向量的一半加到和减出中心，精确取得四个操作数。

## 两条规则与共同界

`uniform_intervals` 给有界仿射段上的统一局部半径。`Grid`、`Alternating` 按整数中心序号奇偶分组，同组开区间互不相交。两个仿射规则在左右两端都严格等于同一倒数图上的规则。`ConeRule` 用比例坐标延拓到整个穿孔平面，证明竖直方向也有完整解析邻域。`SelectionWeights` 中八个待界多项式在可行时均至多十二次，因而只需对有限个系数取局部界。`LocalBounds` 和 `BoundedRules` 先取解析及有界条件成立的邻域，再用单位球面的紧性和开集族的单调性取共同界。`ShiftSelection` 恢复 \(F_0\)，两个位置同时减去 \(b\)，上误差改为 \(d+be\)，实际操作数不动。

## 复现记录

作者侧使用 Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。在空项目输出目录重建至 `Sixth`、`ConeRule` 的 82 个本包源与 30 个本地上游模块，随后只复用逐源比对相同的这 112 项制品，在新目录增加 8 项至 `FiniteCover`。两批合计 120 项均单线程逐源 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`，逐模块锁定 `leanchecker -v` 重放。曾有一次文档换行让声明提取误读 `theorem with`，已修正文档并从空目录重新开始，未跳过提取错误。

新增 29 项按相对路径排序为 `ActualProgram AffineRules Alternating AnalyticCrossing AnalyticEnd AnalyticEntry AnalyticHead AnalyticRows AnalyticTilt Arcs BoundedRules Centers ConeRule FiniteCover FinitePlan Grid LocalBounds LocalEnd LocalTilt Partners Prescription Selection SelectionGerm SelectionWeights ShiftSelection Tilt TiltPlan TiltSystem TwoRules`。按前篇相同算法，新增清单摘要 `d0b807de13bb5e6c43e88efa449eed6439112289187dacbb7834218a0d5ffac1`。基线 61 项摘要 `b9cdf1209cac998edb3dd05f2782b5130c0277f4b74fe88811eba29bd27a07a9` 保持不变，合并 90 项摘要 `3d08e885da47ea8e9a0817ef2a9133aeb58ac878110c16b39ef904d4064034cd`。最终双入口为 `StructureCompetition.PencilSelection.Sixth` 和 `StructureCompetition.PencilSelection.FiniteCover`。

本包新增 126 条具名证明，合计 609 条，公开导入逐项打印公理。全导入 1,765 个互异常量，1,108 个定理条目，全部 `collectAxioms` 与逐常量 `#print axioms` 一致。127 项无公理、126 项仅依赖 `propext`、4 项依赖 `propext` 与 `Quot.sound`、2 项依赖 `propext` 与 `Classical.choice`、其余 1,506 项只用这三个标准公理。本记录限于作者侧核验。
