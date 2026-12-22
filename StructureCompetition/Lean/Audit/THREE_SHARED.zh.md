# 10-X · 逐目标的显式程序、共享成本与有限菜单间隙

研究源为提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [THREE-SHARED §§1–3、5](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/MultiplicationBudget/general-degree/THREE-SHARED.md)，Git 对象 `c89c7a266fc52921fa2dc036483339f49682c9bf`。命名空间为 `StructureCompetition.ThreeShared`。自由实线性组合、两个读出的乘积和完整多项式环采用 [PencilSelection 的程序定义](../StructureCompetition/PencilSelection/Program.lean)。

## 固定族与维数

[Flag](../StructureCompetition/ThreeShared/Flag.lean) 使用
\[
 L=X^4,\quad H=X^8+X^6+X^3,\quad T=HL,\quad R=H+X^2+X,
 \qquad A=T^2-R^2/4,\quad G=TR+LX^2 .
\]
从 \(1,X\) 开始，四个门给出 \(V=\langle1,X,X^2,L,H,T\rangle\)。\(W=V+\langle A,G\rangle\)，其维数为 8。由前缀的 \(h=1\) 和两个真乘积的极化定理，W 的每个成员都有六门程序。两个新增主元 G、A 的次数分别是 20、24。

[Tower](../StructureCompetition/ThreeShared/Tower.lean) 从索引零起定义 \(E_i=GTH^i=P_{7+i}\)。令 \(S_0=W,\ S_{i+1}=S_i+\langle E_i\rangle\)。对 \(m\ge6\) 取 \(X_m=S_{m-6}\)。每个 \(E_i\) 首一，次数 \(32+8i\)，高于旧空间的所有次数。因此 `dim_targets` 给出 \(\dim X_m=m+2\)，`targets_mono` 给出嵌套性。

## 一对可复用的真实乘积

[Joint](../StructureCompetition/ThreeShared/Joint.lean) 给出另一种直接构造。先在 V 上增加两个乘积
\[
 B=(R-X)(T/2+R+X+L),\quad C=(R+X)(T/2-R+X).
\]
令 \(F=T-(R+X)/8\in V\)。两条多项式恒等式 `extract_G`、`extract_A` 为
\[
 G=B+C-T,\qquad A=TF+(C-X^2)/4.
\]
第一式用 \(L(R-X)=T+LX^2\)。第二式用 \(C=(R+X)T/2-R^2+X^2\)。增加第七门 \(TF\) 后，八维 W 完整可用。再逐项加 \(GT\) 和前一项乘 H 即得 `joint` 的共享 \(m+1\) 门上界。

## 逐目标只用 m 门

[Individual](../StructureCompetition/ThreeShared/Individual.lean) 处理 \(m=7+k\) 时的任意目标，写为
\[
 v+bG+aA+Tq,\quad v\in V,\quad
 q\in\langle G,GH,\ldots,GH^k\rangle.
\]
先作前六门。用 k 步 Horner 递推 \(z\mapsto zH+cG\) 得 q。将最后一门取为 \(T(q+aF)\)，与免费读出 \(v+bG+a(C-X^2)/4\) 相加，便是所求目标。该程序容许所有系数为零，无须按最高非零项挑选不同次数的定理。\(m=6\) 直接使用 W 的两门个体构造。公开结论 `individual` 给出的实际程序还保留 V。

这一证明只处理上述指定空间。它不依赖 MIXED-HORNER 的一般全次数定理，也不能代替后者。第一批四个模块的 55 条公理打印见 [AxiomsThreeShared](AxiomsThreeShared.lean)。

## 从逼近程序抽取整个旗标

[Window](../StructureCompetition/ThreeShared/Window.lean) 在 \(\deg\le d\) 上逐系数嵌入，\(d\ge 2^m\) 包含所有可能的中间读出。因而即使先出现高次项再精确消掉，也没有丢失读出。[Projection](../StructureCompetition/ThreeShared/Projection.lean) 和 [Compact](../StructureCompetition/ThreeShared/Compact.lean) 以正交投影表示子空间并取收敛子列。[Trace](../StructureCompetition/ThreeShared/Trace.lean) 保留每一门的两个任意旧读出和新乘积。

若一列至多 m 门的程序一致逼近整个单位目标球面，则最终读出空间的极限包含目标。空间维数每门至多增加一，起始维数为二，故达到 \(m+2\) 时每层都必须达到其维数上界。对全部前缀同时取子列。[Forced](../StructureCompetition/ThreeShared/Forced.lean) 用次数界和维数固定第二、三、四层极限为
\[
 E=\langle1,X,X^2,L\rangle,\qquad U=E+\langle H\rangle,\qquad V=U+\langle T\rangle .
\]
[Quartic](../StructureCompetition/ThreeShared/Quartic.lean) 和 [Normal](../StructureCompetition/ThreeShared/Normal.lean) 对第二层选取 \(X^4+\tau_n X^3\) 且 \(\tau_n\to0\)，第三、四层分别选取趋于 H、T 的读出。这些是移动空间中的实际列。

## 第五层平方与延拓的交集

令 \(F_5=V+\langle A\rangle\)，平方表示全部两两乘积的线性张成。[FifthSquare](../StructureCompetition/ThreeShared/FifthSquare.lean) 先写 \(F_5^2=\langle A^2\rangle+AV+V^2\)。其中低于 48 次的列至多 36 次，低于 24 次的列至多 20 次。再由 [Mismatch](../StructureCompetition/ThreeShared/Mismatch.lean) 计算
\[
  \deg(E_2-A^2)=46,\qquad \deg(E_0-AR-A/4)=22.
\]
[Intersection](../StructureCompetition/ThreeShared/Intersection.lean) 的 `fifth_intersection` 对任意 k 证明 \(S_k\cap F_5^2=W\)。高于 48 次的项先由首一性排除。48 次项与 \(A^2\) 抵消后留下 46 次矛盾。40 次项落在空档。32 次项用第二个余式排除。同样有 \(S_k\cap V^2=W\)。

[移动铅笔的排除](PENCIL_OBSTRUCTION.zh.md) 单独证明平方空间的极限控制。第四、五层的平方维数分别至多 17、23。用达到上界的移动独立列保证没有额外的逃逸方向。第五层一门实乘积满足七次必要条件，在 \(v+\alpha A+\beta G\) 上化为 \(16\beta(\alpha^2+\beta^2)^3=0\)，故第五极限只能是 \(F_5\)。[Prescribed](../StructureCompetition/ThreeShared/Prescribed.lean) 随后强制第六极限为 W。第六门可同时在两个因子中使用第五个新读出。消去与新读出相乘的六列、除去已知零点并对全实轴作统一排除后，不存在趋于 G 的第六层读出。这里没有假定某个因子序列或其系数有界。

## 结论与量词

[Nested](../StructureCompetition/ThreeShared/Nested.lean) 中 `no_flag` 排除上述逼近旗标。[SharedCost](../StructureCompetition/ThreeShared/SharedCost.lean) 定义共享成本及共同程序序列的闭包成本，统一误差阈值对全部单位目标生效，最后读出可随目标改变。上界给出共同精确程序，故两种最小值都为 \(m+1\)。[MenuGap](../StructureCompetition/ThreeShared/MenuGap.lean) 使用有限个真子空间无法覆盖整个目标空间的结果。对任意实范数 N 和正整数 j，`strict_error` 给出
\[
 \exists\epsilon>0\ \forall(S_i)_{1\le i\le j}\ \exists p\in X_m,\quad
 N(p)=1,\qquad\forall i,\ \forall q\in S_i,\quad N(p-q)>\epsilon .
\]
各 \(S_i\) 是任意 m 门程序的读出空间。常数允许依赖 \(m,d,N,j\)。逐目标自适应误差为零。总定理 `nested` 的唯一数值条件为 \(m\ge6\)。

[FiniteFlag](../StructureCompetition/ThreeShared/FiniteFlag.lean) 另取 \(K=W+\langle AG\rangle,\ J=K+\langle TAG\rangle\)。两项新增次数为 44、56。`finite_flag` 给出 W、K、J 的共享及闭包成本依次恰为 7、8、9。\(AH\) 是六门可算的 32 次多项式且不属于 J。这里的 K、J 与 \(X_7,X_8\) 区分。原稿第 3 节对 K、J 的其他个体结论与第 4 节的扰动问题不计入本定理。

[第三关审查](THREE_SHARED_REFEREE.zh.md) 另从原始系数重核主元、量词和极限秩。[第四关盲审](THREE_SHARED_BLIND.zh.md) 对从 Nested 可达的 83 个模块完成了独立复建、重放及逐项公理核对。
