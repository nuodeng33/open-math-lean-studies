# 10-X-1 至 10-X-3 · 逐目标的显式程序与共享上界

研究源为提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [THREE-SHARED §§1、5](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/MultiplicationBudget/general-degree/THREE-SHARED.md)，Git 对象 `c89c7a266fc52921fa2dc036483339f49682c9bf`。命名空间为 `StructureCompetition.ThreeShared`。自由实线性组合、两个读出的乘积和完整多项式环采用 [PencilSelection 的程序定义](../StructureCompetition/PencilSelection/Program.lean)。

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

这一证明只处理上述指定空间。它不依赖 MIXED-HORNER 的一般全次数定理，也不能代替后者。第一批四个模块的 55 条公理打印见 [AxiomsThreeShared](AxiomsThreeShared.lean)。共享下界、闭包和有限菜单的正误差另行核验。
