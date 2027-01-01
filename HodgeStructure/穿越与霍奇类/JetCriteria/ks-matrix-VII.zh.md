# 反射核给实际的一次扩张矩阵及其完整 Yoneda 平方

手证。考虑光滑复射影 $S$、椭圆曲线 $E$ 和 $X=S\times A$，$A=E^g$。不要求给定对象 $F\in\operatorname{Perf}(X)$ 为图层，也不要求其支撑光滑。这里求解的是二次方程，不断言更高阶延拓。

## 一、一条椭圆曲线

对自同构 $r$ 写 $K_r=\mathcal O_{\Gamma_r}$，输入在前，作用为 $r_*$。记 $K_1$ 为对角。固定不变向量 $\partial_z$，用它归一一阶法向。

先取 $r=-1_E$。两图横截于四枚二挠点，故
\[
 \operatorname{Ext}^1(K_1,K_r)=\bigoplus_{p\in E[2]}\mathbf C q_p.
\]
局部地 $q_p$ 是用 $y-x$ 解消源后，取值 $1$ 于交点的箭头。右卷积 $K_r$ 把此箭头送到 $(r\times1)^*q_p:K_r\to K_1[1]$，仍在同点非零。对不同点，两箭头的积为零。这里可直接用带支撑复形 $\mathbf R\mathcal Hom$ 的乘法。由 $K_{E^2}=\mathcal O$ 的 Serre 完美配对，
\[
 ((r\times1)^*q_p)[1]\,q_p\ne0
 \quad\text{于}\quad
 \operatorname{Ext}^2(K_1,K_1)=H^1(E,T_E).
\]

这一步用全局 Serre 对偶。两图的局部交代数本身读不到此平方。所有 $q_p$ 由同一不变向量给出，二挠对角平移把四份积送到彼此，在 $H^1(T_E)$ 上恒等。所以 $q=\sum q_p$ 的平方为同一非零数的四倍。把 $q$ 乘一个公共复常数，平方即指定的 $\kappa=\partial_z\otimes d\bar z$。文中的 $d\bar z$ 表示固定的 $H^1(\mathcal O_E)$ 基。

## 二、对应到对象的障碍

对阿贝尔簇 $A$ 在 $A^2$ 作 $(x,y)\mapsto(x,y-x)$，则 $K_1=\mathcal O_A\boxtimes\mathcal O_0$。从 Künneth 与原点 Koszul 解消，二次自扩张按
\[
 \bigoplus_{i+j=2}H^i(\mathcal O_A)\otimes\wedge^jT_0 A
\]
分解。$H^1(T_A)$ 这一项由对角一阶加厚的扩张先作用，再与 $H^1(T_A)$ 缩并得到。因为同一坐标变换下该扩张是第二位置原点的一阶加厚，局部 Koszul 的一阶映射就是恒等张量。故把此核作用在 $F$ 上正给沿相应底方向的 Atiyah 障碍 $\operatorname{ob}_{\kappa}(F)$。若选另一对角差的符号约定，同时改 $q$ 的归一化。参照 [Huybrechts–Thomas，§§2–3](https://arxiv.org/pdf/0805.3527)。加入 $S$ 时对每个核外乘 $S$ 的恒等核，结论不变。

设 $r_i$ 为第 $i$ 条曲线反号，$G=(\mathbf Z/2)^g$。取
\[
 P=\bigoplus_{\gamma\in G}\gamma_*F,\qquad
 D_{\;r_i\gamma,\gamma}=t_i\,q_i(\gamma_*F),\qquad t_i\in\mathbf C .
\]
其余分块为零，$q_i$ 是相应位置的上述一次核箭头。不同位置的两个长度二路径由外积换序相反。于是完整地有
\[
 D^2=\operatorname{ob}_{\sum_i t_i^2\kappa_i}(P).
\]
这是 $\operatorname{Ext}^2(P,P)$ 的等式，保留重数、所有异端块和自扩张全部分量。

更一般，给定 $a:F\to F[1]$，其逐份复制 $\widetilde a=\bigoplus_\gamma\gamma_*a$ 满足 $D\widetilde a+\widetilde aD=0$，因为导出核与对象的两个一次箭头交换有负号。故
\[
 (D+\widetilde a)^2=\operatorname{ob}_{\sum_i t_i^2\kappa_i}(P)+\widetilde{a^2}.
\]
仅对部分因子作此操作亦可。这里 $S$ 方向的任一既有矩阵可以保留，不过不能由此补出相容的所有 $S$ 方向。

## 三、能读回什么

若取了全部反号，$\mathrm{ch}(P)$ 是 $\mathrm{ch}(F)$ 的未归一群和。Künneth 两个不同的活动一次位置都被求和杀掉。故不能把此结果直接用作非零 Kuga–Satake 方向的延拓。下一份改用不交换的换位，处理含非对角项的矩阵。
