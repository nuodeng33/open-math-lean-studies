# 全纯陈形式 III　固定秩度量方程的光滑和实解析解

手证。设 \(X\) 紧 Kähler，取 II 两种模型之一。
若目标为全体实光滑恰当 \((a,a)\) 形式 \(\Theta_a\)，
**先假定 \(\Theta_1=0\)**。则在同一固定全纯丛上有度量 \(h\) 满足
\[
  \operatorname{ch}_a(h)-\operatorname{ch}_a(h_0)=\Theta_a
            \qquad(1\le a\le n).                                  \tag{1}
\]
底度量与输入实解析时可取实解析度量。

## 一　把方程放到无核的空间

令 \(\mathcal A=\bigoplus_{m=0}^{n-1}\Lambda_{\mathbf R}^{m,m}X\)，
\(\mathcal B=\bigoplus_{a=1}^n\Lambda_{\mathbf R}^{a,a}X\)。
用 \(D=i\partial\bar\partial:\mathcal A\to\mathcal B\)。
以 \(R\) 为 II 给出的全局右逆。
\(P(t,\tau)\) 记 II (2) 的合表，已知
\[
   P(t,0)=0,\qquad
   \partial_\tau P(0,0)R=D .
\]
写 \(\Delta=\Delta_{\bar\partial}=\Delta_\partial\)，
\(\Pi\) 为各档调和投影。
给 \(\xi\in\mathcal B\) 取值的形式，解
\[
 \mathcal F(t,\xi,\gamma)=
 (\Delta^2+\Pi)\gamma+
 D^*\big(P(t,R\gamma)-D\gamma-\xi\big)=0 .                         \tag{2}
\]

固定整数 \(s>n\)，在 \(H^{s+4}_{\rm Sob}(\mathcal A)\) 解未知量，
\(\xi\in H^{s+2}_{\rm Sob}(\mathcal B)\)，输出在 \(H^s_{\rm Sob}(\mathcal A)\)。
\(P\) 对未知量为二阶，按 I 的有限矩阵求逆、指数和乘积公式，
由 Sobolev 代数性质，(2) 给原点附近的 Banach 空间实解析映射。
零点关于 \(\gamma\) 的导数就是 \(\Delta^2+\Pi\)，由紧 Kähler 上 Hodge 分解
及椭圆估计为同构。故对所有小 \((t,\xi)\) 有唯一的小解，且解实解析依赖小参数。
在此范围内关于 \(\gamma\) 的导数仍为同构。

对 (2) 投影至调和部分得到 \(\Pi\gamma=0\)。
利用 \(\Delta\) 与 \(\partial^*,\bar\partial^*\) 交换，
且 \(\partial^*D^*=\bar\partial^*D^*=0\)，得 \(\partial^*\gamma,\bar\partial^*\gamma\)
调和而又与调和形式正交，故二者均为零。
由 Kähler 恒等式，
\(D^*D\gamma=\bar\partial^*\partial^*\partial\bar\partial\gamma=\Delta^2\gamma\)。
故 (2) 给
\[
 D^*\big(P(t,R\gamma)-\xi\big)=0.
\]
当 \(t>0\)、\(\xi\) 恰当且解光滑时，括号内是 \(D\) 的像，
故本身为零。所需正则性下一节单独给出。

## 二　只有一份小参数，正则性不反复缩小

固定 (2) 中这一份 \(t,\xi\)。在一张相对紧坐标小片上平凡化
\(\mathcal A\)。取实光滑截断 \(\chi\) 支撑在片内，在所检点附近为一。
对小实向量 \(v\)，\(\psi_v(x)=x+\chi(x)v\) 是局部变换，延为全局微分同胚。
令 \(T_v\) 是在该平凡化中把各系数与 \(\psi_v\) 复合、片外恒等的算子，
对源及靶的相同丛都如此做。不需 \(\psi_v\) 保持复结构。

若数据光滑，则
\[
 (v,g)\longmapsto
  T_v\bigl(\mathcal F(t,\xi,T_v^{-1}g)\bigr)                     \tag{3}
\]
在 \((0,\gamma)\) 附近为光滑映射；若数据实解析、坐标和丛架实解析，则为实解析映射。
这里不可对任意 Sobolev 未知量直接求平移参数的导数。
实际将两边平移在微分表达中约去。链式法则只留下 \(g\) 的至多四阶导数，
\(\psi_v\) 各阶导数，\((d\psi_v)^{-1}\) 和各固定系数与 \(\psi_v\) 的复合。
后者对参数 \(v\) 在所需任一固定有限阶范数中光滑。
实解析时有公共复参数半径，由固定紧片上的解析延拓和 Cauchy 估计可见，
对 \(\chi\) 只用有限阶微分，不要求其解析。

\(\Pi\) 项只需把有限个调和基向量及积分核作同样复合，
对积分变量换元后另乘 Jacobian。
调和基在实解析情形的正则性用
[Morrey–Nirenberg 的线性椭圆解析正则性](https://doi.org/10.1002/cpa.3160100204)。
支撑以外各项独立于 \(v\)。这样得到 (3) 所需的 Banach 映射性质。

(3) 关于 \(g\) 的导数在 \((0,\gamma)\) 仍是前节的同构。
再用隐函数定理得解关于 \(v\) 光滑或实解析；
由 \(T_v\gamma\to\gamma\) 的 Sobolev 强连续性和局部唯一性，解就是 \(T_v\gamma\)。
强连续性可从光滑逼近和小 \(v\) 时一致的变换范数看出。
在所检点作连续的点值评价，恰得其邻域内 \(\gamma\) 的坐标表达。
故解具有所需的正则性。

## 三　预定输入

取 \(\xi_a=t^{a-1}\Theta_a\)，由于 \(\Theta_1=0\)，只需选 \(t>0\)
充分小即可同时满足 (2) 的条件。把解代入 \(K=1/t\) 与
\(h=h(K,R\gamma)\)，上一节及归一式给 (1)。
若一批给定输入在 \(H^{s+2}_{\rm Sob}\) 范数中一致有界，可用同一 \(t\)。
对光滑或实解析有限维参数族，(3) 将基参数同时列入隐函数定理，
解在参数和底坐标中共同光滑或实解析，紧参数底可统一取 \(t\)。
