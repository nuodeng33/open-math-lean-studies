# 跨过两支的积分给出首个非零阶的线性上界

沿 [silent-I–IV](./silent-I.zh.md)。本页对任意深度 $d$ 的树给出独立上界。记 $\eta\in H^1(T,\mathcal O_T)$ 是根值 $F$ 的差类。如果
$$
             \eta\in\operatorname{im}[
           H^1(D(T)/F^j)\to H^1(T,\mathcal O_T)],\qquad j\ge2,
$$
则
$$
                              2j-3\le d .                            \tag{1}
$$
因此取 $d=4a-5$ 时，$\tau=\partial\eta$ 首次在 $F^1D/F^j$ 中被检出的 $j$ 满足
$$
                               a+1\le j\le 2a .
$$
直接代入 (1) 也给右端 $2a$，左端用 silent-III 的显式提升。这里 $D(T)$ 是完整导出复形在 $T$ 上的全局截面，$F$ 兼指根值，滤过用上标区别。

## 一　从任何导出提升推出普通偏导约束

在两支相遇的仿射开部，用
$$
       \mathbb C[x,y]\longrightarrow R,\qquad
                       y_i\mapsto(0,g_i),\quad x\mapsto(x,x)
$$
给闭嵌入，核为 $J$。这是 *实际* 相遇图的理想，不要求仅由上两页的双色乘积生成。按 [Bhatt 推论 4.27 和注 4.29](https://arxiv.org/pdf/1207.6193#page=12) 从导出滤过到普通形式完成的无穷小滤过有自然保滤过映射。只用这一方向。模 $F^j$ 的后者在形式次数 $u<j$ 为环境 $\Omega^u/J^{j-u}\Omega^u$。

该仿射图上可取环境一形式 $\omega$ 代表提升，满足
$$
                         d\omega\in J^{j-2}\Omega^2 .
$$
因为是有限个仿射加厚上的层，不需要其它 Čech 项。它在两支光滑图上的限制分别是 $dh_0,dh_1$，$h_i\in\mathbb C[x]$，并且改一下常数后
$$
                          h_1-h_0\equiv F\pmod I .                  \tag{2}
$$
具体地，在每份正规化 $\mathbf P^N$ 上，截断到 $<j$ 的普通 de Rham 一次超上同调都为零，给出物件端的零同伦。限制到仿射图，零同伦就是 $h_i$。亦可把局部嵌入直接用在正规化各支，按环境到两支的代入取值。与 $\mathcal O$ 比较时，该零同伦的两份差给出正规化差短正合列中的剩余类。由于原来投影为 $\eta$，得到 (2)。若变更局部一形式代表，零同伦随同一份环境函数一起变动，其两支的差在 $I$ 中。

沿 $y=tg(x)$ 作多项式代入。任一 $J$ 中元素在此代入后都属于 $I^2\mathbb C[x,t]$。事实上其零次项因 $y=0$ 为零，线性项在 $y=g$ 时由更高项抵消，所以代入 $tg$ 时线性项也在 $I^2$。在同一代入下写
$$
       \omega=\gamma(x,t)+h(x,t)\,dt ,
$$
其中 $\gamma$ 没有 $dt$，$h\in I\mathbb C[x,t]$，因为 $dy_i=t\,dg_i+g_i\,dt$。同理 $d\omega$ 的 $dt$ 系数在 $I^{2(j-2)+1}\Omega^1_x[t]$。

将该系数 $\partial_t\gamma-d_xh$ 从零积至一，取
$$
               G=h_1-h_0-\int_0^1 h(x,t)\,dt .
$$
全部是特征零下的多项式运算。因此
$$
                       G\equiv F\bmod I,\qquad
                         dG\in I^{2j-3}\Omega^1_x .                 \tag{3}
$$

## 二　对树求一次方向微分就能限制最大的理想幂

对每个深度 $d\ge0$ 的子树记其多项式环为 $R_d$，相应理想和根值为 $I_d,F_d$，$\epsilon_d$ 表常数项。构造线性泛函
$$
 \lambda_d:R_d\to\mathbb C,\qquad \rho_d:\Omega^1_{R_d}\to\mathbb C
$$
使
$$
 \begin{gathered}
 \lambda_d(1)=0,\quad \lambda_d(I_d)=0,\quad
                 \lambda_d(F_d h)=\epsilon_d(h),\\
 \rho_d(dh)=\lambda_d(h),\qquad
 \rho_d(I_d^{d+1}\Omega^1)=0,\qquad \rho_d(F_d^2\Omega^1)=0 .         \tag{4}
 \end{gathered}
$$
叶子处取 $R_0=\mathbb C[x]$，$I_0=(x^2)$，$F_0=x$，$\lambda_0$ 取 $x$ 系数，$\rho_0$ 取 $dx$ 的系数在零点的值。

每个孩子先取
$$
                    h\mapsto\epsilon_{d-1}(h)+u\,\lambda_{d-1}(h)
                        \in\mathbb C[u]/u^2 .
$$
按 (4)，此映射消去该孩子的理想，且将乘其根值转成乘变量 $u$。这只要求模线性。十份张量后记变量为 $u_1,\dots,u_{10}$，五五分组求和为 $U,V$。

对两组各自取置换平均，得到 $\mathbb C[U,V]/(U^6,V^6)$ 中的元素。因为同组中无平方单项式的对称和正是相应次幂除阶乘。该平均保持对 $U,V$ 的模线性，保持常数项。最后用 silent-I 第一节的检验泛函乘 $-5$，这就定义 $\lambda_d$。该泛函消去本顶点的全部关系，在 $f$ 上取一，且 $\lambda(fh)$ 取 $h$ 的常数项，因为 $f$ 等于 $-U^3V^3/5$ 模关系，乘正次即被七次关系杀死。因此 (4) 第一行成立。

该构造还表明，$\lambda_d$ 是有限份
$$
                \phi_1\otimes\cdots\otimes\phi_{10}
$$
的线性组合，其中恰有五或六个 $\phi_i=\lambda_{d-1}$，其它为 $\epsilon_{d-1}$。这是由于末级检验只看五次及六次，且逐组平均不改总次数。对每份张量择一个 $\lambda_{d-1}$ 位置。仅取微分沿该位置的分量，将这一份 $\lambda_{d-1}$ 换为 $\rho_{d-1}$，其余位置保持。按相同线性组合得到 $\rho_d$，于是 $\rho_d(dh)=\lambda_d(h)$ 在纯张量上成立，线性延拓即得。

上述每份微分张量消去乘七个或更多孩子根值的任意项。因为 $\epsilon$ 位置连一份根值也不能承受，$\lambda$ 与 $\rho$ 位置各自最多承受一份，最多六个位置。因此，$F_d^2$ 的每项至少用十份孩子根值，已被消去。本顶点新加的每条关系至少用四份孩子根值，所以 $I_d^{d+1}$ 中凡含两个或更多新关系的项也被消去。

剩余项至少含 $d$ 份孩子自身理想内的因子。若其中一份出现在非选定的微分位置，该项已由 $\lambda$ 或 $\epsilon$ 消去。若全在选定位置，则由归纳假设 $\rho_{d-1}(I_{d-1}^{d}\Omega^1)=0$ 消去。以上论证均允许乘任意其它多项式，先按各子树展开为纯张量即可。这证明 (4)。

代入 (3)，$\rho_d(dG)=\lambda_d(F_d)=1$，故 $2j-3$ 必小于 $d+1$。上界 (1) 得证。

## 三　同一阶数也控制与 $X$ 的乘积

当 $b\ne0$ 时，silent-IV 构造的 $\operatorname{ch}^-_{p+1}$ 首次在 $F^{p+1}/F^{p+j}$ 中非零的 $j$ 与本页的 $\tau$ 完全相同。一个方向用乘法，另一方向用该页末尾将滤过降低 $p$ 的积分。于是同一对上下界适用于任意允许方向的整表示，不随 $p$ 或原簇而异。
