# 去掉零系数十　一份开二盖上的全部最低权和全部反号 Chow 群

在[第八](./free-kernel-VIII.zh.md)、[第九](./free-kernel-IX.zh.md)份的条件下，取 $m\ge N+1$。写
$$
 D_m^0=\mathbf P\ker\!\left(\bigoplus_{i=1}^m\mathbf C^3\to B\right)
                      -\bigcup_i\{\delta(z_i)=0\},\quad
 \widetilde D_m^0=\left\{w^2=\prod_{i=1}^m\delta(z_i)\right\}
                    \longrightarrow D_m^0 .
$$
第四份证明在这些行数下仍然成立，取到光滑连通的仿射二盖，$\dim\widetilde D_m^0=3m-N-2$。记 $\tau:V_m^\circ\to\widetilde D_m^0$ 为除以偶换号的映射，$\delta_m=m-d-1$。

## 一　两条全称公式

任意光滑连通复拟射影簇 $R$、任意整数 $p$，有有理 Chow 群同构
$$
 \boxed{\quad
     \mathrm{CH}^{p+\delta_m}(\widetilde D_m^0\times R)^-
        \simeq
         \mathrm{CH}^p(S\times R)/h\,\mathrm{CH}^{p-1}(S\times R) .
 \quad}                                                               \tag{1}
$$
正号项即 $\mathrm{CH}^{p+\delta_m}(R)$，用任一判别式在底开部平凡化二倍超面类即可。任意整数 $k$、$b=k+2\delta_m$，在有理霍奇结构中有
$$
 \boxed{\quad
       W_b H^b(\widetilde D_m^0)^-
         \simeq
             \left(H^k(S)/h H^{k-2}(S)\right)(-\delta_m).
 \quad}                                                               \tag{2}
$$
正号最低权仅在 $b=0$ 有一份常数。右端超出范围的群按零解释，(2) 包含奇次。当 $k>d$ 时 (2) 为零，由硬 Lefschetz；$0\le k\le d$ 时右端是相应的原始空间。特别是 **$m=N+1$ 已足以使同一张光滑仿射二盖保有 $S$ 的全部原始上同调**，连同每个原始商的确切代数像。与 $m=N$ 时只在 $0<p<d$ 处理 (1) 相比，这里的范围也包括顶次 Chow 群和任意大附乘。

## 二　核的上界

正向按主册 1790 的单位约定，用
$$
              \alpha\longmapsto\tau_*\big(M_m(\alpha)|_{V_m^\circ}\big).
$$
覆盖的推前在全负号上可逆，逆为 $\tau^*/2^{m-1}$。由第八份 (3)、第九份第二节及 Chow 局部化，此箭头已在 (1) 中给出从分子出发的满射，且杀掉分母。对 (2) 也相同，因为第八份给了闭模型 $V_m$ 的全负号纯性，第三份的支撑权论证在任意次数都使
$$
                   e_mH^b(V_m)\longrightarrow e_m W_b H^b(V_m^\circ)
$$
满射。这里仅把 $V_m$ 当作 $V_m^\circ$ 的环境，$V_m$ 本身通常不适当。

两个理论中，限制到全非零位置的核均为各单个坐标面的总推前。Chow 用整子簇逐个局部化。上同调用第三份第一节，奇次并无变化。对 $C_m=Q_U T_V$ 作用到删第 $j$ 行的任一边界，由第一份第三节其像形如
$$
                        k^*(\gamma\boxtimes\eta_j),
           \qquad \gamma\in e_I A^*(U_I) ,
$$
其中 $k$ 在此公式为增添一行的包含。同调时将 $A^*$ 换成普通上同调。若 $m-1>N$，由第八份 (1)，全部 $\gamma$ 均来自 $S$，故这份像包含在 $\mathcal L_m(h\cdot A^*(S))$，同调亦然。

若 $m-1=N$，$U_I$ 端还可能多出与有限余点相应的项。这时取任一该点，先为旧位置选核线、放开第二位置，再作反号投影，附乘时另乘 $R$ 的任意类。全部余项由这些生成。因为 $\Delta_m=S$，新增位置在该点的矩阵可逆。新增方程在 $\mathbf P^1\times\mathbf P^1$ 中是一份射影同构的图，故 $\eta_j$ 在其上为零。新增方程沿旧位置源的拉回仍是 Cartier，照第二份的带支撑计算，全部余项对这一 $k^*$ 均贡献零。因而相同的包含对这一档也成立。

现在若 $M_m\alpha$ 在开部消失，施 $C_m$ 后由第八份 (2)
$$
            (-1)^{N+m-1}\mathcal L_m\alpha
                     \ \in\ \mathcal L_m(h\cdot A^*(S)).
$$
由 $\mathcal L_m$ 单射，核的上界得证。同调一样。若在 (2) 下取到一枚实际类，先取代表循环、拉回并闭包到 $V_m$，再施 $C_m$ 和 $\mathcal L_m$ 的实际逆，补同一单位号，即取回 $S$ 上模 $h$ 的实际类。因此代数像准确对应，不需给所有 $H^k(S)$ 选择代数的原始投影。

## 三　每一档都可用同一族极大平面

再取主册 1785 的数值条件及任意 $N$ 枚行同时满足其中要求。令 $\widehat S$ 与 $\mathcal E,\mathcal G$ 如第六、七份，取全部 $m$ 个位置。各个 $\Psi$ 的像在允许标记上仍逐点张满 $\ker x$，$\operatorname{rk}\mathcal G=2m-N$。故同一个
$$
           S\xleftarrow{p_T}\widehat S
          \xleftarrow{\rho}J\xrightarrow{b}V_m^\circ
                     \xrightarrow{\tau}\widetilde D_m^0
$$
给 (1)、(2) 的正向
$$
                \epsilon^-\,\tau_* b_*\rho^*p_T^* .
$$
因为第七份第一节只要求 $V_m\times\mathbf P^N$ 在 $H_m$ 中余维 $N$ 且对源横截，仍由秩 $N$ 的同一满射给出。第七份定义 $\Theta$ 时取了全表 $m=N$ 的反向逆及换底平均，和这里的归一化有区别。
