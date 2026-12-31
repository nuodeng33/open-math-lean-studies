# 非约化完全交的分量基本类与最高次数读出

这里允许 $Z=V(Q_1,\ldots,Q_m)\subset\mathbb P^{2m-1}$ 是任意完全交概形，$W_j$ 是约化支撑的不可约分量。$J=(Q_1,\ldots,Q_m)$，$S=\mathbb C[z_1,\ldots,z_{2m}]$，$\delta=\sum(\deg Q_i-1)$，$n=m-1\ge1$，$s=m(d-2)$。设 $X=V(F)$ 光滑，$g_i=\partial_{x_i}F$ 是一般 $m$ 个独立坐标方向的导数，$(Q,g)$ 没有射影公共零点。以下只处理分量识别与扭曲正合后的读出，不涉及如何从二阶条件构造闭类。

## 1　厚化上的正确定义

对 $W_j$ 取光滑射影解消 $T_j$，复合到整个概形 $Z$，记为 $f_j$。设 $\Omega$ 为射影体积形式。对有序坐标方向组 $I=(i_1,\ldots,i_m)$，记
$$
               \Omega_I=\iota_{i_m}\cdots\iota_{i_1}\Omega .
$$
这是全射影空间的 $(m-1)$ 形式，带 $\mathcal O(m)$ 扭转。定义 $b_{j,I}$ 为 $f_j^*\Omega_I$ 经[对偶迹](https://stacks.math.columbia.edu/tag/0B6X)
$$
          f_{j*}\omega_{T_j}(m)\longrightarrow\omega_Z(m)
                    \simeq\mathcal O_Z(\delta)
$$
所得的截面，按完全交的有序伴随约定统一规范符号。因 $Z$ 仍是正维算术 Cohen–Macaulay 完全交，$H^0(Z,\mathcal O_Z(\delta))=(S/J)_\delta$，$H^0(Z,\mathcal O_Z)=\mathbb C$。非约化时 $b_{j,I}$ 可能在**每个约化分量上均取零**。保留迹得到的商环元素至关重要。

在 $W_j$ 的光滑通点，取局部方程 $u_1,\ldots,u_m$ 切出约化分量，写 $Q=A u$，其余分量已删去。则
$$
                  b_{j,I}=(\det A)\det(\partial_I u)\pmod J .        \tag{1}
$$
这个等式是在厚化环中，右侧对 $\det(\partial_Iu)$ 的任一提升都相同，因 $(\det A)u_i\in J$。证明如下。对偶迹局部是闭浸入 $\mathcal O/(Q)\to\mathcal O/(u)$ 所诱导的
$$
 \mathrm{Ext}^m(\mathcal O/(u),\omega_{\mathbf P})
       \longrightarrow\mathrm{Ext}^m(\mathcal O/(Q),\omega_{\mathbf P}).
$$
取两份 Koszul 解消，由 $Q=A u$ 的顶外幂知该映射乘 $\det A$。光滑分量上的伴随同构将 $\Omega_I$ 识别为 $\det(\partial_I u)$，只差上面固定的符号。可在去顶点的锥上验证，取 $u$ 为来自射影图的零次局部函数，$du_1\wedge\cdots\wedge du_m\wedge\Omega_I=\det(\partial_Iu)\Omega$ 在分量上成立。所有线丛局部坐标按相同扭转取值。若在别的分量通点，迹为零。

## 2　整个支撑上的基本流

令 $M=H^m_J S$，以方括号表示有序广义分式。设
$$
 \beta_j=\sum_{|I|=m}\left[\frac{b_{j,I}}{Q_1,\ldots,Q_m}\right] dz_I
                               \in M\otimes_S\Omega_S^m ,
$$
对递增指标组求和。它的缩放权为 $\delta-\sum\deg Q_i+m=0$，被 $J$ 消去。在 $W_j$ 的一般光滑处，由 (1) 得
$$
             \beta_j=\left[\frac{du_1\wedge\cdots\wedge du_m}
                                      {u_1,\ldots,u_m}\right].          \tag{2}
$$
分母变换律同样由 Koszul 顶外幂后送入局部上同调的直接极限得到。在其他分量通点为零。这里得到的是约化分量的一倍基本流。例如把 $u_1$ 加厚成 $u_1^a$，式 (1) 贡献的是 $u_1^{a-1}$，而直接求加厚方程的 Jacobian 会多乘 $a$。

验证 $d\beta_j=0$ 和在 $W_j\subset X$ 时 $dF\wedge\beta_j=0$，只需在各通点验证。确实
$$
 M=\varinjlim_k S/(Q_1^k,\ldots,Q_m^k)
$$
的过渡乘 $\prod Q_i$，由正则列性质为单射，各级商没有嵌入素理想，所以 $M$ 到各极小素理想局部化的直和为单射。有限自由形式模同样如此。由 (2) 第一式立即成立，第二式用 $F\in(u)$ 给 $dF\in\sum S\,du_i+\sum u_i\Omega^1$。还得到 $\sqrt J\,\beta_j=0$。这避免了用约化点值判定非约化环元素的错误。

## 3　分量周期

任取非零顶次迹 $\tau:(S/(Q,g))_{s+\delta}\to\mathbb C$。若 $W_j\subset X$，则
$$
          \int_{W_j}\mathrm{Res}_X\frac{P\Omega}{F^m}
             =c\,\tau(b_{j,x}P),\qquad P\in S_s,                    \tag{3}
$$
其中 $x$ 为所选的方向组，$c$ 为与分量无关的非零规范常数。证明与约化版相同。$g$ 在整个非约化 $Z$ 上无基点，其 Koszul 复形给
$$
           (S/(Q,g))_{s+\delta}\simeq H^n(Z,\omega_Z),\quad
                      U\longmapsto[U/\prod g_i].
$$
正扭转的 $\omega_Z$ 的所有正次上同调仍消失，这是算术 Cohen–Macaulay 与顶次对偶的结果。解消上的 [Carlson–Griffiths 覆盖代表](https://arxiv.org/pdf/1812.03964#page=7) 为 $\pm P\Omega_x/(n!\prod g_i)$，取对偶迹后即为带 $b_{j,x}$ 的 Čech 分式。迹对适当复合相容把积分转成 (3)。这个论证没有使用厚化本身是光滑或约化的。

## 4　扭曲正合蕴含最高系数消失

这个环节可直接在局部上同调中完成，无须比较两次不同的权滤过。写 $D=d+dF\wedge$。若
$$
          \alpha-\sum_{W_j\subset X} c_j\beta_j=D\gamma
                    \quad\text{在 } M\otimes_S\Omega_S^m,
                                                                    \tag{4}
$$
且左侧权零，其中 $\alpha=\sum_I[\ell_I/(Q)]dz_I$，$\deg\ell_I=\delta$，那么
$$
       \ell_x-\sum c_j b_{j,x}\in(Q,g).
                                                                    \tag{5}
$$
当 $\delta<d-1$ 时，(5) 更强地给出 $\ell_x=\sum c_j b_{j,x}$ 在 $S/J$ 中成立。

关键在于 $(M\otimes\Omega_S^\bullet,dF\wedge)$ 的第 $m$ 次以下上同调消失。每个 $S/(Q_1^k,\ldots,Q_m^k)$ 上，$g_1,\ldots,g_m$ 仍为正则列，因合在一起为齐次参数系。故这 $m$ 个梯度分量的上链 Koszul 复形只在次数 $m$ 有上同调。添上其余梯度分量仍不可能在更低次数产生上同调。直接极限正合，断言对 $M$ 成立。

$\gamma$ 有限个权分量，记最高为 $\gamma_w$。若 $w>-d$，由 (4) 最高权给 $dF\wedge\gamma_w=0$。刚证的 Koszul 消失给 $\gamma_w=dF\wedge\eta_{w-d}$。将 $\gamma$ 换成 $\gamma-D\eta_{w-d}$，右端不变，最高权严格下降。有限次后 (4) 的权零部分等于 $dF\wedge\gamma_{-d}$，所选 $x$ 的系数属于 $(g)M$。把它作分子，除以 $g_1,\ldots,g_m$ 送到
$$
        H^m_{(g)}M\simeq H^{2m}_{(Q,g)}S
$$
便为零。此同构由两份 Čech 复形的双复形及 $H^q_J S=0$ 对 $q\ne m$ 得出，分式映射正是接上 $g$ 分母。$S/(Q,g)$ 到最后一个局部上同调的简单分式映射单射，仍由正则列的幂次商直接极限得到。这证明 (5)。

最后，若起点只是说扭曲带支撑 de Rham 类相等，也确实能得到 (4)。取 $J$ 的 Čech 局部上同调与代数扭曲 de Rham 双复形，先作局部上同调只剩第 $m$ 行，所得微分就是 $D$。因此同类给出实际的有限代数 $\gamma$。若 $\delta<d-1$，对所有一般方向同时应用，方向组构成稠密开集且系数交替多线性，故 $\alpha=\sum c_j\beta_j$ 在模中已经相等，特别原 $\alpha$ 被约化理想消去。这比只在顶次周期上比较更强。
