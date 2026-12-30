# 58　含三切线的双平面上，两个负根与一份等价核

这是为三处构造几何输入的一步。先在曲面平方上说明确实存在的丛与扩张箭头，未断言这些箭头已经能在希尔伯特平方上给出所需的稳定丛。

令 S 是以光滑六次曲线为分歧的复双平面，h 为直线拉回，$\iota$ 为甲板对合。要求有一条直线在三个不同点相切，均为二阶接触。这样的光滑六次曲线存在。取坐标使直线为 $z=0$，指定二元三次式 g 有三个单根，方程取
$$
                            g(x,y)^2+z F_5(x,y,z)=0.
$$
在直线外用 Bertini，三点处令 $F_5$ 非零即可。直线的逆像分为两条光滑有理曲线 $D,D'$，由 $\iota$ 交换。于是
$$
                 h=D+D',\qquad D^2=(D')^2=-2,\qquad DD'=3 .
$$

## 1　额外除子不破坏评价核的双侧稳定

取 $r\ge2,\ t=2r,\ L=\mathcal O_S(th)$。在曲面平方取 [HodgeAlternative 17 第一节](../HodgeAlternative/17-self.md) 的两点评价核 K，并令 $U=(1,\iota)^*K^\vee$。L 很丰沛、K 局部自由、卷积给出导出等价的原证明都不要求皮卡秩一。这里补上有额外除子的稳定性检查。

对任一有非零截面的线丛 M 记 $k=(h,M)$。对光滑 $H\in|h|$ 逐次取限制，H 的亏格二。
在 H 上次数为零、一、二的线丛截面数分别至多一、一、二，至少三的次数 j 给 $j-1$ 个截面。因此
$$
 h^0(M)\le\sum_{i=0}^{\lfloor k/2\rfloor} h^0(H,M(-ih)|_H)
  \le
     \begin{cases}
       1 & k=0,\\
       a^2+2 & k=2a,\ a\ge1,\\
       a(a+1)+1 & k=2a+1 .
     \end{cases}
$$
若 $K_x$ 有秩 $0<j<t^2$、行列式 $M^{-1}$ 的子层，斜率不低于 $K_x$，则 $j\ge tk/2$，且外幂嵌入给 $h^0(M)>0$。所以 $k<2t$。上表每行都至多为 j。偶数行用 $a(t-a)\ge t-1$，奇数行用 $a(t-1-a)+t/2-1\ge0$。

在 $H^0(I_x L)$ 上取一组一般点评价给出的对偶基，还令其中任 j 个点评价在 $H^0(M)$ 上单射。这些条件是有限个稠密开条件。给定非零的 $\bigwedge^j K_x\otimes M$ 截面，在每一外幂位置的系数都在相应的 j 个点上消失，因此只能为零，矛盾。两侧均得稳定。于是 U 关于 $h_1+h_2$ 稳定，两侧限制一般纤维即可。

交换 U 的两侧有自然等变结构，取自 K 的两槽交换并同时作用 $\iota$。仍有
$$
      \frac{c_1(U)}{t^2}=\frac{h_1+h_2}{t},\qquad
       \kappa_2(U)=-t^2([\mathrm{pt}]_1+[\mathrm{pt}]_2)-\mathfrak d ,
$$
其中 $\mathfrak d$ 是整个二次格的逆张量。这里对合在 h 之外取负号，因为双平面到平面的拉推复合为 $1+\iota^*$，其二次像仅有 h 方向。

在对角上，U 的交换迹的秩为 $3t$，一陈为 $6h$。直接验算时，K 的两项评价目标被交换，迹零。截面空间的迹为
$$
                 \binom{t+2}2-\binom{t-1}2=3t .
$$
剩余的图支撑项由评价差得到，带有负号角色。对角与对合图沿分歧曲线 B 相遇，过剩一维的余切方向来自 B 的切向差，交换在其上取负号。故导出限制后，该项在 B 上的等变虚秩迹为负二。因 $[B]=3h$，对偶前一陈为 $-6h$，对偶后即得所述的 $6h$。不能只取图的集合交。

## 2　两份球面丛

对 $C=D,D'$ 取曲面上的丛
$$
        G_C=\ker\big(H^0(C,\mathcal O_C(r-1))\otimes\mathcal O_S
                              \longrightarrow i_*\mathcal O_C(r-1)\big)^\vee ,
$$
其中 $i:C\to S$，曲线次数用 $C\simeq\mathbb P^1$ 的标准坐标。核局部自由，因目标是光滑除子上线丛的推前。对偶给出
$$
       0\longrightarrow \mathcal O_S^r\longrightarrow G_C
                     \longrightarrow i_*\mathcal O_C(-r-1)
                     \longrightarrow0.
\tag{1}
$$
得 Mukai 向量 $v(G_C)=(r,C,0)$。且 $H^0(G_C^\vee)=0$，$H^0(G_C)$ 由左端给出。

关于 h，$G_C$ 的次数为一。若有正的真低秩无挠商，其次数至少为零，因为 (1) 使该商在一般点被截面生成。次数零时，取一般点处独立的足够多截面，在商的双对偶上给出同秩平凡丛的映射，行列式为非零常数，故商的双对偶平凡。这与 $H^0(G_C^\vee)=0$ 矛盾。因此真低秩商次数至少为一，给出斜率稳定。

写 $A=G_D,\ B'=G_{D'}$。两者不同、同斜率、稳定。由 Mukai 配对和 Serre 对偶，
$$
 \operatorname{Ext}^1(A,A)=\operatorname{Ext}^1(B',B')=0,\qquad
 \dim\operatorname{Ext}^1(A,B')=\dim\operatorname{Ext}^1(B',A)=3 .
$$
自扩张二次均为一维，不同丛间零、二次均为零。两组三维空间由 Serre 配对互为对偶。

## 3　核入口的全部分次

记 $T$ 是结构层的球面扭转。对 $G_C$，(1) 以及 $H^2(G_C)=0,\ \chi(G_C)=r$ 给
$$
    T(G_C)=i_*\mathcal O_C(-r-1),\qquad
    T\big(L\otimes T(G_C)\big)=G_C^\vee[1].
$$
后一式用 $L|_C$ 次数 $2r$ 和评价正合列。[HodgeAlternative 17 第二节](../HodgeAlternative/17-self.md) 的卷积以未移位的对角理想为核，每次比 T 少一次移位。故
$$
                 \Phi_{U^\vee}(G_C)=G_{\iota C}^\vee[-1].
\tag{2}
$$
于是对 $C,C'\in\{D,D'\}$，
$$
    \operatorname{Ext}^i_{S^2}(U,G_C\boxtimes G_{C'})
           \simeq \operatorname{Ext}^{i-1}_{S}(G_{\iota C},G_{C'}).
\tag{3}
$$
一阶入口仅在不同的两点 $A\boxtimes B',B'\boxtimes A$ 上，各一维。交换在这两份之间互换，故可取非零交换不变箭头。二阶恰在 $A\boxtimes A,B'\boxtimes B'$，各三维。在 (3) 中沿第二端再复合就是普通复合，沿第一端则先作用 (2) 的等价再移入对偶。特别，两种从一阶入口再走一次非零一阶曲面箭头到二阶的映射都是同构。

还可判定交换在这两个三维二阶空间上均为负恒等，所用的外积交换不额外张反号。对 $U^\vee\otimes(G_C\boxtimes G_C)$ 用交换的全纯 Lefschetz 公式。在固定对角上，外积的迹是 $\psi^2 G_C$。法丛是带反号的 $T_S$，故
$$
     \frac{\operatorname{td}(S)}
                {\operatorname{ch}(\lambda_{+1} T_S^\vee)}
                 =\frac14+\frac1{12}c_2(S).
$$
这里 $\lambda_{+1} T_S^\vee=\sum_j\bigwedge^j T_S^\vee$。第一节的图项还要取到二陈。对偶前的图项沿 B 的两个有符号分次为
$-L|_B$ 和 $-L|_B\otimes\Omega_B$，故曲面上的二陈积分为
$$
           -2t(h,B)-\deg K_B+B^2=-12t .
$$
用 $\int\operatorname{ch}_2(\psi^2 G_C)=-4r$，得到总迹
$$
            \frac14\big(-12tr-12(h,C)-12tr\big)+6tr=-3 .
$$
由 (3) 这里只有二阶空间，故三维全取负号。

这说明在交换不变的扩张中，第一次沿 $U\to A\boxtimes B'$ 及其对调走，再进入不带反号的 $A\boxtimes A$ 时，二阶关系自动满足。相反，若末端再张反号，则必须真正核验两条路径的和。
