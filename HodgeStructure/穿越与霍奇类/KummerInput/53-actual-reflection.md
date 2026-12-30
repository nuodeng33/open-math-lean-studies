# 每一根负整线给出真实的 K3 自对应核，两个度量在墙的相反侧

在同一张 K3 和同一整格上，沿一枚丰沛方向的两边作微扰。所给核的秩随线长增长。随后用它移动同步开片。

## 1　普通局部自由核

令 $X$ 为射影 K3，$h$ 为有理射线上的 Kähler 类。取与 $h$ 垂直的非零整线 $L$，写 $v=c_1(L)$、$r=-v^2/2$。两号线均无截面，因为有截面的零除子必须与丰沛类有严格正配对。于是 $r\ge2$，$h^1(L)=r-2$。令 $X_y\times X_x$ 为同一张曲面的两份，$\pi_y,\pi_x$ 为投影。设
$$
     B=I_\Delta\otimes\pi_x^*L,\qquad
     T=R^1\pi_{y*} B .
$$
由理想列，$T$ 是秩 $r-1$ 的丛，且
$$
       0\longrightarrow L\longrightarrow T
               \longrightarrow H^1(L)\otimes O_X\longrightarrow0 .
$$
由相对 Serre 对偶 $R\pi_{y*}R\mathcal Hom(B,O)=T^\vee[-1]$。所以有一份规范到标架的扩张
$$
 \boxed{\quad
             0\longrightarrow\pi_y^* T
                     \longrightarrow\mathcal K
                     \longrightarrow B\longrightarrow0 ,
             \qquad [\mathcal K]\leftrightarrow\operatorname{id}_T .
         \quad}                                                      \tag{1}
$$
沿每个 $y$ 限制仍是相应的恒等扩张。它在 $x=y$ 也局部自由。确实从
$0\to I_yL\to L\to k_yL\to0$ 取 Ext 至 $O$，局部扩张值是满射
$\operatorname{Ext}^1(I_yL,O)\twoheadrightarrow\operatorname{Ext}^2(k_yL,O)$，
因 $H^2(L^{-1})=0$。故恒等扩张的局部值非零。正则曲面点的极大理想有自由分解 $0\to R\to R^2\to\mathfrak m\to0$，一维局部一次 Ext 的非零元恰给自由丛，余下分量可在常值空间换基后分开。$B$ 对 $y$ 平坦，故 (1) 对 $y$ 平坦，每个纤维局部自由即给总核局部自由。

核给出导出自等价。按 [Seidel–Thomas, Theorem 1.2](https://arxiv.org/pdf/math/0001043#page=3) 的球面扭等价，$I_\Delta$ 是 $T_O[-1]$ 的核。在 $x$ 槽再施 $T_O^{-1}$ 于 $B$，其三角为
$$
              T_O^{-1}B\to B\to \pi_y^* T[1].
$$
最后一箭头正是 (1) 的恒等元。故沿 $y$ 到 $x$ 是等价的复合。互换输入输出也给等价，例如用完美核的对偶函子及相对 Serre 对偶，转置核给原函子的右伴随经两端导出对偶共轭再加统一移位。

## 2　所有取点的稳定性

取实 $(1,1)$ 方向 $u$ 使 $(v,u)>0$，对 $h_\epsilon=h+\epsilon u$、$0<\epsilon\ll1$，所有 $\mathcal K_y$ 斜率稳定。先看 $h$。每个纤维是同斜率半稳定层 $O^{r-1},I_y L$ 的扩张。若一份非零真低秩子层在 $h$ 取等，且投影到 $I_yL$ 非零，则在去掉余维二后投影满到 $L$，并与 $O^{r-1}$ 相交于一个常值子空间 $W$。这是因为交与像斜率均须取等，交的饱和是平凡丛中的等斜率直和项，像的余商没有除子。此时将扩张模去 $W$ 后必在该开部劈开。但
$$
     \operatorname{Ext}^1_X(I_yL,O)
               \longrightarrow
       \operatorname{Ext}^1_{X^\circ}(L,O)
$$
单射。一般地，删去有限点时 $R\Gamma_{\rm supp} O$ 从次数二才开始，故 $R\operatorname{Hom}(I_y L,R\Gamma_{\rm supp}O)$ 同样从二次才开始。于是 (1) 的恒等元到任何非零商的投影均不可能在开部消失。

故真取等子层只在初始常值部分，其一陈为零，至多差有限点。它在 $h_\epsilon$ 的斜率严格低于总均值。原来严格低的子层可统一处理。固定一条足够正的线使总核嵌入其若干份直和。各纤维上的子层行列式为该线的有界次幂减一有效除子。若在 $h$ 附近有机会失稳，其有效度对 $h$ 有统一上界，故只涉有限整一陈。此处用紧曲面上的固定光滑对偶形式控制系数，和主册 683 第三节相同。于是角度可对所有 $y$ 一致，亦可对闭小锥中 $(v,u)$ 有统一正下界的方向一致。

## 3　核实现哪一枚反射

写
$$
                 R_v z=z+(v,z)v/r,\qquad b=v/r .
$$
由 (1) 的理想列和 $T$ 公式，整张核陈表为
$$
      \operatorname{ch}\mathcal K=
                 (r-2)+e^{v_y}+e^{v_x}-[\Delta]e^{v_x}\operatorname{td}_X^{-1}.
$$
末项指沿对角推入，$\operatorname{td}_X^{-1}=1-2p_X$。两侧每秩首类都是 $b$。故
$$
 \boxed{\quad
        e^{-b_y-b_x}\frac{\operatorname{ch}\mathcal K}{r}
           =(1-p_y)(1-p_x)
                 +r^{-2}p_y p_x-r^{-1}\Gamma_{R_v}.
       \quad}                                                       \tag{2}
$$
可直接核对混合项 $-[\Delta]_{2,2}/r-v_yv_x/r^2$。点行可由导出等价的 Mukai 配对恢复，或直接展开。

在 $x$ 用 $h_\epsilon$，在 $y$ 用 $R_vh_\epsilon=h+\epsilon R_vu$，两者均 Kähler。沿 $x$ 限制到所有纤维都稳定，因此取有理方向时在充分偏向 $x$ 斜率的积极化上稳定，因为沿 $x$ 的斜率差有有理离散间隔，沿 $y$ 的斜率由总核嵌入一份固定正线丛的直和而有统一上界，故在 $h_{\epsilon,x}+t(R_vh_\epsilon)_y$、$t$ 足够大时成立。由 (2) 及主册 537，核有同步射影超全纯联络，独立放缩两度量仍射影 Hermitian–Einstein。由简单性得稳定。尤其在同一中心两侧的小开锥中都可用。对实方向亦可先在一个有理内点取稳定，再用稳定性开放性。以下只需要朝指定有理方向的充分小正位移与其某个邻域。

这个核不要求在原来的墙 $h$ 上有同一稳定性。原壁上 (1) 自身已经有一份等斜率子丛，若将此条件漏掉，利用它自由变动匹配极化就不成立。
