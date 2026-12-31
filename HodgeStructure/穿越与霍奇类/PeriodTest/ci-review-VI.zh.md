# 非约化完全交的独立复核 VI　从穿孔直线束返回射影支撑

接 V 的 $\omega=\sum_{k\ge1}P_k'\,dz_1\wedge\cdots\wedge dz_N$，其中 $P_k'$ 的次数为 $kd-N$，$k\le m$，$P_m'=P_0$。记 $P=\mathbb P^{N-1}$，$U=P\setminus Z$。以下把指数联络在仿射锥补集上的消失精确送回射影开部。全直线束上的一般 Dwork 比较可参看 [Dimca–Maaref–Sabbah–Saito](https://arxiv.org/abs/math/9906078)。本稿用穿孔直线束，多出的一项不能丢。

## 一　相对复形的显式计算

把 $\mathbb A^N\setminus0$ 看作 $\mathcal O_P(-1)^\times$，商掉纤维上的 $\mu_d$ 得
$$
                \pi:E^\times=\mathcal O_P(-d)^\times\longrightarrow P .
$$
$F$ 下降为纤维线性函数 $\Phi$。$P_k'\,dz_1\wedge\cdots\wedge dz_N$ 权为 $kd$，所以 $\omega$ 下降到 $E^\times$。V 中它在 $\mathbb A^N\setminus W$ 扭曲正合，下降后在 $\pi^{-1}U$ 仍然如此，因有限 étale 拉回有迹左逆。这里取代数 de Rham 的超上同调，正合不要求存在一张全局正则原函数。

在 $P$ 上局部取纤维坐标 $b$，$\Phi=bf$，$f$ 为 $X$ 的局部方程。$\pi$ 仿射。相对方向是
$$
     \mathcal O[b,b^{-1}]
       \xrightarrow{\partial_b+f}
     \mathcal O[b,b^{-1}]\,db .
$$
其核为零，因为最高次系数乘非零因子 $f$。余核以 $e_j=[b^j db]$，$j\in\mathbb Z$ 表示，有全部关系
$$
                   j e_{j-1}+f e_j=0 .
$$
$j\le-1$ 形成自由直和项 $\mathcal O e_{-1}$。$j\ge0$ 形成直和项 $\mathcal O(*X)/\mathcal O$，同构为
$$
                  e_j\longmapsto (-1)^j j!\,f^{-j-1}.
 \tag{1}
$$
这里 $f e_0=0$，其余关系正是各阶主部的包含。没有遗漏关系，因为相对微分的每个单项式给且只给一条所列关系。换坐标 $b'=ab$、$f'=a^{-1}f$，相对微分中 $e'_j=a^{j+1}e_j$，所以 $e_{-1}$ 和 (1) 都全局相容。

按基底微分次数过滤后只有一行相对同调。等价地，直接把含 $db$ 的项送到相对余核，无 $db$ 的项送到零，给出降一次的拟同构，取基底形式写在前面。所得复形记 $\mathcal M^\bullet$。在 $e_j$ 上的水平联络为
$$
                   \nabla(h e_j)=dh\, e_j + h\,df\,e_{j+1}.
$$
这也由原微分直接读出。对 $j\ge0$ 恰是 (1) 的通常微分。故有短正合列
$$
 0\to \Omega_P^\bullet(*X)/\Omega_P^\bullet
       \longrightarrow \mathcal M^\bullet
       \longrightarrow \Omega_P^\bullet\to0 .
 \tag{2}
$$
按 $e_{-1}$ 提升右端，额外微分为 $df/f$ 外乘。由光滑除子的留数同构，左端拟同构于 $\Omega_X^\bullet[-1]$，(2) 的连接映射就是从 $P$ 到 $X$ 的限制，差一个共同符号。同样的论证在任一基底开部成立。$df/f$ 在换图时差正则形式，在主部商中不产生额外类。

## 二　顶形式的像和权

在 $\mathcal O_P(-1)^\times$ 上写 $z=t x$，其中 $x$ 是局部选的代表，$b=t^d$。于是
$$
      P_k'(z)\,dz_1\wedge\cdots\wedge dz_N
       =t^{kd-1}dt\wedge P_k'(x)\Omega(x)
       =\frac1d b^{k-1}db\wedge P_k'(x)\Omega(x).
$$
故 $\omega$ 在 (2) 由左端的类进入，左端留数为以下类的共同非零倍数
$$
        u=\sum_{k=1}^m(-1)^{k-1}(k-1)!
                \operatorname{Res}_X\frac{P_k'\Omega}{F^k}
                       \in H^{N-2}(X,\mathbb C).
$$
V 已证 $u^{n,n}$ 为 $\lambda$ 的非零倍数。由 $\pi^{-1}U$ 上的消失及 (2) 的正合性，
$$
           u|_{X\cap U}\in
            \operatorname{im}\!\left(H^{N-2}(U,\mathbb C)
                      \to H^{N-2}(X\cap U,\mathbb C)\right).
 \tag{3}
$$

注意 $U$ 的上同调可能多于环境幂。令 $q=N-2$。$u$ 来自光滑射影 $X$，所以其限制在最低权 $W_q$。由 [Deligne 的混合霍奇结构严格性，参看 Voisin 的综述](https://webusers.imj-prg.fr/~claire.voisin/Articlesweb/voisinhodge.pdf#page=15)，(3) 的原像可以取在 $W_qH^q(U)$。这个最低权恰为光滑射影紧化 $P$ 的像。也可直接用 $Z$ 的支撑序列，$H^{q+1}_Z(P)$ 对偶于射影 $Z$ 的相应上同调并带扭转，权至少 $q+1$，故商中没有权 $q$。所以 $u$ 属于
$$
      \mathbb C h^n+\ker(H^q(X,\mathbb C)\to H^q(X\setminus B,\mathbb C)).
$$
这是有理纯霍奇子结构的复化，因此 $u^{n,n}$ 也在其中。$\lambda$ 有理，解有理线性方程就得 V 的 (2)。

这里用 $\mathcal O_P(-d)^\times$ 的原因很具体。若一开始把纤维的零点加上，便没有 $e_{-1}$，从而看不见 (3) 中可能出现的环境项。若直接将局部有负权的原函数按正权的阶乘积分，也会漏掉同一项。
