# 高次底域微分也能精确计算允许扣常数后的最小维数

沿 [219](./219-dlog-tails.md) 的 $E^a$ 上那一份相容类，使用 [220](./220-dlog-center.md) 的 $e_N$。$N\ge1$，允许每一阶重新选取定义在 $k=\overline{\mathbb Q}$ 上的光滑连通有限型参数簇 $S$、一枚 $K_1(E^a\times S)$ 的整类及一条 $\mathbb C[[t]]$ 弧。在扣掉其中心常值后，须在 $R_N=\mathbb C[t]/t^{N+1}$ 的整群内实现指定截断。记 $h=\dim S$。

**工作定理。** 对 $a\ge2$，
$$
                 \boxed{\quad e_N=aN+\left\lceil
                                      \frac{N+1}{a+2}\right\rceil .\quad} \tag{1}
$$
$a=1$ 的精确答案是 220 的 $2\lceil N/2\rceil$，此处的下界要用 $a-1>0$。不允许扣常数时，两种情形都需要 $(a+1)N$。

## 一　弧的导数与系数方向必须一起放进参数切空间

写 $D=(a+1)N$，$R=\mathbb C[[t]]$。取前 $N$ 组 $d\lambda_j,\omega_{j,1},\ldots,\omega_{j,a}$ 的对偶导子，记其复线性张成为 $V$，维数 $D$。按对偶基写
$$
          V=V_\lambda\oplus Y_1\oplus\cdots\oplus Y_N ,
$$
其中 $V_\lambda$ 为 $N$ 个标量的导子方向，每个 $Y_j$ 为相应 $a$ 个椭圆方向。令 $x_j=d\lambda_j|_V$，$\beta_j=\omega_{j,1}\wedge\cdots\wedge\omega_{j,a}|_V$，即各 $Y_j$ 上的体积形式，向其它直和项延零。

对任何实现，在 219 式 (2) 中得到 $S$ 上闭 $(a+1)$ 形式 $\eta$。以下将其沿弧拉回并限于 $R$ 上 $V$ 及时间导子 $\partial_t$ 的张成。各系数导子逐项作用于 $R$ 且使 $t$ 不动。记所得形式为 $\theta$，写水平部分与 $dt$ 开头部分为 $\theta_H,\theta_T$，即 $\theta=\theta_H+dt\wedge\theta_T$。从指定读数及其 $d_\mathbb C$ 由 219 式 (2) 同时得到
$$
 \begin{aligned}
     \theta_H&\equiv\theta_0+\sum_{j=1}^N t^j x_j\wedge\beta_j
                                                  &&\pmod {t^{N+1}},\\
     \theta_T&\equiv\sum_{j=1}^N j\lambda_j t^{j-1}\beta_j
                                                  &&\pmod {t^N}.
 \end{aligned}                                                       \tag{2}
$$
$\theta_0$ 是中心限制的水平常数项，不预设为零。第二式来自把积分求导，故只保留到低一阶。

给 $S$ 在中心附近取 $h$ 个 étale 坐标。它们沿弧的微分定义一份矩阵
$$
          A(t): (V\otimes R)\oplus R\partial_t\longrightarrow R^h .
$$
记 $\mathcal K=\ker A(t)$，其模 $t$ 像为 $K_0$。因 $R$ 为离散赋值环，像自由，故核为直和项。可设 $h<D$，令 $q=D-h>0$，于是 $\dim K_0\ge q+1$。任一核向量 $\zeta=v(t)+w(t)\partial_t$ 满足 $\iota_\zeta\theta=0$。

## 二　先看带 $dt$ 的部分

由 $\iota_{v(t)}\theta_T=0$，且 $a-1\ge1$，各份 $\iota_{v(t)}\beta_j$ 只用互不相交的 $Y_j$，所以
$$
               \operatorname{pr}_{Y_j}v(t)
                             \equiv0\pmod {t^{N-j+1}} .              \tag{3}
$$
这里用 $\lambda_j\ne0$ 和对体积形式收缩的单射。特别 $v(0)\in V_\lambda$。再看水平部分，代入 (3) 即有
$$
   \iota_{v(t)}\theta_0
     \equiv-\sum_{j=1}^N\big(t^j x_j(v(t))
                         +j\lambda_j t^{j-1}w(t)\big)\beta_j .        \tag{4}
$$
总能模 $t^N$ 读 (4)，当 $w(0)=0$ 时能模 $t^{N+1}$ 读。因为第二行误差会再乘 $w$ 才进入水平部分。

定义纯线性空间
$$
   H=\{v\in V:\iota_v\theta_0\in\operatorname{span}(\beta_1,\ldots,\beta_N)\},
   \qquad
   \iota_v\theta_0=\sum b_j(v)\beta_j\quad(v\in H).
$$
写 $m$ 为 $b:H\to\mathbb C^N$ 的秩，$s$ 为不恒零的分量数。则
$$
                           \dim H\le D-a s,\qquad s\ge m .           \tag{5}
$$
确实 $0=\iota_v^2\theta_0=\sum b_j(v)\iota_v\beta_j$，由 $a-1\ge1$ 各项分别为零。若 $b_j$ 在 $H$ 上不恒零，在线性空间的一个稠密开集上必有 $\operatorname{pr}_{Y_j}v=0$，从而整个 $H$ 都如此。

## 三　核的维数下界与参数的下界

若存在 $w(0)\ne0$ 的核向量，则在 (4) 依次取 $t^{j-1}$ 的系数，每次都得到 $b(H)$ 中一个第 $j$ 项非零、其后位置为零的向量。于是 $m=N=s$。由 (5)，$\dim H\le N$，故 $b$ 单射。然而 $K_0$ 维数至少二，能取到另一份 $w(0)=0,v(0)\ne0$ 的核向量。它在 (4) 的常数项给 $v(0)\in\ker b$，矛盾。

所以全部核向量的 $w(0)$ 均为零。把 $K_0$ 视为 $V_\lambda$ 中的子空间，由 (4) 有 $K_0\subseteq\ker b$。选一份从 $K_0$ 到 $\mathcal K$ 的复线性提升，把提升中 $w(t)$ 的一次系数记为线性泛函 $w_1$。在 $K_0$ 上，
$$
                 v_0\longmapsto
                   (x_j(v_0)+j\lambda_j w_1(v_0))_{j=1}^N
$$
是单射加至多秩一的映射，故秩至少 $q$。至少 $q$ 个坐标函数不恒零。对每个这样的 $j$，取使其非零的一枚 $v_0$。以提升代入 (4)，取 $t^j$ 的系数，就得到 $b(H)$ 中第 $j$ 项非零、其后位置皆零的向量。因此 $m\ge q$。由 (5)，
$$
               2q+1\le\dim K_0+m\le\dim H\le D-a q .
$$
即 $h=D-q\ge aN+\lceil(N+1)/(a+2)\rceil$。这一步中把时间导子一起放进矩阵，得到了取整时需要的额外一维。

## 四　把每个高次项的坐标同时用于若干个低次项

令 $r=\lceil(N+1)/(a+2)\rceil$。取参数簇
$$
              \mathbb A^1_z\times\mathbb G_m^{r-1}
                             \times (E^a)^N
$$
的一个光滑开部。称 $N-r+1,\ldots,N$ 为高次编号，其余为低次编号。每个高次 $j$ 都有其椭圆参数组 $P_j=(P_{j,1},\ldots,P_{j,a})$，$j<N$ 时再有一枚乘法坐标 $u_j$；约定 $u_N=1$。可用的参数位置按 $j=N,N-1,\ldots,N-r+1$ 排列，最先一组有 $a$ 个椭圆位置，其余各有 $a+1$ 个位置。把低次编号 $i=1,\ldots,N-r$ 依次分配给这些位置。因为
$$
                       N-r\le(a+1)r-1
$$
故足够。每个配对都满足 $i+j>N$。确实对 $j=N$ 显然，对 $j=N-l,\ l\ge1$，在它以前已有 $(a+1)l-1$ 个位置，故 $i\ge(a+1)l>l$。

每个椭圆位置选择一枚定义在 $k$ 上的非恒定有理函数作坐标，缩到在相应 $Q_{j,b}$ 附近可逆且 étale 的开部。取 $\lambda_N$ 的一枚 $N$ 次根 $c$，定义
$$
                       z(t)=ct,\qquad u_j(0)=\lambda_j/c^j
                                   \quad(j<N\text{ 为高次}).
$$
第一枚时间参数同时携带最高次的标量，因而无须再给第 $N$ 组添乘法坐标。所有椭圆坐标的中心均取相应 $Q$，低次组保持常值。

若一个高次位置分给低次 $i$，令其坐标函数 $f_i$ 满足
$$
                       f_i(t)=f_i(0)\exp(\lambda_i t^i).
$$
乘法坐标直接代入，椭圆位置用 étale 提升。没有分到的高次位置保持常值。设 $x(P_j)$ 是 219 的第 $j$ 组 Poincaré 零次外积。取一份定义在 $k$ 上的整类
$$
       \sum_{i\ \mathrm{低次}} [f_i]\cdot x(P_i)
       +\sum_{j\ \mathrm{高次}}[1+z^j u_j]\cdot x(P_j).
$$
缩小到上述各函数均可逆的开部即可。所有表达沿弧中心有定义。

低次各项的 $x(P_i)$ 恒定，所以扣掉中心后贡献恰为要求的 $t^i\lambda_i$ 乘原来的 $a$ 份微分外积。对高次 $j$，有 $2j>N$，因为 $a\ge2$ 时 $r\le\lceil N/2\rceil$。故
$$
                   1+z(t)^j u_j(t)
                     \equiv \exp(\lambda_j t^j)\pmod {t^{N+1}} .
$$
这里若 $u_j$ 运动，在第 $i$ 阶开始，$i+j>N$。同样每个运动的椭圆位置都在某个这样的 $i$ 阶才改变。给 $t$ 和 $dt$ 同时赋权一，其普通绝对微分的变化也只从第 $i$ 权开始。高次单位的对数微分从第 $j$ 权开始，因此这些椭圆位置的变化在乘积中不会影响任何不超过 $N$ 的权。

于是扣去中心并积分后，全部权至 $N$ 都与 219 的指定截断相同。这里用椭圆的 Poincaré 零次类时，无论位置是否运动，其在局部参数图上的陈特征只在第一因子 $H^1(\mathcal O)$ 张参数一形式中有贡献，理由如 220 第二节。故没有另一个未核查的位置。双方都来自实际盘，按 1409 在 $R_N$ 上的整类相等。所用参数维数是 $aN+r$，达到 (1)。

本页的下界允许任意参数簇与任意一次类，上界只用一组显式相乘的单位和椭圆对应。各阶可分别达到，仍无法把所有阶放进同一有限维参数簇。
