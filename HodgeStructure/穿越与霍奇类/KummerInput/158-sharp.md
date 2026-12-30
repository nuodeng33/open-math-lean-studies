# 用一次除子变换达到全部充分大秩，保留非极化方向

在光滑连通复射影 n 维簇 X 上给定很丰沛 H，$n\ge2$。以下的 H 可表示线丛或一陈类。给定关于 H 斜率稳定、行列式平凡的向量丛 A，秩 $d\ge2$。也允许 $A=0,d=0$，平凡线丛可一并放入这一种。只要 R 充分大，就存在关于 H 斜率稳定的向量丛 E，令
$$
 \boxed{\quad
     \operatorname{rk} E=R,\qquad
     [E]=[A]+(R-d)[\mathcal O_X]-[\mathcal O_X(kH)]
                         +[\mathcal O_X((k-1)H)]
        \quad\text{于 }K_0(X).\quad}                                \tag{1}
$$
取任一光滑连通 $D\in|H|$，令 k 是使 $h^0(D,\mathcal O_D(kH))\ge R-d$ 的最小非负整数。则
$$
            k\sim\left(\frac{(n-1)!\,R}{H^n}\right)^{1/(n-1)},
      \qquad c_1(E)=-H,\quad c_2(E)=c_2(A)+kH^2 .
$$
由 Hilbert 首项和 (1) 即得这些式子。于是
$$
  \frac{D(E)}{R^{\,1+1/(n-1)}}\ \longrightarrow\
               2H^n\left(\frac{(n-1)!}{H^n}\right)^{1/(n-1)} .       \tag{2}
$$
左边沿全体充分大的 R 取极限。任意给定丰沛极化可先换成固定很丰沛倍数再应用，稳定性不变，判别式数只差固定因子。结合[第 157 份](./157-power.md)，对每张固定的单连通 X 和极化，逐个秩所能取到的最小判别式**恰为 $R^{1+1/(n-1)}$ 量级**。没有给出最优常数。上界构造本身无需单连通性。

## 一　一个外幂消失估计

记 Y 为任意光滑连通射影簇，V 是一条线丛 L 的生成截面子空间，$M_V=\ker(V\otimes\mathcal O_Y\to L)$。若 B 为任一向量丛，则
$$
    H^0(Y,\wedge^j M_V\otimes B)=0
               \qquad\text{当 } j\ge h^0(Y,B),\quad j\ge1 .          \tag{3}
$$
这是 Green 型的外幂消失，相关用法可见 [Ein–Lazarsfeld–Mustopa 第二节](https://arxiv.org/pdf/1211.6921#page=6)。这里直接给证明。将截面看成 $\wedge^j V$ 值的 B 截面。选 j 个一般点，并在各点平凡化 L 的纤维，以这 j 个取值泛函的外积收缩。所得 B 截面在各个所取点皆零，因为来自 $\wedge^j M_V$。一般 j 个点足以检出任何 B 截面，可逐次选点使未被检出的子空间维数至少降一。故收缩为零。
由于一般点元组稠密，该结论对一切元组成立。所有点的取值泛函张成 $V^\vee$，其外积也张成对应的外幂，故原截面为零。

还要用到一件有界性事实。在固定 $(Y,H)$ 上，所有线丛 P 若 $c_1(P)H^{\dim Y-1}\le c$，则 $h^0(P)$ 有一致上界。dim Y 为一时是曲线上的次数估计。更高维时沿固定一般超平面反复降扭到次数负，用限制正合列及低一维结论。由于只需有界次下降，结论成立。于是对任一固定向量丛 B，$h^0(B\otimes P)$ 也有一致上界，因为 B 可嵌入固定充分高扭的若干份直和。

## 二　变换和饱和

设 $m=R-d$。在 D 上选 $\mathcal O_D(kH)$ 的 m 个线性独立且无公共零点的截面，张成 V。一般选择可以做到，因为 $m>\dim D$ 且线丛全局生成。再取
$$
               \phi:A|_D\longrightarrow\mathcal O_D(kH),
$$
若 $d>0$，取非零映射。记 $i:D\hookrightarrow X$，作满射核
$$
       0\longrightarrow E\longrightarrow
                      W=A\oplus(V\otimes\mathcal O_X)
         \xrightarrow{(\phi,{\rm ev})}i_*\mathcal O_D(kH)
                              \longrightarrow0 .                    \tag{4}
$$
在 D 上每点有一枚局部可逆系数，故局部可消成一列 $\mathcal O_X\to\mathcal O_D$ 与若干零列，E 是向量丛。将 D 的线用两项消解即得 (1)。

若 $F\subset E$ 为失稳子层，令 $l=\operatorname{rk} F$，$0<l<R$。再令 $\overline F$ 是 F 在 W 中的饱和。因 W 多稳定且斜率零，
$$
   -H^n<-\frac{lH^n}{R}\ \le\ c_1(F)H^{n-1}
             \ \le\ c_1(\overline F)H^{n-1}\ \le\ 0 .              \tag{5}
$$
若 $\overline F$ 不在 E 内，则其在 (4) 右端的像为 D 上非零的线丛子层。此像在 D 泛点的长度一，使饱和至少增加 $H^n$ 度，违背 (5)。故可用 $\overline F$ 代替 F。于是 $W/F$ 无挠，$F|_D\to W|_D$ 单射，因为 D 的方程在 $W/F$ 上为非零因子。

若 $c_1(F)H^{n-1}=0$，则 F 是 W 的零斜率直和项。这是多稳定丛的等斜率性质，也可对饱和子层用 Hermite–Einstein 联络的子层曲率公式，第二基本形式为零，遂在其光滑处平行分裂，再由反身性延拓。因 A 稳定、秩至少二，且与平凡线丛不同构，这样的非零直和项必含全部 A 或一份常数线。前者由 $\phi\ne0$ 排除，后者由 V 的线性独立性排除。$A=0$ 时只有后者。

于是整数 $b=-c_1(F)H^{n-1}$ 至少一，(5) 迫
$$
                           l\ge R/H^n .                              \tag{6}
$$

## 三　大秩与除子外幂冲突

取 $P=(\det F)^\vee|_D$。由 (5) 它关于 $H|_D$ 的次数小于 $H^n$。取行列式映射并限到 D，得
$$
             0\ne z\in H^0(D,\wedge^l W|_D\otimes P).
$$
行列式映射先在局部自由处取，再由双对偶延拓。由于 F 在 W 中饱和，D 泛点处是直和子模，所以限制后不为零。由 (4)，z 被 $(\phi,{\rm ev})$ 收缩为零，先在 D 泛点检验即可。

按来自 A 的槽数 j 分解 z，取最大的非零 j。$0\le j\le d$。在收缩结果的 j 槽部分，没有更高一项经 $\phi$ 进入，故这一项自己被 V 的取值收缩为零。因而
$$
        0\ne z_j\in H^0\left(D,\wedge^{l-j} M_V\otimes
                            \wedge^j A|_D\otimes P\right).
$$
由第一节，$h^0(D,\wedge^j A|_D\otimes P)$ 对所有这些 P 和有限多个 j 有统一上界。但由 (6)，$l-j$ 至少为 $R/H^n-d$。充分大的 R 便与 (3) 矛盾。因此 E 稳定。

若 $X=\mathbb P^n$，H 为超平面，$A=0$，则 (5) 已经没有负整数可选。故这一特例只需 $R\ge n$ 及 $R\le\binom{k+n-1}{n-1}$，稳定性不需取极限。此时 $D(E)=2Rk-(R-1)$。

## 四　为何高维代价与霍奇检测可以同时保留

设对某一 j 给出上同调类上的线性泛函 $\ell$，它在 $H\smile H^{2j-2}(X,\mathbb Q)$ 上为零。由 (1) 和 $c_1(E)=-H$，第 153 份的中心读数满足
$$
                     \ell(z_j(E))=\ell(\operatorname{ch}_j(A)).
$$
因此一旦用 A 得到非零读数，便可在每个充分大秩上保持精确同一读数，并实现 (2) 的最优增长指数。对[二十一次幂](./154-determinant.md)取
$\ell(z)=\int\delta z$ 即可。反过来，$A=0$ 的丛有同样的归一化极限，所有这些读数却都为零。

这解释了一个限制。只观察最优增长**指数**，即使给定非零读数的存在性，也不会在这个指数上产生额外损失。真正决定能否从高秩恢复低秩有界实现的，是允许能量逼近这条增长尺度的方式以及读数能否在拆除背景后仍然保留。
