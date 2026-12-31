# 厚化检验 XIV　少一层时只剩几何亏格份导数

承 W1264–1266。以下是手证。令 $X$ 为光滑连通复射影簇，$n=2p\ge4$，$L$ 很丰沛，$d$ 充分大，
$$
             g=h^0(X,K_X),\quad s=\dim|L^d|,\quad m(p-1)\ge n .
$$
对于 W1266 的实际障碍计费，有
$$
  \boxed{\quad b_{d,m}(\alpha)<s-g\quad\Longrightarrow\quad
            \alpha\in N^1H^n(X,\mathbb C)\cap H^{p,p}(X).\quad}          \tag{1}
$$
特别在四维可将五层降为四层，在六维可将四层降为三层。若 $g=0$，数值门槛也保持原样。一般的代价只损失常数 $g$，不影响 $d^{2p}$ 的首项。本页未将有真闭支撑的任意高维有理霍奇类判为代数类。

## 一　先给每个丛一组有限坐标

单张光滑 $B\in|L^d|$ 上给定 $E\in K_0(mB)_\mathbb Q$。在沿 $B$ 的普通复微分完成中取子复形
$$
     D_B^0=I^{n+1}\widehat\Omega^0,\quad
     D_B^1=I^n\widehat\Omega^1,\quad
     D_B^j=\widehat\Omega^j\quad(j\ge2),
$$
$I=\mathcal O_X(-B)$。按 $m(p-1)\ge n$，$mp\ge n+1$，故厚化的 $F^p$ 进入 $D_B$。置
$$
         G_B^j=I^{n+1-j}\Omega_X^j,\qquad 0\le j\le n .
$$
其完成为约化光滑 $B$ 的导出过滤第 $n+1$ 份，因 $\dim B=n-1$ 而无上同调。除去该完成后，$D_B$ 的有限商即
$$
                \Omega_X^{\ge2}/G_B^{\ge2}.
$$
$G_B^{\ge2}$ 每项都负扭，层上同调在 $q<n$ 消失。故有自然同构
$$
  \mathbb H^n(X,D_B)\simeq \mathbb H^n(X,\Omega_X^{\ge2})=F^2H^n(X,\mathbb C).
$$
沿此同构取 $E$ 的第 $p$ 份负循环特征，记结果为 $y(B,E)$。由 W1265 第一节的有限商
$\Omega^j_X/I^{p+1-j}\Omega_X^j,\ 2\le j\le p$，仍得
$$
            y(B,E)\in F^p,\qquad \operatorname{gr}_F^p y(B,E)=j_B(E).
                                                                         \tag{2}
$$
此处 $D_B^1$ 的微分至少消失 $n-1$ 阶，足够射到该商。

在给定光滑除子族及其厚化上的实际丛族时，$y$ 是参数的正则函数，取值于固定向量空间 $F^p$。确切地说，在光滑参数底上先用相对底微分作同一复形。有限商与逐项负扭消失沿底给相同的第 $n$ 次导出推前同构。前者是常空间张结构层，固定环境 $X$ 的 Hodge 退化保证其为 $F^2$。各有限商与换底相容，因相对 Cartier 幂及相对微分局部自由性。由相对负循环特征得截面，取点恢复 (2)。在非光滑参数底需要时，也可先取标记分量的光滑解消，再在其上作全部计算。

## 二　一条光滑仿射曲线上的唯一误差，及其导数解释

令 $C$ 为光滑连通仿射曲线，$P=X\times C$，$Y\subset P$ 是光滑截面族。此步不要求参数非常值。$E$ 仍为实际丛差。用 $P$ 上对 $\mathbb C$ 的普通微分，仍令 $D^0=I^{n+1}\widehat A^0,\ D^1=I^n\widehat A^1,\ D^j=\widehat A^j$ 对 $j\ge2$，$A=\Omega_P^\bullet$。取
$$
            G^j=I^{n+1-j}\Omega_P^j,\quad 0\le j\le n+1.
$$
$\dim Y=n$，所以 $\widehat G$ 依旧无上同调。取 $E$ 的特征类先至 $D$，再至 $D/\widehat G=A^{\ge2}/G^{\ge2}$，记所给类为 $z$。

与 W1264 不同，现在 $G^{n+1}=\Omega_P^{n+1}$，唯一多出的一项不再负扭。其余 $G^j$ 在 $j\ge2$ 都满足层上同调 $q<n$ 时消失。故
$$
  H^{n+1}(G^{\ge2})\simeq
  \Gamma(P,\Omega_P^{n+1})
     =H^0(X,K_X)\otimes\Gamma(C,\Omega_C^1).
$$
这里对复形取超上同调。确实其余各项总次数至少 $n+2$，不会贡献，也不会有射到这份顶形式的入边界。因此 $z$ 在普通环境截断中的提升障碍由唯一一份全局顶形式 $\omega$ 给出。

取有限仿射覆盖的 Čech 总复形，先将 $z$ 的代表提为 $A^{\ge2}$ 的次数 $n$ 上链，再扣掉 $G^{\ge2}$ 的上链，使所取上链 $\widetilde b$ 满足
$$
                         d_{\rm tot}\widetilde b=\omega .
$$
投到相对 $C$ 的微分后，$\omega$ 消失，得到一份真正的闭上链。其在相对 $F^2$ 中的类按第一节正是 $y$。这里完成商到相对完成商的映射就是逐项投影，故与沿纤维定义的 $y$ 相同。

再用全 de Rham 复形的正合列
$$
 0\to \operatorname{pr}_C^*\Omega_C^1\otimes
      \Omega_{P/C}^{\bullet-1}
     \longrightarrow\Omega_P^\bullet
     \longrightarrow\Omega_{P/C}^\bullet\to0 .
$$
在 $X\times C$ 上，连接正是固定 $H^n(X)$ 中系数的外微分，可在积仿射覆盖逐项验证；不需要非适当参数底 Hodge 谱序列退化。选择的连接代表就是 $\omega$。因此在 $H^n(X)\otimes\Gamma(C,\Omega_C^1)$ 内
$$
                       d_Cy = \pm [\omega]\in
                        F^nH^n(X)\otimes\Gamma(C,\Omega_C^1).           \tag{3}
$$
只差总复形移位的固定符号。光滑射影 $X$ 上 $H^0(K_X)\hookrightarrow H^n(X)$ 为单射，所以若 $y$ 在此曲线上是常值，$\omega=0$。这时 $\widetilde b$ 已是所求环境闭上链，给
$$
 b|_Y=\mathrm{ch}_p(E|_Y),\qquad
 b|_{X\times\{t\}}=y .
$$
若曲线的截面非常值，W1265 第二节联合权严格性及 W1260 的关联内定位遂给 $y\in N^1H^n(X,\mathbb C)$。

## 三　消去有限个参数

取 W1261、1266 的标记分量，过所给丛差的点。其像维数至少 $s-b_{d,m}(\alpha)>g$。在约化分量的光滑连通仿射稠密开部 $T$ 上作第一节的 $y$。过光滑点用曲线检验任意切方向，(3) 证明
$$
                           y\bmod F^n
$$
在整个 $T$ 上为常值。特别按 (2)，所有 $\operatorname{gr}_F^p y$ 相同，且它们等于原标记点的 $\alpha$。这里用 W1261 的普通读数在整个局部自由开部上的正则性。即便原点在 $T$ 外，也无需将一阶导数通过奇异点。

$y$ 的像现在至多有 $g$ 维。对 $(\phi,y):T\to |L^d|\times F^pH^n(X)$ 的像使用纤维维数定理，必有一份 $y$ 的常值纤维在 $\phi$ 下仍有正维像。取该纤维内一条光滑连通仿射曲线映到 $T$，使 $\phi$ 非常值。沿它第二节的障碍为零，故 $y$ 有真闭支撑。取 $(p,p)$ 分量用 $N^1$ 是有理子霍奇结构，得 (1)。

因此 W1266 的量词归纳也可用
$$
              m=\left\lceil\frac{2p}{p-1}\right\rceil,\qquad
              b_{d,m}(\alpha)< h^0(X,L^d)-1-g .
$$
正向仍用固定环境丛的一致常数界。反向对有理输入由 (1) 保留有理真闭支撑。若 $g>0$，单独一条曲线的 $y$ 可能尚有顶次导数，本页没有将 (3) 自动变成完整常值。
