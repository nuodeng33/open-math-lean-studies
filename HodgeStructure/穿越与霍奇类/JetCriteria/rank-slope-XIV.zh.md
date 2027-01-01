# 每根都不半稳定时，最小跳跃位置恰好余维二

沿 [XII](./rank-slope-XII.zh.md)。任意 $b\ge p\ge2$ 及任意 $m\ge2$，下面取 $X=(\mathbf P^1)^b$，构造归一化的实际丛 $F$。每根闭层椭圆纤维都含正次数子丛，所有 $h_1(x,L)$ 都是一或二，跳到二的集合在 $X\times\widehat E$ 恰为余维二。第 $p$ 个原簇方向的一阶读数非零。

只用前 $p$ 槽。记 $M_\varepsilon=\boxtimes_i\mathcal O(\varepsilon_i)$，$\varepsilon_i=\pm1$，$A=M_{(-1,\ldots,-1)}$。有
$$
                        \sum_\varepsilon[M_\varepsilon]=2^p
$$
于整 $K_0(X)$。对每个 $M_\varepsilon\ne A$，取两枚互逆的零度标签，所有标签两两不同。把重复两次后的外积项统一编号 $M_i,L_i$。取 $E$ 上一枚度一线丛 $H$。先在闭层构造
$$
    0\longrightarrow \bigoplus_i M_i\boxtimes L_i
          \longrightarrow V
          \longrightarrow A\boxtimes H\longrightarrow0,
    \qquad F_1=V\oplus(A\boxtimes H^{-1}) .
$$
每份扩张类取
$$
     s_i\otimes e_i
       \in H^0(X,M_iA^{-1})\otimes H^1(E,L_iH^{-1}),
$$
其中 $e_i\ne0$，另一因子取非零一般截面 $s_i$。可取到是因为 $M_i A^{-1}$ 的各次数均为零或二且至少有一个二。令 $D_i$ 为 $s_i$ 的零除子。

闭层的整类为秩 $2^{p+1}$，因为每对互逆标签在椭圆曲线上和为二，$H,H^{-1}$ 之和同理。$V$ 在每根椭圆纤维上都是度一子丛，故该纤维不半稳定。

取任意 $x$。对表外的零度 $L$，$V_x\otimes L^{-1}$ 的截面只有一维，来自右边的度一线丛，负次项没有截面。若 $L=L_i$，左边有一枚截面，右边的一枚截面能否提起由连接
$$
                 H^0(E,HL_i^{-1})\to H^1(E,\mathcal O_E)
$$
检测。该箭头就是 $s_i(x)$ 乘一枚非零同构，由 Serre 对偶与 $e_i\ne0$ 即得。因此
$$
                            T=\bigcup_i D_i\times\{L_i\}
$$
恰为余维二，且每一点上的截面数都不超过二。

最后挑出全取正号的一份，令其标签在整层替换成 $L_i\otimes\mathcal L_t$，其中变形方向为固定的 $v$，其余全部项不变。扩张数据可以提升到整个 $m$ 层，因为椭圆侧度负一的线丛无截面，一次上同调在各层自由秩一且与换底相容。故得到实际丛 $F$。按扩张列在整 $K_0$ 中相加，直接算得
$$
                     D_1(F)=\operatorname{ch}_p(M_{(+1,\ldots,+1)})
                             =h_1\cdots h_p\ne0 .
$$
右端 $h_i$ 为各槽点类。故 XII 中全不半稳定分支的余维界也可取等。这是普通有理代数方向的几何实例，不表示非代数方向也已构造至同一跳跃大小。
