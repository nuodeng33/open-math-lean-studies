# 任一极化来源的全部阿贝尔实现能否一次备齐

## 1　固定的输入和所有允许变化的目标

取任意有限族纯可极化有理 Hodge 结构 $V_j$，权可以互不相同。记 $V=\bigoplus_jV_j$。特别可同时取任意有限批光滑复射影簇的全体有理上同调。允许目标 $M$ 取自这些结构任意张量、对偶与 Tate 扭转中的任一不可约有理成分，记其权为 $n$。问每个 $m\ge0$ 上的下列发生问题。

$$
        M((n-m)/2)\ \text{是否为某一复阿贝尔簇的 }
                         H^m(B,\mathbb Q)\text{ 的直和项？}
$$

只考虑 $n\equiv m\bmod 2$。本题允许 $B$ 随 $M,m$ 任意改变。对偶由极化换回原块再扭转。

**同时发生定理。** 存在一个只依赖原有限族的有限维复阿贝尔簇 $C$，使每个可行 $(M,m)$ 均能由 $H^m(C^m,\mathbb Q)$ 实现，零次时 $C^0$ 是点。加入 $H^1(C)$ 作为新的输入块，再取全部张量、对偶与扭转，同一结论仍对同一个 $C$ 成立。

这里的不可约限制有意义。一份 $H^m(C^m)$ 只需容纳每个同构类的一个拷贝，不要求容纳任意大的指定重数。对 $m>0$ 增加幂数可放入任意有限重数。零次多重数需允许多个点。

这将[原来的阿贝尔簇输入](../UniversalSource/01-common-source.md)扩展到未假设属于阿贝尔型的目标。不会把任意高权结构当成权一结构。下面给出一次有限计算，它能连同不可发生的情形一起处理。计算假设已知原族的有理 Hodge 群、根系和圆周资料，没有声称能从任意复方程有效求得这些资料。

## 2　偶数根读数

令 $G$ 为联合作用的 Hodge 圆 $h$ 在 $\prod_j\mathrm{GL}(V_j)$ 内生成的最小有理代数群。它连通，因为圆周像包含于恒等分量。按权分别取极化 $\psi_j$，选择符号使 $\bigoplus\psi_j(-,h(i)-)$ 正定。$G$ 分别保持各极化。相对于这个正定型的逆转置在 $G_\mathbb R$ 上就是内共轭 $\operatorname{Ad}(h(i))$，故为 Cartan 对合，$G$ 约化。这一判据可对照 [Milne 的极化论证](https://www.jmilne.org/math/articles/CMT.pdf#page=3)。由于每个 $V_j$ 上 $h(-1)$ 是 $(-1)^{\mathrm{wt}(V_j)}$ 倍单位，$h(-1)$ 在 $G$ 中心。因而根在 Hodge 圆上的指数全为偶数。

按[共同提升的第一节](../UniversalSource/02-realization.md)取导群的单连通覆盖 $H$、连通中心 $Z$ 与截断基根系星号作用及中心格作用的 Galois CM 域 $L$。该节只用内 Cartan 对合和中心紧性，在这里同样成立。记 $\Gamma^+$ 为 $\operatorname{Gal}(L/\mathbb Q)$ 中每对复共轭位置的一份代表，$W$ 为 $H$ 的 Weyl 群。圆周余特征的有理提升及其共轭记为 $(u_\tau,z_\tau)$，测试位置取

$$
        I=\Gamma^+\times W,\qquad (w u_\tau,z_\tau).
$$

记 $S\subset\mathbb Z^I$ 为 $V$ 全体权在这些位置上的读数。它是有限表，由极化知 $S=-S$。每一行所有整数同奇偶，但不同行的奇偶可以不同。$D$ 表示对固定 $\tau$ 不随 $w$ 变化的全部有理函数。由于原表示忠实，权生成整个整字符格。由圆周生成性及各简单因子 Weyl 表示的不可约性，有直和

$$
 \operatorname{span}_{\mathbb Q} S+D
     = \{F_\lambda:\lambda\in X^*(T_H)_{\mathbb Q}\}\oplus D,\qquad
 F_\lambda(\tau,w)=\langle\lambda,w u_\tau\rangle.
$$

这里 $T_H$ 是半单部分的极大环面。确实每个绝对简单因子上至少有一个共轭圆周投影非零，否则其全体 Galois 共轭因子都得不到原圆周生成。该非零投影的 Weyl 轨道差张满相应空间，而每块上的导群读数平均为零。中心侧只产生常数块。

## 3　直接构造字母表

对每枚根 $\alpha$，设

$$
        2r_\alpha=\max_{\tau,w}\langle\alpha,w u_\tau\rangle .
$$

分块共轭与 Weyl 移动保留偶数性，上一节的张成性和根反射给 $r_\alpha\ge1$。取所有正向最大位置 $i=(\tau,w)$，配以 $j=(\tau,s_\alpha w)$，其中 $s_\alpha$ 是根反射。定义

$$
 Y=\left\{s\in\{\pm1\}^I\cap(\operatorname{span}_{\mathbb Q} S+D):
       \quad s_i=s_j\ \text{对所有}\ r_\alpha>1\ \text{的上述配对}\right\}.
$$

对于 $s=F_\lambda+d$，每一对都给出精确关系

$$
        s_i-s_j=2r_\alpha\langle\lambda,\alpha^\vee\rangle .
$$

左端仅为 $0,\pm2$。因此新增的相等条件恰与全部余根读数为整数等价，并且所有余根读数都在 $\{0,\pm1\}$。若任一根指数超过二，该根整个 Weyl 轨道上的余根读数全零，故 $\lambda$ 在对应绝对简单因子上为零。这既是障碍，也是足够的整性修正。保留下来的每份导群权，在每个简单因子上都是零或极小权的 Weyl 共轭。若所有根最大读数均为二便无需修正。

[下一份](./02-supply.md)将把每个通过检验的符号变成同一个阿贝尔簇上的一次权，再证明没有外来阿贝尔簇能以更少的次数实现同一目标。
