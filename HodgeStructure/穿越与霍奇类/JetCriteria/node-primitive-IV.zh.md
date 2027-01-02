# 节点本原交四　任意实际循环变成一枚二次曲面上子簇的本原测试

给光滑连通复射影 $X$，$\dim X=d\ge1$，$1\le p\le d$ 及任一 $\alpha\in\mathrm{CH}^p(X)_\mathbf Q$。令
$$
                          h=6d-p .
$$
本页构造一张不可约真闭子簇 $Z\subset Q^{2h-2}$，使
$$
 \begin{array}{rcl}
  [\alpha]_{\rm Betti}\ne0
    &\Longleftrightarrow&
               \operatorname{im}(H_{2h-2}(Z,\mathbf Q)\to\Pi)\ne0,\\
  [\alpha]_{\rm num}\ne0
    &\Longleftrightarrow&
               \operatorname{im}(\mathrm{CH}_{h-1}(Z)_\mathbf Q\to\Pi)\ne0.
 \end{array}                                                         \tag{1}
$$
$\Pi$ 如[第一份](./node-primitive-I.zh.md)。二次曲面的维数不随循环的次数、系数、表示复杂度变化。

## 一　拿掉正扭引入的低阶成分

取 $X$ 上很丰沛极化 $L$。用光滑簇上有理陈特征的同构，取整 $K_0$ 类 $u$ 满足
$$
                          \operatorname{ch}(u)=m\alpha
$$
在整个有理 Chow 环中成立，$m>0$ 为清分母整数。写 $u=[P]-[Q_0]$，两丛同秩，先添同一平凡丛到秩大于 $d$。同时作 $kL$ 的充分高正扭，再各自压掉一般平凡子丛至秩 $d$，得 $P',Q'$。确实一处秩亏需 $d+1$ 条条件，足以同时避开。

对充分大的 $l$，将 $Q'$ 逐点嵌入 $\mathcal O(lL)^{\oplus 2d}$，用 $Q'^\vee(lL)$ 的整体生成和同样的 $d+1$ 条件即可。记商为 $B$，令
$$
               N=2d,\qquad V=(P'\oplus B)(-lL).
$$
这是秩 $N$ 的实际丛。两次所压平凡丛秩相同，再把最后的正扭反扭，得到**精确**公式
$$
            \operatorname{ch}(V)=N+m\alpha\exp((k-l)L).              \tag{2}
$$
故 $c_j(V)$ 在 $0<j<p$ 时为零，第 $p$ 项为 $(-1)^{p-1}(p-1)!\,m\alpha$，以后各项全在理想 $(\alpha)$ 中。这里没有剩下不含 $\alpha$ 的纯极化幂。

在 $T=X\times\mathbf P^{N-p}$ 上，记 $z$ 为第二因子超平面类，令 $R=V\boxtimes\mathcal O(1)$，则
$$
                 c_N(R)=\sum_{j=p}^{d} c_j(V) z^{N-j}.                \tag{3}
$$
因此该类同调为零当且仅当 $\alpha$ 同调为零，数值为零亦然。正向把 (3) 沿第二因子积分，反向用 (2)，数值零类在光滑射影簇的 Chow 环内为理想且沿投影拉回仍数值零。

## 二　一份子丛旗标

写 $a=\dim T=3d-p$。取 $u_0$ 充分大，令
$$
             F=\operatorname{pr}_1^*\mathcal O_X(-u_0 L)^{\oplus(N+a)}.
$$
因 $R\otimes\operatorname{pr}_1^*\mathcal O_X(u_0L)$ 全局生成，可取一般逐点满射 $F\to R$。秩亏余维为 $a+1$，记核为 $A$，秩 $a$。另因 $F$ 只来自 $X$，可在 $X$ 上按余维 $d+1$ 的条件取一般逐点单射到平凡秩
$$
                          h=N+a+d=6d-p
$$
丛，再拉回 $T$。故得到[第三份](./node-primitive-III.zh.md)要求的旗标。这里没有要求 $R$ 自身整体生成。

取该页的 $S,f$，令 $Z=f(S)$。它是不可约射影簇，且
$$
                 \dim Z\le\dim S=h-1+d-p<2h-2.
$$
不需要 $f$ 到像有限或单射。第三份给
$$
  f^*\delta\ \text{同调为零}\ \Longleftrightarrow\
                  \alpha\ \text{同调为零},\qquad
  f^*\delta\ \text{数值为零}\ \Longleftrightarrow\
                  \alpha\ \text{数值为零}.                             \tag{4}
$$

## 三　到像上读全部循环，并能送回给定的 $X$

$S\to Z$ 适当满射。有理 Chow 群的推前满，对每个不可约子簇取支配预像再切至泛有限即可。同调在映到纯目标 $Q$ 后的像也由 $S$ 给尽，用适当满射在最高权上的拉回单射。故在 $S$ 上用 $\delta$ 的拉回作全部同调和全部代数测试，由 Poincaré 对偶及数值等价定义，(4) 正好给 (1)。

还可看到明确的互送。记 $\sigma:S\to X$ 为复合。由 (2)、(3) 及第三份 (1)、(4)，可取
$$
      C\in\mathrm{CH}^{h-1-p}(S)_\mathbf Q,\qquad
      f^*\delta=\sigma^*\alpha\cdot C,\qquad
      \sigma_* C=(-1)^{a+N+p}(p-1)!\, m\ne0 .                         \tag{5}
$$
具体先从 (3) 每个 $c_j(V)$ 的多项式提一份 $\alpha$，按第三份 (4) 乘指定括号及符号，再沿两份射影丛积分即得常数。没有在 Chow 环内除以可能为零因子的 $\alpha$。

任一给出本原交数的 $Z$ 上 $h-1$ 维循环，把它按有理系数提升成 $S$ 上的 $B_0$，则 $\sigma_*(C B_0)$ 是 $X$ 上一份实际互补次循环，对 $\alpha$ 的交数正是原本原交数。反向从 $X$ 上的互补次循环拉回 $S$ 再经 $f$ 推到 $Q$，支撑在 $Z$，与 $\delta$ 的交数仅乘 (5) 的非零常数。
