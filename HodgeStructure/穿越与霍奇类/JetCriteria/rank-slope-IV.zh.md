# 任意维数的两倍加一　约化整类与整份相对类同时归一

取 [III](./rank-slope-III.zh.md) 的 $X,E$ 及 $b=\dim X\ge1$。本页把 III 第四节 $4b$ 的共同秩改到 $R=2b+1$，并给出 [formal-III](./formal-III.zh.md) 的一维有理符号情形下预先指定整个整相对类的结果。只给上界，未证最优。

## 一　三份丛压到总秩 $2b+1$

给定 $X$ 上任意整秩零虚类 $\beta\in K_0(X)$，选任意很丰沛 $H$。存在 $X$ 上三份实际丛 $A,B,C$，秩依次为 $b,b,1$，以及正整数 $u,a,c$，使
$$
    [A]+[B]+[C]=R,\qquad
    [A]-b-u([C]-1)=[H^c]\beta .                                       \tag{1}
$$

写 $\beta=[P]-[Q]$，$P,Q$ 同秩。沿 $H$ 取充分大 $a$，取一份满射 $(H^{-a})^{\oplus u}\to Q$，核为 $J$，可令 $u\ge b$。则 $P\oplus J$ 秩为 $u$。取 $c>a$ 充分大使 $(P\oplus J)\otimes H^c$ 全局生成。除去 $u-b$ 个处处线性无关的一般截面，商为秩 $b$ 的全局生成丛 $A$。置 $C=H^{c-a}$。于是
$$
                [A]=[H^c]\beta+u[C]-(u-b).
$$
从 $\mathcal O_X^R$ 一般满射到 $A\oplus C$，取核为 $B$，即得 (1)。两次要求的最大秩在每一点上的失败集均为余维 $b+1$，所以一般选择对整张 $X$ 同时有效。若 $u=b$，第一步无需除截面。

## 二　只用定秩丛，任意阶同时取回

固定 $0\ne v\in H^1(E,\mathcal O_E)$，以 $\mathcal L_\gamma$ 表示 $E[t]/t^m$ 上由 $\exp(\gamma(t) f_{ij})$ 给出的线丛，其中 $f_{ij}$ 代表 $v$，$\gamma\in t\,\mathbb C[t]/t^m$。它与降层相容。置
$$
             \tau(\gamma)=[\mathcal L_\gamma]-1 .
$$
则 $\tau(\gamma+\gamma')=\tau(\gamma)+\tau(\gamma')$ 在整 $K_0$ 中成立。事实上 $E_m$ 上任两线丛 $L_1,L_2$ 有 $([L_1]-1)([L_2]-1)=0$。先对两份很丰沛线丛逐个取一般截面，可使约化零集有限且不交。截面在约化曲线上非零，在整层也为非零因子，由 $t$ 的逐层过滤即得。两份 Koszul 的乘积支撑为空，给出所需恒等式。任意线丛为两份很丰沛线丛之商，将 $[L_i]-1$ 写为相应差乘可逆元即可。

置 $\gamma_0=(u-b)\gamma/R$。取实际丛
$$
 {\cal F}=
 (A\boxtimes\mathcal L_{\gamma_0+\gamma})
  \oplus(B\boxtimes\mathcal L_{\gamma_0})
  \oplus(C\boxtimes\mathcal L_{\gamma_0-u\gamma}) .
$$
约化为从 $X$ 拉回的 $A\oplus B\oplus C$，特别所有椭圆纤维在闭层都平凡。由 (1) 与整加性
$$
 \begin{aligned}
 [\mathcal F]-R
   &=R\,\tau(\gamma_0)+([A]-u[C])\boxtimes\tau(\gamma)\\
   &=([H^c]\beta)\boxtimes\tau(\gamma).                                \tag{2}
 \end{aligned}
$$
只在定义指数的参数中除以 $R$，整 $K_0$ 等式中未除以任何整数。

普通陈特征投到 [III](./rank-slope-III.zh.md) 的槽得
$$
        \sum_{j=1}^{m-1} D_j(\mathcal F)\,t^{j-1}dt
                      =\operatorname{ch}_p(H^c\beta)\,d\gamma .
$$
因 $\mathcal L_\gamma$ 不依赖 $X$，仅 $d\gamma\otimes v$ 贡献，取同一过渡函数号约定。若预给 $y$ 为有理代数方向，取 $\beta$ 为相应结构层的整组合，使低于 $p$ 次陈特征为零、$\operatorname{ch}_p(\beta)=q y$，$q\ne0$ 为有理数。取 $\gamma=t/q$，得 $D_1(\mathcal F)=y$。这就把 III 的三项等价中的 $4b$ 统一改为 $2b+1$，包括 $m\ge2b+1$ 才需检验一根半稳定的那条。

## 三　仅有一条有理符号线时，整份相对类也可以指定

沿 formal-III 令 $W=H^{2p}(X,\mathbb Q(p))^\chi$ 一维，并且 $\chi$ 其余次数的上同调均零。取 $H$ 为有限群不变很丰沛。规定整相对类 $z_m\in I_m$，使 $D_1(z_m)\ne0$。固定 $m\ge R=2b+1$，则以下条件等价。

1. $W$ 由一份有理代数循环生成。
2. 存在秩 $R$ 的一份实际丛 $\mathcal F$ 满足 $[\mathcal F]=R+z_m$ 于整 $K_0$，并有一根约化椭圆纤维半稳定。
3. 对任意 $k\ge2$ 及任意 $z_k\in I_k$，存在秩 $R$ 实际丛满足整等式，且每根约化椭圆纤维平凡。若所给 $z_k$ 彼此相容，可取同一份整形式丛的限制。

第二项到第一项由 III，$[F_1]=R$ 给 $\Delta=e=0$，且非零 $D_1$ 在符号线上。将代数类投影回 $\chi$ 仍代数，有理消元即可。第三项到第二项显然。

从第一项出发，取结构层整组合，再对 $\beta$ 作用
$\sum_{g\in G}\chi(g) g^*$。所得整虚类具有正确的符号，普通 $\operatorname{ch}_p$ 为非零的该线生成元；其它次数的通常陈特征均为零。于是在 (2) 中 $[H^c]\beta$ 仍具符号且保留该生成元。椭圆反演把 $\mathcal L_\gamma$ 送到 $\mathcal L_{-\gamma}$，故把 $\tau$ 送到 $-\tau$，由幂零对数在 $H^1(\mathcal O_E)$ 上的自然性及反演的负号即见。所以 (2) 的右端本身属于整相对符号部分。由 formal-III 的同构，选 $\gamma$ 为指定读数相对于该生成元的逐项原函数，常数项取零，就得到全部整等式。所有 $k$ 的丛若取相容的参数，自然有相容的降层同构，由形式存在定理可代数化。

在双平面 $S^{21}$ 上，此处 $b=42$，因而一层 $m=85$、秩 $85$ 且一根半稳定椭圆纤维已足以测试完整符号输入。此处没有证明该半稳定点必然存在。完全不要求半稳定时，formal-III 无条件提供的秩是 $86$。这两个秩均是构造上界，没有证明两者之间存在一个单位的最优差。
