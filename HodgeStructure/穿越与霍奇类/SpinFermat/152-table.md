# 152　只用图和十九条线，精确分开本原行列式与全族共有项

令 S 为[151](./151-divisors.md)中的平方二 Fermat 双平面，$d_j=c_1(L_j)$ 为其中的十九枚本原除子。写
$$
     X=S^{21},\quad T=h^\perp\subset H^2(S,\mathbb Q),\quad
     h_j=\operatorname{pr}_j^*h,\quad H=\sum_j h_j .
$$
在有理 Betti 上同调中，$\bigwedge^{21}T$ 经交替嵌入给出 $H^{42}(X,\mathbb Q)$ 中的本原行列式线，记作 $\Lambda$。

**结论。** 存在余维二支撑上的凝聚层 V 和一份非零类 $\delta\in\Lambda$，满足
$$
        \operatorname{ch}(V)=P(h_1,\ldots,h_{21})+\delta,
             \qquad \operatorname{Ext}^1_X(V,V)=0 .                \tag{1}
$$
P 是有理多项式。这里控制的是全部陈特征。没有预先假设其它 K3 的行列式代数。

## 一　两种图

取 $\zeta=e^{\pi i/3}$，令
$$
    g(x,y,z,w)=(\zeta x,y,z,w),\qquad
    \iota(x,y,z,w)=(x,y,z,-w).
$$
两者交换且保持 h。在 $z=1$ 图上全纯二式是 $dx\wedge dy/w$ 的非零常数倍，故 g 的拉回在周期线上乘 $\zeta$。$\iota$ 在 T 上作用为负单位，因为双覆盖的拉回推下复合为 $1+\iota^*$，像为来自平面的极化线。

对 $\eta=+1,-1$ 分别令 $g_\eta=g,\iota g$，图记作 $\Gamma_\eta\subset S^2$。记 $p=h^2/2$ 为点类。图的法丛同构于曲面切丛，Todd 类为 $1+2p$。
由 Grothendieck–Riemann–Roch 和 Künneth 分解，
$$
\begin{aligned}
         \operatorname{ch}(\mathcal O_{\Gamma_\eta})
             &=C+\eta B ,\\
       C &=p\boxtimes1+1\boxtimes p+\tfrac12h\boxtimes h-2p\boxtimes p ,
                         \qquad B\in T\otimes T .
\end{aligned}
$$
这里 B 在交型下是 g 在 T 上给出的等距，按指标约定也可为其逆。T 是十九维本原除子空间与二维超越平面 U 的正交和。B 在 $U\otimes U$ 中的交替部分非零，因为 g 在 U 上有两个互逆且不相等的特征值，因而不自伴。

## 二　符号求和

令 $\pi\in\mathfrak S_{21}$ 指定依次放置两个图槽和十九个线槽的位置，$\varepsilon\in\{\pm1\}^{19}$。在图槽取号
$$
                         \eta=\operatorname{sgn}(\pi)\prod_j\varepsilon_j .
$$
令 $V_{\pi,\varepsilon}$ 为按 $\pi$ 放置的
$$
               \mathcal O_{\Gamma_\eta}\boxtimes
                   L_1^{\varepsilon_1}\boxtimes\cdots\boxtimes L_{19}^{\varepsilon_{19}}
$$
并令 V 为所有这些层的直和。对固定 $\pi$，在未重排的记号中，对全部 $\varepsilon$ 求和后的陈特征为
$$
    2^{19}\left[
             C\boxtimes\mathop{\boxtimes}_{j=1}^{19}(1+d_j^2/2)
      + \operatorname{sgn}(\pi) B
                              \boxtimes d_1\boxtimes\cdots\boxtimes d_{19}
            \right].                                             \tag{2}
$$
因为每条线的陈特征为 $1+\varepsilon_j d_j+d_j^2/2$，偶部分的和及全奇部分的和恰为这两项。
第一项中 $d_j^2$ 均为 p 的有理倍数，故只给所述多项式。第二项重排后对全部 $\pi$ 求和是完整交替化。由第一节及十九条线的独立性，此项非零，且完全位于 $\Lambda$。记它为 $\delta$。特别地 $h_i\delta=0$ 对每个 i 都成立。

## 三　不同直和项不会发生一次混合

单项自扩张为零。图为光滑余维二正则嵌入，其结构层的一次自扩张由 $H^1(\mathcal O_S)$ 和法丛的 $H^0(T_S)$ 控制，两者都为零。其余线槽各有 $H^1(\mathcal O_S)=0$。以下检查不同项间一次 Ext，两种次序都包括。

**图位置的无序对不同。** 两个图条件涉及不相交的两个位置对，或共用一个位置。两式都是独立的，在目标一方的支撑上，另一方的两条局部方程仍为正则列。若共用一处，可先把共用位置当自由变量，另外两个位置分别被两条图条件决定。用 Koszul 分解计算，层 Ext 在零、一次均为零，故全局一次 Ext 也为零。

**图位置的无序对相同。** 在共同的十九个外部位置上，若 $L_i^{\pm1},L_j^{\pm1}$ 不同，它们之间的 Hom 为零。因差为非平凡且与充足 h 交零的线丛，有截面就会给非零有效且度零的除子。独立性保证不同标签或符号对应不同线。若两项在至少两处外部线不同，由 Künneth 立即得一次 Ext 为零。若只不同一处，标签排列相同，恰有一处变号。两张图一定不同。同向时图的 $\eta$ 改号，反向时一张图改为其逆图，而 $g^2$ 既非单位也非 $\iota$。不同图之间 Hom 为零，再用 Künneth 即可。

最后，十九个线位置完全一致而两项不同，只能来自交换图的两个位置，所以图的号同时相反。在同一顺序中比较 $g_\eta$ 与 $g_{-\eta}^{-1}$，相交条件为 $\iota g^2$ 的不动点。它们只有有限个。确实平面上须在 $x=0$ 或 $[1:0:0]$，前一情形还要 $w=0$，后一情形的两张被交换，因为 $(\zeta^2)^3=1$。故在一张图的光滑曲面上，另一张图的两个方程给零维交。在正则局部环上构成正则列，即使交不横截也可用相同 Koszul 计算。于是最后的一次 Ext 也为零，证明 (1)。

## 四　实际范围

V 使用 $21!\,2^{19}$ 个直和位置，构造是有限的，没有逐一物化这些层。符号求和保障除行列式之外的整张上同调表都由各位置 h 给出，第三节则保障对单一固定簇 X 的一次层变形为零。下一份检验在共同移动底曲面时这批层会发生什么。
