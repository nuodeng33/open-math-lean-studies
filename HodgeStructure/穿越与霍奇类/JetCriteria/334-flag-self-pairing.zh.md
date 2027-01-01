# 334　从带标记直线上的修改到一张紧致旗簇，直接计算非零自交

**来源和范围。** 本组使用 [Dongzhe Zheng，On the Kimura–O'Sullivan, Hodge and Voisin conjectures for Dwork hypersurfaces，v1，§§3–6](https://hexagonmath.org/pdf/2612.04681v1#page=11) 的带两面旗和余向量的修改塔。该预印本 Theorem 6.1 已给出长度等于秩时取行列式的旗簇构造，Theorem C 已声称共同或独立很一般参数的所有幂。以下不主张这项构造和上述结论的优先权。我们只取一端字符恒等的情形。在 Betti 层面用旗簇本身的中次自交检验非零，再直接把根坐标送到 Dwork 商的稠密环面。这避免使用该文的 Chow 消项、交换对应和一般卷积比较。后续目的在于 [333](./333-even-powers.zh.md) 给出的任意代数相关参数及任取辅助簇的量词。

## 一　修改塔

取 $s\ge2$，固定 $p\in\mathbb A^1_{\mathbb C}\setminus\{0,1\}$，以 $z$ 记射影直线坐标。初始丛 $E_0=\mathcal O^{\oplus s}$，有一组基 $e_1,\ldots,e_s$。在 $0$ 取由末尾向前的全旗，在 $\infty$ 取从首位向后的全旗，在 $1$ 取坐标和余向量。所有修改都在同一点 $p$ 进行，旗和余向量沿其它点上的同构传递。

令 $Z_j$ 参化前 $j$ 步链
$$
 E_0\hookrightarrow E_1\hookrightarrow\cdots\hookrightarrow E_j,
        \qquad E_i/E_{i-1}\simeq\mathbb C_p.
$$
在 $p$ 附近以 $w=z-p$ 为局部参数。前步格为 $H$ 时，下一步就是在 $w^{-1}H/H$ 中选一条线，再取逆像。后者是秩 $s$ 向量丛上的相对射影空间构造，存在泛修改丛。局部验证只须将所选线补成基，再把该基的首元除以 $w$。因此
$$
     Z=Z_s\text{ 光滑射影},\qquad
     \dim Z=s(s-1)=2h,\quad h=\tfrac12s(s-1).
$$

## 二　特殊终点

记初始格为 $\Lambda$，$V=\Lambda/w\Lambda$。令 $F_j\subset Z_j$ 为所有格都在 $w^{-1}\Lambda$ 内的闭条件。此时 $H_i/\Lambda$ 是
$w^{-1}\Lambda/\Lambda=V$ 的 $i$ 维子空间 $V_i$。反向取逆像即恢复格。这在族中同样成立，因为各 $H_i/\Lambda$ 及其 逐级商均为局部自由的底上模，且每点嵌入秩恒定。于是
$$
 F_j=\operatorname{Flag}(1,\ldots,j;V),\qquad
 F=F_s=\operatorname{Flag}(V).
$$
最后一步的子空间是整个 $V$。$F$ 为维数 $h$ 的光滑闭子簇，固定终点恰为 $w^{-1}\Lambda$。

## 三　法丛的总陈类

以下所有丛均可拉回到 $F$。记 $L_j=V_j/V_{j-1}$。在 $F_{j-1}$ 上的外层射影丛来自
$$
             U_j=w^{-1}H_{j-1}/H_{j-1}
                           \simeq H_{j-1}/wH_{j-1}.
$$
由 $wH_{j-1}\subset\Lambda\subset H_{j-1}$ 得短正合列
$$
                0\longrightarrow V/V_{j-1}
                \longrightarrow U_j
                \longrightarrow V_{j-1}\longrightarrow0.
$$
$F_j$ 相对 $F_{j-1}$ 是左边子丛的线射影化，外层相对切空间为 $\operatorname{Hom}(L_j,U_j/L_j)$，内层为 $\operatorname{Hom}(L_j,V/V_j)$，相对法空间为 $\operatorname{Hom}(L_j,V_{j-1})$。

沿每一层先拉回前一步嵌入，再嵌入相对射影子丛，用法丛正合列及 Whitney 公式得到
$$
 \begin{aligned}
 c(N_{F/Z})&=\prod_{1\le i<j\le s}c(L_j^\vee\otimes L_i),\\
 c(T_F)&=\prod_{1\le i<j\le s}c(L_i^\vee\otimes L_j).
 \end{aligned}
$$
特别 $c(N_{F/Z})=c(T_F^\vee)$；不必断言丛同构。由自交公式与复 Gauss–Bonnet，
$$
                \int_F c_h(N_{F/Z})=(-1)^h\chi(F)=(-1)^h s!.
$$
最后等式也可由每一层射影空间的 Euler 数相乘得到。

**开放环境同样有效。** 若 $U\subset Z$ 是包含整张 $F$ 的开部，$F$ 仍紧致，在普通 $H^{2h}(U)$ 的 Gysin 类限制到 $F$ 后积分就是上式。若在 $U$ 上有一份有限平展覆盖在 $F$ 上分成互不相交的副本，则同一张副本上的自交仍为上式，不同副本间的限制为零。因而这些副本的普通上同调类线性独立。
