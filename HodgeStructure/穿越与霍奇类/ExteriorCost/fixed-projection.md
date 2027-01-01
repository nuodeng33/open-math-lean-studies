# 任意固定旗上，平方根代数化及更高的无支撑下界

设 $X$ 光滑连通射影，$\dim X=n\ge4$，$D$ 是很丰沛有效 Cartier 除子，$H=\mathcal O_X(D)$。允许非约化、奇异、可约。沿用[固定厚度的旗](./fixed-tail.md)，$C\subset U\subset T\subset\cdots\subset D$ 为逐次用 $H$ 切出的纯维 Cartier 旗，$\dim T=3$。$F$ 是 $mD$ 上一份秩 $r$ 的实际丛，且 $\mathrm{ch}(F|_T)=r$ 于有理 Betti 群中。

**结论一。** 有只依赖固定旗和极化的常数 $A>0$，使
$$
                 m\ge A(r+h^0(C,F|_C))^2
             \quad\Longrightarrow\quad
             F\text{ 可延到 }D\text{ 的一个开邻域}.                  \tag{1}
$$
这使[固定曲线](./fixed-curve.md)中的四次方根提高到平方根，并允许秩一并计入。

**结论二。** 再设 $n=2p$、秩固定。若按[固定重数的移动](./fixed-multiple.md)在充分高的层数读出中次方向，且该方向连真闭支撑都没有，则
$$
                   1+h^0(C,F|_C)=
                      \Omega\left(m^{(n-1)/(2n-4)}\right).            \tag{2}
$$
在四维、六维、四十二维分别为 $3/4,5/8,41/80$。四维与[前一版本](./fixed-tail.md)相同，更高维严格加强。两条都是必要代价的下界，不假设有理方向已满足低代价。

## 一　三维射影空间上的定量正则性

给任一 $\mathbb P^3$ 上的丛 $V$，固定一条直线 $\ell_0$，记其分裂次数按递减为 $g_i$。设
$$
   s=\sum_i|g_i|,\qquad c=\int_{\mathbb P^3}h\,\mathrm{ch}_2(V),
             \qquad \Delta=\frac12\sum_i g_i^2-c.
$$
由[二次超曲面的子式论证](./quadric-sharp.md)前两节，把其中的 $r$ 换成 $2c$，并在 (5) 中沿 $\ell_0$ 作和，可知 $\Delta$ 为非负整数。对于通过任意点的铅笔一般线 $\ell$，用前两节相同的饱和过滤和子式构造，得到
$$
 \begin{aligned}
    \sum_i(d_i-g_i)^2&\le2\Delta,\\
    \Delta_\ell=\tfrac12\sum d_i^2-c
       &\le2\Delta+s\sqrt{2\Delta}\le 3\Delta+s^2 .
 \end{aligned}
$$
取两枚次数 $\Delta$，两枚次数 $3\Delta+s^2$ 的子式线性组合，按前页 (7) 得
$$
                     \mathfrak m^{8\Delta+2s^2} H^1_* V=0 .
$$
当 $\Delta=0$ 时一枚常数子式已说明 $H^1_* V=0$。

任取过 $\ell_0$ 的平面 $P$。对每个 $t$ 都有 $h^1(P,V(t))\le\Delta$。对此，零次截面数由向 $\ell_0$ 逐次负扭限制知不超过 $\sum_i h^0(P,\mathcal O(t+g_i))$，二次经对偶后也满足同样的分裂上界，而 Euler 数恰比直和少 $\Delta$。从 $t\ge s$ 起，$V|_{\ell_0}(t)$ 已零正则，故 $h^1(P,V(t))$ 非零时随扭数严格下降，见[三维截面第二节](./fixed-threefold.md)。于是从 $s+\Delta$ 起为零，$H^1_* V$ 的生成次数至多 $s+\Delta$。结合前式，一次群在 $t\ge s+9\Delta+2s^2$ 消失。二、三次群从同一界起消失，因平面的正次群从 $s+\Delta$ 起都消失，沿限制列正扭到 Serre 消失即可。因此
$$
                      \operatorname{reg}V\le s+9\Delta+2s^2+3.        \tag{3}
$$

## 二　用一条线性射影把旗压到三维

以 $\pi:T\to\mathbb P^3$ 记固定的线性有限射影，使 $C$ 是一条线 $\ell_0$ 的完整逆像。可取现有切出 $U,C$ 的两枚方程，再选两枚一次式在 $C$ 上没有公共零点。所得射影拉回超平面为很丰沛层，故有限。因 $T$ 是纯维 Cohen–Macaulay，射影空间光滑，故 $\pi$ 有限平坦。令 $W=\pi_*(F|_T)$，这是一份丛。记 $b=r+h^0(C,F|_C)$。

$W$ 的 Hilbert 多项式是 $\pi_*\mathcal O_T$ 的 $r$ 倍。确实 $T$ 是完全交，对操作陈特征用 Riemann–Roch 或其基本 Todd 类的投影公式，此处只需有理上同调中的陈类等式。故 $\operatorname{rk}W,\deg W$ 及 $\int h\,\mathrm{ch}_2(W)$ 均为 $O(r)$。若 $W|_{\ell_0}$ 的分裂次数为 $g_i$，则
$$
   \sum_i |g_i|=2\sum_i(g_i)_+-\deg W
                 \le2h^0(C,F|_C)-\deg W=O(b).
$$
于是 (3) 同时给 $\operatorname{reg}W,\operatorname{reg} W^\vee=O(b^2)$。正负两侧均只用同一条曲线的原丛截面数。因 $\pi$ 有限，第一项推出 $F|_T$ 关于 $H$ 在环境射影空间内的正则性为 $O(b^2)$，第二项经 $\mathbb P^3$ 上对偶给
$$
                 H^q(T,F|_T(-jH))=0
                    \quad (0\le q\le2,\ j\ge A_1 b^2).             \tag{4}
$$

取 $t=O(b^2)$ 使 $F|_T(tH)$ 零正则。令 $c_0\ge1$ 为 $\mathcal O_T$ 的一个固定正则界。逐次取评价满射，若原丛零正则，核在加 $c_0$ 个扭后零正则。一次上同调用截面乘法满射，较高次用原丛零正则及 $\mathcal O_T$ 的正则界。因此 $F|_T$ 有一份右端三项分别为 $\mathcal O_T(-t-i c_0)$ 的有限直和的丛消解，$i=0,1,2$，只需精确到这些位置。对偶后张 $F|_T(-jH)$，由 (4) 得
$$
          H^q(T,\operatorname{End}(F|_T)(-jH))=0
                  \quad(0\le q\le2,\ j\ge A_2 b^2).                 \tag{5}
$$
沿旗从 $T$ 到 $D$ 反复用负扭限制列，得 (5) 对 $D$ 也成立。每一层为 Gorenstein，故足够负扭时零至二次确实消失。按[三维截面第三节](./fixed-threefold.md)逐层延拓后代数化，形式丛的约化限制在这里的闭点深度至少三。故得 (1)。

## 三　保留高度，同时缩短有贡献的区间

现固定秩，记 $E_j=\operatorname{End}_0(F|_{Y_j})$。由[原旗的高度界](./fixed-tail.md)第一、三节，对于 $l\ge0$ 有
$$
             h^2(T,E_3(-lH))=O(b^4).
$$
由 (5) 这个上界只在 $l<A_2 b^2$ 的区间需要。再向上走 $n-4$ 层，每步求尾和只乘 $O(b^2)$。因此
$$
       h^2(D,E_{n-1}(-lH))=O(b^{2n-4}),\qquad
       h^2(mD,\operatorname{End}_0 F)=O(m b^{2n-4}).
$$
最后一步只取 $m$ 个理想幂分次。由[非约化成员的第一条界](./fixed-multiple.md)无真闭支撑时左边至少是 $\Omega(m^n)$，得 (2)。同一层若有任意有限批丛，只要读数的线性组合没有真闭支撑，其中至少一枚单独读数也没有。

本文 (1) 对任意固定旗成立，不需读数本身是中次。代数化后的丛给环境相干层，其陈特征经有限消解就是代数类。若系数限制在所检验的环境方向上单射，也可据此取回该方向。
