# 用两种线性跳跃的顶项把同一份循环送至自由开部

沿主册 W1774–1780，固定 $S,X=\mathbf P^N$、$Y=W^N$、$U,V,H$ 与全负号投影 $e$，取 $0<p<d$，$a=N-d+p$，$j=2(d-p)$。将 [392](./rankjump-compact.md) 的底改记为 $B_0=(\mathbf P^1)^N$，射影丛记为 $P=\mathbf P_{B_0}(E)$。本页的 $U$ 为主册的光滑自由开部。记 $r=N-1$。

有正则映射
$$
 \begin{aligned}
       \psi:Y\times\mathbf P^{N-1}&\longrightarrow P,\\
          ((u_i,w_i),[c])&\longmapsto
             \left((u_i)_i,\left[\left(
                 c_i\,\frac{u_i w_i^\mathsf t}{u_i\wedge w_i}
                                            \right)_i\right]\right).
 \end{aligned}
$$
分母按固定二元基读数。由定义 $\psi^{-1}(T)=V$，且 $\psi_V:V\to T$ 仅经过 $T_{\rm sm}$，见 [393](./rankjump-small.md)。写
$$
 \mathcal R:H_{j+2r}(T)\to H^{2a-2}(V)
$$
为先限制到光滑开部的 Borel–Moore 同调，再按 Poincaré 对偶取 $\psi_V^*$。以下给出实际反向关系。

**工作定理。** $e\mathcal R$ 给出到 $eH^{2a-2}(V,\mathbf Q)$ 的满射。具体地，按 [391](./rankjump-betti.md) 给出的顶项
$$
                    J_T:H_j(C)\to H_{j+2r}(T)
$$
已经足够，即使只取其中 $\widehat S\to S$ 的 Poincaré 对偶拉回亦然。这个子空间至 $eH^{2a-2}(V,\mathbf Q)$ 是带相应 Tate 移位的同构，两向都由实际代数运算保持循环类。没有把 $T$ 的交上同调或抽象的分解定理投影作为输入。

## 一　共同的紧化关联

令
$$
       \overline H=\{(x,u,[z])\in X\times P:
                                   \langle x,\varphi(z)\rangle=0\}.
$$
沿 $X\times B_0$ 看，射影超面方程的系数为 $\varphi_u^\vee x$，退化零集为 $C'\simeq C$，其中 $C'$ 用 392 的关联定义。故有顶项
$$
      J_C:H_j(C)\longrightarrow H_{j+4N-2}(\overline H)
$$
即拉回到其上的 $\mathbf P^{2N-1}$ 丛再推前。沿 $P$ 看，退化零集是 $T$，顶项 $J_{T,\overline H}$ 用 $X$ 的基本类。两者都是 390、391 的情形，秩一靶丛时允许 $T$ 奇异。

## 二　两份顶项之间恰差 $(-1)^N$

对任一 $\alpha\in H_j(C)$，有整关系
$$
              J_C\alpha\ \equiv\
               (-1)^N J_{T,\overline H} J_T\alpha
                      \pmod{\text{沿 }P\text{ 分解的全部普通项}} .
\tag{1}
$$
在 Chow 群上同样成立。以下只在 $C_{\rm red}$ 上工作，因这两份箭头都经实际射影丛。后者光滑，额外乘积测试时也可直接按循环系数使用。

在 $C_{\rm red}$ 上 $\varphi$ 像丛 $D_N$ 的秩恰为 $N$。先换到它的完全旗标丛，取
$$
                  0=D_0\subset D_1\subset\cdots\subset D_N .
$$
所用输入先平滑拉回，再乘以旗标丛各步相对超面的相应最高幂，使沿底推前还原原输入。以下交全在这份基变换上做。记 $L_i=D_i/D_{i-1}$。在 $\overline H$ 的限制内放入
$$
                A_i=\{x|_{D_i}=0,\quad \varphi(z)\in D_i\}
                           \quad(0\le i\le N),
$$
即两射影子丛的积。$A_N$ 正给 $J_C$，$A_0$ 正给另一份顶项复合。

对 $1\le i\le N$ 只要求 $x|_{D_{i-1}}=0,\ \varphi(z)\in D_i$，再施 $\overline H$ 的方程。该方程现在是 $L_i$ 上的一次值与一次余值相乘，所得相对 Cartier 除子恰为 $A_{i-1}+A_i$，均一次。作为沿 $P$ 的箭头，先在其底取 $\varphi(z)\in D_i$ 的射影子丛，再在 $X$ 上施
$$
                      c_{i-1}(\mathcal O_X(1)\otimes D_{i-1}^\vee),
$$
最后取 $\overline H$ 的局部化一陈类。该多项式对 $h_x$ 的次数至多 $N-1$。按局部化陈类与底的适当推前相容，换回以后全部是 390 第三节沿 $P$ 的普通项。因施一次式的相对除子及两支均逐底为正确维数，也可在同调上先沿两射影丛平滑拉回，再验此 Cartier 交。交替相加即得 (1)。

## 三　开部的实际比较

$\psi$ 加上恒等 $x$ 坐标限制为 $H\to\overline H$，记 $\Psi$。其像在光滑开部内。确实 $\overline H$ 奇点只能在 $P$ 端的 $T$ 上，而 $T_{\rm sm}$ 上的微分秩为 $N+1$，故对非零 $x$ 的微分组合不能消失。

将 (1) 限至该光滑开部，取 Poincaré 对偶，再沿 $\Psi$ 拉回。逐项核对。

* 普通项仍是主册 1779 沿 $Y\times\mathbf P^{N-1}$ 的普通项。确实 $P$ 光滑，在 $\overline H$ 的光滑开部上，局部化一陈类的对偶正是从环境限制上同调，$h_x$ 次数至多 $N-1$ 不变。
* 沿 $P$ 的顶项来自 $X\times T_{\rm sm}$。$\psi$ 对 $T_{\rm sm}$ 横截，因为 $\psi^{-1}(T)=V$ 按概形光滑且有正确余维 $N+1$。相应在两份超面内 $\Psi$ 仍对 $X\times T_{\rm sm}$ 横截，两边余维同为 $N$，并且概形逆像是光滑的 $X\times V$。故顶项取回正是主册 1779 由 $V$ 给出的顶项，输入为 $\mathcal R(J_T\alpha)$。

* 沿 $X\times B_0$ 的顶项 $J_C\alpha$ 由 $C'_{\rm red}$ 上的整份 $\mathbf P(E)$ 给出。取回时，先沿忘掉 $w_i$ 的光滑映射 $Y\to B_0$ 换底，再在该射影丛里限制到由每个 $w_i$ 确定的 $\mathbf P^{N-1}$ 线性子丛。后者整体已在 $H$ 的换底环境内实现，即在 $\overline H\times_{B_0}Y$ 中切出 $H$。它对从 $C'_{\rm red}$ 提起的源光滑载体横截，因为在每个整份 $\mathbf P^{2N-1}$ 上正是余维 $N$ 的线性截面，周围的换底空间和 $H$ 也沿交集光滑、相差同一余维。故该项变成主册 1779 沿 $X\times Y$ 的顶项。输入正由 $C'_{\rm red}$ 上的 $\alpha$ 沿各 $w_i\ne u_i$ 的仿射直线丛提起，再推入 $U$ 得到。以上可逐个光滑分量使用，不要求 $C'$ 概形约化。

取 $\alpha$ 为从 $S$ 拉至 $\widehat S$ 的方向，按主册 1776–1777，最后一条输入施 $e$ 就是该方向在 $U$ 上的指定像。因为先让 $w_i$ 在各自整条射影直线上自由，再限至上述开部，给出的正是同一份 Borel–Moore 同调类。

此时共同上同调次数为 $2a+2N-2$。按主册 W1779 取两份普通项的同一商，(1) 说明由 $U$ 输入经该商再去 $V$ 的结果，恰是
$$
                     (-1)^N e\,\mathcal R(J_T\alpha).
$$
由该页的可逆性得本页结论。两向保持实际代数性由同一操作或主册的对应给出。这里的 $e$ 只在 $H,U,V$ 施加，未视作紧空间上选择左右标记时的固有作用。

一个直接约束是，从原簇到 $T$ 的以上各类，不会仅因为 $T$ 有奇点就成为仅支撑在奇点上的同调类。它们限制到 $T_{\rm sm}$ 仍然逐个独立。反过来，若能在 $T_{\rm sm}$ 上找实际循环，其经 $\psi_V^*$ 和 $e$ 后读回某个指定方向，也可在原簇上还原该方向。这里只是给出了方向的真正去处，尚未给所有方向找到所需的开部循环。

上文从共同商返回 $V$ 用的是 $j_{V*}q_V^*$ 的逆，亦即 $(-1)^N q_{V*}j_V^*$。若按主册 W1790 用未添号的 $q_{V*}j_V^*$，则两枚 $(-1)^N$ 抵消，所得正是 $e\mathcal R(J_T\alpha)$。对 W1790 的基本类再沿偶数换号的商 $\pi$ 作 $\pi_*$，每张标记图到指定支的泛次数为一，故输出为 $([B_Z^+]-[B_Z^-])/2$。
