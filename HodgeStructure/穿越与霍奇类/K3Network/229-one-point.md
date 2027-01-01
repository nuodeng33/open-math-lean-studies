# 只留一个特殊点的正规射影簇与一枚负 KH 类

沿 [178](./178-elliptic-node.md)、[179](./179-ruling-test.md)，固定 $n=87$、$r=86$。三重换底后 $f:X\to C$ 的底是椭圆曲线。$Y\subset X^n$ 把 $87$ 个底点之和固定为全部临界值之和。$G=(\mathbb Z/2)^n\rtimes\mathfrak S_n$，$\chi$ 是各槽换层负号乘置换符号。令
$$
 H=\ker\chi,\qquad Z=\operatorname{Bl}_{\operatorname{Sing}Y}Y,\qquad
 Y^\circ=\operatorname{Bl}_{\operatorname{Sing}Y\setminus\mathscr O}Y,\qquad
 D=Y^\circ/H .
$$
各中心取约化结构。这里上标圆圈表示部分解消，$Y^\circ$ 仍为射影簇。$\mathscr O$ 是恰将每一枚临界值用一次的节点轨道。商是实际的正规射影复簇，维数 $173$，除 $o=\mathscr O/H$ 外各点都有光滑有限商局部模型，而 $o$ 处没有这种模型。

**手证结论。** $D$ 的每个 $H^a(D,\mathbb Q)$ 都是纯重 $a$。有
$$
 KH_{-i}(D)_{\mathbb Q}=0\quad(i\ge2),\qquad
 KH_{-1}(D)_{\mathbb Q}\simeq H^{173}_{\rm cdh}(D,\mathbb Q(86))
 =
 \begin{cases}
  0 & W\ \text{数值非零},\\
  \mathbb Q\beta & W\ \text{数值为零}.
 \end{cases}                                                    \tag{1}
$$
$KH$ 是同伦不变代数 K 理论。$W$ 是 [179](./179-ruling-test.md) 里已知同调非零的整循环。$\beta$ 是以下边界箭头对两族平面之差的取值。故只要上述单个 $D$ 满足 [Burke、Popa、Shen 猜想 B](https://arxiv.org/pdf/2607.12672#page=4) 的 $i=1$ 一项，原始双平面二十一次积的行列式便代数。这里没有调用这一猜想作为定理。

## 一　剩余点和全部有理上同调

$Y$ 不可约、只有普通节点，所以各簇均正规，不可约性保持。有限群作用下射影商存在，例如先把丰沛线丛平移后取张量积取得线性化。按 178，$\mathscr O$ 中每点稳定群都有 $\chi=-1$ 的元素，故 $H$ 作用仍传递。固定 $y\in\mathscr O$。稳定群 $H_y$ 正是 $84$ 枚单节点上的偶数次换层，在环境切空间中是同时改变对应 $84$ 枚独立坐标中偶数枚的符号。它保持两族极大线性空间各自，记
$$
         E_{\mathscr O}=\coprod_{z\in\mathscr O}E_z .
$$
对每个次数 $a$，限制
$$
 H^a(Z,\mathbb Q)^H\oplus H^a(\mathscr O,\mathbb Q)^H
                 \longrightarrow H^a(E_{\mathscr O},\mathbb Q)^H        \tag{2}
$$
满射。零次用点。正偶次的超平面幂用 $\sum_{z\in\mathscr O}(-E_z)^j$，因法丛是 $\mathcal O(-1)$。剩余仅 $a=172$ 的本原线。它由带号的 $\sum\ell_z$ 生成，按 178 式 (1) 从 $Z$ 上带号部分满射到这条线。奇次靶为零。

有限商的有理上同调经拉回就是不变量。因为有限态射的高阶直像为零，普通直像的不变层是常值层，平均投影正合。此同构保持混合霍奇结构。对 $Y^\circ$ 由 $Z$ 压下 $E_{\mathscr O}$ 的适当方块取混合霍奇结构长正合列及 $H$ 不变量。由 (2) 得 $H^a(D,\mathbb Q)$ 注入 (2) 左边，所以纯。

另一方面，$o$ 处的局部有理上同调并非流形的。节点穿孔小邻域同伦等价于 $E_y$ 的负一次线丛去零截面，且可保持 $H_y$ 作用。确实在 $y$ 附近各槽椭圆参数取局部加法坐标，单节点局部由双覆方程 $w^2=b(t,x)$ 给出。$b_t\ne0$，$x$ 在该纤维有普通二重根。由隐函数定理先解 $t=t(w^2,x)$，再对 $t(0,x)$ 作一元配方并将 $w$ 乘以一个可逆的 $w^2,x$ 的解析函数，恰得保持换层的二次型坐标。双节点槽稳定群平凡，用普通 Morse 坐标。取不变小球后径向缩放即可。穿孔邻域的 $H^{172}$ 按 Gysin 列为除去超平面幂后的本原线，在 $H_y$ 下仍非零。因此商点链环的 $H^{172}$ 非零。光滑点的小球模有限群的链环有理上同调只有零次和顶次，故 $o$ 不是此种点。

## 二　用有限对应计算余核

记 $H^a_{\rm cdh}(-,\mathbb Q(j))$ 为有理 cdh 动机上同调。用到的外部输入是
[Burke、Popa、Shen 第五节及定理 5.5](https://arxiv.org/pdf/2607.12672#page=26) 的光滑比较和有理谱序列退化，以及[命题 20.1 的有限对应迹](https://arxiv.org/pdf/2607.12672#page=65)。

具体对 $q:Y^\circ\to D$，各次有
$$
     q^*:H^a_{\rm cdh}(D,\mathbb Q(j))\xrightarrow{\sim}
                  H^a_{\rm cdh}(Y^\circ,\mathbb Q(j))^H .
$$
说明满射这一步。两端正规，$\Gamma_q$ 与其转置都可按所引命题的证明作有限对应。将群除去作用核记为 $\bar H$，则
$\Gamma_q^t\circ\Gamma_q=\sum_{g\in\bar H}\Gamma_g$
作为源上的有限对应。泛点处是可分 Galois 扩张的通常图分解，每项系数一，且有限对应每个分量都支配源，所以没有竖直修正。故 $q^*\operatorname{Tr}_q$ 是 $|\bar H|$ 倍的平均，另一向复合已由该命题给出。

对部分解消的同一方块取 cdh 长正合列。所有角中除 $Y^\circ$ 外皆光滑，故其 $H^k_{\rm cdh}(-,\mathbb Q(j))$ 在 $k>2j$ 消失，在 $k=2j$ 就是 $\operatorname{CH}^j_{\mathbb Q}$。于是 $i\ge2$ 时 $H^{2j+i}_{\rm cdh}(D,\mathbb Q(j))=0$，$i=1$ 时它为下列箭头的余核
$$
 \operatorname{CH}^j(Z)_{\mathbb Q}^H\oplus
 \operatorname{CH}^j(\mathscr O)_{\mathbb Q}^H
                 \longrightarrow \operatorname{CH}^j(E_{\mathscr O})_{\mathbb Q}^H.
                                                                    \tag{3}
$$
在二次曲面上循环类映射在各次都是同构，可用分裂二次曲面的胞腔分解。零次和超平面幂仍有 (2) 的实际代数原像。唯一可能留下的是 $j=86$ 的 $\sum\ell_z$，记其边界在 $D$ 上的对应类为 $\beta$。由于带号投影和限制交换，(3) 命中该方向恰当 $Z$ 的低次带号上同调有代数代表。按 [179](./179-ruling-test.md) 这又恰当 $W$ 数值非零。

所引有理退化给 $KH_{-i}$ 的相伴分次为这些 $H^{2j+i}_{\rm cdh}$，范围 $0\le j\le173-i$。至多一格存留，故 (1) 成立，无须选择谱序列分裂。

## 三　边界

$\beta$ 在普通贝蒂上同调中的边界读数为零，由 (2) 已知。它在动机上同调中是否也为零正是上述困难。不能把商奇性的负 KH 消失结论直接用于 $o$，也没有把这里的 $KH$ 偷换成普通非连通 K 理论。若 $\beta\ne0$，则同时给出猜想 B 的反例和 $Z$ 上有理霍奇猜想的反例。若 $\beta=0$，则按 [178](./178-elliptic-node.md) 得到 $S^{21}$ 的原始行列式。尚未判定两种情况中的哪一种发生。
