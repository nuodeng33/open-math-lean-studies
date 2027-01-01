# 椭圆辅助曲线（一）读数里额外的方向由哪些曲线几何给出

**工作手证，待复核。** $X$ 是光滑复射影簇，固定 $p$，写
$$
 H=H^{2p}(X,\mathbb Q)(p),\qquad A=A^p(X)\subset H^{0,0}\cap H
$$
为全部有理代数循环类的像。取有限多条两两不同源的无复乘椭圆曲线 $E_i$，记 $V_i=H^1(E_i,\mathbb Q)$，$V_i^+=V_i^{1,0}$，$V_i^-=V_i^{0,1}$。让 $C$ 遍历光滑连通射影曲线，$P=H^1(C,\mathbb Q)$。考虑实际有理代数对应
$$
            Z\in\operatorname{CH}^{p+1}(X\times E_i\times C)_\mathbb Q .
$$
可对两个曲线位置作用一次投影 $\Delta-\{o\}\times C-C\times\{o\}$ 以及 $E_i$ 上同样的投影。以下出现的两种箭头均由 $Z$ 给出：
$$
              P\longrightarrow H\otimes V_i,\qquad
              V_i\otimes P(1)\longrightarrow H .
$$
左边先沿 $C$ 积掉，右边再沿 $E_i$ 积掉；括号 $(1)$ 扭整个张量。保留前两个曲线位置的一次后，$X$ 位置的次数已经是 $2p$，不需要假定 $X$ 的 Künneth 投影代数。

两边全部像之和分别记 $B_i$、$W_i$。令 $C_i\subset H^{0,0}$ 为 $B_i^{0,1}$ 投到 $H^{0,0}\otimes V_i^-$ 去掉一维因子所得的空间，等价地
$$
                 C_i=\sum_Z Z_*(V_i^+\otimes P^-(1)).
$$
这里 $P^-=P^{0,1}$。后一个等式因为 $V_i^+$ 与 $V_i^-$ 配对非退化，且第一箭头是严格的霍奇态射。特别
$$
                  W_i^{0,0}=C_i+\overline{C_i}.                     \tag{1}
$$

## 一　分解中没有隐含的曲线来源

有以下**有理霍奇子结构的内部直和**：
$$
 W_i=A\oplus S_i\oplus\bigoplus_{j\ne i} M_{ij}\oplus R_i .           \tag{2}
$$
各项均由实际代数对应的像给出，含义如下。

* $S_i$ 是所有 $C=E_i$ 的对应作用在 $\operatorname{Sym}^2 V_i(1)$ 上的像之和。有 $s_i$ 份标准对称平方表示。
* $M_{ij}=M_{ji}$ 是所有 $C=E_j$ 的对应作用在 $V_i\otimes V_j(1)$ 上的像之和，有 $m_{ij}$ 份标准交叉表示。
* $R_i$ 只需用 $P$ 中没有任何 $V_j$ 因子的部分。作为霍奇结构可写作 $V_i\otimes T_i(1)$，$T_i$ 是若干曲线的一次上同调之和的一份霍奇商，且没有列出的任何 $V_j$ 因子。写 $t_i=\dim_\mathbb C T_i^{0,1}$。

跨各个 $i$ 放在一起，公共 $A$ 只取一份，同一 $M_{ij}$ 也只取一份，所得仍为内部直和。特别
$$
                 W_i\cap W_j=A\oplus M_{ij}\quad(i\ne j),\qquad
                 W_i\cap W_j\cap W_k=A\quad(i,j,k\text{ 互异}).     \tag{3}
$$
这一步包含反方向的来源选择。两条指定椭圆曲线各自配上任意曲线能共同产生的非代数方向，已经全由**这两条曲线自身的积**经实际对应产生，不必保留任意的辅助 Jacobian。

### 证明

各所需像有限维，先选有限批对应张满，取它们涉及的全部 $P$、$V_i$ 及 $H$ 的联合霍奇群，即包含霍奇圆的最小有理代数群。它连通且约化，事实上连通分支已含霍奇圆；在各纯直和项的有理子表示都是子霍奇结构，由极化取补，故这份忠实表示半单。无复乘给每个 $V_i$ 上的像为 $\operatorname{SL}_2$。具体地，极化使像含于该群，霍奇圆保证它非平凡，若为真连通约化子群就只能为环面。此时在二维表示的有理交换子维数至少二，与无复乘矛盾。这里 $V_i$ 的有理霍奇自同态正是椭圆曲线的有理自同态，可由复环面的格描述直接看出。

因李代数约化，每一份 $\mathfrak{sl}(V_i)$ 商由唯一的一个有理单理想 $\mathfrak s_i$ 同构地给出。若 $i\ne j$ 对应同一理想，两份二维标准表示在此理想上有理同构，其余理想及中心在两份上都为零，故是霍奇同构，违反不同源。于是这些有理单理想两两独立。它们在 $H$ 或某些 $P$ 上可以非零。

看单个 $P$ 上每份 $\mathfrak s_i$ 的作用。分裂 $\mathfrak{sl}_2$ 的有理表示按 $\operatorname{Sym}^d V_i$ 分解。其重数空间
$$
           \operatorname{Hom}_{\mathfrak s_i}
                       (\operatorname{Sym}^d V_i,P)
$$
为霍奇子结构，因为该理想受霍奇圆共轭保持。求值给出实际霍奇同构到相应同型部分。若重数空间有一项类型 $(a,b)$，则 $(a+d,b),(a,b+d)$ 都是 $P$ 的类型。于是 $d\le1$，且 $d=1$ 时只能是 $(a,b)=(0,0)$。故非平凡的 $\mathfrak s_i$ 部分恰为若干份 $V_i$。同时取所有 $i$ 就得到
$$
             P=\bigoplus_j V_j^{\oplus n_j}\ \oplus\ P^\circ ,
              \qquad \mathfrak s_j P^\circ=0\ \text{对全部 }j .
$$
这些投影、嵌入、商箭头都是曲线一次上同调间的有理霍奇映射，按曲线积的 Lefschetz $(1,1)$ 定理用实际有理除子实现。

代回 $V_i\otimes P(1)\to H$，先用上述除子对应，再与 $Z$ 复合。$V_i\otimes V_i(1)$ 的交替平方是平凡线，由对角的一次部分给出，其像因而代数。反向任意代数类与对角取外积都可产生该类。其余部分分别是 (2) 的三种来源。对称与交替投影可以实际交换两槽，记住一次张量的置换号。$V_i\otimes P^\circ(1)$ 的像之和由 $\mathfrak s_i$ 的标准同型性写作 $V_i\otimes T_i(1)$，其重数空间是上述全部 $P^\circ$ 之和的商。所有列出的 $\mathfrak s_j$ 均在 $T_i$ 上为零。

这些像按 $\bigoplus_j\mathfrak s_j$ 的最高权分别为 $0,\ 2e_i,\ e_i+e_j,\ e_i$，其中 $e_i$ 表第 $i$ 份标准表示的权；除已明确识别的共同项外均不同。特别交叉项 $M_{ij}$ 与 $M_{ji}$ 包含同一批对应，只交换两个曲线位置，故确实相等。由此得 (2)–(3)。对称及交叉表示的重数空间类型为 $(0,0)$，因为它们直接由各自标准霍奇结构的若干份经求像得到。

## 二　把一次读数也分开

(2) 中各项可在来源上独立投出，且每次投出后仍来自实际对应。因此 $C_i$ 是如下各项的直和：
$$
 A_\mathbb C,\qquad
 S_i^{0,0},\qquad
   (V_i^+\otimes V_j^-(1))^{\oplus m_{ij}}\ (j\ne i),\qquad
 V_i^+\otimes T_i^-(1).                                               \tag{4}
$$
这里 $S_i^{0,0}$ 是 $V_i^+ V_i^-$ 在每一份对称平方的线。来源上的对称投影正将 $V_i^+\otimes V_i^-$ 送满该线。最后一项由 $P^\circ\to T_i$ 的霍奇严格性。特别
$$
  C_i\cap\overline{C_i}=A_\mathbb C\oplus S_i^{0,0},\qquad
  C_i\cap\overline{C_j}=
       A_\mathbb C\oplus(V_i^+\otimes V_j^-(1))^{\oplus m_{ij}}
                  \quad (i\ne j).
$$
而各 $C_i/A_\mathbb C$ 在 $H^{0,0}/A_\mathbb C$ 内为直和，因为在唯一可能重叠的 $M_{ij}$ 上两边恰取相反的两条独立直线。

每一份额外来源都没有有理霍奇向量。事实上它在某个 $\mathfrak s_i$ 上只有非平凡同型项，而一枚贝蒂有理的 $(0,0)$ 向量必被整个霍奇群逐点固定。因此
$$
        W_i\cap H_{\rm Hdg}=A,\qquad
        C_i\cap H_{\rm Hdg}=A,\qquad H_{\rm Hdg}=H^{0,0}\cap H.
$$

## 三　不良同源类的精确贡献

写 $d_i=\dim_\mathbb C C_i/A_\mathbb C$。由 (2)、(4) 有
$$
   d_i=\dim W_i^{-1,1}=s_i+t_i+\sum_{j\ne i}m_{ij},\qquad
   \sum_i d_i=\dim\left(\sum_i W_i\right)^{-1,1}
                                      +\sum_{i<j}m_{ij}.
$$
因此
$$
     \boxed{\quad
       \sum_i d_i\le
         \min\!\left(h^{p,p}(X)-\dim_\mathbb Q A,\
                                      2h^{p-1,p+1}(X)\right).\quad}    \tag{5}
$$
把 $p=0$ 时的负次霍奇数记零。这些量不因把所用椭圆曲线换成同源曲线而改变，因同源给实际双向有理对应。尤其对一张固定的 $X$，对每个余维，所有复椭圆曲线中除去有限个无复乘同源类，其它每个无复乘辅助曲线均给 $C_i=A_\mathbb C$。

两个上界可同时取等。取 $X=E_1\times E_2$ 和 $p=1$，以原两条椭圆曲线为辅助，交叉项由恒等对应给出，$m_{12}=1$。有理除子空间只有两坐标方向，$h^{1,1}=4,\ h^{0,2}=1$。故 $d_1=d_2=1$，(5) 两边同时为二。
