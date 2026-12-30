# 从双平面的两点消失条件得到所有长度的自配核

令 $S_0$ 为复射影 K3 曲面，$\operatorname{Pic}(S_0)=\mathbb Zh$，$h$ 丰沛且 $h^2=2$。可取[皮卡秩一的双平面](https://math.uni-paderborn.de/fileadmin-eim/mathematik/AG-Computeralgebra/Publications-elsenhans/ants4.pdf#page=1)。令 $\iota$ 为甲板对合，$R\ge3$ 任意，$r=R^2$。本篇构造 $S_0^{[n]}\times S_0^{[n]}$ 上的**普通**向量丛，$n\ge2$，随后要沿两侧同一个带标记的变形移动。这里不要求 R 为奇数。

## 一　双向稳定的曲面核

置 $L=\mathcal O(Rh)$，$V=H^0(S_0,L)$，$\dim V=R^2+2$。L 很丰沛。确实，在六次分支的双平面上，R 次平面多项式分离平面点及切方向，再加双覆盖的三次坐标乘 $R-3$ 次多项式，就能分离同一平面点的两份原像及分歧处的核方向。

在 $S_0\times S_0$ 上令 K 为下列正合列的首项，$\Delta$ 为对角。
$$
     0\to K\to V\otimes\mathcal O
           \longrightarrow L_1\oplus L_2
           \xrightarrow{\text{取差}}\Delta_* L\to0 .                \tag{1}
$$
说明中间的正合性。先在第一槽取评价核，再到 $\mathcal I_\Delta L_2$。对第一槽的每一点 x，目标是 $I_xL$，源是平凡化的 $H^0(I_xL)$。因 L 很丰沛，评价满射，包括 x 处。这些目标对第一槽平坦，故原映射满射。

对角是正则余维二嵌入，故其理想有长度一的局部自由消解。于是 K 局部自由，在两侧交换下自然对称。一般 $(x,y)$ 上的纤维是同时在两点消失的截面空间，不把这个描述照搬到 $x=y$。

固定 x，记 $K_x$ 为另一槽上的丛。其秩 r，一陈 $-Rh$。若有秩 $0<j<r$ 的子层斜率不低于它，写其行列式为 $\mathcal O(-kh)$。取外幂并越过余维二延拓，有
$$
       0\ne s\in H^0\big(\textstyle\bigwedge^j K_x\otimes\mathcal O(kh)\big),
                 \qquad k\ge0,\quad j\ge Rk .
$$
这里 $k\ge0$ 来自 $K_x$ 嵌入平凡丛。因此 $k<R$。当 $k\ge1$，
$$
              h^0(\mathcal O(kh))=k^2+2\le R k
$$
因为 $k(R-k)\ge R-1\ge2$。$k=0$ 时也有 $h^0\le j$。

取 $\dim H^0(I_xL)$ 枚一般点，使其评价在选定标架后给该截面空间的一组对偶基，并使其中任 j 枚的评价都能在 $H^0(\mathcal O(kh))$ 上给单射。两条均为有限个稠密开条件，因为这些线性系的截面能由一般点逐次分辨。在对应的外幂基中，s 的每个系数在它所用的 j 枚点上都为零，因为该点处 $K_x$ 落在相应坐标超平面中。故 $s=0$，矛盾。交换两侧即得全部切片稳定。

置
$$
                   U=(1\times\iota)^\ast K^\vee .
$$
它仍然在两侧交换下对称，因为 (1) 在两边同时作用 $\iota$ 下自然等变。

## 二　等价性和整个正规化陈特征

K 是两次对角理想变换之间张 L 的卷积核。确实，在三份曲面的积上，将第一、二槽的对角理想乘 $L_2$，再用第二、三槽的对角理想正合列。到第一、三槽的导出推前就是第一节用过的满射
$$
 \operatorname{pr}_1^*\ker(V\otimes\mathcal O_{S_0}\to L)
                       \longrightarrow \mathcal I_\Delta L_2
$$
的核。这里两道对角横截，取第二道对角时第一道理想无高 Tor；对 $I_x L$ 的高次上同调消失来自 L 丰沛且无基点。

对角理想移位一是关于结构层的[球面扭转核](https://www.math.uni-bonn.de/people/huybrech/K3Global.pdf#page=341)。所以 K 给等价。取对偶核、转置与移位给逆等价，故 U 亦给等价。

写 $\mathbf p_i$ 为各自的点类，$\mathfrak d$ 为二次交型的逆张量。则
$$
      \frac{c_1(U)}r=(h_1+h_2)/R,\qquad
      \kappa(U)= r(1-\mathbf p_1)(1-\mathbf p_2)
                 -\mathfrak d+\frac{\mathbf p_1\mathbf p_2}{r}.
                                                                    \tag{2}
$$
可以直接从 (1) 核验。对偶后对角项为 $\Delta_* L^{-1}$，因为嵌入余维二、法丛行列式平凡。未复合甲板之前的 Mukai 作用在三种输入上为
$$
      1\mapsto1,\qquad
      x\mapsto x+R(x,h)1,\qquad
      \mathbf p\mapsto r+R h+\mathbf p .
$$
在两边各乘 $e^{-h/R}$，得到首尾以比例 $1/r,r$ 对调，二次部分为 $x\mapsto x-(x,h)h$。甲板对合在 $\mathbb Q h$ 上取正号，在正交补上取负号，因为不变部分来自商平面。故复合以后整个二次部分是负恒等。再除去两枚 Todd 平方根 $1+\mathbf p_i$ 即得 (2)。

## 三　同一曲面两侧的平凡角色核

令 $Y=S_0^{[n]}$，$b:I_n\to S_0^n,\ q:I_n\to Y$ 为等谱希尔伯特概形的投影。取
$$
             E=\left((q\times q)_*(b\times b)^*U^{\boxtimes n}
                                       \right)^{\mathfrak S_{n,\mathrm{diag}}}.
                                                                    \tag{3}
$$
用普通置换线性化，**不张反号角色**，也不附加一侧半例外线丛。由 q 有限平坦，E 局部自由。其秩为 $N=n!r^n$。它是等价核。这是[第 910 份](../910-用两条例外纤维核对核的角色与混合项.md)对任意 n 的版本。具体地，在 [Markman 的 BKR 合成，式 (7.1)、(7.2)](https://arxiv.org/pdf/2204.00516#page=30) 中将输入改成 $U[1]$。外积的 Koszul 符号在每个换位上为负，恰抵消式 (7.2) 的反号。去掉总移位 $[n]$ 以及第一侧张线，得到 (3)。该操作只用等变外积、BKR 等价及其逆的核，适用于任何等价核 U；也见该文第 7.2 节开头。

令 $\delta$ 为 Y 的半例外类。则
$$
 \begin{split}
     c_1(E)/N &= \sum_{\lambda=1}^2 \big(\mu_n(h)_\lambda/R
                                                    -\delta_\lambda/2\big),\\
      \kappa_2(E)_{\rm pure,\lambda}&=-N c_2(Y)_\lambda/24,\\
     \kappa_2(E)_{(2,2)}&=-(n-1)!\,r^{n-1}\operatorname{id}_{H^2(Y)} .
 \end{split}                                                        \tag{4}
$$
末式使用第一侧的 Beauville–Bogomolov 型升指标。

先看纯项。由[正秩等价的正规化对应反转次数，Markman 引理 4.1](https://arxiv.org/pdf/2204.00516#page=17)，
$\kappa(E)\sqrt{\mathrm{td}_{Y\times Y}}$ 对一点类的作用只有余维零项。转置也一样，因为转置核亦给等价。Todd 平方根的余维二项是 $c_2/24$，故得到纯项。

在双侧点都互异时，有序拉回分成 $n!$ 份，按两边点之间的双射标号。每份是 n 枚 U 的外积。由 (2) 得到曲面的一陈部分。对于两枚指定点之间的混合二陈，正好 $(n-1)!$ 份用到该配对，其余 $n-1$ 枚丛各给秩 r。这就得到混合项在曲面方向的作用。

再在一边固定一般例外直线，即恰有两点碰撞，其余 $n-2$ 点互异并固定。另一边取有序互异开集。在碰撞的一边，q 在这条直线上的逆像按选定互异点的标号及双点位置分为 $n!/2$ 份分歧重二纤维。每份的两层为 $\mathcal O,\mathcal O(1)$。丛因子在两层中相同，因为约化后所有支撑点都已固定。
故在 K 群中有共同的曲线因子 $\mathcal O\oplus\mathcal O(1)$，给斜率在这一直线上的值 $1/2$，且正规化后二陈无交叉项。两边互换也成立。

最后固定两边的一般例外直线。记 $u,v$ 为 $\mathcal O(1)$ 的两个类。取每边一种有序标号，并令两个双点都占最前两位。按两个换位的符号分解
$$
               D=\bigoplus_{\pi\in\mathfrak S_n}
                      \bigotimes_{i=1}^n U_{x_i,y_{\pi(i)}} .
$$
这给出 E 在两条直线上的过滤分次。确实，可在各支撑点对的乘积邻域上平凡化 U。选定一对标号后，所有双射作为直和保留，两个稳定子群分别交换双点标号，对应的正、反号因子分别张 $\mathcal O,\mathcal O(1)$。两个换位各自无固定双射，故各自的迹为零。其乘积恰固定把第一对双点送至第二对双点的 $2(n-2)!$ 枚双射；各份上交换两枚同一个 r 维空间，其迹为 $r^{n-1}$。

正规化后二陈在 $uv$ 上的系数是两枚换位乘积的迹除以四。因为每枚换位在消去一半斜率后，正、反号两侧的一陈权重分别为 $-1/2,+1/2$。故该系数为 $(n-2)!r^{n-1}/2$。乘以 $\delta$ 的平方 $-2(n-1)$ 即为 (4) 最后一枚特征值。
