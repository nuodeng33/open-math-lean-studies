# 泛点只剩满长块的准备　用一枚辅助矩阵同时控制两端的特征值

工作手证。目标是在[上一页](./157-generic-all-next.md)的整层 $U^a=0$ 下，让泛点块**全长 $a$**，超过此前的 $a-1$。本页在函数域上作准备，[下一页](./159-generic-free.md)实现为实际丛。所用的控制步骤是线性系统的观测器思想，下文直接作有限维证明。

## 一　从七阶表得到一条单向箭头

固定 $k=a-1\ge2$，令 $F=\mathbb C(X)$，$A_F=F[t]/t^2$。取 157 第二节的实际丛 $R,U$，在高扭补长**之前**停下。记约化长 $k$ 链的重数空间为 $K$，长一链的为 $G$。用 $K_i$ 表示长链的第 $i$ 个槽，$0\le i<k$。在 $P$ 的代数局部框架上，由于 $W,D$ 的形状，
$$
              U=n+tD',\qquad D'=M(W)D ,
$$
其中 $D'$ 只在 $K_0\oplus G$ 内部有矩阵
$$
                           \begin{pmatrix}d&b\\c&g\end{pmatrix}.
$$
这一页的 $d,b,c,g$ 指代入后的矩阵，区别于七阶常数表。尤其 $b:G\to K$，$d$ 处处平方为零。后者是因为
$$
                         d=M(A)d_{\rm seven},
$$
$d_{\rm seven}$ 只从长二子链送向长五子链，$M(A)$ 保持这两条子链所对应的空间。

在函数域上把框架换成 $1+tZ$，其中 $Z$ 只把 $K_1$ 按 $c$ 送到 $G$。系数增加 $nZ-Zn$，故 $c$ 可消去，其余三块不变。记正规形为 $(d,b,g)$。另一种可用的换基是 $1+Y$，其中 $Y$ 只把 $K_0$ 按 $y$ 送到 $G$，它与 $n$ 交换。用 $1+Y$ 作左共轭，再按前法消去新 $c$，得到
$$
            (d,b,g)\longmapsto (d-by,\ b,\ g+yb).                    \tag{1}
$$
这是原双数模的真同构，只在函数域上使用。

## 二　某一部分的常特征值来自适当性

下式在泛点取有限维交
$$
                        I=\bigcap_{i\ge0}\ker(bg^i)\subset G.
$$
则 $g|_I$ 的特征值全在 $\mathbb C$。必须证明这一点，不能假定 $g$ 自己在原簇上是全局全纯自同态。

在每个代数开片上，同样取有限核交至 $0\le i<\dim G$，由 Cayley–Hamilton 等于无限交，给相干层。平凡化之间的约化过渡矩阵是把 $P$ 的过渡代入 $W$，因此在每份 $K_i$、$G$ 上分块对角，外加一枚 $K_0\to G$ 的下三角项。这个下三角项只产生式 (1) 的变化。完整过渡的一次项还可能加上与 $n$ 的交换子。该交换子的 $G\to G$ 和 $G\to K_0$ 两块恒为零。因此在对应对角换基之外，$b$ 不变，$g$ 只增加 $yb$。这既不改变这些核的交，也不改变 $g$ 在交上的作用。故前述相干层及其自同态全局粘合。适当性使其全局自同态代数为有限维复向量空间，$g|_I$ 被一枚常系数首一多项式杀掉，断言得证。

另有 $\operatorname{tr}g\in\mathbb C$，因为它等于 $[t]\operatorname{tr}(U)$，已知 $\operatorname{tr}d=0$。

## 三　让一份校正后的矩阵具有常特征值

存在 $L:K\to G$ 使 $g-Lb$ 的特征值全在 $\mathbb C$。在 $G/I$ 上，$b$ 与诱导的 $g$ 仍简记为 $b,g$。令
$$
 V_0=G/I,\qquad V_i=\bigcap_{0\le j<i}\ker(bg^j),
$$
则某个 $V_r=0$。逆向选 $V_i=V_{i+1}\oplus E_i$，使 $gE_i\subseteq E_{i-1}$ 对 $i\ge1$ 成立。可行性来自 $gV_i\subseteq V_{i-1}$ 且若 $x\in E_i$、$gx\in V_i$，必有 $x\in V_{i+1}$，从而 $x=0$。故选 $E_{i-1}$ 时可以包含 $gE_i$。取商上的 $\bar L$ 使 $\bar Lb=g$ 在 $E_0$ 上成立，因 $b$ 在 $E_0$ 单射。于是 $g-\bar L b$ 在商上幂零。任取 $\bar L$ 到 $G$ 的线性提升 $L$。在 $I$ 上原有作用不变，故结论成立。

## 四　两端同时受控

取 $H=G\oplus G$，定义
$$
 \begin{gathered}
  v:H\to G,\quad v(y,u)=u,\qquad w:K\to H,\quad w(x)=(Lx,0),\\
             Z=\begin{pmatrix}g-Lb&1\\-g^2&-g\end{pmatrix}\in\operatorname{End}H .
 \end{gathered}
$$
$\operatorname{tr}Z\in\mathbb C$，由上两节。可写 $Z=d_*+g_*$，两份的特征值都在 $\mathbb C$。具体令 $\mu=\operatorname{tr}Z/\dim H$，选基使所有对角元均为 $\mu$，再按严格下三角与含对角的上三角分开即可。所述选基可由归纳得到。非标量时取 $x,Zx$ 线性独立，选余补包含 $Zx-\mu x$，余补上的压缩仍具有相同平均迹。标量时无须操作。

在原 $(d,b,g)$ 上直和一份辅助正规形 $(d_*,1_H,g_*)$，两端空间各添一份 $H$。这些是合法的整层表示，因为只在链首和短槽内有一次项，且从长链首到短槽的块为零。对直和使用式 (1)，其中
$$
                 y=\begin{pmatrix}0&v\\ w&d_*\end{pmatrix}:
                                  K\oplus H\to G\oplus H .
$$
仍记短槽至长槽的箭头为 $b'=\operatorname{diag}(b,1_H)$，得到
$$
          d'=\begin{pmatrix}d&-bv\\-w&0\end{pmatrix},\qquad
          g'=\begin{pmatrix}g&v\\wb&Z\end{pmatrix}.
$$
$d'$ 在 $H$ 的第二份、$K$、$H$ 的第一份这个顺序上为三角形，对角只有 $0,d,0$，所以幂零。

在 $G\oplus G\oplus G$ 上，$g'$ 的作用为
$$
          (x,y,u)\longmapsto
             (gx+u,\ Lbx+(g-Lb)y+u,\ -g^2y-gu).
$$
第一与第二项之差为 $(g-Lb)(x-y)$，在不变子空间 $x=y$ 上的作用为 $(y,u)\mapsto (gy+u,-g(gy+u))$，平方为零。因此 $g'$ 的特征值全在 $\mathbb C$。这一有限步构造用到[任意域上的线性极点配置](https://mitter.lids.mit.edu/publications/7_controllability_pole_SIAM.pdf)的基本思路，第 3 节已对这里需要的情形给出直接证明。

综上，辅助正规形两端都只有常特征值。加入后经一次真实双数换基，合并的两端也都只有常特征值。$b'$ 在这里不要求可逆或恒定，$g$ 也从未要求在整个空间上具有常特征值。这是下一页能够用不同扭数实现全局箭头的条件。
