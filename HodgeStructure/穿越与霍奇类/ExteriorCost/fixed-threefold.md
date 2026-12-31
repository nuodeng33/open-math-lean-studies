# 检查曲线、曲面和三维截面的三个数，给出一份丛越过全部厚度的充分界

**单向判定的工作手证。** 这里只检验给定丛是否已走得足够远。超过下列阈值一定能继续，低于阈值的丛也可能能继续。对类取最小后会得到严格二分。

设 $X$ 为光滑连通复射影簇，$\dim X=n\ge4$，$H$ 很丰沛。固定**任意**光滑 $B\in|H|$ 及任意一面光滑连通旗
$$
 C=Y_1\subset U=Y_2\subset T=Y_3\subset\cdots\subset Y_{n-1}=B ,
 \qquad\dim Y_i=i,\qquad Y_{i-1}\in\left|H\big|_{Y_i}\right|.
$$
末式表示按限制的极化逐次取超平面。允许 $n=4$ 时 $T=B$。对 $mB$ 上任意正秩向量丛 $F$，在各约化截面上记
$$
 E_i=\operatorname{End}_0(F|_{Y_i}),\qquad
 x=h^0(C,E_1),\qquad y=h^1(U,E_2),\qquad z=h^2(T,E_3).
$$
用这三个普通整数计算
$$
\begin{aligned}
 P&=y+\binom{x+1}{2},\\
 Q&=z+(x+1)P+\binom{P+1}{2},\\
 \tau(x,y,z)&=x+P+3+Q .
\end{aligned}                                                    \tag{1}
$$

**结论。** 若 $m\ge\tau(x,y,z)$，则 $F$ 本身来自 $B$ 的一个 Zariski 开邻域上的向量丛。阈值中没有环境维数、秩、极化次数、Hilbert 多项式或任何未指定常数。三个数均在同一张预先固定的三维截面内取得。对所有 $j\ge\tau$，还有
$$
 H^2(B,\operatorname{End}(F|_B)(-jH))=0 .                         \tag{2}
$$

展开 (1) 得到
$$
  8\tau+4x^2+12x+1=(x^2+3x+2y+5)^2+8z.                           \tag{1a}
$$
所以单个数值检验 $(x^2+3x+2y+5)^2+8z\le8m$ 已足够。若某一份丛不能延拓到所有阶，其右侧代价至少是 $8m+4x^2+12x+9$。

## 一　一次群从三个初值出发

以下 $t$ 表示张上 $tH$，置 $W_i=E_i\otimes K_{Y_i}$。迹配对在迹零部分非退化。由 Serre 对偶，$a_i(t)=h^1(Y_i,W_i(t))$ 在 $t=0$ 的前三项正是 $x,y,z$。伴随给
$$
 0\longrightarrow W_i(t)\longrightarrow W_i(t+1)
     \longrightarrow W_{i-1}(t)\longrightarrow0,
 \qquad a_i(t+1)\le a_i(t)+a_{i-1}(t).                           \tag{3}
$$
对 $t\ge0$，有
$$
                   a_1(t)\le\max(x-t,0).                         \tag{4}
$$
事实上 $a_1(t)=h^0(C,E_1(-t))$。取两枚限制到 $C$ 后独立的一次式。若 $a_1(t+1)>0$，两式乘出的两份子空间不可能重合。否则在曲线泛点，一枚非常数有理函数保持一个非零有限维复向量子空间，在其中取特征向量会迫使该函数为常数。因此 $a_1(t)\ge a_1(t+1)+1$。非零一次式的乘法本来就单射，这也处理零的情形。

## 二　何时只能严格下降

在 $i=2,3$，若对所有 $t\ge u$ 有 $W_{i-1}(t)$ 零正则且 $a_{i-1}(t)=0$，则
$$
        a_i(u+k)\le \max(a_i(u)-k,0)\qquad (k\ge0).              \tag{5}
$$
由 (3) 所涉一次群间总是满射。若有一步维数相同，(3) 的截面映射就满射到 $H^0(W_{i-1}(t))$。由 [Castelnuovo–Mumford 正则性的乘法引理](https://stacks.math.columbia.edu/tag/089X)，该空间乘环境一次式张满下一步截面，故满射将一直持续。以后一次群维数恒定，由 Serre 消失必为零。这里正则性在 $H$ 给出的环境射影空间中计算，环境一次式在 $Y_i$ 上都有定义。

现在取 $i=2$。由 (4)，可取 $u=x+1$。由 (3) 求和，对所有 $t\ge0$ 有
$$
                a_2(t)\le y+\sum_{s\ge0} a_1(s)\le P .
$$
从 $u$ 开始用 (5)，得到
$$
 \begin{aligned}
 a_2(t)&=0 \quad(t\ge x+1+P),\\
 \sum_{s\ge0} a_2(s)&\le (x+1)P+\binom{P+1}{2}.
 \end{aligned}                                                   \tag{6}
$$
此外当 $t\ge x$ 时，(3) 在二次上的箭头为同构，因为 $a_1(t)=0$ 且曲线上没有二次群。由 Serre 消失，$H^2(W_2(t))=0$ 对所有这些 $t$ 成立。

取 $i=3$。由 (6) 及上句，$u=x+P+3$ 足够使 $W_2(t)$ 零正则且 $a_2(t)=0$。由 (3) 与 (6) 有 $a_3(u)\le Q$，再用 (5) 得
$$
                       a_3(t)=0\quad(t\ge\tau).
$$
这就是 $H^2(T,E_3(-t))=0$。

## 三　从三维到原簇

若 $i>3$，且 $H^2(Y_{i-1},E_{i-1}(-t))=0$ 对 $t\ge\tau$ 成立，限制列给满射
$$
      H^2(Y_i,E_i(-t-1))\longrightarrow H^2(Y_i,E_i(-t)).
$$
左边反复加大负扭后，由 Serre 对偶与 Serre 消失为零，因 $2<i$。于是从三维起不再增加阈值。标量部分 $H^2(B,\mathcal O_B(-t))$ 对所有 $t>0$ 已由 Kodaira 消失为零，故得 (2)。

从 $jB$ 到 $(j+1)B$ 的核为 $\mathcal O_B(-jH)$，过渡矩阵的三重交叠误差落在 (2) 的群中。由 (2) 逐次提升，连同各层的限制同构取得形式向量丛。[SGA 2，XII，定理 3.1](https://grothendiecksga.com/read/sga2/en/XII-3.html) 给出 $X$ 上相干层，其完备化为这份形式丛。基为点，$B$ 是丰沛 Cartier 除子，局部自由性保证局部方程正则，约化限制在闭点深度为 $n-1$。由完备化的忠实平坦性，相干层在 $B$ 邻域局部自由。这就证明了结论。

## 四　有理代数性与强制增长

取 $H=L^d$，$L$ 很丰沛，$d$ 充分大，以便主册 1243、1250 的系数限制是同构。固定 $1\le p\le n-2$、$\alpha\in H^p(X,\Omega_X^p)$，只在刚才指定的同一 $B$ 及同一面旗上工作。对 $m\ge2$ 定义
$$
 b_m(\alpha)=\min_{\sum_i q_i j_B(F_i)=\alpha}
                         \max_i\tau(x_i,y_i,z_i),
                 \qquad q_i\in\mathbb Q.
$$
允许任意有限个 $mB$ 上的正秩实际丛，以它们限制到 $2B$ 后的第 $p$ 个普通陈特征作读数。空的可行集取无穷，零目标可用平凡丛。则
$$
 \begin{array}{ll}
 \alpha\text{ 有理代数}&\Longrightarrow\quad \sup_{m\ge2}b_m(\alpha)<\infty ,\\
 \alpha\text{ 非有理代数}&\Longrightarrow\quad b_m(\alpha)>m
                                         \quad\text{对每个 }m\ge2 .
 \end{array}                                                       \tag{7}
$$
前者取环境循环的结构层及其有限丛消解。反之，若任何一次有 $b_m\le m$，第三节将每个 $F_i$ 延成在 $B$ 附近局部自由的环境相干层。作有限丛消解后，限制到 $2B$ 仍给原来的 $F_i$。因此 $j_B(F_i)$ 已是环境陈特征。这里不要求调整 $B$，也不需要不同 $m$ 上的丛相容。限制一步保持全部三个初值，故 $b_m$ 单调不减。

此处与主册 1274 的自变量不同。那里扩大极化次数，现在固定极化与截面，逐次加厚。即使各层任意重选丛和秩，只要在无穷子列上同时有
$$
             x_i=o(m^{1/4}),\qquad y_i=o(m^{1/2}),\qquad z_i=o(m)
$$
且小量对该层所用的丛一致，就已经足够。比如 $x_i$ 一致有界时，若 $y_i\le a\sqrt m+o(\sqrt m)$，$z_i\le bm+o(m)$ 且 $a^2/2+b<1$，仍然足够。反例的检验可用主册 1263 的 $\sqrt2\,\alpha$。选择一张定义在 $\overline{\mathbb Q}$ 上的光滑高次截面时，其每个 $b_m$ 有限，且全部严格大于 $m$。该方向没有 Betti 有理性。

本结论给的是低维上同调的充分小量和非代数时的下界，尚未从有理霍奇条件产生这些小量。
