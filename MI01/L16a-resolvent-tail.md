# L16a：非整次伸缩曲率的交叉两阶展开与奇值尾

本稿是独立的矩阵估计，不使用最坏点条件。固定 $3<t<4$，
$m=t-2,\ K=t-1,\ 0<\mu<1$。用 [L05](L05-three-ray-lower-bound.md) 的谱核
$\mathcal D_t$ 和 $\mathcal C(W)=\operatorname{tr}P W(I-P)W^K$（$P$ 为首行投影）。
令
$$
 {\cal J}={\cal D}_t-(K-\mu){\cal C},\qquad
 f(x,y)=\frac{L_t(x,y)-(K-\mu)(x-y)(x^K-y^K)}{(x-y)^2}
$$
按连续值延拓。给定同阶有限半正定阵 $S,T$，$0<l<1$，
$0<k\le M l^{K/2}$（$M$ 固定），设
$$
 W(C)=\begin{pmatrix}S&C\\ C^*&lT\end{pmatrix}\succeq0,\quad
 C_0=kS^{1/2}T^{1/2},\quad G=C-C_0,\quad
 H_0=\begin{pmatrix}1&k\\k&l\end{pmatrix}.
$$
在 $S,T$ 的左右谱基以 $x,z$ 表示谱值，$y=lz$。记
$$
 \begin{aligned}
 A(G)&=\sum x^m|G_{xz}|^2,& N(G)&=\sum y(x+y)^{m-1}|G_{xz}|^2,\\
 \mathcal R(C)&={\cal J}(W(C))-\sum f(x,y)|C_{xz}|^2,&
 D&=\|S^{t/2}-T^{t/2}\|_2^2 .
 \end{aligned}
$$
谱值按重数计，范数为 Hilbert–Schmidt 范数。$\mathcal R_0$ 表示
$S=T=1,\ C=k$ 的同一余项。记 $\langle X,Y\rangle=\operatorname{Re\,tr}X^*Y$。

**结论。** 置 $\rho=k/\sqrt l$，则
$$
 \boxed{\quad
 \mathcal R(C)\ \ge\ \mathcal R_0+
 \mathcal R(G/(1+\rho))-
 O(k^3)|\langle S^{K/2},G T^{K/2}\rangle|
 -o(1)\{l A(G)+N(G)+k^2 lD\}
 \quad}                                                            \tag{1}
$$
在 (1) 假设 $\operatorname{tr} S^t=\operatorname{tr} T^t=1$；
放宽至 $\operatorname{tr} S^t,\operatorname{tr} T^t\le1$ 时，右侧另减
$O(k^4)(2-\operatorname{tr}S^t-\operatorname{tr}T^t)$。
所有 $o(1)$ 指 $l\downarrow0$，**一致于维数、谱和核空间**，
隐常数仅依赖 $t,\mu,M$。这里 $\mathcal R(G/(1+\rho))$ 保持原对角；
由正半定分块收缩分解，$G=S^{1/2}V(lT)^{1/2}$ 且
$\|V\|_\infty\le1+\rho$，所以可行。只证经典估计，不称为原题结论。

## 1. 余项的积分

写 $d\omega=\lambda^{t-1}d\lambda,\ F_a=a/(a+\lambda)$，
$F=F_S,\ J=F_{lT}$。在每个 $\lambda>0$ 上记
$$
 Z=F^{1/2}V J^{1/2},\quad U=F^{1/2}J^{1/2},\quad B=Z+\rho U
 =(S+\lambda)^{-1/2} C(lT+\lambda)^{-1/2},\qquad
 B^\natural=B(I-B^*B)^{-1}.
$$
取 $L=I-F,\ R=I-J,\ \kappa=-\sin(\pi t)/\pi>0$。有
$$
 \mathcal R(C)=\kappa\int
 \left\{\operatorname{tr}L(B^\natural R(B^\natural)^*-B R B^*)
 -(K-\mu)\operatorname{tr}\frac{(B^*B)^2}{I-B^*B}\right\}\,d\omega .    \tag{2}
$$
证明：每个非负特征值 $w$ 用
$$
 w^t=-t\kappa\int[\log(1+w/\lambda)-w/\lambda+
 (w/\lambda)^2/2-(w/\lambda)^3/3]\,d\omega
$$
（分部积分即得）。施加两行伸缩
$W\mapsto \operatorname{diag}(e^{u/2},e^{v/2})W
\operatorname{diag}(e^{u/2},e^{v/2})$。
对迹幂取 $\partial_u\partial_v/t$ 得 $\mathcal D_t$，因为同时伸缩的齐次性
和 L05 §3 的二阶公式；另将 $C$ 换成 $e^{w/2}C$ 对 $w$ 取一阶导除以 $t$
得 $\mathcal C$。行伸缩下对数行列式的交叉部分是
$\log\det(I-B^*B)$，其中 $F,J$ 换为 $F_{e^u S},F_{e^v lT}$。
一阶行导分别使相应的 $F,J$ 乘 $L,R$，故对负对数的混合行导
为 $\operatorname{tr}L B^\natural R(B^\natural)^*$，交叉伸缩导为
$\operatorname{tr}B^*B/(I-B^*B)$。扣掉交叉二次项后其余低次多项式皆消失。
交叉二次项恰为所列 $f$：在 $W(0)$ 谱基用
$\mathcal J(W)=\tfrac12\langle [W,P], f(L_W,R_W)[W,P]\rangle$
（$L_W,R_W$ 为左右乘）并将交叉块趋零，利用 $f$ 连续即可。
上述微分可先在交叉系数小于一时做，再取左极限：
无穷端扣二次后为 $O_{S,T,C}(\lambda^{-4})$，
零端 $\|(I-B^*B)^{-1}\|\le1+\|lT\|/\lambda$，二次分母可积。
这也说明奇异情形合法。

若只取 (2) 的 $\mathcal C$ 一项，可得
$\mathcal C(W(C))\ge\sum (x^K-y^K)/(x-y)\,|C_{xz}|^2$。
又 $\mathcal D_t\ge K\mathcal C$，因 [L15](L15-degenerate-hermite.md) (3)
的 $j\ge0$ 证明使用 $0<t-3\le1$，故这里也适用。因此
$$
 \mathcal J(W(C))\ge \mu A(C)+c N(C),\qquad c=c(t,\mu)>0,             \tag{3}
$$
因为 $(x^K-y^K)/(x-y)-x^m=y(x^m-y^m)/(x-y)$。

## 2. 取出常量和一次项：所需的积分比较

以下 $\|\,\|$ 单写时为 Hilbert–Schmidt 范数。先记
$$
 \begin{aligned}
 \int\|F^{1/2}ZJ^{1/2}\|^2d\omega &\lesssim N(G),&
 \int\|Z\|_4^4d\omega&\lesssim N(G),\\
 \int\|FZ\|^2d\omega &\lesssim A(G),&
 \int\|ZJ\|^2d\omega&\lesssim N(G).
 \end{aligned}                                                       \tag{4}
$$
首式逐格积分 $xy/[(x+\lambda)^2(y+\lambda)^2]$，在
$x+y=1$ 后用较大端有正下界，另一端分母至少 $\lambda^2$。
第二式由 $\operatorname{tr}(ZZ^*)^2
=\operatorname{tr}(F^{1/2}ZJ^{1/2}V^*)^2$ 和 Cauchy；
后两式例如把 $(x+\lambda)^{-1}(y+\lambda)^{-1}F_x^2$
中的 $y+\lambda$ 下界为 $\lambda$ 后缩放。另有
$$
 \begin{aligned}
 \int\|F(J-F_{lS})\|^2d\omega+\int\|(F-F_T)J\|^2d\omega
   &\lesssim l^m D,\\
 \int(F_xF_{lx})^2d\omega&\lesssim l^2 x^t .
 \end{aligned}                                                        \tag{5}
$$
第一行换 $\lambda=l\zeta$，用
$F_x\le l^{-1}F_{lx}$，$|F_x-F_z|\le l^{-1}|F_{lx}-F_{lz}|$
（第二式由显式差商），再对 $x,z$ 的双谱基积分。
将 $\max(x,z)$ 归一，零端有界，无穷端平方积为 $O(\zeta^{-4})$，
若较小端 $>1/2$ 还可提出 $|x-z|^2$；因子是 $l^{t-2}$。
第二行用 $F_{lx}\le lx/\lambda$。

把 (2) 的逆阵按几何级数展开。第 $2n$ 次项（$n\ge2$）由至多 $O(n)$ 个
长度 $2n$ 的交替字组成，字母为 $B,B^*$，间插至多两个 $L,R$。
将 $B=\rho U+Z$ 代入，只取零个或一个 $Z$ 的项，和分别记为 $I_0,I_1$。
现在证明
$$
 \begin{aligned}
 |I_0-\mathcal R_0|&\lesssim
 k^4(2-\operatorname{tr}S^t-\operatorname{tr}T^t)+\rho^4 l^m D,\\
 |I_1|&\lesssim k^3|\langle S^{K/2},G T^{K/2}\rangle|
              +\rho^3 l^{m/2}\sqrt{N(G)D}.
 \end{aligned}                                                        \tag{6}
$$

**零次项。** 将 $L,R$ 展开。逐字循环合并根号，相应迹成为
$\rho^{2n}\operatorname{tr}(F^{a_1}J^{d_1}\cdots F^{a_n}J^{d_n})$，
$a_i,d_i\ge1,\ \sum(a_i+d_i)\le 2n+2$。
以 $J=F_{lS}+(J-F_{lS})$ 展开所有 $J$。
至少两个差的字，给两个不同位置的差各配一个相邻的 $F$，
以 (5) 和其余因子范数有界得 $O(l^m D)$。
即使两个差在同一 $J$ 组，也可用该组左右两侧各一 $F$；
若该组中有未变的 $F_{lS}$，它可与 $F$ 交换。
两差在不同组但有共同邻位时取各自同一方向的 $F$。
全无差的字积分恰为对应标量乘 $\operatorname{tr}S^t$，
由 (5) 对应标量模为 $O(l^2)$。

仅一差时，是在两谱基对
$$
 d(x,z)=\int F_x^a F_{lx}^{d-1}(F_{lz}-F_{lx})\,d\omega,
 \qquad a,d\ge2
$$
乘重叠模方求和。$d(x,x)=0$；在 $x/2\le z\le2x$，
按 $z$ 的一、二阶导至多 $O(l^2)x^{t-j}$，因为对数导数
$|(z\partial_z)^iF_{lz}|\lesssim F_{lx}$ 且有 (5)。
离开该区，Cauchy 与 (5) 逐格给
$|d(x,z)|\lesssim l^{1+m/2}x^{t/2}|x^{t/2}-z^{t/2}|$。
故可扣去 $c_l x^{t-1}(z-x)$，$c_l=O(l^2)$
（用齐次性），余项一致至多 $O(l^m)|x^{t/2}-z^{t/2}|^2$。
求和后线性项的迹由
$$
 |\operatorname{tr} S^{t-1}(T-S)|\lesssim
 D+|\operatorname{tr} T^t-\operatorname{tr} S^t|
$$
控制，这由标量一阶余项与幂差平方同阶可知。
字数至多指数增长，$\rho^{2n}$ 可求和，给出 (6) 首行。

**一次项。** 展开 $L,R$ 后每字按实部或取伴随，至标量因子
$\rho^{2n-1}$ 是 $\operatorname{Re\,tr}V^* F\,\mathcal A\, J$，
中间 $\mathcal A$ 至少含一对相邻的 $F,J$，并可能有多余端幂。
这里先把端部所有多余 $F$ 留在左边，所有多余 $J$ 留在右边；
它们在 $\|F V J\|$ 的检验中均为收缩。将**内部**的 $J$ 换为 $F_{lS}$
代价 $O(l^{m/2}\sqrt{N(G)D})$：各差邻接 $F$，按 (4)–(5)
作 Hilbert–Schmidt 配对。若相邻 $J$ 重复，换同一组时从左或右的
$F$ 端开始，前已换的 $F_{lS}$ 可穿过 $F$。
当 $n=2$ 时，内部字顺序可能为 $J F$，用 (5) 的伴随。
此后逐格系数为
$$
 d_1(x,z)=\int F_x^a F_{lx}^d F_{lz}^e\,d\omega,\qquad
 a\ge2,\quad d,e\ge1 ,
$$
其中 $e\le2$。在 $x=z$ 等于 $c_l x^t$，$c_l=O(l^2)$。有
$$
 |d_1(x,z)-c_l (xz)^{t/2}|
 \lesssim l^{m/2}\sqrt{x y^2(x+y)^{m-1}}\,|x^{t/2}-z^{t/2}|,
 \qquad y=lz .                                                       \tag{7}
$$
确实 $d_1$ 至多
$O(l)x^{t/2}\sqrt{x y^2(x+y)^{m-1}}$，由 (4) 首式对应 $V$ 的单格权、
(5) 次行及 Cauchy；$c_l(xz)^{t/2}$ 除以根号至多
$O(l)x^{(m+1)/2}z^{m/2}/(x+lz)^{(m-1)/2}\lesssim l(x^{t/2}+z^{t/2})$。
离开可比区即得 (7)，可比区对数导与原积分同阶，用等点消去。
因此 (7) 乘 $V$ 配对求和给所需误差；
主项为 $c_l\operatorname{Re\,tr} S^{t/2} V T^{t/2}
=c_l\langle S^{K/2},G T^{K/2}\rangle/\sqrt l$。
由 $\rho^3 l^2/\sqrt l=k^3$ 得 (6) 次行。

## 3. 其余字与纯 $Z$ 的比较

定义
$$
 B_*^{\rm err}
 = A(G)+l^{-(m-1)}N(G)+l^{m/2}\sqrt{D N(G)} .
$$
这是积分尺度的量，并非矩阵 $B$。对于带有 $L,R$ 的相邻字，
有以下四次估计（$D_1$ 表示 $I$ 或 $L$，$D_2$ 表示 $I$ 或 $R$）：
$$
 \int\big(\|U^* D_1 Z\|^2+\|U D_2 Z^*\|^2\big)d\omega
       \lesssim B_*^{\rm err}.                                     \tag{8}
$$
第一平方为 $\operatorname{tr} J V_1^* F J F V_1$，
$V_1=D_1 V$。把中间 $J$ 换为 $F_{lS}$：
代价按 Cauchy 至多
$\|F V_1 J\|\|(J-F_{lS})F V_1\|$，积分由 (4)–(5) 控制。
换后因 $F_{lx}\le F_x$，由 (4) 的 $FZ$ 平方界给 $O(A(G))$。
第二平方反向操作，把中间 $F$ 换为 $F_T$。
已换后的积分逐格由
$$
 \int \frac{F_y F_{y/l}}{(x+\lambda)(y+\lambda)}\,d\omega
 \lesssim l^{-(m-1)}y^m
$$
控制；此处 $F_{y/l}$ 为标量函数，不是商。分段于 $y,y/l$，
用 $x+\lambda\ge\lambda$、$F_d\le\min(1,d/\lambda)$ 即得。
这样 (8) 不需要比较两个矩阵的最小非零谱值。

先只考虑有限个次数。将每字代入 $B=Z+\rho U$，
扣掉 §2 的零次和一次项及纯 $Z$ 项：
* 至少四个 $Z$ 的字，取其中四个用 Schatten 4，余下用算子范数，
  合计为 $O_n(\rho N(G))$。
* 恰有两个 $Z$，若不相邻，各自左右从相邻 $U,U^*$ 取得
  $F^{1/2},J^{1/2}$，由 (4) 给 $O_n(\rho^{2n-2}N(G))$。
  相邻则从外侧各取一个完整的 $U$，用 (8) 得
  $O_n(\rho^{2n-2} B_*^{\rm err})$。插在相邻处的 $L,R$
  与同侧谱因子交换，不使界增大。
* 恰有三个 $Z$，$n=2$ 时把中间的 $Z=F^{1/2}V J^{1/2}$ 也分开，
  使另两个 $Z$ 各取得左右两半谱因子，按 (4) 给 $O(\rho N(G))$。
  $n\ge3$ 时若无相邻 $Z$，同前取两处；若有相邻 $Z$，
  将它们组成一个 HS 因子（至多 $\|Z\|_4^2$），
  另一个 $Z$ 必有完整 $U$ 邻接，用 (8) 和 Cauchy 可界为
  $O_n(\rho^{2n-3}(B_*^{\rm err}+N(G)))$。

由于 $\rho^2\lesssim l^m$ 且 $m>1$，
$$
 \rho^2 B_*^{\rm err}+\rho N(G)
       =o(1)\{l A(G)+N(G)+k^2l D\}.                               \tag{9}
$$
末个混合项只需
$\rho^2l^{m/2}/(k\sqrt l)=O(l^{m-1})$。
在纯 $Z$ 项改成 $Z/(1+\rho)$ 亦只花 $O_n(\rho N(G))$。

## 4. 奇值尾必须相对于 $G$ 结算

不能以 $\|B\|_\infty$ 距一有统一间隙为由截断，因为这样的间隙不存在。
下证 (2) 中次数 $2n,\ n>n_0$ 的尾，在扣掉 §2 相应的常量和一次项后，
至多
$$
 o_{n_0\to\infty}(1) N(G)+O\big(\rho^2(B_*^{\rm err}+N(G))\big) .      \tag{10}
$$
对 $B'=Z/(1+\rho)$ 的纯尾同样成立，无常量和一次项。
这里 $O$ 常数独立于 $n_0$，而 $o_{n_0\to\infty}$ 一致于充分小的 $l$。

第一步，令 $s_i$ 为 $B$ 的奇值，$d_i=1-s_i^2$。有
$$
 \int\#\{s_i>1/4\}\,d\omega\lesssim N(G),\qquad
 \int\#\{d_i\le d\}\,d\omega\lesssim d^{\,t-1}N(G)\quad(0<d\le1/32).
                                                                    \tag{11}
$$
前者由 $\|B-Z\|_\infty\le\rho\le1/32$ 和 (4) 的四次估计。
后者用 $B^*B\preceq J$，故每个相应的右奇向量在 $I-J>16d$
上的投影长至多 $1/4$。记 $\Pi$ 为 $I-J\le16d$ 的投影，
则 $\|Z\Pi e_i\|\ge 1/2$，从而个数至多 $4\|Z\Pi\|^2$。
此处仅右谱 $y\gtrsim\lambda/d$ 入账。逐格
$$
 \int_0^{32dy}\frac{\lambda^{t-1}\,d\lambda}
                    {(x+\lambda)(y+\lambda)}
       \lesssim d^{t-1}y^{t-2},
$$
即得。对 $B'$ 同理（不需减去 $\rho U$）。

以下把奇值 $>1/4$ 的部分置零，得到 $B_{\rm lo}$。
在高奇值至少出现一次的尾和中，(2) 的单迹部分可直接按奇值求和；
含 $L,R$ 的部分在奇值基中由矩阵元 $L_{ij}R_{ji}$ 和两个奇值给出。
把每对分到较大奇值的指标，另一指标的绝对和至多一，因 $L,R$ 为收缩。
故原尾与低奇值尾之差的绝对值至多绝对常数乘
$$
 \sum_{s_i>1/4}\sum_{n>n_0} n\,s_i^{2n}.
$$
由 (11) 其积分是 $o_{n_0\to\infty}(1)N(G)$：
固定 $d_i\ge d$ 先用几何衰减，$d_i<d$ 则用 $O(d_i^{-2})$
并按二进分层求和，损失 $O(d^{t-3})$，此处需 $t>3$。

第二步，在 $B_{\rm lo}=\rho U+Z'$
上只需 $\|Z'\|_\infty\le1/4+\rho$。
$Z'-Z$ 的范数至多一，秩至多 (11) 首项的个数。
故 (4) 的加权平方、四次估计和 (8) 对 $Z'$ 仍可用，右侧容许加
$O(N(G))$（只用这些积分估计，不假设 $Z'$ 仍可相对分解）。
当 $n_0\ge2$ 时按 §3 的二次、三次情形重复，
不需要 $n=2$ 的特殊分解。相应字数至多多项式阶，
且含 $\rho^{2n-2}$ 或 $\rho^{2n-3}$。
至少四个 $Z'$ 的全部字用四个 Schatten 4，剩余权重和至多
$O(n^5)(1/4+2\rho)^{2n-4}$，故积分尾为 $o_{n_0\to\infty}(1)N(G)$。
零次项未变，一次项由 $Z'$ 换回 $Z$ 只损失
$O(n^2)\rho^{2n-1}$ 乘高奇值个数，因为每一处差皆可用迹范数控制。
纯 $B'$ 的低尾更直接，由四次估计和 $\|B'_{\rm lo}\|_\infty\le1/4$ 即可。
这证明 (10)。

最后先选 $n_0$ 大，再令 $l\downarrow0$；
(9)–(10) 给全余项比较。代入 (6)，
$\rho^4l^m/(k^2 l)=O(l^{2m-2})$，
$\rho^3l^{m/2}/(k\sqrt l)=O(l^{3m/2-1})$，故 (1) 成立。
这里的先后极限只产生一个依赖 $t,\mu,M$ 的一致小量，
没有对趋零的 $G$ 或维数另取阈值。
