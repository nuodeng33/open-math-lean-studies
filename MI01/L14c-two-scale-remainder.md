# L14c：同时缩短行和角宽时，迹余项的相对下界

**命题。** 采用 [L14a](L14a-harmonic-main-form.md) 的 $t=K+1\ge3$、
$0<c\ll1,\ m=c^{K/2},\ h=cG(c),\ D_X,D_Y,\ell,\mathcal L$。
令 $d>0$ 充分小，
$$
 v=d c^{t/2},\qquad M(u)=\begin{pmatrix}1&u\sqrt c\\u\sqrt c&c\end{pmatrix},
 \quad M(v)=\begin{pmatrix}1&d c m\\ d c m&c\end{pmatrix}.
$$
定义实参数
$$
 \xi=\frac{(M(v)^K)_{12}}{d m h},\qquad
 U_1=\frac{(M(v)^K)_{11}-1}{v^2},\quad U_2=c\frac{(M(v)^K)_{22}-c^K}{v^2},
 \qquad D_1=D_X/c^t,\quad D_2=D_Y.
$$
取相容方阵 $P,Q\succ0,\ C$，满足
$R=\left(\begin{smallmatrix}P&d C\\d C^*&Q\end{smallmatrix}\right)\succeq0$。
令 $P'=cP,\ J=\operatorname{diag}(P',cQ),\ \phi(H)=\operatorname{tr}H^t/t$。
有
$$
 \begin{aligned}
 \Omega&=\frac{\phi(cR)-\phi(J)}{v^2}-\xi\mathcal L(C)
      -\frac1t\left[(U_1-\xi D_1)\operatorname{tr}(P')^t
                    +(U_2-\xi D_2)\operatorname{tr}Q^t\right],\\
 B&=\mathcal L(C-mQ)+c\|(P')^{t/2}-Q^{t/2}\|_2^2,\\
                       \boxed{\ \Omega\ge -O(d^{2/t})\,B .\ }   \tag{1}
 \end{aligned}
$$
常数只依赖 $t$；特别不依赖 $c$ 的正下界。此处
$(\phi(cR)-\phi(J))/v^2=(\phi(R)-\phi(\operatorname{diag}(P,Q)))/d^2$。
这是一条适配 [L14b](L14b-dyadic-phase-anchor.md) 的解析估计，
不是原下界本身。经典证明，未 Lean。

## 1. 标量系数与三阶下界

对 $u\to0$，$M(u)$ 的两个解析谱值分别为 $1+O(cu^2),\ c(1+O(u^2))$；
可直接用二次公式，取固定小复盘，常数对 $c$ 小一致。
$M(u)^K$ 的两个对角项的 $u^2$ 系数为
$c\partial_1\ell(1,c), c\partial_2\ell(1,c)$，由二阶差商公式。
非对角项除以 $u\sqrt c$ 恰为两个谱值的 $K$ 次幂差商。
故
$$
 \xi=1+O(v^2),\quad U_i=D_i+O(v^2),\quad
 D_1=c\partial_1\ell(1,c),\quad D_2=c^2G'(c),\quad D_1+D_2=(t-2)h .
                                                               \tag{2}
$$
若 $t=3$，标量二次幂和矩阵迹立方精确截断，$\Omega=0$。
以下取 $t>3$。

我们沿用 [L08i](L08i-weighted-analytic-jets.md) (1)–(2)，把有效范围说明到
$3<t\le4$。该证明中 $d_*=t-3$ 只需正：在 L08i (5) 前的三点差商积分中，
$0<d_*\le1$ 时将齐次归一后的最小变量设为零，误差从一阶改为
$O((\min|x_i|/\max|x_i|)^{d_*})$；这是因为小公共扇区中
$|a^{d_*}-b^{d_*}|\lesssim|a-b|^{d_*}$，按 $|a-b|$ 与
$\max(|a|,|b|)/2$ 的大小分两段即得。
两点项和单点项有同一模；故对数变量仍有固定正指数衰减，
条带 Fourier、虚幂增长吸收、解析延拓及三线完全相同。
特别 $\nu=(t-2)/2>0,\ \beta=(t-3)/2>0$ 足够。
沿任意一个实 Hermitian 方向，由正定点到半正定点，
$\phi$ 以三阶 Taylor 多项式为下界：
用 [Heinävaara, Corollary 1.2](https://arxiv.org/html/2310.03227v1)
于 $x\mapsto x_+^t/t$ 的光滑正卷积，因其分布四阶导非负。
在正定起点各阶导收敛（谱差商），终点由连续性。仅用于这一实方向，
不将复盘内诸矩阵作同时谱表示。

## 2. 固定盘与收缩盘的两种尺度

置
$$
 \begin{gathered}
 C_0=m(P')^{1/2}Q^{1/2},\qquad
 D=c^{1-t/2}(C-C_0),\qquad
 \widehat D=\begin{pmatrix}0&D\\D^*&0\end{pmatrix},\\
 S(u)=J+u\sqrt c\begin{pmatrix}0&(P')^{1/2}Q^{1/2}\\
                   Q^{1/2}(P')^{1/2}&0\end{pmatrix},\quad
 \mathbb B(u)=M(u)\otimes Q,\qquad H=S-\mathbb B,\quad
 S_\lambda=\mathbb B+\lambda H\quad(0\le\lambda\le1).
 \end{gathered}
$$
$S(v)+v\widehat D=cR$。各 $S_\lambda$ 在固定小盘上实部正定，
因为 $S$ 与 $\mathbb B$ 均为 $M(u)\otimes I$ 的合同。
记 $N=B^{1/t},\ \alpha=(t-2)/t,\ L=v^{-\alpha}c^{-\nu/t}$。
使用 L08i 的 $W_\nu$（左右乘幂的范数和）。有
$$
 \begin{aligned}
 \|H\|_t&\lesssim c^{-1/t}N,\qquad
       W_\nu(\mathbb B,H;2)\lesssim c^{-1/2}N^{t/2},\\
 \|\widehat D\|_t&\lesssim v^{-\alpha}N,\qquad
       W_\nu(J,\widehat D;2)\lesssim N^{t/2},\qquad
       W_\nu(\mathbb B,\widehat D;2)\lesssim L N^{t/2}.
 \end{aligned}                                                  \tag{3}
$$
第一行如 L08j §2：用 $P',Q$ 双谱比较控制
$\|P'-Q\|_t,\ \|((P')^{1/2}-Q^{1/2})Q^{1/2}\|_t$ 于 $O(c^{-1/t}N)$，
且这些差左右乘 $Q^\nu$ 的 Hilbert–Schmidt 范数为 $O(c^{-1/2}N^{t/2})$。
例如第二个差的左乘界，先用双谱将左权取作 $(P')^\nu$，
再以 $\|(P')^\nu-Q^\nu\|_{t/\nu}\lesssim(c^{-1/t}N)^\nu$ 换权；
这些谱幂比较可由 [L08g](L08g-resolvent-orthogonal.md) (3) 和
L14b §4 的两端插值得到。$M(u)^\nu$ 的算子范数一致有界。
第二行首式正是 L14b §4 的半正定估计
$d^{t-2}\|C-C_0\|_t^t\lesssim B$，其证明只用 $B$ 和半正定条件。
中式因 $c^{1-t/2}c^\nu=1$ 与 $\mathcal L(C-C_0)\lesssim B$。
末式将 $J$ 谱权换为两侧 $Q^\nu$：
一侧已是 $c^\nu Q^\nu$，直接去掉 $c^\nu$；另一侧将
$(P')^\nu$ 改为 $Q^\nu$，另付
$O((c^{-1/t}N)^\nu v^{-\alpha}N)$。
去掉 $c^\nu$ 的代价也可付，因 $L\ge c^{-\nu}$。

由 L08i (2)，在固定小盘中
$$
 W_\nu(S_\lambda,H;2)\lesssim c^{-1/2}N^{t/2},\qquad
 W_\nu(S_\lambda,\widehat D;2)\lesssim L N^{t/2}.
$$
从 $S(0)=J$ 用 Cauchy 估计又有
$W_\nu(S(u),\widehat D;2)\lesssim N^{t/2}$ 在 $|u|\le c_1/L$
成立，$c_1>0$ 为固定常数。

## 3. 消去高阶的常量和一次项

依 [L08j](L08j-all-orthogonal.md) §3 定义
$$
 \begin{aligned}
 \Lambda(u)&=\phi(\mathbb B)+D\phi_{\mathbb B}[H+u\widehat D],\\
 B_0&=\phi(S)-\phi(\mathbb B)-D\phi_{\mathbb B}[H],\qquad
 B_1=(D\phi_S-D\phi_{\mathbb B})[\widehat D],\\
 B_2&=D^2\phi_S[\widehat D,\widehat D]/2,\quad
 B_3=D^3\phi_S[\widehat D,\widehat D,\widehat D]/6 .
 \end{aligned}
$$
由 (3)、二阶界及沿 $S_\lambda$ 积分，在固定小盘上
$$
 |B_0|\lesssim c^{-1}B,\qquad |B_1|\lesssim c^{-1/2}L B,\qquad
 |B_2|\lesssim L^2B .
$$
在收缩盘上 $|B_3|\lesssim v^{-1}B$，由 L08i (1) 的三阶和插值式
（用 $\|\widehat D\|_t\lesssim v^{-\alpha}N$ 及收缩盘的 $W_\nu$ 界）。
$\Lambda$ 为偶函数，$B_j$ 有与 $j$ 相同的奇偶性。
按 §1 的实三阶下界，
$\phi(cR)\ge\Lambda(v)+\sum_{j=0}^3 v^j B_j(v)$。
另一方面在 $u=0$ 的常数和二次系数，
$\Lambda+\sum_{j=0}^3 u^j B_j$ 与 $\phi(S(u)+u\widehat D)$ 相同，
即 $\phi(J)$ 和 $\mathcal L(C)$。
由奇偶性及 Cauchy 估计，扣掉这两项并除以 $v^2$ 后，
四个 $B_j$ 项的误差总和至多
$$
 O(v^2/c+v^2 L/\sqrt c+v^2 L^2+vL)\,B=O(d^{2/t})B,
$$
因 $vL=d^{2/t}c^{1-\nu/t}$。特别实点 $v$ 在收缩盘半径的一半以内。

余下 $\{\Lambda(v)-\Lambda(0)-v^2[u^2]\Lambda\}/v^2$。
令
$$
 R_0=\operatorname{tr}Q^t,\qquad R_1=\operatorname{tr}Q^K(P'-Q),
 \qquad R_2=\operatorname{Re\,tr}Q^K(C/m-Q).
$$
由定义 $\Lambda=\phi(M(u))R_0+(M(u)^K)_{11}R_1+
                  2u\sqrt c(M(u)^K)_{12} R_2$，
故上式三个系数依次为
$$
 (U_1+U_2+2\xi h)/t-h,\qquad U_1-D_1,\qquad 2(\xi-1)h .
$$
而
$$
 \operatorname{tr}(P')^t=R_0+tR_1+O(B/c),\qquad
 \mathcal L(C)=hR_0+D_1 R_1+2h R_2+O((1+c^{-\nu})B).
$$
首式由双谱比较。次式展开
$\mathcal L(C)=c\sum_{x',y}\ell(x',cy)|(C/m)_{x'y}|^2$；
纯二次误差被 $B$ 控制。纯重叠项用
$|\ell(r,c)-G(c)-(r-1)\partial_1\ell(1,c)|
\lesssim(r^{t/2}-1)^2$，
在 $r$ 近 $1$ 二阶展开，其余看增长阶。交叉项由 Cauchy，
用 $|\ell(r,c)-G(c)|^2/\ell(r,c)\lesssim
(1+c^{-2\nu})(r^{t/2}-1)^2$，此处 $r=x'/y$，
$r<1/2$ 时用 $\ell(r,c)\ge c^{t-2}$ 即可。
所以按 (2)，三个系数恰消去 (1) 所减的高阶系数，
余下至多 $O(v^2(c^{-1}+1+c^{-\nu}))B=O(d^2)B$。
这就证明 (1)。需要时将 $P,Q$ 同时增添 $\varepsilon I$，
各量连续且常数无秩依赖，故可传至半正定点。
