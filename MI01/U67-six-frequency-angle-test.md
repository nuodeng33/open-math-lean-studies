# U67：不等角两列的六频判据、开邻域及小谱窗

**范围。** 沿用 [U66](U66-coupled-spectral-Hessian.md) 的 $4<q\le8,\ K=q-1,\ p=2q/K$。只讨论两输出有相同有限维数上限、任意列数与相容列宽下**严格全局上界最坏点**的两列实现；并不把给定压缩表视为自动满足全局性，未排尽一般两列。经典证明，无数值证书、未 Lean。

按 [U61 §4](U61-large-row-mismatch.md) 作同一环境内的方块化和转置，四格严格正（零格由 [L08 §1](L08-triangular-stability.md) 排除）。列置换使 $\det V>0$，以旋转矩阵 $O_\theta$ 的首列为 $(\cos\theta,\sin\theta)^\top$，同尺度归一有
$$
 V=O_\theta\operatorname{diag}(1,t^{K/2})O_\phi^\top,\qquad
 0<\theta,\phi<\pi/2,\qquad
 0<t=\lambda_{\min}(H)/\lambda_{\max}(H)<1.
$$
两角中没有 $\pi/4$ 时令
$$
                 \lambda=\frac{\tan(2\phi)}{\tan(2\theta)}\ne0 .
$$
角处于 $\pi/4$ 两侧时这是**负数**。下述三项均成立：

* §2 的显式有限判据若通过，排除此极值。
* 每个固定的 $(q,t)$ 上，$\lambda=1$ 有一个开邻域被排除；只要 $(q,t)$ 留在所述开闭参数域内的任意紧集，邻域可统一。两角正好都为 $\pi/4$ 则已由 U66 排除。
* 存在绝对 $t_0>0$，使 $0<t<t_0$ 时，以下两个闭角域内的极值也被排除：
$$
 \begin{array}{ll}
 4<q\le6:&1/2\le|\lambda|\le2,\\
 6\le q\le8:&2/3\le|\lambda|\le3/2 .
 \end{array}                                                        \tag{1}
$$
不指定 $t_0$ 的数值，不处理仅一角正好等于 $\pi/4$ 的情形。

## 1. 共同低频轴

沿用 U66 的 $A,H,P,R,e,j,J,C,W,\Delta$。取
$$
 M=\frac{P-p_0I}{\cos(2\theta)},\quad N=\frac{R-r_0I}{\cos(2\phi)},\qquad
 p_0=\frac{[1;P]_A}{\operatorname{tr}A^q},\quad
 r_0=\frac{[1;R]_A}{\operatorname{tr}A^q}.
$$
标量侧同式，$p_0,r_0$ 两端一致。则
$$
 \Delta[1;M]=\Delta[1;N]=\Delta[e;M,N]=0,\qquad
 \Delta[C;M],\Delta[C;N]>0,\quad \Delta[W;M],\Delta[W;N]\ge0,             \tag{2}
$$
$$
 \Delta\begin{pmatrix}[1-j;M]&[e-J;M,N]\\
                     [e-J;M,N]&[1-j;N]\end{pmatrix}\succeq0 .        \tag{3}
$$
确实 U66 的二参数伸缩在任意实方向上有同一极值号，故该稿 (2) 可对任意方向写成矩阵正半定。改成 $M,N$ 只是作对角合同，因为 $1-j,e-J,C,W$ 在零频消失。对前面三个矩，$[e;P,I]=[1;P]$、$[e;R,I]=[1;R]$ 且两端总质量相等，故中心化也不变号。

在 $H$ 的有序谱基，$P_0,R_0$ 分别是 $(\cos\theta,-\sin\theta)$、$(\cos\phi,-\sin\phi)$ 生成的投影。因中心化，$M_0,N_0$ 的对角向量**相同**，均是 $(t^q,-1)/(1+t^q)$；非对角元之比 $(N_0)_{12}/(M_0)_{12}=\lambda$。也即两个频率 $0,v_*=-\tfrac12\log t$ 的标量核轴分别为 $(1,1),(1,\lambda)$。

## 2. 只在一个频率求值的判据

定义
$$
 X=\cosh v,\quad D=\cosh((K-1)v),\quad
 F=1-K\sinh v/\sinh(Kv),\quad Y=K\sinh v\coth(Kv)-X ,
$$
$$
 \mathcal H(f)=\left[f-f'\frac{D-1}{D'}\right]_{v=v_*}.
$$
任取 $\xi>0$。以下分母须非零：
$$
 b=\frac{2\mathcal H(X)-\lambda-\lambda^{-1}}
          {2\mathcal H(Y)-(\xi\lambda+1/(\xi\lambda))\mathcal H(F)},
 \quad Z=X-bY,\quad
 (b_1,b_2)=(b/\xi,b\xi),\quad(\lambda_1,\lambda_2)=(\lambda,\lambda^{-1}),
$$
$$
 c_i=\left[\frac{\lambda_i Z-1+b_i F}{D-1}\right]_{v=v_*},
 \qquad a_i=1-b_i-c_i .                                                \tag{4}
$$
**排除判据：**
$$
 b>0,\quad a_i>0,\quad c_i>0,\qquad
 \mathfrak m=(c_1+c_2)(K-1)^2+(4b-b_1-b_2)(K^2-1)/3-2>0 .             \tag{5}
$$

证明。令 $M_i(v)=1-b_i F+c_i(D-1)$，构造
$$
 B(v)=\frac1{\cosh(qv)}
              \begin{pmatrix} M_1(v)&-Z(v)\\-Z(v)&M_2(v)\end{pmatrix}.
$$
两对角元恰为 $1-a_i W-c_i C-b_i(1-j)$，非对角元为 $-e-b(e-J)$。在 $0,v_*$ 分别消去 §1 指定的两个轴。若 $B\succeq0$，按 U66 (6) 同样逐谱对求和，标量端为零，矩阵端须非负；但 (2)、(3) 给严格负差，其中二阶乘子是对角 $b_1,b_2$、非对角 $b$ 的秩一正半定阵。故只须证正半定。

写 $T=M_1M_2-Z^2$。有 $M_i=a_i+c_iD+b_i(1-F)>0$，$T(0)=0,\ T''(0)=\mathfrak m>0$。在 $v_*$，$T=0$ 且
$$
 \left[M_1'/\lambda+\lambda M_2'-2Z'\right]_{v=v_*}=0 ,
$$
后式正是 (4) 的 $b$ 之定义，故 $T'=0$。由 $b_1b_2=b^2$ 消去平方分母，$4\sinh(Kv)T(v)$ 的双曲正弦展开按降序如下：
$$
\begin{array}{c|l}
 3K-2 & c_1c_2\\
 2K-1 & 2(a_1c_2+a_2c_1)\\
 K+2 & -(1+b-bK)^2\\
 K & 4a_1a_2+2c_1c_2-2(1+b)^2+2b^2K^2+2K(b_1c_2+b_2c_1)\\
 K-2 & -c_1c_2-(1+b+bK)^2-2K(b_1c_2+b_2c_1)\\
 1 & 2(a_1c_2+a_2c_1)+4K(b_1a_2+b_2a_1).
\end{array}                                                            \tag{6}
$$
因 $K>3$ 频率严格分开，去掉零系数，正频至多四次变号，正负合计至多九次。由实指数和的 Descartes 规则，实根至多九个，含重数。此规则也可归纳证明：除去最低频指数再求导，删首项；若前两项同号，在最左根前还必有一导数零点，因为函数及导数在充分负处同号。异号时直接用 Rolle 即可。

零点 $0$ 三重、$\pm v_*$ 各至少二重；在正半轴两端均为正（零端用 (5)，无穷端用首项）。若再有正根或 $v_*$ 增阶，则正根总重数至少四，和反射、零端合计至少十一，矛盾。因此 $T\ge0$。在 $v=\infty$ 时 $B$ 连续趋零，单零谱不遗漏，判据得证。

## 3. 对称点附近

取 $\lambda=\xi=1$。将 U66 (4) 除以该式常数 $L$，正是本稿的 $B$，$a_i=a_{\rm U66}/L,\ c_i=1/L,\ b_i=b=b_{\rm U66}/L$。确实双切要求 (4)；其分子 $2(\mathcal H(X)-1)>0$，因 $(D-1)/(X-1)$ 严增且导数严格正（U66 §2），所以有此解即保证分母非零。由 U66 (5) 的零频恰三重及另一特征值在零处严格正，$\mathfrak m>0$。故全部严格条件可由连续性延拓，紧参数集上取有限覆盖即可。

## 4. 小谱和异号角

可转置使 $l=|\lambda|\ge1$。在 (1) 两个窗分别取
$$
 \begin{array}{c|c|c|c}
 K\text{ 的闭包}& e_0=1/(K-1)& l_{\max}&y_0\\\hline
 [3,5]&[1/4,1/2]&2&5/8\\
 [5,7]&[1/6,1/4]&3/2&5/12 .
 \end{array}
$$
令
$$
 d_0=1-2e_0,\qquad s=\min\{l^2,(1-e_0^2/y_0)/(1-y_0)\},\qquad
 y=\frac{s-1+\sqrt{(s-1)^2+4se_0^2}}{2s},\quad x=e_0^2/y,\quad \xi=y/e_0.
$$
则 $e_0\le y\le y_0,\ 0<x\le e_0$，且 $(1-x)/(1-y)=s$。确实 $(1-e_0^2/y)/(1-y)$ 在 $e_0\le y\le y_0$ 严增。还需两条严格不等式：
$$
 d_0l^2<s,\qquad x+y<4e_0-\frac{6e_0^2}{1+2e_0}.                      \tag{7}
$$
第一条只需验证 $1-e_0^2/y_0-(1-y_0)(1-2e_0)l_{\max}^2>0$。第二条因 $x+y\le y_0+e_0^2/y_0$，只须
$4e_0-6e_0^2/(1+2e_0)-y_0-e_0^2/y_0>0$。两式左端均关于 $e_0$ 凹，代入上表各区间两端即严格正。

以下极限均指 $v_*\to\infty$，在上表的闭包与两种符号上一致。置 $\alpha=(K-2)/(K-1)>0$。有
$$
 \mathcal H(X)\sim \alpha X(v_*),\quad
 \mathcal H(F)=1+o(1),\quad
 \mathcal H(Y)=(K-1)\mathcal H(X)+o(1).
$$
最后一式用 $Y-(K-1)X=O(e^{-v})$ 且导数同阶。故分母最终正，$b\to e_0,\ b_1\to x,\ b_2\to y$（即相应差为 $o(1)$）。再由 (4) 的精确式，
$$
 2\mathcal H(Z)=(\lambda+\lambda^{-1})
                  - (b_1/\lambda+b_2\lambda)\mathcal H(F),\qquad
 Z(v_*)=\mathcal H(Z)/\alpha+o(1) .
$$
后一式因为 $Z=(1-b(K-1))X+O(e^{-v})$ 且 $\mathcal H(Z)$ 一致有界。代回即得
$$
 \begin{aligned}
 c_1(D(v_*)-1)&=\frac{l^2(1-y)-d_0(1-x)}{2\alpha}+o(1),\\
 c_2(D(v_*)-1)&=\frac{(1-x)/l^2-d_0(1-y)}{2\alpha}+o(1).
 \end{aligned}
$$
第一分子用 $s\le l^2,\ d_0<1$，第二分子用 (7)，两者一致严格正。因 $c_i\to0$，两个 $a_i$ 亦最终严格正。最后
$$
 \mathfrak m=(4e_0-x-y)(K^2-1)/3-2+o(1)>0
$$
正是 (7) 第二式。故所有小谱窗共用某个 $t_0>0$。在 $K=3$ 处只作参数极限估计，不在那里使用 (6) 的严格频序。
