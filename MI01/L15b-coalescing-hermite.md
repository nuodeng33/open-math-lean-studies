# L15b：双节点合流，删去低指数窗口证明的近正交依赖

**目的。** 本稿是 [R04e](R04e-lower-near-three-halves.md) §2 紧谱段的替代证明。
它不预设某个近正交比较，因而可去掉该段所调用的 R04a 及其分摊、非交换预算等上游引理。
不扩大已证指数窗口，也不代替该文 §1 的两列入口。

用 [L15](L15-degenerate-hermite.md) 的记号，设 $3<t\le7/2$，
$K=t-1$，$a=t/K$，$\theta=a/2$。对一个固定有限输出、自由列数和列宽的
严格下界全局最坏点，要求有三条线性无关的标量列外积。取
$H,W$ 如 [R04](R04-lower-interior.md) §1，置
$$
 T=H^{t/2},\quad U=W^{t/2},\quad R=H^K,\quad X=W^K,\quad
 \operatorname{tr}T^2=\operatorname{tr}U^2=1,\quad
 b=\frac{\lambda_-(H)}{\lambda_+(H)},\quad \tau=b^{t/2}.
$$
设 $P$ 为短行投影（第二行），$w$ 为其在标量首谱线上的质量，
$d^2=w(1-w)$。取 $k=H_{12}$；$S_{12}>0$ 且 $S$ 可逆，故 $k,d>0$、$0<b<1$。

**命题。** 给定 $b_0\in(0,1)$，若 $b\ge b_0$，则
$$
 \big|\mathcal D_t(W)-\mathcal D_t(H)-K\Delta\big|
           \ \le C_{b_0}(t-3)\Delta,\qquad
 \Delta=\mathcal C(W)-\mathcal C(H)>0 .                         \tag{1}
$$
常数与块尺寸、$k,d,1-b$ 无关。结合 [L05](L05-three-ray-lower-bound.md) (8)
立刻使 $p\downarrow3/2$ 的这类最坏点必有 $b\to0$。
经典证明，未 Lean。

## 1. 不随行交叉退化的两条误差权

全稿隐常数只依赖 $b_0$。有
$$
 \tau\gtrsim1,\quad H_{ii},R_{ii}\asymp1,\qquad
 T_{12}\asymp R_{12}\asymp k\asymp d(1-\tau).
$$
这里 $\tau\gtrsim1$ 仅指有依赖 $b_0$ 的正下界。前三个交叉量由
二阶谱公式或正紧集上的幂差商比较。我们证明经同一次块行酉换基、补零后
存在 $Z\succeq0,\ \operatorname{tr}Z^2=1$，使
$$
          V=U-T\otimes Z,\qquad
       \|[V,P]\|_2^2+k^2\|V\|_2^2\lesssim\Delta .               \tag{2}
$$

具体地，用 [L15a](L15a-weak-cross-anchor.md) §§1–2 的真实边际
$M_i=X_{ii}/\|X_{ii}\|_a$。该文 (3)–(6) 原样成立：这几式只用接触、
行质量和按 $R_{12}$ 两尾取一正正列，不用弱交叉。保留列的斜率
$r$ 满足 $c k\le r\le C/k$、交叉超额 $\lesssim\Delta/k$。
故取 $\epsilon_1=r\Delta/k,\ \epsilon_2=\Delta/(rk)$ 时，
两边际及两锚形状的配对亏量分别为 $O(\epsilon_i)$。
L15a (7) 逐字成立；(8) 中前两项分别为
$O((1+kr)\Delta),O((1+k/r)\Delta)$，末项为
$O(k\sqrt{\epsilon_1\epsilon_2})$，全为 $O(\Delta)$。
故吸收右酉后，以 $D=M_1\oplus M_2,\ X_0=D^{1/2}(R\otimes I)D^{1/2}$，
仍由带余量 ALT 与迹 Young 有
$$
 \operatorname{tr}WX_0\ge1-O(\Delta),\qquad
 \|U-X_0^\theta\|_2^2+k^2\|M_1^\theta-M_2^\theta\|_2^2\lesssim\Delta .
                                                               \tag{3}
$$
取 $Z=M_1^\theta$。若 $z=R_{12}/\sqrt{R_{11}R_{22}}\le1/2$，用 L15a §3，
其 (10) 右边的因子本为 $z\sqrt{R_{22}/R_{11}}\asymp k$，
左边单独扣去的项与 $P$ 交换，故 (3) 给 (2)。
若 $z>1/2$，则 $k\gtrsim1$，由
[R03](R03-contact-modular-bridge.md) §2 中 (4) 之后的换形状估计
$$
 \|X_0^\theta-T\otimes M_1^\theta\|_2^2
    \lesssim (R_{22}H_{22}+R_{12}H_{12})\|M_1^\theta-M_2^\theta\|_2^2
    \lesssim\Delta ,
$$
所以 (2) 也成立。注意 (2) 并不声称小 $k$ 下总量 $\|V\|_2^2=O(\Delta)$。

## 2. 两个节点接近一时的混合谱展开

记 $f=c,j$ 为 L15 (3) 的两个倒数对称核，$f_0=f(\tau)$。
由该文 §1，它们全域有界，正紧集上到二阶导数一致有界，且
$f'(1)=0$。对 $x,y\ge0$ 有
$$
 \begin{split}
 |f(x/y)-f_0|\,y&\lesssim |x-\tau y|,\\
 |(f(x/y)-f_0)y^2-f'(\tau)y(x-\tau y)|&\lesssim|x-\tau y|^2,\\
 |f(x/y)-f_0|\,xy&\lesssim|x-\tau y|\,|y-\tau x| .             \tag{4}
 \end{split}
$$
前两行是单节点 Taylor。末行尤为关键：在包含
$\tau,\tau^{-1}$ 的稍大正紧集内，$f(s)$ 在两节点的线性插值恒为
$f_0$，其误差至多 $C|s-\tau||s-\tau^{-1}|$；
两点合流也无需除以两点距离。外部以有界性及两端增长比较，零谱直接取值。

令 $E_\pm$ 是 $T$ 的两谱投影，$D_0=E_-PE_+\otimes I$，
$L=[U,P]$，$L_0=(1-\tau)(UD_0^*-D_0U)$，
$B=UD_0-\tau D_0U=VD_0-\tau D_0V$。以 $\mathcal M$ 表示在 $U$ 谱基
按项乘 $f(x_i/x_j)-f_0$ 的算子。由 (2) 和 $\|D_0\|_{\rm op}=d$，
$$
 \|L-L_0\|_2^2+(1-\tau)^2\|B\|_2^2\lesssim\Delta,\qquad
 \|\mathcal M L_0\|_2^2\lesssim(1-\tau)^2\|B\|_2^2\lesssim\Delta .
$$
第二式用了 (4) 首行。由 (4) 后两行如 L15 (5)，
$$
 \tfrac12\langle L_0,\mathcal M L_0\rangle
   =(1-\tau)^2 f'(\tau)\operatorname{Re}\langle D_0(T\otimes Z),B\rangle
       +O(\Delta).
$$
的确两自项及交叉项误差至多常数乘 $(1-\tau)^2\|B\|_2^2$，
换 $D_0U$ 为 $D_0(T\otimes Z)$ 的代价至多常数乘
$(1-\tau)^2 d^2\|V\|_2^2$。不去掉这些 $(1-\tau)^2$ 即可。
按 L15 §2 末段再展开 $f_0\|L\|_2^2/2$，取
$N_{ij}=\operatorname{Re\,tr}ZV_{ij}$，两个核均有双向展开
$$
 \mathscr F_f(U)-\mathscr F_f(T)=d\mathscr F_f(T)[N]+O(\Delta).
                                                               \tag{5}
$$

## 3. 不除以消失的谱隙

沿用 L15 §3 标量坐标 $l=\operatorname{tr}T^2,\ m=\operatorname{tr}PT^2/l,\ \tau$。
置 $F_f=(1-\tau)^2 f(\tau)/(1+\tau^2)$，
$L_f=\partial_\tau(d^2F_f)$（固定 $m$），则
$$
 \mathscr F_f(T)=l d^2F_f,\quad
 \partial_\tau d^2=-\frac{2\tau(1-2w)^2}{1-\tau^4},\qquad
 |\partial_m d^2|\lesssim(1-\tau)^{-1}.
$$
由 $F_c=(1-b)(1-b^K)/(1+\tau^2)$ 得
$F_c\asymp(1-\tau)^2,\ -F_c'\asymp1-\tau$；
$|F_j|\lesssim(1-\tau)^2,\ |F_j'|\lesssim1-\tau$。故
$$
       -L_c\asymp[(1-2w)^2+d^2](1-\tau)\asymp1-\tau,\qquad
       |L_j|\lesssim1-\tau .
$$
令 $\lambda=L_j/L_c$，则 $|\lambda|\lesssim1$；又因核均有
$|f'(\tau)|\lesssim 1-\tau$，相同前因子的导数彼此消去后有
$$
 |F_j-\lambda F_c|
   =d^2\frac{|F_jF_c'-F_cF_j'|}{|L_c|}
   \lesssim d^2(1-\tau)^4 .
$$
因此 $d\mathscr F_j(T)-\lambda d\mathscr F_c(T)$ 的 $\tau$ 系数为零，
$l,m$ 系数 $O(d^2(1-\tau)^3)=O(k^2)$。由行、总质量相同，
$|dl[N]|+|dm[N]|\lesssim\|V\|_2^2$，即使 $\tau$ 接近一也无须估计
$d\tau[N]$。结合 (2)、(5)，先有
$d\mathscr F_c(T)[N]=\Delta+O(\Delta)$，继而
$\mathscr F_j(U)-\mathscr F_j(T)=O(\Delta)$。按 L15 (3) 即为 (1)。

**替代链。** 取 $b_0$ 为任一固定正门槛即可使 R04e §2 的违例序列必有
$b\to0$（若不然选一个正下界子列）。其余小 $b$ 分界按 R04c、L15a、L15 处理，
两列按 U49 与外部 Opposite 入口处理。此证明只依赖 R04 §1 的基本接触，
不用 R04 §2 的非退化假设，也不用 R04a 的统一近正交半径。
