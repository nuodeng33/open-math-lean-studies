# L15：低指数退化标量谱的交换子 Hermite 桥

**命题（条件桥）。** 取 [R04](R04-lower-interior.md) 中的三射线严格下界全局最坏点。
置 $3<t=p/(2-p)\le 7/2,\ K=t-1$，令 $P$ 为短行投影，
$$
 U=W^{t/2},\quad T=H^{t/2},\quad b=\lambda_-(H)/\lambda_+(H),\quad
 \tau=b^{t/2},\quad \operatorname{tr} U^2=\operatorname{tr} T^2=1 .
$$
不妨短行在第二行。设 $E_\pm$ 是 $T$ 的谱投影，
$w=\operatorname{tr}PE_+\in(0,1/2]$，
$d^2=w(1-w)$。在 $b\le1/4$ 时 $d\asymp H_{12}\asymp (H^K)_{12}$。
仍记 $\Delta=\mathcal C(W)-\mathcal C(H)>0$。
若补零、行内酉变换后存在同阶 $Z\succeq0,\ \operatorname{tr}Z^2=1$，令
$V=U-U_*,\ U_*=T\otimes Z$，满足
$$
 b\|[V,P]\|_2^2\le C_0\Delta,\qquad
 d^2\|V\|_2^2\le C_0 b^K\Delta,                              \tag{1}
$$
则有
$$
 \mathcal D_t(W)-\mathcal D_t(H)
       \ \ge\ K\Delta-C(1+C_0)(t-3)\Delta .                   \tag{2}
$$
这里 $C$ 为绝对常数，$\|\cdot\|_2$ 是 Hilbert–Schmidt 范数；
凡上下文明确均省略张量恒等阵。由 L05 (8)，左侧非正，
故对 $p\downarrow3/2$，在 (1) 的常数有界时排除严格极值。
本稿不预设 (1) 总成立；只给出桥。与非退化的 R03 不同，
允许 $d$ 远小于 $b^{t/2}$ 或远大于 $b^{K/2}$，不需要三微分系统的逆一致有界。
经典推导，未 Lean。

## 1. 两个零模谱可用的核

对正矩阵 $Y$（允许半正定），在其谱基 $x_i$ 下置
$$
 \mathscr F_f(Y)=\tfrac12\sum_{i,j} f(x_i/x_j)\,|[Y,P]_{ij}|^2 .
$$
下文两个实核均在倒数下不变，$0,\infty$ 用连续值，$0/0$ 项无贡献。
对 $0<s<1$，令 $r=s^{2/t},\ e=t-3$，定义
$$
 \begin{aligned}
  c(s)&=\frac{(1-r)(1-r^K)}{(1-s)^2},\\
  j(s)&=\frac{r}{(1-s)^2}
        \left[1+r^{K-1}-2r\,\frac{1-r^e}{e(1-r)}\right] .
 \end{aligned}                                               \tag{3}
$$
两核在 $s=1$ 按合流值取值。按 L05 §3 的谱式逐对计算，
$$
 \mathscr F_c(U)=\mathcal C(W),\qquad
 \mathscr F_j(U)=\frac{\mathcal D_t(W)-K\mathcal C(W)}{t-3}.
$$
标量端相同。第二个恒等式也可先核
$L_t(1,r)-K(1-r)(1-r^K)=e(r+r^K)-2r^2(1-r^e)/(1-r)$。
特别 $j\ge0$：取 $r=\exp(-2x)$，
$r(1-r^e)/(e(1-r))=r^{(1+e)/2}\sinh(ex)/(e\sinh x)\le r^{(1+e)/2}$，
再用算几平均。

两核一致有界，且 $f=c,j$ 均有
$$
  |f(s)-f(0)|+s|f'(s)|+s^2|f''(s)|\lesssim s^{2/t}\quad(0<s\le 1).
$$
事实上 $e^{-1}(1-r^e)=\int_0^{-\log r}\exp(-ey)\,dy$，
在小 $r$ 端只有对数损失且前乘 $r^2$；在 $1$ 处的双零
由 Taylor 或差商延拓一致消去。这也证明
$0\le j(\tau)\lesssim b$。因 $\tau\le1/8$，
对 $x,y\ge0$，写 $f_0=f(\tau)$，有
$$
 \begin{aligned}
 |f(x/y)-f_0|\,y &\lesssim (b/\tau)|x-\tau y|,\\
 |(f(x/y)-f_0)y^2-f'(\tau)y(x-\tau y)|
    &\lesssim (b/\tau^2)|x-\tau y|^2,\\
 |f(x/y)-f_0|\,xy &\lesssim (b/\tau^2)|x-\tau y||y-\tau x|.
 \end{aligned}                                               \tag{4}
$$
前二行在 $x/y\in[\tau/2,2\tau]$ 直接 Taylor，外部用
$|f(s)-f(0)|\lesssim\min(1,s^{2/t})$；
末行先按 $x\le y$ 用第一行及 $y-\tau x\ge(1-\tau)y$，再按对称性。

## 2. 只拟合两个混合方向

隐常数在本节允许乘 $1+C_0$，最后合并进 (2)。
写 $L=[U,P],\ D=E_-PE_+\otimes I$，所以 $\|D\|_{\rm op}=d$。令
$$
 L_0=(1-\tau)(U D^*-D U),\qquad
 B=UD-\tau DU=VD-\tau DV.
$$
在 $U_*$ 处 $L=L_0$。记
$E_1=\|[V,P]\|_2^2+d^2\|V\|_2^2$，则
$$
 \|L-L_0\|_2^2\lesssim E_1,\quad b E_1\lesssim\Delta,\quad
 \|B\|_2^2\lesssim d^2\|V\|_2^2\lesssim b^K\Delta .
$$
令 $\mathcal M$ 在 $U$ 的谱基中按项乘 $f(x_i/x_j)-f_0$。
由 (4) 首行及倒数对称，
$\|\mathcal M L_0\|_2^2\lesssim (b/\tau)^2\|B\|_2^2\lesssim b\Delta$。
故 $\operatorname{Re}\langle L-L_0,\mathcal M L_0\rangle=O(\Delta)$。
当 $f=j$，$\mathcal M\ge -j(\tau)I\ge-O(b)I$，故
$\langle L-L_0,\mathcal M(L-L_0)\rangle\ge-O(\Delta)$；
当 $f=c$，其绝对值至多 $O(E_1)$。内积均是 HS 内积。

由 (4) 后两行对 $DU$ 及其伴随配方，
$$
 \tfrac12\langle L_0,\mathcal M L_0\rangle
    =(1-\tau)^2 f'(\tau)\operatorname{Re}\langle DU,B\rangle+O(\Delta).
                                                               \tag{5}
$$
两自项相同；交叉项用
$|D_{ij}D_{ji}||x_i-\tau x_j||x_j-\tau x_i|$
的和至多 $\|B\|_2^2$，再乘 $b/\tau^2=b^{-K}$。
式 (5) 的 $DU$ 可换成 $DU_*$，误差
$O((b/\tau)d^2\|V\|_2^2)=O(\Delta)$。

现在把 $\mathscr F_f$ 分成 $f_0\|L\|_2^2/2$ 及含 $\mathcal M$ 的项。
前者直接展开，后者按 (5)。两项一次部分只通过实对称二阶阵
$N_{ij}=\operatorname{Re}\operatorname{tr}Z V_{ij}$ 作用；
确因 $U_*=T\otimes Z$，而 $P,D$ 为实二阶阵张量恒等阵。
它们恰为标量二阶泛函在 $T$ 处的微分：可在二阶空间取 $Z=1$，
以上 (4)–(5) 对固定 $T$ 的误差全为二次量（此时也可对 $j$ 的末余项取绝对值）。
于是
$$
 \begin{aligned}
 \mathscr F_j(U)-\mathscr F_j(T)&\ge d\mathscr F_j(T)[N]-O(\Delta),\\
 \mathscr F_c(U)-\mathscr F_c(T)&= d\mathscr F_c(T)[N]+O(\Delta+E_1).
 \end{aligned}                                               \tag{6}
$$
对第二行保留 $E_1$ 是有意的，不能预设其被 $\Delta$ 一致控制。

## 3. 一阶消元，避免解退化的三个微分

对实对称二阶正定基点，用坐标
$l=\operatorname{tr}T^2,\ m=\operatorname{tr}P T^2/l,\ \tau$；
两个谱值不同，且首谱方向两个分量均不为零，故为局部坐标。
令
$$
 w=\frac{m(1+\tau^2)-\tau^2}{1-\tau^2},\quad d^2=w(1-w),\quad
 F_f(\tau)=\frac{(1-\tau)^2}{1+\tau^2}f(\tau),\qquad
 \mathscr F_f(T)= l d^2 F_f(\tau).
$$
在基点 $l=1$，固定 $m$ 有
$$
 \partial_\tau d^2=-\frac{2\tau(1-2w)^2}{1-\tau^4},\qquad
 F_c\asymp1,\quad -F_c'\asymp b/\tau,\qquad
 |F_j|+\tau|F_j'|\lesssim b.
$$
第二、三式由 $F_c=(1-b)(1-b^K)/(1+\tau^2)$，其余由 (3)。
写 $L_f=\partial_\tau(d^2 F_f)$，
则 $-L_c\asymp \tau+d^2 b/\tau$：若 $(1-2w)^2$ 小，
$d^2$ 离零，第二项已控制第一项。令 $\lambda=L_j/L_c$。
于是
$$
 |\lambda|\lesssim b+\min\{1,d^2/b^K\},\qquad
 |F_j-\lambda F_c|
    =\left|\frac{d^2(F_jF_c'-F_cF_j')}{L_c}\right|
        \lesssim d^2/b^K .                                      \tag{7}
$$
故 $d\mathscr F_j-\lambda d\mathscr F_c$ 的 $\tau$ 系数恰为零，
其 $l,m$ 系数皆 $O(d^2/b^K)$，因 $\partial_m d^2$ 一致有界。
行质量与总质量相同，直接展开
$\operatorname{tr}U^2,\operatorname{tr}P U^2$ 得
$|dl[N]|+|dm[N]|\lesssim\|V\|_2^2$。所以 (1) 给
$$
 d\mathscr F_j(T)[N]=\lambda\,d\mathscr F_c(T)[N]+O(\Delta).
$$
注意 $|\lambda|E_1\lesssim\Delta$，依次由 (7)、(1) 和
$\|[V,P]\|_2\le2\|V\|_2$。
代入 (6)，即得 $\mathscr F_j(U)-\mathscr F_j(T)\ge-O(\Delta)$。
乘 $t-3$ 并恢复精确的 $K\Delta$，便是 (2)。
特别即使 $d\ll b^{t/2}$，证明也未把 $O(E_1)$ 单独当成 $O(\Delta)$。
