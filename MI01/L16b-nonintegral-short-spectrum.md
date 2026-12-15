# L16b：三次至四次之间，非整曲率核的短谱三射线排除

**结论。** 固定 $3<t<4$，即 $p=2t/(t+1)\in(3/2,8/5)$。
在 [L05](L05-three-ray-lower-bound.md) 的两行有限输出维数、
任意有限列和列宽的未正则化严格下界全局最坏点，
若有三条线性无关的原标量列外积，则
$b=\lambda_-(H)/\lambda_+(H)$ 有仅依赖 $p$ 的正下界。
总 Gram 可奇异，允许原槽为零和梯度有负号。
不要求三射线间隔下界；也不排除一般两射线、其余谱比或任意给定表的违例。
端点 $p=8/5$ 见 [L16](L16-quartic-short-spectrum.md)。
本稿不声称 $p$ 趋两端时常数一致；经典证明，未 Lean。

## 1. 标量预算与正接触列

记 $K=t-1,\ m=t-2,\ \mu=1/16,\ a=t-3+\mu$。
沿用 [L16a](L16a-resolvent-tail.md) 的 $f,\mathcal J,\mathcal R$ 等。
用 L05 的 $\|\Sigma\|_{p/2}=1,\ \|Q\|_{p/2}=\gamma<1$，
$\Sigma=C_p(T_0)C_p(T_0)^\top,\ Q=T_0 T_0^*,\
H=\Sigma^{1/(t+1)},\ W=(Q/\gamma)^{1/(t+1)}$。
反设有上述极值序列 $b\to0$。
由 [R05](R05-cancelled-kernel.md) 取 $T_1=4$，交换行后
$H$ 首特征单位向量的第二分量至多 $M b^{K/2}$，$M$ 绝对。
按 L16 §§1–2 取
$$
 h=H_{11},\quad H_0=H/h=\begin{pmatrix}1&k\\k&l\end{pmatrix},\qquad
 W_0=\gamma W/h=W(C)=\begin{pmatrix}S&C\\C^*&lT\end{pmatrix},\quad R=H_0^K .
$$
故 $\|S\|_t,\|T\|_t\le1,\ l\sim b,\ 0<k\lesssim l^{K/2}$，
$R_{11}\to1,\ R_{12}/k\to1,\ R_{22}=O(l^K)$。
按正半定锥上的反三角，$\gamma\ge\operatorname{tr}\Sigma
=(1+b^{t+1})/(1+b^t)^{(t+1)/t}\to1$。
写 $\delta=(\mathcal C(W)-\mathcal C(H))/h^t>0$。
由 L05 (8)、$\mathcal J(H_0)>0$（L16a (3)）及齐次性，
$$
       \mathcal J(H_0)-\mathcal J(W_0)\ge (K-\mu)\gamma^t\delta.       \tag{1}
$$

取 $(x_j,y_j)^\top$ 为 $h^{-K/2}H^{-1}C_p(T_0)$ 各列，
则外积和为 $R$。在 $\mathcal P=\{j:x_j,y_j>0\}$ 有
$J=\sum_{\mathcal P}x_jy_j\ge R_{12}$，且每列有 $e=e_j\ge0$
满足 $\sum_{\mathcal P}x_jy_j e_j\le\delta$。
固定任一这样的列，令 $r=y_j/x_j$。与 L16 (3) 完全相同，
一次补零和两行各自极分解后，正对偶形状是 $E^{K/2},F^{K/2}\succeq0$，
$\operatorname{tr}E^t=\operatorname{tr}F^t=1$；
全部涉及 $W_0$ 的量在这个规范下计算。精确地，
$$
 \begin{aligned}
 \epsilon_1&=1-\operatorname{tr}S E^K=r e,\quad
 \epsilon_2=1-\operatorname{tr}T F^K=e/(rl),\qquad
 \langle E^{K/2},C F^{K/2}\rangle=k+e,\\
 S E^{K/2}+rC F^{K/2}&=(1+rk)E^{K/2+1},\\
 lT F^{K/2}+r^{-1}C^*E^{K/2}&=(l+k/r)F^{K/2+1}.
 \end{aligned}                                                      \tag{2}
$$
这里 $e_j=(\gamma/h)\delta_j J_{1j}J_{2j}$ 取自 L05 (5)，
该式中的 $J_{ij}=\gamma h^{K/2}(x_j,y_j)_i$。
式 (2) 的后两行只在正正接触列微分，不对原零槽微分。
从此隐常数依赖固定 $t$；所有小量对接触列及维数一致。

## 2. 形状预算与一阶项

置
$$
 L=1-\operatorname{tr}S F^K,\quad D_*=L+\epsilon_2,\qquad
 D_1=\langle S^{K/2},C F^{K/2}\rangle,\quad
 D_2=\langle S^{K/2},C T^{K/2}\rangle .
$$
若 $P_0,Q_0\succeq0,\ \operatorname{tr}P_0^t=1,\ \operatorname{tr}Q_0^t\le1$，
$\epsilon=1-\operatorname{tr} P_0^K Q_0$，则
$$
 \begin{gathered}
  \|P_0^{t/2}-Q_0^{t/2}\|_2^2+
   \operatorname{tr} Q_0(P_0^{K/2}-Q_0^{K/2})^2+
   1-\operatorname{tr} Q_0^t\lesssim\epsilon,\\
  0\le1-\operatorname{tr}P_0^{t-j}Q_0^j\le j\epsilon\qquad(1\le j\le t).
 \end{gathered}                                                      \tag{3}
$$
首行用完整双谱基对比 $y^t+Kx^t-tx^K y$ 的标量双零及两端；
次行是 Hölder 以及 $z^j\ge1+j(z-1)$。还反复用
$\|X^dY^{t/2-d}-X^{t/2}\|_2\le\|Y^{t/2}-X^{t/2}\|_2$，
$0\le d\le t/2$，同样逐格成立。
故 $D=\|S^{t/2}-T^{t/2}\|_2^2\lesssim D_*$，两行 $t$ 次质量亏量和
$\lesssim D_*$。

对 $(P_0,Q_0)=(E,S),(F,T)$ 分别记
$u_i=\operatorname{tr}P_0^{K/2+1}Q_0^{K/2}$、
$v_i=\operatorname{tr}P_0^{K/2}Q_0^{K/2+1}$。由 (2) 得
$$
 D_1=ku_1+(u_1-v_1)/r\ge
 k-\tfrac K2(1+kr)e,\qquad
 D_2=ku_2+O((1+kr)e).                                              \tag{4}
$$
确实 $\langle E^{K/2},CT^{K/2}\rangle=ku_2+rl(u_2-v_2)$。
同时替换两形状的交叉差由 $W_0\succeq0$ 和 (3)
控制为 $O(\sqrt{l\epsilon_1\epsilon_2})=O(e)$；
再用 $|u_i-v_i|\lesssim\epsilon_i$ 即得。
令 $C_0=k S^{1/2}T^{1/2},\ G=C-C_0$，则
$$
 |\langle S^{K/2},G T^{K/2}\rangle|
   \lesssim kD_*+(1+kr)e.                                        \tag{5}
$$
这里 $1-\operatorname{tr} S^{t/2}T^{t/2}\lesssim D_*$ 由平方差展开。

主要的长行测试只用一个平方：
$$
 E_L=\|S^{m/2}C-k S^{1/2}F^{K/2}\|_2^2,\qquad
 A(C)=E_L+2kD_1-k^2(1-L),\qquad A(G)\lesssim E_L+k^2D_* .            \tag{6}
$$
末式由 $S^{m/2}C_0/k$ 和 $S^{1/2}F^{K/2}$ 均距 $S^{t/2}$
至多 $O(\sqrt{D_*})$。

## 3. 交叉二次核的高阶尾

仍用 L16a 的谱记号 $x,z\ge0,\ y=lz$。
由 L05 的 $L_t$ 直接展开，令
$$
 f_1(x,y)=f(x,y)-\mu x^m,\qquad
 d(x,y)=f_1(x,y)-a x^{m-1}y .
$$
有 $f_1(x,y)\ge c y(x+y)^{m-1}$（也可用 L16a (3) 取交叉二次项），且
$$
 |(y\partial_y)^j d(x,y)|\lesssim y^m,\qquad j=0,1,2 .              \tag{7}
$$
确实 $f(1,s)=\mu+(t-3+\mu)s+O(s^2)$，对数导余阶不变；
在 $s=1$ 用合流值，$s\to\infty$ 用齐次与对称，$x=0$ 直接代入。

记 $\mathfrak d(C)=\sum d(x,lz)|C_{xz}|^2$，
对 $f_1$ 亦记 $\mathfrak f_1$。有
$$
 \begin{aligned}
 \mathfrak d(C_0)&=k^2 d(1,l)+O(l^m k^2 D_*),\\
 \tfrac12\,d\mathfrak d(C_0)[G]
   &= k d(1,l)\langle S^{K/2},G T^{K/2}\rangle
         +O(k l^{m/2}\sqrt{D_* N(G)}).
 \end{aligned}                                                      \tag{8}
$$
第一式在两谱基中对 $x z\, d(x,lz)$ 于 $z=x$ 扣去常项
$x^t d(1,l)$ 和一次项 $c_l x^{t-1}(z-x)$，$c_l=O(l^m)$。
由 (7) 在 $x/2\le z\le2x$ 取二阶，在外部用齐次粗界，
余项至多 $O(l^m)|z^{t/2}-x^{t/2}|^2$。
线性迹按 L16a §2 或 (3) 的双谱亏量控制为 $O(l^m D_*)$。
第二式只需逐格
$$
 |\sqrt{xz}\,d(x,lz)-(xz)^{K/2} d(1,l)|
 \lesssim l^{m/2}\sqrt{y(x+y)^{m-1}}\,|x^{t/2}-z^{t/2}|.
$$
离开可比区直接用 $y(x+y)^{m-1}\ge y^m$ 和 (7)，
可比区用等点消去及一次导。与 $G$ 配对即得。

由 L16a (1)、(3)，$\rho=k/\sqrt l$，
$$
 \mathfrak f_1(G)+\mathcal R(G/(1+\rho))
 \ge [1-(1+\rho)^{-2}]\mathfrak f_1(G)
     +c(1+\rho)^{-2}N(G).
$$
故 (8) 末误差可付任意小倍 $N(G)$ 加 $O(k^2 l^m D_*)$。
设 $B(C)=\sum x^{m-1} z |C_{xz}|^2$，结合 (5)–(8) 后，
$$
 \begin{aligned}
 \mathcal J(W_0)\ \ge\ &
 \mu A(C)+a l\{B(C_0)+dB(C_0)[G]\}
           +k^2 d(1,l)+\mathcal R_0\\
 &-o(1)\{E_L+k^2l D_*+k(1+kr)e\}.
 \end{aligned}                                                      \tag{9}
$$
特别，$k^4=o(k^2l)$，且 $l^m=o(l)$。
这里未将一般 $C$ 的高次尾视为小量；是先在 $G/(1+\rho)$ 上用
非负谱核和余量，再扣除基点与一次配对。

## 4. 剩余混合乘积恰化为 $3/2$ 次幂

在 (9) 中的混合项精确地是
$$
 B(C_0)+dB(C_0)[G]
   =2k\langle S^{m-1/2}T^{3/2},C\rangle
                   -k^2\operatorname{tr}S^m T^2 .                 \tag{10}
$$
首配对从左取出 $S^{m/2}$，不取逆。由 (6)，其值为
$$
 k\operatorname{Re\,tr} S^{m/2}T^{3/2} F^{K/2}
     +O(\sqrt{E_L D_*}+(1+kr)e+kL).
$$
具体地，余项配对的一端是
$S^{(m-1)/2} T^{3/2}$，距 $S^{t/2}$ 为 $O(\sqrt{D_*})$；
改为 $S^{1/2}F^{K/2}$ 仍在此误差内，配出的实数恰为
$D_1-k(1-L)=O((1+kr)e+kL)$。


将迹中 $F^{K/2}$ 换为 $S^{K/2}$ 的误差至多
$O(L+\sqrt{L D_*})$。确实 $T^{3/2}=S^{3/2}+(T^{3/2}-S^{3/2})$，
第一项由 (3) 及 $\operatorname{tr}S^t=1-O(L)$，
第二项把 $S^{m/2}=S^{1/2}S^{(m-1)/2}$ 循环分配，两个 HS 因子分别是
$S^{(m-1)/2}(T^{3/2}-S^{3/2})$ 与 $(F^{K/2}-S^{K/2})S^{1/2}$。

因此主项只需估计
$$
 1-2\operatorname{tr} S^{t-3/2}T^{3/2}+\operatorname{tr} S^{t-2}T^2
 \le \tfrac32\epsilon_2+O(L+\sqrt{L D_*}).                          \tag{11}
$$
逐格先对 $x\ge0$ 使用
$$
 1-2x^{3/2}+x^2=1-x+x(1-\sqrt x)^2
 \ \le\ 1-x+\frac{x^3-3x+2}{6}
 \ \le\ 1-x+\frac{x^t-tx+t-1}{2t}.
$$
前一界用 $(1+\sqrt x)^2(x+2)\ge8\sqrt2 x$；后一界由
$(x^s-1)/s$ 随 $s>0$ 单调。对 $S,T$ 的双谱基按 $S$ 特征值
$t$ 次幂齐次化（零谱取连续值），左侧 (11) 至多
$\tfrac32(1-\operatorname{tr} S^{t-1}T)$，因为
$\operatorname{tr} T^t\le1$、$\operatorname{tr} S^t\le1$。
最后
$$
 1-\operatorname{tr} S^{t-1}T
 =\epsilon_2+\operatorname{tr}(F^{t-1}-S^{t-1})F
                +\operatorname{tr}(F^{t-1}-S^{t-1})(T-F).
$$
中项由 (3) 为 $O(L)$；末项拆
$$
 S^{t-1}-F^{t-1}
 =S^{t/2-1}(S^{t/2}-F^{t/2})
 +(S^{t/2-1}-F^{t/2-1})F\,F^{t/2-1}.
$$
各自紧邻 $T-F$ 的幂与它配成 HS 因子，范数 $O(\sqrt{D_*})$，
因为 $(T-F)S^{t/2-1}$ 先经 $T-S$、$S-F$ 分拆即可。
另一因子范数由 (3) 均为 $O(\sqrt L)$。从而 (11) 成立。

## 5. 三项标量谐结算

精确的标量参照为
$$
 \mathcal J(H_0)=\mu k^2+a l k^2+k^2 d(1,l)+\mathcal R_0 .
$$
由 (6)、(9)–(11) 和 (4)，相减后用正项 $\mu E_L+\mu k^2 L$
支付 $O(lk\sqrt{E_L D_*}+lk^2\sqrt{L D_*})$，
仅剩 $O(l^2 k^2 D_*)$。其余 $O(lk^2 L)$ 和小量也可吸收，
注意 $lk^2\epsilon_2=k^2e/r$。得到逐正正列成立的
$$
 \mathcal J(H_0)-\mathcal J(W_0)
 \le e_j\left\{(K\mu+o(1))k+
 (\tfrac32 a+o(1))k^2/r_j+O(k^2r_j)\right\}.
$$
左侧是共同的酉不变量，不对不同接触的矩阵本身取均值。
按 L16 §5，以 $x_jy_j$ 为正权，乘上括号的倒数后求和并用 Cauchy，
因 $J\ge k(1+o(1)),\ R_{11}=1+o(1),\ R_{22}=o(1)$，得到
$$
 \mathcal J(H_0)-\mathcal J(W_0)
 \le (K\mu+\tfrac32 a+o(1))\delta .
$$
但 $K\mu+\tfrac32 a\le3/16+(3/2)(1+1/16)=57/32$
严格小于 $K-\mu\ge31/16$，与 (1) 矛盾。
本证明对固定指数仅用 $3<t<4$；其中 L16a 的高奇值尾和无穷端
分别用严格的 $t-3>0$ 与 $4-t>0$，不能把小量直接取成端点一致。
