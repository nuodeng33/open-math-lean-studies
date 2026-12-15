# L16：四次核的三种同规范测试排除小谱比极值

**结论与量词。** 固定 $p=8/5$，故 $t=p/(2-p)=4,\ K=t-1=3,\ q=8/3$。
在任意固定两行有限输出维数、允许任意有限列数和相容列宽的
**未正则化严格下界全局最坏点**，若有三条线性无关的标量列外积，
则 $b=\lambda_-(H)/\lambda_+(H)$ 有与维数无关的绝对正下界。
这里 $H$ 见 [L05](L05-three-ray-lower-bound.md) §1。保留负梯度、零槽和奇异总 Gram。
不宣称两射线、任意给定输入、其他指数或 $p=8/5$ 全题。经典证明，未 Lean。

证明分两步。设 $H$ 首特征单位向量为 $(u,v)^\top$，交换行后 $u\ge v>0$。
[R05](R05-cancelled-kernel.md) 在 $T_1=4$ 已给绝对 $C_0,b_0$：
$b\le b_0$ 时必有 $v<C_0 b^{3/2}$。下文对**任意固定** $M<\infty$
排除 $b\to0,\ v\le M b^{3/2}$ 的上述极值序列。取 $M=C_0$ 即得结论；
全稿 $O,o,\lesssim$ 仅可依赖 $M$，不依赖列数、列宽、接触斜率或矩阵维数。

## 1. 精确的四次预算

原矩阵记 $T_0$，写 $\Sigma=C_p(T_0)C_p(T_0)^\top,\ Q=T_0 T_0^*$。
按 L05 归一
$$
 \|\Sigma\|_{4/5}=1,\quad\|Q\|_{4/5}=\gamma<1,\qquad
 W=(Q/\gamma)^{1/5},\quad H=\Sigma^{1/5}.
$$
$\operatorname{tr} W^4=\operatorname{tr}H^4=1$，且 $\gamma\to1$：
对列 Gram 使用正半定锥上 Schatten $4/5$ 反三角，再对每一列换到右 Gram
并对上下块重复，得到
$$
 \gamma\ge \sum_{ij}\|(T_0)_{ij}\|_p^2
 =\operatorname{tr}\Sigma=(1+b^5)/(1+b^4)^{5/4}.
$$
反三角也直接由迹幂凹性对各自单位化的矩阵作凸组合得到。

依 L05 (7)–(8)，$\Delta=\mathcal C(W)-\mathcal C(H)>0$，
$\mathcal D_4(W)\le\mathcal D_4(H)$。设
$$
 h=H_{11},\qquad H_0=H/h=\begin{pmatrix}1&k\\ k&l\end{pmatrix},\quad
 W_0=\gamma W/h=\begin{pmatrix}S&C\\ C^*&lT\end{pmatrix},\quad
 R=H_0^3,\quad \delta=\Delta/h^4 .
$$
这里 $C$ 是交叉块，$T$ 是归一的短行压缩。纯行测试 L05 (3) 给
$\|S\|_4,\|T\|_4\le1$。由 $v\le M b^{3/2}$，
$$
 l\sim b,\quad 0<k\lesssim l^{3/2},\quad
 R_{11}=1+o(1),\quad R_{22}=O(l^3),\quad R_{12}=k(1+o(1)).
$$
**固定 $\mu=1/4$**，不随 $b$ 改变。令
$\mathcal F=\mathcal D_4-(3-\mu)\mathcal C$。
谱核恒等式
$L_4(x,y)=2(x-y)(x^3-y^3)+(x^2-y^2)^2$
给 $\mathcal D_4(W_0)=2\mathcal C(W_0)+\|(W_0^2)_{12}\|_2^2$。
展开两项可得
$$
 \begin{aligned}
 \mathcal F(W_0)&=\mu\|SC\|_2^2+(1+\mu)l\|S^{1/2}CT^{1/2}\|_2^2
       +\mu l^2\|CT\|_2^2-(1-\mu)\|C\|_4^4,\\
 \mathcal F(H_0)&=k^2\{\mu+(1+\mu)l+\mu l^2-(1-\mu)k^2\}>0 .
 \end{aligned}                                                     \tag{1}
$$
特别是标量参照中的 $l^2$、$k^2$ 系数在相减前不丢弃。
由四次齐次性，
$$
 \mathcal F(H_0)-\mathcal F(W_0)
 \ge (1-\gamma^4)\mathcal F(H_0)+(3-\mu)\gamma^4\delta
 \ge (3-\mu)\gamma^4\delta .                                        \tag{2}
$$

## 2. 逐接触列的同一规范

令 $(x_j,y_j)^\top$ 为 $h^{-3/2}H^{-1}C_p(T_0)$ 的第 $j$ 列，
则外积和为 $R$。只在 $\mathcal P=\{j:x_j,y_j>0\}$ 上作测试；
$J=\sum_{\mathcal P}x_j y_j\ge R_{12}$，因为非零列不可能两分量都非正。
由 L05 (3)–(7)，每个 $j\in\mathcal P$ 有真实单位 $q$ 对偶支撑 $A,B$
和数 $e=e_j\ge0$，满足
$$
 \sum_{\mathcal P}x_j y_j e_j\le\delta .
$$
确实，L05 (5) 中 $J_{ij}=\gamma h^{3/2}(x_j,y_j)_i$，
$e_j=(\gamma/h)\delta_jJ_{1j}J_{2j}$，求和后直接用 (7)。
记 $r=y_j/x_j>0$；此处没有挑选有限斜率窗口。

每个 $j$ 只选**一次**规范：补零为公共方阵，以两行各自左酉使
$A=E^{3/2},\ B=F^{3/2}$ 都正半定，$\operatorname{tr}E^4=\operatorname{tr}F^4=1$。
同时对 $W_0$ 作对应块对角酉共轭，不动列坐标。
这是极分解的酉延拓，无需支撑可逆。下文三个测试均在同一规范；
不同 $j$ 可选不同规范，但只对酉不变的标量结论求和。
由 L05 (5) 和 L05 (3) 在此列取等后的实微分，
$$
 \begin{aligned}
 \epsilon_1&=1-\operatorname{tr}SE^3=r e,\qquad
 \epsilon_2=1-\operatorname{tr}TF^3=e/(rl),\qquad
 \operatorname{Re\,tr} A^*CB=k+e,\\
 SA+rCB&=(1+rk)E^{5/2},\qquad
 lTB+r^{-1}C^*A=(l+k/r)F^{5/2}.
 \end{aligned}                                                      \tag{3}
$$
正正列两原槽非零；此处与 [L15a](L15a-weak-cross-anchor.md) (6)
同理，仅用 L05 的变分，不调用 L15a 的指数或角度限制。
本稿 $\langle X,Y\rangle=\operatorname{Re\,tr} X^*Y$。

## 3. 双谱比较与两个线性配对

若 $A_0,D\succeq0,\ \operatorname{tr}A_0^4=1,\ \operatorname{tr}D^4\le1$，
记 $\epsilon=1-\operatorname{tr}A_0^3D,\ u_0=\operatorname{tr}A_0^{5/2}D^{3/2},\
v_0=\operatorname{tr}A_0^{3/2}D^{5/2}$。有
$$
 \begin{gathered}
 0\le1-u_0\le3\epsilon/2,\qquad -\epsilon\le u_0-v_0\lesssim\epsilon,\qquad
 1-2u_0+\operatorname{tr}A_0^2 D^2\le4\epsilon/3,\\
 \|A_0^2-D^2\|_2^2+\operatorname{tr}D(A_0^{3/2}-D^{3/2})^2\lesssim\epsilon .
 \end{gathered}                                                     \tag{4}
$$
在两谱基取 $x=d/a$，权为 $a^4$ 乘重叠模方（略去 $a=0$），
是概率且 $\mathbb E x^4\le1,\ \mathbb E x=1-\epsilon$。
幂 $3/2,5/2$ 的一次切线及 Hölder 给第一式和第二式上界；
下界来自
$$
 x^{3/2}(1-x)+(1-x)+(x^4-1)/2
 =(1-x)[x^{3/2}+1-(1+x+x^2+x^3)/2]\ge0
$$
（分别比较 $x^{3/2}$ 与 $x^2$）。
再用 $1-2x^{3/2}+x^2=1-x+x(1-\sqrt{x})^2$ 及
$12x(1-\sqrt{x})^2\le x^4-4x+3$；后者约去 $(1-\sqrt{x})^2$
即由 $(1+\sqrt x)^2(x^2+2x+3)\ge4\sqrt x(2x+3)\ge8\sqrt6 x$ 得。
末行在完整双谱基逐项与 $d^4+3a^4-4a^3d$ 比较，
等点二阶、两端有限，求和至多 $4\epsilon$ 乘绝对常数。

另对 $X,Y\succeq0,\ 0\le w\le2$，
$\|X^wY^{2-w}-X^2\|_2\le\|X^2-Y^2\|_2$，
由标量幂夹在两个平方之间；故 $\|[X,Y]\|_2\le2\|X^2-Y^2\|_2$。
还有 $\|X-Y\|_4^4\le\|X^2-Y^2\|_2^2$：展开后用
$\operatorname{tr}XYXY\le\operatorname{tr}X^2Y^2$ 和
$\operatorname{tr}(X^3Y+XY^3)\ge2\operatorname{tr}X^2Y^2$。

设
$$
 L=1-\operatorname{tr}SF^3\ge0,\quad D_*=L+\epsilon_2,\quad
 D_1=\langle S^{3/2},CF^{3/2}\rangle,\qquad
 D_2=\langle S^{3/2},CT^{3/2}\rangle .
$$
对 $(A_0,D)=(E,S),(F,T)$ 分别以下标 $1,2$ 标记 (4) 的 $u_0,v_0$。
由 (3) 得
$$
 D_1=ku_1+(u_1-v_1)/r\ge k-e-\tfrac32 kr e,\qquad
 \langle E^{3/2},CT^{3/2}\rangle=ku_2+rl(u_2-v_2).
$$
同时更换两端的交叉差由 $W_0\succeq0$ 及 (4) 控制：
$$
 |\langle S^{3/2}-E^{3/2},C(T^{3/2}-F^{3/2})\rangle|
 \lesssim\sqrt{l\epsilon_1\epsilon_2}=e .
$$
所以
$$
 D_2=ku_2+O((1+kr)e),\qquad
 1-2u_2+\operatorname{tr}S^2T^2
 \le\tfrac43\epsilon_2+O(\sqrt{L\epsilon_2}).                       \tag{5}
$$
最后一步把 $(S^2-F^2)T^2$ 的迹拆为配 $F^2$（非正）和配 $T^2-F^2$，
应用 (4)。同理
$\|S^2-T^2\|_2^2+\|S-T\|_4^4\lesssim D_*$ 且
$0\le1-\operatorname{tr} S^2 T^2\lesssim D_*$；
后者展开前一个平方，再用 $1-\operatorname{tr} S^4\le4L$、
$1-\operatorname{tr} T^4\le4\epsilon_2$。

## 4. 三次配方与四次误差

写 $B_0=S^{1/2}T^{1/2},\ G=C-kB_0$。三种测试用精确平方恒等式
$$
 \begin{aligned}
 \|SC\|_2^2
 &=E_L+2kD_1-k^2(1-L), & E_L&=\|SC-kS^{1/2}F^{3/2}\|_2^2,\\
 \|CT\|_2^2
 &=E_R+2kD_2-k^2\operatorname{tr}S^3T, &
 E_R&=\|CT-kS^{3/2}T^{1/2}\|_2^2,\\
 \|S^{1/2}CT^{1/2}\|_2^2
 &=E_M+2kD_2-k^2\operatorname{tr}S^2T^2, &
 E_M&=\|S^{1/2}G T^{1/2}\|_2^2 .
 \end{aligned}                                                      \tag{6}
$$
这里 $\operatorname{tr}S^3 T\le1$。我们证明
$$
 \|C\|_4^4\le k^4+(9/8+o(1))lE_M+o(1)(E_L+l^2E_R)
              +O(k^4 D_*+k^3(1+kr)e).                              \tag{7}
$$

由正半定分块的收缩分解，$G=S^{1/2}U T^{1/2}$，$\|U\|_\infty\le\sqrt l+k$；
奇异时在支撑上取收缩，余下补零。展开 $\operatorname{tr}|G+kB_0|^4$。
常数项至多 $k^4$。纯 $G$ 项与三次项绝对值之和至多
$$
 ((\sqrt l+k)^2+4k(\sqrt l+k)) E_M=(1+o(1))l E_M.
$$
确实 $\operatorname{tr}G G^*G V^*$，$V=S^{1/2}U' T^{1/2}$，等于
$\operatorname{tr}(S^{1/2}G T^{1/2})U^*(S^{1/2}G T^{1/2})(U')^*$，
分别取 $U'=U,I$。

二次项绝对值至多 $O(k^2)(\|B_0^*G\|_2^2+\|G B_0^*\|_2^2)$。
第一平方把夹在两侧 $S^{1/2}$ 中间的 $T$ 写成 $S+(T-S)$，得到上界
$$
 \|SG\|_2^2+\|S-T\|_4\|G\|_4\|SG\|_2 ,
$$
因为 $\|S^{1/2}G\|_{8/3}^2=\|G^*SG\|_{4/3}\le\|G\|_4\|SG\|_2$。
另一项相同换为 $\|GT\|_2$。由 (6) 和 §3 的双谱幂比较，
$$
 \|SG\|_2^2+\|GT\|_2^2\lesssim E_L+E_R+k^2D_* :
$$
$SB_0=S^{3/2}T^{1/2}$ 与 $S^{1/2}F^{3/2}$ 皆距 $S^2$ 为
$O(\sqrt{D_*})$，而 $B_0 T=S^{1/2}T^{3/2}$ 同理。
先用 $2ab\le a^2+b^2$ 分出 $O(k^2)(\|SG\|_2^2+\|GT\|_2^2)$，
再以 $\|G\|_4^4\lesssim l E_M$ 控制
$O(k^2)\|S-T\|_4^2\|G\|_4^2$。因 $k^2=o(l^2)$，二次项合计至多
$o(1)(E_L+l^2 E_R)+l E_M/16+O(k^4 D_*)$。

一次项为 $4k^3\langle B_0 B_0^*B_0,G\rangle$，
$B_0B_0^*B_0=S^{1/2}T S T^{1/2}$。
换为 $S^{3/2}T^{3/2}$ 的代价至多
$O(k^3)\|[S,T]\|_2\sqrt{E_M}\le l E_M/16+O(k^6D_*/l)$。
余下配对恰为 $D_2-k\operatorname{tr}S^2T^2$，
由 (5) 其绝对值至多 $O(kD_*+(1+kr)e)$。
因 $k^6/l=O(k^4)$，合并即 (7)。

## 5. 对标量约束取谐均值

把 (5)–(7) 代回 (1) 相减。
三项平方余量可支付 (7) 的相应误差，因为
$1+\mu-(1-\mu)9/8>0$。第一行的净亏至多
$\mu(2ke+3k^2r e-k^2L)$；右端测试的净亏至多
$O(l^2)(k^2\epsilon_2+k(1+kr)e)$。
中项的净亏至多
$$
 (1+\mu)l\{\tfrac43 k^2\epsilon_2
         +O(k^2\sqrt{L\epsilon_2}+k(1+kr)e)\}.
$$
以 $\mu k^2 L$ 吸收 $O(lk^2\sqrt{L\epsilon_2}+k^4 L)$，
仅余 $O(l^2k^2\epsilon_2)$。因
$l\epsilon_2=e/r$、$k^2/l=o(1)$，得到对每条正正列均成立的标量式
$$
 \mathcal F(H_0)-\mathcal F(W_0)
 \le e_j(A k+B k^2/r_j+C_* k^2 r_j),\qquad
 A=2\mu+o(1),\quad B=\tfrac43(1+\mu)+o(1),\quad C_*=O(1)>0 .          \tag{8}
$$
所有误差取共同非负上界；即使 $r_j\to0,\infty$ 也不改变三项权重。
左端按 (2) 严格正且与所选规范无关。用 §2 的 $e_j$ 预算，
再用正权 $x_j y_j$ 的 Cauchy–Schwarz，
$$
 \begin{aligned}
 \mathcal F(H_0)-\mathcal F(W_0)
 &\le\delta\left(\sum_{\mathcal P}
 \frac{x_jy_j}{A k+B k^2/r_j+C_* k^2r_j}\right)^{-1}\\
 &\le\delta\,\frac{A k J+B k^2 R_{11}+C_* k^2 R_{22}}{J^2}
 \le (1/2+5/3+o(1))\delta .
 \end{aligned}
$$
末步用 $J\ge k(1+o(1))$；两端斜率直接由上下行平方质量结算。
这与 (2) 的 $(11/4-o(1))\delta$ 矛盾。证明仅排除指定三射线严格极值
的小谱比，不把极值的谱条件转嫁到未经最优化的原输入。
