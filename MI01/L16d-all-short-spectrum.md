# L16d：全部固定低指数的小谱三射线最坏点排除

**定理。** 固定任意 $3/2<p<2$。对任意两行有限输出维数，
允许任意有限列数与相容列宽的**未正则化下界全局最坏点** $T_0$，
若 $\|T_0\|_p<\|C_p(T_0)\|_p$，且有三个线性无关的原标量列外积，
则存在仅依赖 $p$ 的 $c_p>0$ 使
$$
                   \sigma_2(C_p(T_0))\ \ge\ c_p\,\sigma_1(C_p(T_0)).
$$
总 Gram 可奇异，梯度槽可负，原槽可零。特别，改变块尺寸或列数
不能产生固定该 $p$ 的上述最坏点且标量谱比趋零。
**这是极值必要条件**，不把任意给定输入的谱比带入最坏点，
不排除两射线或内区极值，也不声称阈值对 $p\uparrow2$ 一致。

本稿使用 [R05](R05-cancelled-kernel.md)、
[L16c](L16c-band-resolvent.md)（其中 (2) 使用 Heinävaara 的外部二维结论）
以及 [L05](L05-three-ray-lower-bound.md)。
不需要 [L16](L16-quartic-short-spectrum.md)、
[L16a](L16a-resolvent-tail.md) 的非线性估计或
[L16b](L16b-nonintegral-short-spectrum.md) 的指数限制。
下文给出接触段以明确全参数预算。经典证明，未 Lean。

## 1. 反证归一与接触

写 $t=p/(2-p)>3,\ K=t-1,\ m=t-2,\ q=2t/K$，固定
$$
 \mu=\eta=1/(8t),\qquad a=t-3+\mu .
$$
反设有上述极值，$b=(\sigma_2/\sigma_1)^{2-p}\to0$。
采用 L05 的 $\Sigma=C_p(T_0)C_p(T_0)^\top,\ Q=T_0T_0^*$，
$\|\Sigma\|_{p/2}=1,\ \|Q\|_{p/2}=\gamma<1$，
$H=\Sigma^{1/(t+1)},\ W=(Q/\gamma)^{1/(t+1)}$。
正半定锥上的反三角先对列 Gram，再对同列右 Gram 的两块给
$\gamma\ge\operatorname{tr}\Sigma=(1+b^{t+1})/(1+b^t)^{(t+1)/t}\to1$。
首特征单位向量交换行后第二分量 $v\in(0,1/\sqrt2]$，
R05 在 $T_1=t$ 保证 $v\le M b^{K/2}$。
记
$$
 h=H_{11},\quad H_0=H/h=\begin{pmatrix}1&k\\k&l\end{pmatrix},\qquad
 W_0=\gamma W/h=\begin{pmatrix}S&C\\C^*&lT\end{pmatrix},\qquad R=H_0^K .
$$
纯行支撑给 $\operatorname{tr} S^t,\operatorname{tr}T^t\le1$；
由二阶谱式有 $l\sim b,\ 0<k\lesssim l^{K/2},\
R_{11}\to1,\ R_{12}/k\to1,\ R_{22}=O(l^K)$。
依 L05 (7)–(8) 与 L16c (2)，
$$
 \delta=(\mathcal C(W)-\mathcal C(H))/h^t>0,\qquad
 \mathcal J(H_0)-\mathcal J(W_0)\ge (K-\mu)\gamma^t\delta,             \tag{1}
$$
因为 $\mathcal J=\mathcal D_t-(K-\mu)\mathcal C$ 齐次且 $\mathcal J(H_0)\ge0$。

$(x_j,y_j)^\top$ 表示 $h^{-K/2}H^{-1}C_p(T_0)$ 的列，外积和为 $R$。
在 $\mathcal P=\{j:x_j,y_j>0\}$ 有
$J=\sum_{\mathcal P}x_jy_j\ge R_{12}$（非零列不能两项都非正）。
由 L05 (5)–(7)，令 $e_j=(\gamma/h)\delta_jJ_{1j}J_{2j}$，
其中 $J_{ij}=\gamma h^{K/2}(x_j,y_j)_i$，则
$e_j\ge0,\ \sum_{\mathcal P}x_jy_j e_j\le\delta$。

固定任一该列，置 $e=e_j,\ r=y_j/x_j>0$。
补零并以两行各自左酉使其真实对偶形状为 $E^{K/2},F^{K/2}\succeq0$，
$\operatorname{tr}E^t=\operatorname{tr}F^t=1$。
全程对 $W_0$ 作同一块对角酉共轭。L05 (3) 在此列取等，微分后
$$
 \begin{aligned}
 \epsilon_1&=1-\operatorname{tr}S E^K=r e,\qquad
 \epsilon_2=1-\operatorname{tr}T F^K=e/(rl),\qquad
 \langle E^{K/2},C F^{K/2}\rangle=k+e,\\
 S E^{K/2}+rC F^{K/2}&=(1+rk)E^{K/2+1},\\
 lT F^{K/2}+r^{-1}C^*E^{K/2}&=(l+k/r)F^{K/2+1}.
 \end{aligned}                                                       \tag{2}
$$
这是同列的正正支撑；未沿原零槽直接对范数作微分。
以下所有 $O,o$ 对该选择及维数一致，可依赖固定 $t$。

## 2. 形状及锚的选择

若 $P_0,Q_0\succeq0,\ \operatorname{tr}P_0^t=1,\operatorname{tr}Q_0^t\le1$，
写 $\epsilon=1-\operatorname{tr}P_0^K Q_0$。有
$$
 \begin{aligned}
 &\|P_0^{t/2}-Q_0^{t/2}\|_2^2+
   \operatorname{tr}Q_0(P_0^{K/2}-Q_0^{K/2})^2+
     1-\operatorname{tr}Q_0^t\lesssim\epsilon,\\
 &0\le1-\operatorname{tr}P_0^{t-j}Q_0^j\le j\epsilon\quad(1\le j\le t).
 \end{aligned}                                                       \tag{3}
$$
首行用两谱基对比 $y^t+Kx^t-tx^K y$ 的双零及两端；
后者是 Hölder 及标量一次切线。
又 $\|X^d Y^{t/2-d}-X^{t/2}\|_2\le\|X^{t/2}-Y^{t/2}\|_2$
对 $0\le d\le t/2$ 成立，逐格比较即可。
设
$$
 L=1-\operatorname{tr}SF^K,\quad D_*=L+\epsilon_2,\quad
 D_1=\langle S^{K/2},C F^{K/2}\rangle,\qquad
 D_2=\langle S^{K/2},C T^{K/2}\rangle .
$$
则 L16c 的 $D_+\lesssim D_*$。由 (2)–(3)，
$$
 \begin{aligned}
 |D_1-k|&\lesssim (1+kr)e,\qquad D_1\ge k-(K/2)(1+kr)e,\\
 |D_2-k|&\lesssim k\epsilon_2+(1+kr)e .                              \tag{4}
 \end{aligned}
$$
确实 $D_1=ku+(u-w)/r$，
$u=\operatorname{tr}E^{K/2+1}S^{K/2},\ w=\operatorname{tr}E^{K/2}S^{K/2+1}$。
另一端 $\langle E^{K/2},C T^{K/2}\rangle$ 为相应的 $ku'+rl(u'-w')$，
用 $F,T$ 定义。两端同时替换的交叉差由 $W_0\succeq0$ 及 (3)
控制为 $O(\sqrt{l\epsilon_1\epsilon_2})=O(e)$。

现在选择唯一的标量截断。取 $0\le\phi\le1$，光滑且紧支于 $(0,\infty)$，
在足够大的闭区间 $[\epsilon_*,\epsilon_*^{-1}]$ 恒为一，使
$$
              z(1-\phi(z))^2\le \eta\,(z^t-tz+t-1)/t
              \quad\text{对所有 } z\ge0.                          \tag{5}
$$
这是可行的：$tz/(z^t-tz+t-1)$ 在零和无穷端都趋零。
选择只依赖 $t$，不依赖谱、行比、维数、$r$ 或 $e$。
取 L16c 的 $C_0,G=C-C_0$，即在 $S,T$ 的谱基上
$P_x C_0 Q_z=k x\phi(z/x)P_xQ_z$。零端取零。

长行作一次精确配方，定义
$$
 E_L=\|S^{m/2}C-k S^{1/2}F^{K/2}\|_2^2,\qquad
 A(C)=E_L+2kD_1-k^2(1-L).
$$
由 $\phi(1)=1$、双谱一阶比较和 (3)，
$$
 A(G)\lesssim E_L+k^2D_*,\qquad
 |\langle S^{K/2},G T^{K/2}\rangle|\lesssim kD_*+(1+kr)e .            \tag{6}
$$
说明第二式的二阶精度：$\langle S^{K/2},C_0 T^{K/2}\rangle/k$
逐格为 $x^{K/2+1} z^{K/2}\phi(z/x)$ 乘重叠模方。
在 $z=x$ 扣去 $x^t$ 与一次项 $c x^{t-1}(z-x)$ 后，
余量至多 $C|x^{t/2}-z^{t/2}|^2$，且
$|\operatorname{tr}S^{t-1}(T-S)|\lesssim D_+$。
首式只需
$\|S^{m/2}C_0/k-S^{t/2}\|_2\lesssim\sqrt D$，同样逐格成立。

## 3. 去除二次核的次低项

记 $y=lz,\ f_1(x,y)=f(x,y)-\mu x^m$，
$d(x,y)=f_1(x,y)-a x^{m-1}y$，对应二次型记 $\mathfrak f_1,\mathfrak d$。
由 $L_t$ 的显式谱式，在 $w\downarrow0$ 有
$$
       f(1,w)=\mu+a w+O(w^2)
$$
且余项经至多两次 $w\partial_w$ 仍为 $O(w^2)$；
这里只需 $t-1>2$。紧带的作用在于仅此小比值展开就足够。
有
$$
 \begin{aligned}
 \mathfrak d(C_0)&=k^2 d(1,l)+O(l^2k^2D_*),\\
 \tfrac12\,d\mathfrak d(C_0)[G]
 &=k d(1,l)\langle S^{K/2},G T^{K/2}\rangle
          +O(k l^{3/2}\sqrt{D_* N(G)}).                              \tag{7}
 \end{aligned}
$$
首式逐格对 $x^2\phi(z/x)^2 d(x,lz)$ 如 (6) 扣零次和一次项，
所有常数再带 $l^2$；远离带时只剩被扣的两项。第二式用
$$
 |x\phi(z/x)d(x,lz)-(xz)^{K/2}d(1,l)|
 \lesssim l^{3/2}\sqrt{y(x+y)^{m-1}}\,|x^{t/2}-z^{t/2}|.
$$
在带内 $z\asymp x$ 由等点消去及对数导；
带外 $y(x+y)^{m-1}\ge lz\,x^{m-1}$，
$(xz)^{K/2}/(\sqrt z\,x^{(m-1)/2})=x z^{m/2}$，
故亦成立。与 $G$ 作 Cauchy 即得 (7)。

依 L16c (2)，
$$
 \mathfrak f_1(G)+\mathcal R(G/(1+\omega))
 \ge [1-(1+\omega)^{-2}]\mathfrak f_1(G)
      +c(1+\omega)^{-2}N(G).
$$
因此 (7) 末项可用任意小倍 $N(G)$ 加 $O(k^2 l^3 D_*)$ 支付。
记 $B(C)=\sum x^{m-1}z\,\|P_x C Q_z\|_2^2$。
将 L16c (1)、(6)–(7) 代入 $\mathcal J(W_0)$，有
$$
 \begin{aligned}
 \mathcal J(W_0)\ge \ &
 \mu A(C)+a l\{B(C_0)+dB(C_0)[G]\}+k^2 d(1,l)+\mathcal R_0\\
 &\qquad -o(1)\{E_L+k^2lD_*+k(1+kr)e\}.
 \end{aligned}                                                      \tag{8}
$$
此处 $k^4=o(k^2l)$。特别并未直接将纯 $G$ 的非线性余项扔掉。

## 4. 混合项的形状成本可任意接近一

令
$$
 \mathcal U=\sum_{x,z>0} x^{m/2} z \phi(z/x)P_xQ_z,\qquad
 \mathcal E=S^{m/2} C-k S^{t/2}.
$$
直接展开得
$$
 \begin{aligned}
 B(C_0)+dB(C_0)[G]
 &= k^2\sum_{x,z>0} x^K z\,[2\phi(z/x)-\phi(z/x)^2]\|P_xQ_z\|_2^2
       +2k\langle\mathcal U,\mathcal E\rangle .                      \tag{9}
 \end{aligned}
$$
精确指数来自 $m+1=K$。因
$\|\mathcal U-S^{t/2}\|_2\lesssim\sqrt D$，
$\|\mathcal E\|_2\lesssim\sqrt{E_L}+k\sqrt L$，
可将配对的第一因子换为 $S^{1/2}F^{K/2}$，误差至多
$C\sqrt{D_*}(\sqrt{E_L}+k\sqrt L)$。
换后的配对为
$D_1-k\operatorname{tr} F^{K/2} S^{(t+1)/2}=O((1+kr)e+kL)$，
由 (3)–(4) 成立。

(9) 的第一项用 (5) 齐次化，除以 $k^2$ 后至少
$$
 \operatorname{tr} S^K T-\frac{\eta}{t}\operatorname{tr}
       (T^t-tS^K T+K S^t)
 \ \ge\ 1-(1+\eta)(1-\operatorname{tr} S^K T).
$$
这里使用两行 $t$ 次质量各自至多一，并包含零端极限。
最后
$$
 1-\operatorname{tr} S^K T
    \le\epsilon_2+O(L+\sqrt{L D_*}).                                \tag{10}
$$
证之，将 $\operatorname{tr}(F^K-S^K)T$ 分别配 $F$ 与 $T-F$。
前者由 (3) 为 $O(L)$。后者拆
$$
 S^K-F^K=S^{t/2-1}(S^{t/2}-F^{t/2})+
               (S^{t/2-1}-F^{t/2-1})F\,F^{t/2-1}.
$$
靠近 $T-F$ 的幂与其配成 HS 因子，范数为 $O(\sqrt{D_*})$，
其中 $(T-F)S^{t/2-1}$ 通过 $T-S$ 和 $S-F$ 分拆。
另一因子由 (3) 为 $O(\sqrt L)$，即得 (10)。
这一步仅用 $\eta>0$ 是预先固定的小常数；
若始终采用 $\phi(z)=\sqrt z$ 的旧锚，不能保证 (5) 有任意小的系数。

## 5. 标量结算

标量参考项**精确**为
$\mathcal J(H_0)=\mu k^2+a l k^2+k^2 d(1,l)+\mathcal R_0$。
按 (4)、(8)–(10) 相减，
正储备 $\mu E_L+\mu k^2 L$ 足以支付
$O(lk\sqrt{E_LD_*}+lk^2\sqrt{L D_*})$，仅余 $O(l^2 k^2 D_*)$。
其余 $O(lk^2L)$ 与小量也可吸收。用 $lk^2\epsilon_2=k^2e/r$，
得到对任一正正列成立的
$$
 \mathcal J(H_0)-\mathcal J(W_0)
 \le e_j\{(K\mu+o(1))k+((1+\eta)a+o(1))k^2/r_j+C_*k^2r_j\},
$$
其中 $C_*>0$ 可统一取大。不同列无需共享规范，左端是共同的酉不变量。
以 $x_j y_j$ 乘括号倒数求和，结合 $\sum_{\mathcal P}x_j y_j e_j\le\delta$，
Cauchy–Schwarz 给
$$
 \begin{aligned}
 \mathcal J(H_0)-\mathcal J(W_0)
 &\le\delta\frac{(K\mu+o(1))kJ+((1+\eta)a+o(1))k^2R_{11}
                        +C_* k^2 R_{22}}{J^2}\\
 &\le (K\mu+(1+\eta)a+o(1))\delta .
 \end{aligned}
$$
但由 $\mu=\eta=1/(8t)$，
$K\mu+(1+\eta)a+\mu=K-2+2K\mu+\mu^2<K$，
与 (1) 及 $\gamma\to1$ 矛盾。

这仅排除指定三射线严格最坏点的标量谱比退化。定理不要求
$C_p(T_0)$ 的各列皆为正，不把正对偶测试扩展至负槽；
也没有由极值谱比推出实际输入的无条件不等式。
