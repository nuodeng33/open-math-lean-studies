# R05：消一次小谱项，固定指数下的三射线近主谱线排除

**命题。** 固定任意有限 $T_1>3$，取 $3<t=p/(2-p)\le T_1$，即 $3/2<p\le 2T_1/(T_1+1)$。考虑固定任意有限两个输出维数、允许任意有限列数和相容列宽的未正则下界全局最坏点，假设严格违例且有三条线性无关的标量列外积。用 [R04c](R04c-weighted-polar-anchor.md) 的首谱归一记号，
$$
 r=\sigma_2(C_p(T))/\sigma_1(C_p(T)),\quad b=r^{2-p},\quad
 K=t-1,\quad \sigma=r^{p-1}=b^{K/2},\quad \tau=b^{t/2}=r^{p/2}.
$$
设首左单位向量 $h=(u,v)^\top$，换行使 $u\ge v>0$。则存在只依赖 $T_1$ 的 $b_0>0,\ C_0<\infty$ 使
$$
                 b\le b_0\quad\Longrightarrow\quad v<C_0\sigma.     \tag{1}
$$
特别，在任何这样的固定指数紧窗内，$r\to0$ 且 $v/\sigma\to\infty$ 的三射线严格极值序列不可能存在。这里 $v$ 可同时趋零；对实际输入不假设其谱邻域在取最坏点时保持。常数**不宣称**对 $p\uparrow2$ 一致。尚未排除 $v=O(\sigma)$ 的一般中间指数情形，也非两列结论。

关键是用 $\mathcal D_t-2\mathcal C$ 而非 $\mathcal D_t-(t-1)\mathcal C$：前者除以 $t-3$ 并以交换子计量后，常数项之外的首个小谱幂严格高于一。经典推导，未 Lean。

## 1. 带权锚适用的精确范围

记 $w=(v,-u)^\top$，沿用 R04c 的
$$
 S=hh^\top+\tau^2ww^\top,\quad H=S^{1/t},\quad
 P=(TT^*)^{p/2}/\lambda,\quad W=P^{1/t},
 \qquad \lambda=\|T\|_p^p/\|C_p(T)\|_p^p.
$$
取 $\Pi$ 为短行投影，$\mathcal C(A)=\operatorname{tr}\Pi A(I-\Pi)A^K$。由 [L05](L05-three-ray-lower-bound.md) (7)–(8)，
$$
 \Delta=\mathcal C(W)-\mathcal C(H)>0,\qquad
                      \mathcal D_t(W)\le\mathcal D_t(H).            \tag{2}
$$
按首谱而非迹一归一，两侧同乘 $1+\tau^2$，方向不变。

本稿只用 R04c §§1–2 的 $v\ge C_*\sigma$ 段。其原范围 $3\le t\le4$ 可以扩大到 $3\le t\le T_1$，常数允许依赖 $T_1$。细节如下：

* 在 [L12](L12-polar-stability.md) 和 R04c §1 中，$\alpha=1/t\in[1/T_1,1/3]$，$q=2/(1-\alpha)$ 属于 $(2,\infty)$ 的紧子集。双谱基标量比较的幂在端点不跨零（尤其 $1-2\alpha\ge1/3$），归一到谱和为一，在相等处的二阶系数连续且用于下界者一致正。$\sin(\pi\alpha)$ 及 $\int z^\alpha/(1+z)^2\,dz$ 均有依赖于 $T_1$ 的正下界和有限上界，相关核 $\sinh(\alpha x)/(\alpha\sinh x)$ 在无穷端为 $O_{T_1}(\exp(-2|x|/3))$。R04c (3)–(4) 的零谱及 $v^2$ 相位权不依赖指数。
* [L12a](L12a-near-rank-one-contacts.md) 的 (1)–(5) 只用 $0<\alpha\le1/3$、上述标量比较及 [L11](L11-polar-coherence-window.md) 相干不等式。R04c §2 的 $\alpha\delta\le4\sigma^2\ell_i$ 现给 $\delta\le4T_1\sigma^2\ell_i$，故 $m=\tau^2+\delta\lesssim_{T_1}\tau^2$，$m/v^2\lesssim_{T_1} b/C_*^2$ 仍可吸收。最后的横向误差系数至多 $C_{T_1}((\sigma/v)^2+(\sigma/v)\sqrt b)$。先取 $C_*=C_*(T_1)$ 大，再取 $b$ 小即可。这里没有使用依赖主方向一致离轴的 L12a §§3–5。

因此在该范围按同一行酉规范，令 $U=\sqrt P,\ T_0=\sqrt S,\ V=U-T_0\otimes Z$，其中 $Z\succeq0,\operatorname{tr}Z^2=1$ 取自 R04c。除 (1) 型锚外保留 R04c (5)–(6) 的横向质量，得
$$
 \|V\|_2^2\lesssim L,\qquad
 0\le\delta:=\operatorname{tr}(w^\top P w)-\tau^2\lesssim L,\qquad
                       L=\frac{\sigma^2}{v^2}\Delta .               \tag{3}
$$
下文隐常数只依赖 $T_1$。 $\|\cdot\|_2$ 是 Hilbert–Schmidt 范数。

## 2. 三个一次矩不损失小谱幂

用 $h,w$ 基下标表示二阶分块，$N_{ij}=\operatorname{Re\,tr}Z V_{ij}$。
因 $\operatorname{tr}P=1+\tau^2$，由 (3) 展开 $U^2$ 的两个对角块即有
$$
                |N_{hh}|\lesssim L,\qquad \tau |N_{ww}|\lesssim L .
$$
由短行质量 $\operatorname{tr}\Pi P=\operatorname{tr}\Pi S$，同样展开可得
$$
 2v^2N_{hh}+2u^2\tau N_{ww}-2uv(1+\tau)N_{hw}=O(L),
 \qquad v|N_{hw}|\lesssim L .                                    \tag{4}
$$
于是原行基下
$N_{12}=uv(N_{hh}-N_{ww})+(v^2-u^2)N_{hw}$，并且
$$
 \left|\tfrac12\|[U,\Pi]\|_2^2-\tfrac12\|[T_0,\Pi]\|_2^2\right|
 \le 2uv(1-\tau)|N_{12}|+\|V\|_2^2
 \lesssim L+\frac{v^2L}{\tau}
 \le C\big[L+\sqrt b\,\Delta\big] .                               \tag{5}
$$
最后用 $\sigma^2/\tau=b^{t/2-1}\le\sqrt b$。这一步需要 (3) 的真实横向质量，不能只靠距离平方估计一次变分。

## 3. 交换子核与极宽谱比

设 $e=t-3$。对 $0<z<1$，令 $x=z^{2/t}$，定义
$$
 f(z)=1+\frac{2}{(1-z)^2}
      \left[z-x^2\frac{1-x^{e}}{e(1-x)}\right].
$$
以 $f(1/z)=f(z)$ 延拓，端点取连续值。对半正定 $Y$，在其谱基中写
$\mathscr F_f(Y)=\frac12\sum_{ij}f(y_i/y_j)|[Y,\Pi]_{ij}|^2$，双零项取零。与 [L15](L15-degenerate-hermite.md) §1 同样逐谱对计算，
$$
 \mathscr F_f(U)=\frac{\mathcal D_t(W)-2\mathcal C(W)}{t-3},
 \qquad
 \mathscr F_f(T_0)=\frac{\mathcal D_t(H)-2\mathcal C(H)}{t-3}.         \tag{6}
$$
实质为 $L_t(1,x)-2(1-x)(1-x^K)=e(1+x^t)-2x^2(1-x^e)/(1-x)$。

有如下统一估计，$\rho=3/t\in[3/T_1,1)$：
$$
 |f(z)-1|+z|f'(z)|+z^2|f''(z)|\lesssim z^\rho
                                \qquad (0<z\le1).                  \tag{7}
$$
在 $x\le1/2$ 时用 $(1-x^e)/e=\int_0^{-\log x}\exp(-ey)\,dy$；它与前两个对数导数皆受 $C(1+|\log x|)$ 控制，而 $x^2(1+|\log x|)\lesssim x^{3/2}$、$z=x^{t/2}\le x^{3/2}$。在 $x\ge1/2$ 的紧段，方括号在 $x=1$ 二阶消失：令 $x=\exp(-2y)$，则方括号是 $z[1-\sinh(ey)/(e\sinh y)]$，合流后光滑且包含 $e=0$ 的极限。这也处理 $t$ 极靠近 $3$ 而 $x$ 极靠近零的联合情形；不存在固定最小非零谱比假设。

## 4. 只需两个混合方向的插值

记 $f_0=f(\tau)$。仿 L15 (4)，由 (7) 得对 $x,y\ge0$，
$$
 \begin{aligned}
 |f(x/y)-f_0|\,y&\lesssim(\tau^\rho/\tau)|x-\tau y|,\\
 |(f(x/y)-f_0)y^2-f'(\tau)y(x-\tau y)|
            &\lesssim(\tau^\rho/\tau^2)|x-\tau y|^2,\\
 |f(x/y)-f_0|\,xy&\lesssim(\tau^\rho/\tau^2)|x-\tau y||y-\tau x| .
 \end{aligned}                                                     \tag{8}
$$
当 $x/y\in[\tau/2,2\tau]$ 前两式来自 Taylor，区间外用 $\rho\le1$ 与有界性，第三式按 $x\le y$ 或交换两者用首式。零谱直接取极限。关键是 $\tau^\rho=b^{3/2}$。

令 $D=ww^\top\Pi hh^\top\otimes I=-uv\,wh^\top\otimes I$，$J=[U,\Pi]$，
$$
 J_0=(1-\tau)(UD^*-DU),\qquad B=UD-\tau DU=VD-\tau DV .
$$
则 $\|J-J_0\|_2^2\lesssim L$，$\|B\|_2^2\lesssim v^2L=\sigma^2\Delta$。在 $U$ 谱基中记 $\mathcal M$ 为按项乘 $f(y_i/y_j)-f_0$。由 (8) 首行，
$$
 \|\mathcal M J_0\|_2^2
       \lesssim \tau^{2\rho-2}\sigma^2\Delta=b^2\Delta .
$$
故交叉余项为 $O(b\sqrt{L\Delta})$，纯 $J-J_0$ 二次项为 $O(L)$。再由 (8) 末两行展开 $DU$ 及其伴随（L15 (5) 的同一双谱基代数）得
$$
 \tfrac12\langle J_0,\mathcal M J_0\rangle
      =(1-\tau)^2 f'(\tau)\operatorname{Re}\langle D(T_0\otimes Z),B\rangle
              +O(\sqrt b\,\Delta).
$$
确切地，两自项的插值误差和交叉项由
$C\tau^{\rho-2}\|B\|_2^2\lesssim b^{1/2}\Delta$ 控制；$DU$ 换成 $D(T_0\otimes Z)$ 的代价至多 $C\tau^{\rho-1}v^2 L$。而一次项内积恰为
$$
 (uv)^2(N_{ww}-\tau N_{hh}),
$$
故由 (4) 连同其前两式，乘 $f'(\tau)$ 后也至多 $C\tau^{\rho-2}v^2L\lesssim\sqrt b\,\Delta$。

最后 $\mathscr F_f(U)=f_0\|J\|_2^2/2+\langle J,\mathcal M J\rangle/2$，参考端精确为 $f_0\|[T_0,\Pi]\|_2^2/2$。由 (5)–(8) 可得
$$
 \left|\mathcal D_t(W)-\mathcal D_t(H)-2\Delta\right|
      \le C_{T_1}(t-3)\left[(\sigma/v)^2+\sqrt b\right]\Delta .      \tag{9}
$$
先取 $C_0\ge C_*$ 大、再取 $b_0$ 小，使右边严格小于 $2\Delta$。与 (2) 矛盾，故 (1) 成立。

**边界。** 本稿没有使用两列对偶或 Opposite；没有在 $\sigma/v$ 有固定正下界的其他区域将 (9) 误读为排除，也未证明指数上端 $p\to2$ 的统一常数。
