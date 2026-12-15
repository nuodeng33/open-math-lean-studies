# R03：接触亏量到模谱核的二阶桥

**结论。** 对任意固定 $\delta_0>0$，存在 $\varepsilon(\delta_0)>0$，使 $3-\varepsilon(\delta_0)<p<3$ 时，[U43](U43-mass-curvature.md) 的三射线严格全局极大值和该文包含的 [U07](U07-two-column-curvature.md) 两列 $g=0$ 严格全局极大值，均不能同时满足
$$
 \lambda_{\min}(S)\ge\delta_0,\qquad S_{12}\ge\delta_0,
 \qquad \operatorname{tr} S^{p/2}=1 . \tag{1}
$$
只需 [U04](U04-three-column-curvature.md) 的上界接触、行质量及 $\mathcal D_q$ 那一侧曲率。不用列数上界，不假设总 Gram 满秩。不包括一般两列 $g\ne0$。小谱比或小交叉端点另议。经典证明，未 Lean。

沿用 U43 的 $s=p/2,\ q=s/(s-1)$，本文取 $5/2\le p<3$。记
$$
 X=Q/\gamma,\quad A=X^{s-1},\quad B=S^{s-1},\quad
 Y=X^{s/2},\quad T=S^{s/2},\quad P=\text{首行投影}.
$$
在相应空间上，$P$ 亦表示标量首轴投影或其张量扩张。于是
$$
 \operatorname{tr}Y^2=\operatorname{tr}T^2=1,\qquad
 \operatorname{tr}P Y^2=\operatorname{tr}P T^2,\qquad
 \Delta:=\mathcal C(A)-\mathcal C(B)>0,\qquad
 \mathcal D_q(A)\le\mathcal D_q(B). \tag{2}
$$
其中 $\mathcal C(A)=\operatorname{tr}PA(I-P)A^{q-1}$。下文常数仅依赖 $\delta_0$。

## 1. 不要求某一列占固定质量

写 $S=\begin{pmatrix}u&w\\w&v\end{pmatrix}$，各标量列 $(a_j,b_j)^T$。由 $T_{\rm orig}^*T_{\rm orig}$ 对两行作 Schatten $s$ 三角不等式，再按每行 Gram 的列分拆，得 $1<\gamma\le\operatorname{tr}S\le2$。记 $H=\gamma B,\ k=H_{12}$。按 [G04](G04-global-extremal-pencils.md) 的混合接触阵 $J_j$ 和交叉最优值 $f_j$，有
$$
 H-J_j=(f_j-k)
 \begin{pmatrix} r_j&-1\\-1&1/r_j\end{pmatrix},\qquad
 r_j=b_j/a_j,\quad f_j\ge k,\qquad
 \sum_{a_jb_j>0} a_j b_j(f_j-k)=\gamma\Delta .
$$
取 $\eta=\delta_0/4$（非空的 (1) 必有 $\delta_0<1$），所有 $r_j\notin[\eta,1/\eta]$ 的交叉质量之和至多 $\eta\operatorname{tr}S\le w/2$。因而至少一个混合列的比值在此区间且 $f_j-k\le 2\gamma\Delta/w$。这是按**交叉总质量**选择，不要求该列的 $a_j b_j$ 自身有下限。固定它后 $\|H-J_j\|_{\rm op}\lesssim\Delta$。

令 $M,N$ 为该列归一化的两行左 Gram，$\operatorname{tr}M^s=\operatorname{tr}N^s=1$。两行补零到同维，交叉最优迹范数可用酉矩阵实现；即使原列交叉取了另一种最优收缩也可另选此酉。再对第二行作相应酉基变换，所有 (2) 不变。令
$$
 D=M\oplus N,\quad L=S\otimes I,\quad X_0=D^{1/2} L D^{1/2}.
$$
由构造，$\operatorname{tr}A X_0=\operatorname{tr}J_j S\ge\gamma-O(\Delta)\ge 1-O(\Delta)$。

## 2. 带余量的 ALT 及平方根接近

给出所用插值以明确余量。写 $R=D^{s/2},\ Z=L^{s/2}$，则 $\|RZ\|_2^2=1$，下标 $2$ 表示 Hilbert–Schmidt 范数。对 $R^z Z^z$ 在两竖线 $\operatorname{Re}z=1/2,1$ 分别用 Schatten $4,2$ 范数，零核上取零。于 $z=1/s$ 得
$$
 \operatorname{tr}X_0^s
 =\|R^{1/s} Z^{1/s}\|_{2s}^{2s}
 \le (\operatorname{tr}RZRZ)^{s-1}
 \le 1-\tfrac{s-1}{2}\|[R,Z]\|_2^2 . \tag{3}
$$
第一步可直接对 $\operatorname{tr}|W|^{r'(1-z/2)}U^*R^z Z^z$ 用三线定理，$W=U|W|$ 为任意 Schatten $r'=2s/(2s-1)$ 单位对偶矩阵。边界范数至多 $\|R^{1/2}Z^{1/2}\|_4$ 和 $\|RZ\|_2$；第二步用 $\operatorname{tr}RZRZ=1-\|[R,Z]\|_2^2/2$。故这里无需援引一般的定量 ALT 等号定理。

由 Hölder 和第 1 节得 $1-\operatorname{tr} X_0^s\lesssim\Delta$。在 (1) 下 $T_{12}\gtrsim1$，所以 (3) 给
$$
 \|M^{s/2}-N^{s/2}\|_2^2\lesssim\Delta .
$$
又对任意 $U,V\succeq0$ 有
$$
 \|U^{s/2}-V^{s/2}\|_2^2
 \lesssim\operatorname{tr}[U^s-V^s-sV^{s-1}(U-V)] . \tag{4}
$$
在两谱基以重叠模方取权即归到标量，按比值齐次归一，比例 $1$ 用二阶展开，端点 $0,\infty$ 直接取极限，常数在本指数紧区间一致。取 $U=X_0,V=X$ 得 $\|X_0^{s/2}-Y\|_2^2\lesssim\Delta$。

再取 $V=S\otimes M$，则
$$
 \operatorname{tr}V^{s-1}X_0=u B_{11}
  +v B_{22}\operatorname{tr} M^{s-1}N
  +2w B_{12}\operatorname{tr}M^{s-1/2}N^{1/2}
  \ \ge\ 1-O(\Delta).
$$
这里对 $b=1,1/2$ 分别用
$0\le 1-\operatorname{tr} M^{s-b}N^b\lesssim\|M^{s/2}-N^{s/2}\|_2^2$，同样按两谱基把左侧写成加权算几差后比较，$1-b/s,b/s$ 一致远离零。故由 (4)，
$$
 Y_*=T\otimes Z_0,\qquad Z_0=M^{s/2},\qquad
 \operatorname{tr} Z_0^2=1,\qquad
 \|Y-Y_*\|_2^2\lesssim\Delta . \tag{5}
$$

## 3. 四个模谱分量和二次 Hermite 拟合

这里单独给出所需二阶估计，避免在零谱附近假设统一二阶 Fréchet 导数。设 $K(x,y)$ 为实对称二次齐次核，在非负象限连续、正象限光滑。记
$$
 \mathscr F_K(Y)=\sum_{i,j} K(y_i,y_j)|P_{ij}|^2
$$
（在 $Y$ 谱基中）。$Y_*$ 如 (5)，$T$ 的两个谱值 $t_a$ 都在固定正紧区间内。记 $E_a$ 为其谱投影，
$$
 D_{ab}= (E_a P E_b)\otimes I,\qquad r_{ab}=t_a/t_b,\qquad
 \sum D_{ab}=P,\qquad Y_*D_{ab}=r_{ab}D_{ab}Y_*.
$$
令 $V=Y-Y_*$，按两行分块，记实对称二阶阵 $N_{ij}=\operatorname{Re}\operatorname{tr} Z_0 V_{ij}$（这里重新使用字母 $N$）。若 $|K(x,y)|\le C_K(x^2+y^2)$ 且 $K(x,1)$ 在包含上述斜率的稍大正紧区间内 $C^2$ 范数至多 $C_K$，则
$$
 \mathscr F_K(Y)-\mathscr F_K(T)
   =d\mathscr F_K(T)[N]+O(C_K\|V\|_2^2),\qquad
 \|d\mathscr F_K(T)\|\lesssim C_K . \tag{6}
$$

证明：把 $|P_{ij}|^2$ 展成 $D_l,\ D_m$ 的十六组积，$l,m$ 各表一对下标。对每一组以一次多项式插值 $K(x,1)$ 于 $r_l,r_m$（重合用切线），齐次化为 $Q_{lm}(x,y)=a_{lm}xy+b_{lm}y^2$，两系数均 $O(C_K)$。则
$$
 |K(x,y)-Q_{lm}(x,y)|\lesssim C_K |x-r_l y|\,|x-r_m y| .
$$
斜率在正紧区间时为普通插值余项；远离该区间时直接按二次增长比较，包括 $y=0$。余项对 $i,j$ 求和，由 Cauchy 至多为常数乘
$$
 C_K\|YD_l-r_l D_lY\|_2\|YD_m-r_m D_mY\|_2
 \lesssim C_K\|V\|_2^2 .
$$
所剩为二次型
$\sum_{lm}\operatorname{tr}(a_{lm}D_m^*Y D_lY+b_{lm}D_m^*D_lY^2)$。
常数项正好是 $\mathscr F_K(Y_*)=\mathscr F_K(T)$。二次余项由 $\|D_l\|_{\rm op}\le1$ 直接控制；一次项中一个因子为 $T\otimes Z_0$，故取实部后只通过 $N$ 作用（所有标量二阶系数均实）。在标量二阶空间令 $Z_0=1$ 用同样估计，即见一次项正是右侧微分。这证明 (6)。

## 4. 三个一阶量与端点消失核

在 (6) 中取
$$
 \begin{aligned}
 K_C(x,y)&=\tfrac12(x^{2/q}-y^{2/q})(x^{2-2/q}-y^{2-2/q}),\\
 K_D(x,y)&=\tfrac12\left[q(x^2+y^2)
 -(x^{2/q}+y^{2/q})\frac{x^2-y^2}{x^{2/q}-y^{2/q}}\right].
 \end{aligned}
$$
按连续值计算。则 $\mathscr F_{K_C}(Y)=\mathcal C(A)$，
$\mathscr F_{K_D}(Y)=\mathcal D_q(A)$。当 $q=3$，直接因式分解得 $K_D=2K_C$。故对 $K=K_D-2K_C$，(6) 可取 $C_K\lesssim q-3$：对二次增长只需在 $y=1,\ 0\le x\le1$ 求 $q$ 导数，$x=0$ 处 $x^{2/q}\log x$ 连续取零，$x=1$ 处为光滑差商；在正紧区间上连同两个 $x$ 导数同样成立。

按 (2)、(5)、(6)，二阶方向 $N$ 在下列三个标量泛函于 $T$ 的微分下都只有 $O(\Delta)$：
$$
 \operatorname{tr} T^2,\qquad \operatorname{tr} P T^2,\qquad \mathscr F_{K_C}(T).
$$
前两项直接展开平方即可。三微分在实对称二阶阵上构成一致可逆系统。事实上，先由 $T\mapsto T^2$ 换元，此微分可逆。在 $T^2$ 上取坐标 $l=\operatorname{tr}T^2,\ b=((T^2)_{11}-(T^2)_{22})/l,\ u=2(T^2)_{12}/l$。令 $z=b^2+u^2$。则
$$
 \mathscr F_{K_C}(T)=\frac l4\frac{u^2}z\,c_q(z),
 \qquad c_q(z)=\frac{(1-r)(1-r^{q-1})}{1+r^q},\qquad
 r=\left(\frac{1-\sqrt z}{1+\sqrt z}\right)^{1/q}.
$$
在固定 $l,b$ 时对 $u$ 的导数严格正，因 $u>0,\ c_q'(z)>0$。由 (1) 紧性保证 $u$ 一致远离零，$z$ 一致远离 $0,1$，故逆一致有界。这给出 $\|N\|\lesssim\Delta$。

最后再次用 (6)，这次对端点消失核 $K_D-2K_C$，得到
$$
 \big|\mathcal D_q(A)-\mathcal D_q(B)-2\Delta\big|
               \lesssim (q-3)\Delta . \tag{7}
$$
因 $\Delta>0$，当 $q$ 充分接近 $3$，(7) 迫 $\mathcal D_q(A)>\mathcal D_q(B)$，与 (2) 矛盾，证明结论。

**边界。** 这里只用固定的非退化条件 (1)，未由此给出 $\varepsilon$ 的有效数值，也未把小谱比或交叉趋零的常数当作一致。
