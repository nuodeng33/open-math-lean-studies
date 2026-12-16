# U63：割线质量相消与上界伸缩的半幂比较，$4<q\le8$

**定理。** 设 $P$ 是有限维两行分解的行投影（标量侧取对应的一维坐标），$A\succeq0$，$H$ 是二阶正定阵，$H_{12}\ne0$。记 $s=q/(q-1),\ D_x=\sqrt{x}P+I-P$。若
$$
 \operatorname{tr}(D_x A^{q-1}D_x)^s\le
 \operatorname{tr}(D_x H^{q-1}D_x)^s\quad(x>0),\qquad
 \operatorname{tr}A^q=\operatorname{tr}H^q ,
$$
则当 $4<q\le8$，
$$
 \mathcal W_{q/2}(A)\ge\mathcal W_{q/2}(H),\qquad
 \mathcal W_b(R)=\operatorname{tr}P R^b(I-P)R^{q-b}.
 \tag{1}
$$
等号必有 $\mathcal W_b(A)=\mathcal W_b(H)$ 对每个 $0<b<q$。这是 [R10](R10-continuous-upper-wy.md) 的延拓。原 Stieltjes 表示的连续部分已变负，这里使用另一种**正**混合。经典证明附[精确整数证书](check_U63.py)，未作 Lean 验证。

**并非** $p=2q/(q-1)$ 上界本身：$q>4$ 时 [U51](U51-wigner-yanase-support.md) 的相切下界不能照搬；特别是 [L19](L19-two-channel-support.md) 的三分幂核需要 $\mathcal W_{q/3}$，不是 (1)。

## 1. 配对接口

归一至 $\lambda_{\max}(H)=1$，记
$$
 m=2-2/q,\quad \kappa=2m\in(3,7/2],\quad Y=A^{q/2},\quad
 Y_0=H^{q/2},\qquad \operatorname{spec}(Y_0)=\{1,r=t^2\},\quad0<t<1.
$$
换行可令第一行在 $1$ 的谱权 $w\in(0,1/2]$；两行均值 $u=w+(1-w)r,\ v=1+r-u$。
按 [U57 §§1–4](U57-paired-Schur-potentials.md) 和 [R10 §1](R10-continuous-upper-wy.md)，任一行在 $1$ 的权 $\omega\in\{w,1-w\}$，对 $L>1>y>t$ 或 $1>L>t>y>0$ 且
$$
 \omega=\frac{t^\kappa(L^\kappa-1)(1-y^\kappa)}
 {(1-t^\kappa)(L^\kappa y^\kappa-t^\kappa)}
$$
可取关于谱权凸、关于谱变量二次齐次的势，其变分为
$$
 f=|(L^\kappa-1)(L^\kappa-t^\kappa)|g_L+
    |(1-y^\kappa)(y^\kappa-t^\kappa)|g_y,\quad
 g_j(x)=x^m\,\frac{x^{2-m}-j^{2(2-m)}}{x^m-j^{2m}}.               \tag{2}
$$
这些接口只用 $1<s<2,\ ms=2$ 和两谱点；包括奇异 $Y$ 的固定支撑求导及零行。沿用 R10 的 $p_1=f'(1),p_r=f'(r),q_f,\Pi_{f,a}$，其中亦可写成
$$
 q_f=-[r,r,1,1]f,\qquad
 \Pi_{f,a}(x)=(x-r)^2(x-1)^2\Big([x,r,r,1,1]f-\frac{q_f}{x+a}\Big)
$$
（节点合流取连续值）。只须两行各选 (2) 和正移位 $a,b$，使 $ab\le uv$，每行均有
$$
 p_r>r p_1,\quad q_f>0,\quad \Pi_{f,a}(x)>0
      \quad\text{对 }x\ge0,\ x\notin\{r,1\}                         \tag{3}
$$
（另一行以 $b$ 代 $a$）。移位可以向上放宽。此时 U57 (7) 推出 (1)。若 (1) 取等，按 R10 §5，每个 $PYP$ 正谱基向量在 $Y$ 上仅耦合同谱或谱比 $r$ 的点，零端方向不耦合；故 $\mathcal W_b/\mathcal W_{q/2}$ 逐非零谱对与标量侧相同，得所称等号结论。

## 2. 两个极点共担正质量

令 $x=z^2>0,\ v_*=\log(z/j)$。同 R10，
$$
 g_j(x)=x j^{2-2m}\Phi_m(2\cosh v_*),\qquad
 \Phi_m(2\cosh v)=\frac{\sinh((2-m)v)}{\sinh(mv)}.
$$
$\Phi_m(s_*)$ 在主支 $v=\operatorname{arcosh}(s_*/2)$ 是偶商，$v=0$ 可去；$|\Im v|<\pi$ 中的非零分母零点仅 $\pm i\pi/m$，对应同一简单极点 $-\xi=2\cos(\pi/m),\ 0<\xi<1$，留数 $R=2\sin(\pi/m)\sin((2-m)\pi/m)/m>0$。但这次
$$
 \Im\Phi_m(-\chi+i0)=
 \frac{-\sin(m\pi)\cos(m\pi)\sinh(2v)}{|\sinh(m(v+i\pi))|^2}
 >0,\qquad \chi=2\cosh v>2.
$$
割线端点 $-2$ 有界，复无穷端 $O(|s_*|^{2-2m})$，此处 $2-2m<-1$。故割线 Cauchy 积分给
$$
 \Phi_m(s_*)=\frac R{s_*+\xi}-\int_{2}^\infty\frac{d\nu(\chi)}{s_*+\chi},
 \qquad d\nu(\chi)=\pi^{-1}\Im\Phi_m(-\chi+i0)\,d\chi>0.
$$
$\nu$ 有限；乘 $s_*$ 再令 $s_*\to+\infty$ 得 $\int d\nu=R$。**先配对再逐核估计**，得
$$
 g_j(z^2)=j^{4-\kappa}\int_2^\infty (\chi-\xi)G_j(z^2)\,d\nu(\chi),\quad
 G_j(z^2)=\frac{z^4}{d_j(z)},\qquad
 d_j(z)=(z^2+\xi jz+j^2)(z^2+\chi jz+j^2).
 \tag{4}
$$
正紧 $x$ 上 $(\chi-\xi)G_j$ 和一阶导一致有界，零点取零，故 (3) 可逐核验证。直接微分，
$$
 G_j'(z^2)/z^2=\frac1{2d_j(z)}
 \sum_{c\in\{\xi,\chi\}}\frac{cjz+2j^2}{z^2+cjz+j^2}
$$
严格正且严格递减，已经给出第一条。注意两个 $j$ 使用同一个 $\chi$ 和同一测度；单核并非另一个可用势。

## 3. 两个参数图

以下只需对 $G_L+\rho_\kappa G_y$ 证 (3)，其中
$$
 \rho_\kappa=\frac{|(1-y^\kappa)(y^\kappa-t^\kappa)|y^{4-\kappa}}
 {|(L^\kappa-1)(L^\kappa-t^\kappa)|L^{4-\kappa}} .
$$
记 $F(x)=-\log x/(\exp(-\kappa\log x)-1)$，$F(1)=1/\kappa$。如 R10 §3，$F(e^{-s_0})$ 在 $s_0\ge0$ 凸减，斜率在 $[-1/2,0]$。

**图 A。** 取 $a=2/5,\ L=11/10$，对任意行由 $y=t,1$ 的两端值取得所需权。此时
$$
 \rho_\kappa=
 \left(\frac yL\right)^4
 \frac{(1-y^\kappa)(1-(t/y)^\kappa)}{(L^\kappa-1)(1-(t/L)^\kappa)}
 \le \rho_3.
$$
事实上 $F(y)+F(t/y)\le F(1)+F(t)$ 由凸性，$F(1)-F(1/L)$ 和 $F(t)-F(t/L)$ 各不超过 $\frac12\log L$；故上式对数关于 $\kappa$ 的导数非正。若 $uv\ge4/25$，两行均用 A。否则第一行用 A，第二行用 B，移位取 $b=5uv/2$。

**图 B。** 写 $L=X^2,\ n=Y'^2,\ t=25n L^2/36,\ y=nt$，其中 $0<X<7/8,\ 0<Y'<1$。令 $d=7/2$。第二行权为 $1-w$ 等价于
$$
 w=w_\kappa=\frac{(L^\kappa-t^\kappa)(1-n^\kappa)}
                  {(1-(Ln)^\kappa)(1-t^\kappa)},\qquad
 \rho_\kappa=(t/L)^4 n^{4-\kappa}
    \frac{(1-y^\kappa)(1-n^\kappa)}{(1-L^\kappa)(1-(t/L)^\kappa)} .
$$
于是 $w_\kappa\ge w_d,\ \rho_\kappa\le\rho_d$。前者按 R10 §3 用两次斜率界；后者的对数导数为
$F(y)-F(L)+F(n)-\log n-F(t/L)$，与 R10 完全相同（幂 $4$ 代 $3$ 只差与 $\kappa$ 无关的因子），故非负。

为证覆盖，固定 $t<2/5$，令 $L$ 从 $(6/5)\sqrt t$ 增至 $L_0=49/64$，$n=36t/(25L^2)$，起点 $w_\kappa=0$。终点 $w_d=B_1/C_1$，其中
$$
 B_1=(L_0^d-t^d)(1-n^d),\qquad C_1=(1-(L_0 n)^d)(1-t^d).
$$
此时 $0<w_d\le L_0^d<1/2$，且
$$
 25\,[t^2 C_1^2+B_1(C_1-B_1)(1-t^2)^2]-4C_1^2>0.                 \tag{5}
$$
故由 $uv<4/25$ 知 $w<w_d$；连续性给开域内所需的 $L$。对选中的参数，实际移位
$$
 b\ge b_*=\frac52\,[\,t^2+L^d(1-L^d)(1-n^2)\,].                  \tag{6}
$$
因为 $w_d\le w\le1/2$，而 $w_d\le L^d$，又
$$
 (1-(25nL_0/36)^d)(1-n^d)(1-(25nL_0^2/36)^2)^2
   \ \ge\ 1-n^2 .                                                 \tag{7}
$$
以 $L$ 替 $L_0$ 只会增大左侧，再由 $w_d\ge(L^d-t^d)(1-n^d)$ 即得 (6)。两个单变量不等式 (5)、(7) 由下一节精确核验。

## 4. 整数证书

运行 <code>python3 -BI check_U63.py</code>，Python 3、SymPy、NumPy，断言开启。只作整数或有理数运算，NumPy 张量用 object 精度；耗时打印不参与判定。

* <code>endpoints</code> 对 (5) 在 $0\le\sqrt t\le19/30$（覆盖所需范围且 $(6/5)(19/30)<L_0$），对 (7) 在 $0\le\sqrt n\le1$ 作单变量正射影变换。前者系数全正，后者非负。
* 图 A 置 $X=t/y,\ Y'=y$；图 B 用上节 $X,Y'$。各图分别验权为零和上界 $\rho_3,\rho_d$ 两个端点，移位取 $2/5,b_*$。有理响应的分母在内域严格正；线性夹逼即可恢复真实的 $\rho_\kappa$。
* <code>temp</code> 以 $T_j=2(1+t)^3d_j(1)^2d_j(t)^2$ 乘 $q_{G_j}$，以 $T_jd_j(z)$ 乘
$$
 (z^2+a)\Pi_{G_j,a}(z^2)/[(z-1)^2(z-t)^2].
$$
双零用整除检验，后式是移位 $a$ 的仿射函数。混合两极时分别乘另一极的对应分母（共同因子 $2(1+t)^3$ 略去），再清移位和权的正分母。脚本用打包的整数指数做稀疏乘法，逐次断言各维最大次数和无进位。
* 对 $\chi-2$ 的每次系数，图 B 先代 $z=X^4 Z$，图 A 取 $z=Z$；除去公共正单项式 $X^j Y'^k$。对变量 $X,Y',\xi$ 各以 $v\mapsto h v/(1+v)$ 代换并乘 $(1+v)^N$ 清分母，$N$ 为该变量次数，$h$ 为所给上端。这是正半轴至开区间的一一变换。高次数用等价的前缀相加实现：第 $i$ 轮同时把原系数 $0,\ldots,i-1$ 加到 $1,\ldots,i$；第 $j$ 个输入最终在 $k\ge j$ 处的系数为 $\binom{N-j}{k-j}$（先乘 $h^j$ 并清正分母）。最后对每个 $Z$ 多项式单独乘 $(1+Z)^k$ 直到系数非负。$\chi-2$ 零次片在 $Z=0$ 的至少一个系数严格正，给出 (3) 的严格性。

由 (3) 得 (1)。所有参数均按开域严格值使用，无需假设矩阵维数或谱比有统一界；$A$ 的零谱点已由 $Z=0$ 包括。

本次实跑图 A、B 的两条核（零权及权上界）与两个目标共八组，初始射影系数共 **9,407,968** 项，所需 $k$ 最大为 17，所有组均通过。
