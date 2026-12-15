# U58：成对 Schur 势的稳定性与 $8/3$ 的双侧开邻域

**定理。** 存在绝对常数 $\varepsilon>0$，使每个
$|p-8/3|<\varepsilon$ 和任意相容有限复矩形块组成的两块行、任意有限块列表 $T$ 都满足
$$
                          \|T\|_p\le\|C_p(T)\|_p .
$$
这是非有效邻域，不给数值宽度，不声称与 $3$ 的邻域连通。经典证明及有理证书，未 Lean。本稿不改动 [U57](U57-paired-Schur-potentials.md) 的独立单点证明。主要区别是：内域严格号通过合流检验升级成二点谱误差；用三次消元式把它传给模谱对，避免把 $q=4$ 的恒等式直接外推。

## 1. 极值和唯一需要的标量紧性

取 $q=p/(p-2),\ s=p/2=q/(q-1),\ m=2/s,\ \kappa=q-1$。反设有 $q\to4$ 的严格违例。每项固定两个有限输出维数，允许任意列数和相容列宽，取 [G04](G04-global-extremal-pencils.md) 的全局极值 $\gamma>1$，依其 §1 已消到至多三个独立标量外积。记
$$
 V=C_p(T),\quad Q=TT^*,\quad S=VV^T,\quad \|S\|_s=1,\quad
 A=(Q/\gamma)^{1/\kappa},\quad H=S^{1/\kappa},\quad Z=A/\gamma .
$$
则 $\gamma=\|Q\|_s$。如 U57 §6，$S\succ0,\ S_{12}>0$。有
$$
  \lambda_{\min}(S)\gtrsim 1.                                       \tag{1}
$$
这里和以下可只要求在所取序列上统一。否则只在标量 $S$ 上取秩一极限。若一行消失，由 [R03a](R03a-uniform-mismatch.md) §1 的一致短行比较排除；否则首左谱向量两分量一致离零，由该文 §2 的一致主谱邻域排除。两处均在 $5/2\le p\le3$，允许任意列数，适合当前序列。未假定 $S_{12}$ 一致离零，也未固定块维数。

记 $Y=A^{q/2},Y_0=H^{q/2}$。按 U57 的方式归一 $A,H$ 同除 $\lambda_{\max}(H)$ **只用于第 2–4 节的同次比较**。此时 $Y_0$ 的特征值为 $1,r$，$r=t^2$，由 (1) 有 $t\in[t_0,1)$，其中 $t_0>0$ 固定。仍可交换两行使 $Y_0$ 第一轴在 $1$ 处的权 $w\in(0,1/2]$。对于 $R=A,H$ 记
$\mathcal W(R)=\|P R^{q/2}(I-P)\|_2^2$，$P$ 是第一行投影。全局极值给出
$$
 \operatorname{tr}(D_x Y^m D_x)^s\le\operatorname{tr}(D_x Y_0^m D_x)^s
 \quad (x>0),\qquad \operatorname{tr}Y^2=\operatorname{tr}Y_0^2,\qquad
 D_x=\sqrt{x}P+I-P .                                                 \tag{2}
$$

## 2. 保留双节点余量，含合流及小角

令 $u=w+(1-w)r,\ v=1+r-u$。在第一行对角化 $P Y P$，特征值记 $u_i$，单位特征向量对 $Y$ 的谱分布记 $\nu_i$；置 $\xi_i=u_i/u$。对 $|q-4|$ 充分小（可依赖 $t_0$），我们证明
$$
 \boxed{\quad
 \sum_i\int\left(\frac{(x-\xi_i)(x-r\xi_i)}{x+\xi_i}\right)^2d\nu_i(x)
        \ \lesssim\ \mathcal W(A)-\mathcal W(H).\quad}                \tag{3}
$$
$0/0$ 记零，$u_i=0$ 时该分布必为 $\delta_0$。两行可交换。

### 2.1 同一双侧势

U57 §§2–4 逐步适用于 (2)：用 $x^m$ 代 $x^{3/2}$、$s=2/m$，于是 $V_c$ 对谱变量仍为二次齐次。对 $c>-1,\ c\ne0$，同样消去一次项得到 U57 (3)，所需积分收敛因 $1<s<2$。在 U57 (4) 把 $L^3,y^3,t^3$ 分别换成 $L^{2m},y^{2m},t^{2m}$，系数 $\alpha,\beta$ 同换；一阶变分中的单极函数改为
$$
 g_j(x)=\frac{x^m(x^{2-m}-j^{2(2-m)})}{x^m-j^{2m}} .
$$
这是相同一次差商积分，$x=j^2$ 连续延拓。Schur 亏量完全不改，因作用在 $Y$ 而非 $Y^m$ 上。U57 §4 的 $q_0,F_1,F_2,E,\Pi,\theta,\mu,\lambda$ 均用新变分 $f=\alpha g_L+\beta g_y$ 定义，同样推得 U57 (7)。在此推导前提只是 $q_0>0$ 和 $\Pi\ge0$。

### 2.2 两图闭边界的逐项检查

若 $uv\ge4/25$，两行选图 A；否则第一行选 A，第二行选 B。移位仍为 A 的 $2/5$ 以及 B 的 $5uv/2$。图 A 固定 $L=11/10$，$t<y<1$ 由新的 (4) 选取，端点权仍为 $1,0$。图 B 为避免记号冲突，用 $j_0$ 表示 U57 (8) 的 $m$：
$$
 L=(17/20)X',\quad j_0=Y',\quad t=\tfrac23 j_0 L^2,\quad y=j_0t,\qquad
 w=\frac{(L^{2m}-t^{2m})(1-j_0^{2m})}
         {(1-L^{2m}j_0^{2m})(1-t^{2m})}.
$$
仍有 $t<2/5,\ w<1/5$。固定 $t$ 在 $L\in[\sqrt{3t/2},17/20]$ 用介值定理，右端的 $w>1/5$ 在 $m=3/2$ 有 U57 的统一严格裕量，按 $0\le t\le2/5$ 上的连续性在邻近 $m$ 保留。故可严格在内部选参。

以下均在 $t\ge t_0$ 上。图 A 的闭包允许 $y=t,1$ 和 $t=1$。图 B 的 $X',Y'$ 一致离零，闭包可取两个上端点（此图 $t\le(2/3)(17/20)^2<1$）。两图的 $L,y$ 均有正下界。断言
$$
 q_0\asymp1,\quad
 \Pi(x)\ \ge c_*\frac{(x-1)^2(x-r)^2}{(1+x)^2}\quad (x\ge0),
 \qquad c_*>0.                                                       \tag{4}
$$
先在 $m=3/2$ 检验。在 U57 的多项式正象限证书中，取变量为零即保留常数端面，取原变量为一即保留变换后的最高次数端面。附 [check_U58.py](check_U58.py) 直接调用已冻结的 U57 证书，检验以下端面每个多项式全部系数非负、至少一项严格正：

* 图 A 对任意 $0<t<1$，取 $Y'=0,1$；
* 图 B 对 $0<X',Y'<1$ 另取 $Y'=1$、$X'=1$，以及两者同为一。

因此这些端面除去正分母后 $q_0$ 与 $P$（或 $(z+L)P$）各系数严格正。**图 A 的 $t=1$ 不可这么推**，因清分母时另乘过 $1-r$。此处 $\beta=0,\ \alpha>0,\ y=1$。对单极 $g_L$ 用连续延拓 $q_0=-g_L'''(1)/6$，$F_2=-g_L''(1)/2+(1+a)q_0$。在 $L=11/10,\ a=2/5$，单极 $q_0$ 及 U57 §5 单极四次式 $P_L$ 的四次、常数、二次系数依次为
$$
 \frac{133865025}{48014450884},\quad
 \frac{1153384885}{48014450884},\quad
 L^2\frac{383040985}{48014450884},\quad
 \frac{18610283797}{960289017680}.
$$
三次、一次系数为正，分别为四次系数的 $4+L$ 倍和常数系数的 $4+1/L$ 倍。附脚本复算。故 $\Pi(x)(1+x)^2/[(x-1)^2(x-r)^2]$ 在 $m=3/2$ 的全部上述紧域、$0\le x\le\infty$ 上严格正：包括 $x=0$、有限重合点和正无穷，后者的极限为 $F_2>0$。

这一商在参数及 $x$ 上联合连续。具体地，$q_0$ 用负三阶差商 $-[r,r,1,1]f$，双零相除用四阶差商 $[r,r,1,1,x]\Pi$，内部合流只需正轴上的光滑性。$x\downarrow0$ 时两个节点都离零，直接连续；$x\to\infty$ 时 $g_j(x)=O(x^{2-m})$ 一致，仍连续。由紧性即得 (4)，并在 $m$ 的固定邻域中保持。各图边界只用于变分函数的连续性，不需在边界实际构造伸缩 $c$。

### 2.3 回到行谱尺度

$u,v$ 均有正下界。U57 §4 的 $\theta$ 一致离零，$\lambda,\lambda',L_*$ 均有界（$F_2$ 中的一次差商在合流处有界）。对每个 $\xi_i>0$ 的谱分布先将谱值除以 $\xi_i$，再按 U57 §4 的等一次矩凸性取切线，最后乘回 $\xi_i^2$。由 (4) 得
$$
 \mathcal E(\nu_i)\ge\theta\xi_i^2\int\Pi(x/\xi_i)\,d\nu_i(x)
 \ \gtrsim\ \int\left(\frac{(x-\xi_i)(x-r\xi_i)}{x+\xi_i}\right)^2d\nu_i(x).
$$
未引入 $\xi_i$ 的正下限。另一行至少非负。U57 (7) 的系数 $\lambda+\lambda'-L_*$ 在邻域内仍正：在 $m=3/2$ 即使合流，$[p_r-rp_1]/(1-r)$ 也严格正，因为 $p_r\ge t p_1$ 给下界 $t p_1/(1+t)$，两图 $p_1$ 正且连续；其余和仍非负。故 (3) 成立。

## 3. 由行谱二节点到模谱三种比

在 $Y$ 的任一正交谱基中以 $x,y$ 标记谱值，重复谱按基向量计。记 $E$ 为第一行上述基向量在此谱基的等距嵌入矩阵，$P=EE^*$。放
$$
 F_\xi(x)=(x-\xi)(x-r\xi),\qquad
 \Phi(x,y)=\frac{(x-y)(x-r y)(r x-y)}{(x+y)^2}.
$$
双零处定义 $\Phi(0,0)=0$。则
$$
 \sum_{x,y}|\Phi(x,y)P_{xy}|^2
 \lesssim \sum_{x,i}\frac{|F_{\xi_i}(x)E_{xi}|^2}{(x+\xi_i)^2}.
 \tag{5}
$$
右侧即 (3) 左侧。常数只依赖 $r_0=t_0^2$，不含谱隙、行尺度或重数。

只需估 $x\ge y,\ x>0$。对每个二进尺度 $h$，取 $h\le x<2h$，扩大 $y$ 范围为 $0\le y<2h$。按 $\xi_i$ 分组。若 $\xi_i\notin[h/2,4h/r_0]$，则 $|F_{\xi_i}(x)|/(x+\xi_i)\gtrsim h$。对这批列 $I$，利用 $|\Phi|\lesssim h$ 和 $E$ 任意子矩阵算子范数至多一，
$\|\Phi\odot(E_{x,I}E_{y,I}^*)\|_2\lesssim h\|E_{x,I}\|_2$；
此处 $x,y$ 下标指整组行，$\odot$ 表示逐项乘。平方求和由右侧控制。

若 $\xi_i\in[h/2,4h/r_0]$，利用恒等式
$$
 \begin{aligned}
 (x+y)^2\Phi(x,y)
  &=(1+r)^2(x-y)F_\xi(x)\\
  &\quad +\big[r(1+r)\xi+r(x+y)-(1+r)^2 x\big]
                           (F_\xi(x)-F_\xi(y)).
 \end{aligned}                                                       \tag{6}
$$
可由 $F_\xi(x)-F_\xi(y)=(x-y)(x+y-(1+r)\xi)$ 直接展开。将 (6) 乘 $E_{xi}\overline{E_{yi}}$ 对该组求和。只含 $x,y$ 的系数除以 $(x+y)^2$ 后至多 $C/h$；$\xi_i$ 项也可先把 $\xi_i/h$ 乘入右侧或左侧列再用 $C/h$。因而用一次 Hilbert–Schmidt 范数乘算子范数，所得矩形块的范数至多
$$
 \frac C h\left[
   \Big(\sum_{x,i}|F_{\xi_i}(x)E_{xi}|^2\Big)^{1/2}
  +\Big(\sum_{y,i}|F_{\xi_i}(y)E_{yi}|^2\Big)^{1/2}\right] .
$$
其中列皆限这一组。$x+\xi_i,y+\xi_i\lesssim h$，且每个 $\xi_i>0$ 只落入有界多个这种尺度；平方求和即得 (5)。全程无须把逐项乘子当成算子范数收缩。

## 4. 穿过四次的曲率下界

沿 [U04](U04-three-column-curvature.md) 的 $\mathcal C,\mathcal D_q$。在 $Y$ 谱基中，三核相对 $(x-y)^2$ 分别为
$$
 c_q(z)=\frac{(1-z^{2/q})(1-z^{2-2/q})}{(1-z)^2},\qquad
 d_q(z)=\frac{q(1+z^2)-(1+z^{2/q})(1-z^2)/(1-z^{2/q})}{(1-z)^2},
 \qquad 1,
$$
其中 $z=y/x\le1$，同谱取连续延拓；三核对应 $\mathcal C,\mathcal D_q,\mathcal W$。二者在正轴光滑且倒数对称，$d_4=2c_4+1$，
$c_4(z)=1-\sqrt z/(1+\sqrt z)^2$。在 $r\in[r_0,1)$ 定义
$$
 \alpha_q=d_q'(r)/c_q'(r),\qquad \beta_q=d_q(r)-\alpha_q c_q(r).
$$
因 $c_4'(r)/(r-1)=1/[2\sqrt r(1+\sqrt r)^4]>0$，且 $c_q',d_q'$ 都在 $z=1$ 为零，$\alpha_q=2+O(|q-4|),\ \beta_q=1+O(|q-4|)$ 一致。对 $0\le z\le1$，
$$
 |d_q(z)-\alpha_q c_q(z)-\beta_q|
       \lesssim |q-4|\frac{(z-r)^2(1-rz)^2}{(1+z)^4}.              \tag{7}
$$
在 $z\ge r_0/2$ 用 $r,r^{-1}$ 的双切四阶差商（取包含两点的正紧区间），因差函数在 $q=4$ 恒零，四阶导数也一致 $O(|q-4|)$。更小 $z$ 处只需函数一致 $O(|q-4|)$；关于 $q$ 求导产生的正幂乘 $\log z$ 到零仍有界。

由 (7)、(5)、(3)，
$$
 |\mathcal D_q(A)-\alpha_q\mathcal C(A)-\beta_q\mathcal W(A)|
       \lesssim |q-4|[\mathcal W(A)-\mathcal W(H)].
$$
在 $H$ 上左侧为零。因此恢复原同次归一后，充分接近四次有
$$
 \mathcal D_q(A)-\mathcal D_q(H)\ge
       \alpha_q\Delta+\tfrac12[\mathcal W(A)-\mathcal W(H)]
       \ge (2-o(1))\Delta,\qquad
 \Delta=\mathcal C(A)-\mathcal C(H)>0 .                              \tag{8}
$$
最后严格号来自 U04。三独立射线由 U04 排除。若余两列，[U07](U07-two-column-curvature.md) (1) 给 $|g_{\rm mis}|/S_{12}\ge1-o(1)$。没有假设 $q-4$ 的符号。

## 5. 两列极限中的严格代数裕量

一列不可能。由 [R03b](R03b-compact-scalar-interior.md)，两列的归一 $V$ 四格和行列式绝对值均一致离零，故可取正的非退化极限。换列令 $\det V>0$，同时反转行列可令 $g_{\rm mis}\ge0$，故极限 $g_{\rm mis}\ge S_{12}$。所有极限都只取标量，不取变维矩阵极限。记
$$
 H=\begin{pmatrix}h&g\\g&l\end{pmatrix},\quad
 S=\begin{pmatrix}u&w\\w&v\end{pmatrix},\qquad
 D_1=h^q-\operatorname{tr}Z_{11}^q,\quad D_2=l^q-\operatorname{tr}Z_{22}^q .
$$
本节 $u,w,v$ 是原始 $S$ 的元，不是第 2 节的谱权和矩。取下三角 $LL^T=(D_x H D_x)^{q-1}$，参数如 [U49](U49-upper-near-three.md) §3，要求
$\sqrt x \alpha/\beta=V_{11}/V_{21}$。在 $x=1$ 左边 $=u/w$，极限仍严格小于右边；极限 $q=4$ 时左边随 $x\to\infty$ 趋无穷，见 [U56](U56-all-spectrum-conditional-exclusion.md) §2。故可在固定紧区间 $[1+c,C]$ 内逐项选根，并进一步取收敛子列。U49 §4 给
$$
 F(x)=\Gamma_H(x)-\Gamma_Z(x)\le\tau^2 l^{1-q}D_2,
 \qquad \Gamma_R(x)=\operatorname{tr}(D_x R D_x)^q .                 \tag{9}
$$

记 $m_*=\gamma^{-q},\ \zeta=1-m_*$，$a=(\Gamma_H-\Gamma_A)''(1)/2$。由 (8) 有 $a\ge(4-o(1))\Delta$。此时 $w,\lambda_{\min}(S)$ 一致离零，由 [U55](U55-quartic-compression-remainder.md) (1)，
$$
 \begin{aligned}
 F(x)&=(x-1)^2\{m_* a x+(x-1)(xD_1-D_2)\}\\
     &\quad+\zeta[\Gamma_H(x)-(x-1)^3(xh^q-l^q)]
       +o(\Delta).
 \end{aligned}
$$
其中 $0\le D_2\le q l^{q-1}\Delta/v$，$D_1\ge0$。第二行方括号在极限至少 $(3h^4+\tfrac34l^4)x(x-1)^2$。而 $\Delta$ 取标量收敛子列后，其极限至多 $w(\sqrt{hl}-g)/2$，因 U56 (2) 的支撑行列式估计对每个 $q$ 都成立。因此由 U56 (2) 的严格余量，充分靠后该方括号大于 $4\Delta x(x-1)^2$。故
$$
        F(x)\ge(x-1)^2[4x\Delta-(x-1)D_2]+o(\Delta).                \tag{10}
$$

令 $d_2$ 为 $D_2/\Delta$ 的子列极限，以后各字母皆指极限。(9)–(10) 除以正数 $\Delta$ 表明 $d_2>0$，又 $d_2\le4l^3/v$。由 U56 §2 的精确匹配和消元，记 $\eta=h/l,\ \rho=g^2/(hl)\in(0,1)$，则
$$
 \mathcal L(N(x)/M(x))\ge0,\qquad
 (x-1)^2[1+x\rho\eta(\eta+2)]\le
 \frac{(1-\rho)^3x^2\eta^2}{x^2\eta^2+2\rho x\eta+\rho}.
$$
亦即 U56 的 $\mathcal P\le0$，从而 $0<x-1\le(1-\rho)^{3/2}<1-\rho$。但 U56 (7) 的 Bernstein 多项式在此**严格**为正：三角形三个坐标都正，且每级至少一个严格正系数。因此
$(\rho+x\eta^2)\mathcal P-M(x)^2\mathcal L(N/M)>0$，矛盾。

综上任一朝 $q=4$ 收敛的严格违例序列均不存在，得所述双侧开邻域。低谱 $t\downarrow0$ 在第 1 节另用已证明的统一近秩一和短行比较，不是从 U57 开域证书直接取统一常数。
