# U69：两列保持形状的有限三参数测试及五次谱的失配 Schur 条件

**范围。** 对 $2<p<3$ 的严格上界全局最坏点，假定有两列实现。本稿在同一实现、同一对角行尺度上测试两个对角块与交叉块的独立变换，不要求实际矩阵及其各块非奇异。$q=p/(p-2)=5$ 即 $p=5/2$ 时，局部式是显式的二阶半正定矩阵约束；其一个对角元正是 [U07](U07-two-column-curvature.md) 的优化失配条件。其余项需要同一实现上的两个接触损失和若干五次迹矩。只是必要条件，不声称可排全部两列。经典证明，未 Lean。

## 1. 真实投影与标量接触

用 [G04](G04-global-extremal-pencils.md) 的固定两个有限输出维数上限、允许任意有限列数和相容宽度的全局极值。记 $K=q-1,\ s=q/K$，
$$
 V=C_p(T)=\begin{pmatrix}a_1&a_2\\b_1&b_2\end{pmatrix},\quad
 \gamma=\|TT^*\|_s/\|VV^\top\|_s>1,\quad
 A=(TT^*/\gamma)^{1/K}=\begin{pmatrix}B&Z\\Z^*&D\end{pmatrix},\qquad
 H=(VV^\top)^{1/K}=\begin{pmatrix}h&g\\g&l\end{pmatrix}.
$$
不另作整体归一化，有 $\operatorname{tr}A^q=\operatorname{tr}H^q$；行投影 $P$ 取第一行，$\operatorname{tr}P A^q=\operatorname{tr}P H^q$ 由真实行伸缩得。等价地对 $D_x=\sqrt x P+I-P$ 比较 $\operatorname{tr}(D_x A^K D_x)^s$ 与对应标量式，在 $x=1$ 取一阶等号。由 [G06](G06-common-kernel.md) 和 [L08 §1](L08-triangular-stability.md) 可取 $a_j,b_j>0,\ d_V=\det V>0$（必要时换列）。故 $h,l,g>0$。

记 $F_{1j}=T_{1j}/a_j,\ F_{2j}=T_{2j}/b_j$。由 [U05](U05-cross-gap.md) 与 U07 §3 的接触，存在 $d_1,d_2>0$ 使
$$
 \gamma^{-1}\begin{pmatrix}
 \operatorname{tr}B F_{1j}F_{1j}^*&\operatorname{tr} Z F_{2j}F_{1j}^*\\
 \operatorname{tr}Z^* F_{1j}F_{2j}^*&\operatorname{tr}D F_{2j}F_{2j}^*
 \end{pmatrix}
 =
 H-d_j\begin{pmatrix}a_j^{-2}&-(a_j b_j)^{-1}\\
                  -(a_j b_j)^{-1}&b_j^{-2}\end{pmatrix}.
 \tag{1}
$$
令
$$
 \delta_j=\operatorname{tr}P A^j(I-P)A^{q-j}-
           \operatorname{tr}P H^j(I-P)H^{q-j},\qquad
 \delta=\delta_1=d_1+d_2>0,\quad w_j=a_j b_j,\quad w=w_1+w_2 .
$$
最后的和式由交叉项直接相加。下文 $j$ 作列号时只取 $1,2$，$\delta_j$ 的下标则表示幂指数。

## 2. 有限变换

给定实参数 $u,v,k$，将 $A$ 和 $H$ 的两个对角块分别乘 $u,v$，非对角块乘 $k$，所得为 $A',H'$。假设 $H'\succeq0$ 且选出任意逐项非负 $2\times2$ 阵 $V'$ 使
$V'V'^\top=(H')^K$。置 $x_j=V'_{1j}/a_j,\ y_j=V'_{2j}/b_j$。有
$$
 \boxed{\quad
 \frac{\operatorname{tr}(H')^q-\operatorname{tr}(A'_+)^q}{q}
 \le\sum_j d_j\big(u x_j^2+v y_j^2-2k x_j y_j\big).
 \quad}                                                        \tag{2}
$$
这里 $A'_+$ 是谱正部；若 $u,v\ge0,\ 0\le k\le\sqrt{uv}$，两端都半正定，且标量端因非对角非负总有这样的 $V'$，例如非负 Cholesky 分解。

证明：保留 (1) 的形状，按 $V'$ 赋新块范数得 $T'$。于是 (1) 给
$$
 \gamma^{-1}\operatorname{tr} A' T'T'^*
  =\operatorname{tr}(H')^q-\sum_j d_j(u x_j^2+v y_j^2-2k x_j y_j).
$$
用正部、Schatten Hölder、实际全局上界常数 $\gamma$ 及 Young，
$$
 \gamma^{-1}\operatorname{tr} A' T'T'^*
 \le \|A'_+\|_q\|V'V'^\top\|_s
 \le q^{-1}\operatorname{tr}(A'_+)^q+s^{-1}\operatorname{tr}(H')^q ,
$$
即得。$A'$ 不定时不可改用不带正部的奇次幂。

## 3. 两方向同时相切及精确角度消元

置 $u=1+\varepsilon(x+y),\ v=1+\varepsilon(x-y),\ k=1$，$x,y\in\mathbb R$ 任意。记
$$
 \begin{gathered}
 L_A=\operatorname{diag}((x+y)B,(x-y)D),\quad
 L_H=\operatorname{diag}((x+y)h,(x-y)l),\\
 \mathcal H(x,y)=\frac1{2q}
 \left.\frac{d^2}{d\varepsilon^2}
 \left[\operatorname{tr}(A+\varepsilon L_A)_+^q-
       \operatorname{tr}(H+\varepsilon L_H)^q\right]\right|_{0},\\
 C(x,y)=V^{-1}\partial(H^K)[L_H]V^{-\top}=x C_x+y C_y,\qquad
 \chi=\frac{a_1 b_2+a_2 b_1}{d_V},\quad
 Q_*=\sum_j w_j^2/d_j,\\
 \psi_x=d_V(C_x)_{12}+\chi w,\qquad \psi_y=d_V(C_y)_{12}+w_2-w_1 .
 \end{gathered}
$$
$\partial(H^K)$ 表示幂函数在 $H$ 的 Fréchet 导数。则作为二次型
$$
 \boxed{\quad
 0\le \mathcal H(x,y)+
       2x\sum_j d_j C(x,y)_{jj}
       -(y^2+\chi^2 x^2)\delta-2\chi xy(d_2-d_1)
       +\frac{(\psi_x x+\psi_y y)^2}{Q_*} .
 \quad}                                                        \tag{3}
$$
确实 $V'(\varepsilon)=V(I+\varepsilon M+O(\varepsilon^2))$ 的允许一阶速度恰为 $M+M^\top=C(x,y)$。所有这些速度均由
$$
 V'(\varepsilon)=V \big(V^{-1}(H')^K V^{-\top}\big)^{1/2}
                     \exp(\varepsilon(M-C(x,y)/2))
$$
实现，且邻域内保持逐项严格正。令 $x_j=1+\varepsilon f_j+O(\varepsilon^2),\ y_j=1+\varepsilon g_j+O(\varepsilon^2)$，$p_j=f_j-g_j$，$\sigma_1=-1,\ \sigma_2=1$。矩阵乘法给
$$
 p_1=-d_V M_{21}/w_1,\qquad p_2=d_V M_{12}/w_2,\qquad
 f_j+g_j=C(x,y)_{jj}+\sigma_j\chi p_j .
$$
唯一约束为 $\sum \sigma_j w_j p_j=d_V C(x,y)_{12}$。

在 (2) 移项至右侧，函数恒非负且在零取零，二阶项非负。即使 $A$ 奇异，这一步仍合法：$t\mapsto(t_+)^q$ 是 $C^2$，在零一、二阶导均为零；也可在固定谱间隙内分离正谱簇，零簇在扰动下贡献 $O(|\varepsilon|^q)$。右侧原有各括号等于
$(x_j-y_j)^2+\varepsilon[(x+y)x_j^2+(x-y)y_j^2]$，其二阶项为
$$
 p_j^2+2x(f_j+g_j)+2y p_j
 =(p_j+y+\sigma_j\chi x)^2+2xC(x,y)_{jj}-(y+\sigma_j\chi x)^2 .
$$
对允许的 $p_j$ 用带权 Cauchy–Schwarz 精确取最小值，便是 (3)。

为接 U07，记 $g_{\rm mis}=d_V(V^{-1}\partial(H^q)[P]V^{-\top})_{12}$，则
$$
                         \psi_y=2g_{\rm mis}.                      \tag{4}
$$
令 $E=2P-I,\ R=\exp(tE/2)$，则 $(R H R)'|_0=\operatorname{diag}(h,-l)$。按 U07 §2 的差商恒等式，
$\partial_t\{R(R H R)^K R\}|_0=\partial(H^q)[E]$。
再按 $V^{-1}$ 作合同，左侧外两因子的贡献在 $12$ 位为 $(w_2-w_1)/d_V$，右侧 $\partial(H^q)[I]=q H^K$ 对应零非对角，得 (4)。

## 4. 五次谱的显式条件

本节 $q=5$。先定义四个实数
$$
 \begin{gathered}
 D_1=h^5-\operatorname{tr}B^5,\qquad
 R_1=\operatorname{tr}B^3 ZZ^*-h^3g^2,\qquad
 S_1=\operatorname{tr}B^2 Z D Z^*-h^2 l g^2,\qquad
 U_1=\operatorname{tr} B(ZZ^*)^2-hg^4 ,
 \end{gathered}
$$
另四个 $D_2,R_2,S_2,U_2$ 按 $B,D$ 与 $Z,Z^*$ 及 $h,l$ 互换。记 $R_\Sigma=R_1+R_2$，其余同理。由迹展开
$$
 \begin{gathered}
 \delta=R_\Sigma+S_\Sigma+2U_\Sigma,\quad
 \delta_2=R_\Sigma+2S_\Sigma+U_\Sigma,\quad
 D_\Sigma/5=R_\Sigma+S_\Sigma+U_\Sigma,\\
 D_1=4R_1+R_2+3S_1+2S_2+3U_1+2U_2 .                             \tag{5}
 \end{gathered}
$$
前三式依次展开 $\operatorname{tr}P A(I-P)A^4,\operatorname{tr}P A^2(I-P)A^3,\operatorname{tr} A^5$ 并减标量端，用总质量相等；末式取第一行质量，按每个五步闭单词中第一行出现次数计数。

具体说，$\big(\operatorname{tr}(A')^5-\operatorname{tr}(H')^5\big)/5$ 为
$$
 -(u^5D_1+v^5D_2)/5+
 k^2\left[u^3R_1+v^3R_2+u^2 vS_1+uv^2S_2\right]+
 k^4(u U_1+v U_2).
$$
这也可用于 (2) 的半正定域。原点附近正部与普通五次迹差只在零谱簇，为 $O(|\varepsilon|^5)$。置 $a=x+y,\ b=x-y$，于是
$$
 \mathcal H=(-2D_1+3R_1+S_1)a^2+(-2D_2+3R_2+S_2)b^2+2 S_\Sigma ab
 =(4U_\Sigma-7\delta)x^2-(3\delta+4\delta_2)y^2-2\Xi xy ,
$$
其中 $\Xi=D_1-D_2+U_1-U_2$，末步用 (5)。故 (3) 等价于
$$
 \boxed{\ \begin{pmatrix}
 4U_\Sigma-(7+\chi^2)\delta+2\sum d_j(C_x)_{jj}+\psi_x^2/Q_*
   &-\Xi-\chi(d_2-d_1)+\sum d_j(C_y)_{jj}+\psi_x\psi_y/Q_*\\
 * &4(g_{\rm mis}^2/Q_*-\delta-\delta_2)
 \end{pmatrix}\succeq0.\ }                                        \tag{6}
$$
右下角即 U07 §3 优化惩罚，因为 $\mathcal D_5(A)-\mathcal D_5(H)=2(\delta+\delta_2)$。另两项给同一 $d_1,d_2$ 下的联合限制；例如右下角取零时非对角元也必须为零。若按 [U03](U03-square-output-reduction.md) 先取两个相同输出上限，则 [U61 §4](U61-large-row-mismatch.md) 的转置论证适用，转置端另有自己的 (2)、(6)，但两端未必共用损失或迹矩。
