# L08a：一根混合主列旁任意多小列的统一尖锐支撑

**定理。** 固定 $2<q<4$，$p=q/(q-1)$，$F(R)=\operatorname{tr}|R|^q$，$J_q(R)=(RR^*)^{q/2-1}R$。令实非负定权表为
$$
 V=\begin{pmatrix}1&a_1&\cdots&a_n\\d&t_1&\cdots&t_n\end{pmatrix},
 \quad 0<d\le1,\qquad
 m^2=\sum_{j=1}^n(a_j^2+t_j^2),\qquad h=d+\sum_{j=1}^n a_jt_j .
$$
存在只依赖 $q$、**与列数和块尺寸均无关**的 $\varepsilon_q>0$，使下列条件充分：
$$
 m^{q-2}\le\varepsilon_q,\qquad
 m^{q-2}t_j^2\le\varepsilon_q(d^2 t_j^2+h\,a_jt_j)\qquad(1\le j\le n).\tag{1}
$$
记 $I=\{(i,j):V_{ij}>0\}$（主列编号为 $0$），$\Lambda_{ij}=J_q(V)_{ij}/V_{ij}^{q-1}$ 仅在 $I$ 上定义。则对任意相容的复矩形块表 $T,W$，要求 $T$ 在 $I$ 外为零而不限制 $W$，
$$
 \boxed{\quad
 \|T\|_q^q\ \le\ \sum_I \Lambda_{ij}\|T_{ij}\|_q^q,\qquad
 \|W\|_p^p\ \ge\ \sum_I \Lambda_{ij}^{1-p}\|W_{ij}\|_p^p .
 \quad}\tag{2}
$$
所有在用权均正。上界取等恰为补零及分块行列酉变换后的 $V\otimes Y$，下界以 $J_q(V)\otimes J_q(Y)$ 取等。实际块范数表与 $V$ 成比例时得到普通上界；定权表非零槽可以对应实际零块。未证明 (1) 可以删去，也不把 (2) 的下界直接当作任意低指数输入的压缩比较。

**三个推论。**

- 若 $d\ge\delta>0$，则任意多方向、包括纯轴的小列只需总平方和充分小。事实上 $m^{q-2}\le\varepsilon_q\delta^2$ 即可。
- 任给有限 $K>0$，即使 $d$ 任意趋零，若 $t_j\le K a_j d$ 对每个 $j$ 成立，也只需 $m$ 小到依赖 $q,K$ 的程度。因为 $d a_jt_j\ge t_j^2/K$。这包括和跨过平行主列的情形。
- 在两列情形，原尺度表写为 $\left(\begin{smallmatrix}a&1\\ t&d\end{smallmatrix}\right)$。对每个固定 $K$，$0<a,d\le1,\ t\le K ad$ 时，若 $\min(a,d)$ 充分小则本定理适用：必要时转置再同时交换两行两列，使 $a\le d$，于是 $m\le\sqrt{1+K^2}\,a$。这是 [L08](L08-triangular-stability.md) 的跨秩一补充，而非仅在 $t/(ad)$ 很小时扰动。

该证明在 Gram 层只作一次两项分解，将全部小列打包，避免常数随列数增加。只引用 L08 中自证的基本矩阵估计。经典证明，未 Lean，未主张首创。

## 1. Gram 缺口的准次可加性和统一 Jensen 余量

置 $s=q/2,\ \beta=s-1$。对半正定阵定义
$$
 \mathfrak D(P,Q)=\operatorname{tr}\big(P^s-Q^s-sQ^\beta(P-Q)\big).
$$
任意 $\eta>0$ 有
$$
 \mathfrak D(P_1+P_2,Q_1+Q_2)
 \le(1+\eta)\mathfrak D(P_1,Q_1)+(1+\eta^{-1})\mathfrak D(P_2,Q_2).\tag{3}
$$
此外 $0\le z\le1$ 时
$$
 (1-z)\operatorname{tr}Q^s+z\operatorname{tr}P^s
  -\operatorname{tr}((1-z)Q+zP)^s
 \ \gtrsim z(1-z)\,\mathfrak D(P,Q).\tag{4}
$$
全篇 $\lesssim,\gtrsim$ 的常数只依赖 $q$。

证明：记 $D=P-Q,\ R_u=(1-u)Q+uP,\ f(u)=\operatorname{tr}R_u^s$。在 $0<u<1$，限制到 $\operatorname{supp}(P+Q)$，
$$
 f''(u)=\mathcal H_{R_u}(D):=
 s\,\frac{\sin(\pi\beta)}{\pi}\int_0^\infty\lambda^\beta
  \|(R_u+\lambda I)^{-1/2}D(R_u+\lambda I)^{-1/2}\|_2^2\,d\lambda .
$$
这是微分分数幂的 resolvent 公式。若扩大回全空间则 $D$ 在共同核两侧为零。对固定 $D$，$\mathcal H_R(D)$ 随 $R$ 递减：在每个 $\lambda$ 用逆序及 Hilbert–Schmidt 合同比较（见 L08 §3）。又有 $\mathcal H_{cR}(D)=c^{s-2}\mathcal H_R(D)$。于是
$$
 \mathcal H_{P+Q}(D)\le f''(u)\le
 \min(u,1-u)^{s-2}\mathcal H_{P+Q}(D).\tag{5}
$$
右端可积，故 $\mathfrak D(P,Q)=\int_0^1(1-u)f''(u)\,du\lesssim\mathcal H_{P+Q}(D)$；用左端的常数下界作一元强凸性即得 (4)。对两条线段之和，在 $\mathcal H_{R_{1,u}+R_{2,u}}(D_1+D_2)$ 内先用平方范数的 $(1+\eta,1+\eta^{-1})$ 估计，再分别按递减性去掉另一正阵，最后积分即得 (3)。

## 2. 形状亏量与整表 Gram 的精确拆分

补零至所有块同阶。用第一行、第二行及主列的酉变换，把主列写成
$$
 B=\binom{Y}{d Z},\qquad Y,Z\succeq0 .
$$
例如固定主列的输入基，两个块独立作左极分解。其余列写作 $\binom{a_j X_j}{t_j N_j}$，合起来为 $A$。各自用一次右酉变换：若 $a_j\ge d t_j$，令 $X_j\succeq0$；若 $a_j<d t_j$，令 $N_j\succeq0$。零槽的形状变量设为 $Y$，全零列可删去。此举不改变主列。令 $B_0=\binom{Y}{dY}$，$A_0$ 为各小列形状都换作 $Y$ 的矩阵，$T_0=[B_0,A_0]=V\otimes Y$。

对任意形状 $U$ 记
$$
 b_U=F(U)-F(Y)-q\operatorname{Re\,tr}Y^{q-1}(U-Y),\quad
 \ell(H)=\operatorname{tr}Y^{q-2}HH^*,\qquad
 k_U=\mathfrak D(UU^*,Y^2)=b_U-s\ell(U-Y)\ge0.
$$
若 $U\succeq0$，还有 $k_U\gtrsim b_U$。这由 L08 式 (5) 的谱基标量比较直接得到：$k_U=s[(2/q)F(U)+(1-2/q)F(Y)-\operatorname{tr}Y^{q-2}U^2]$。

写 $S=VV^t,\ M=S^\beta$，$U_{10}=Y,U_{20}=Z,U_{1j}=X_j,U_{2j}=N_j$，以及 $w_{ij}=V_{ij}J_q(V)_{ij}$。由于每槽一阶项抵消，且
$$
 \mathcal B(R,H)=F(R+H)-F(R)-DF_R[H]
 =\mathfrak D((R+H)(R+H)^*,RR^*)+
       s\operatorname{tr}(RR^*)^\beta HH^*,
$$
上界的亏量 $\Psi=\sum_Iw_{ij} F(U_{ij})-F(T)$ 恰为
$$
 \Psi=C_0+\sum_{j=1}^n C_j
   -\mathfrak D(BB^*+AA^*,B_0B_0^*+A_0A_0^*),\tag{6}
$$
其中
$$
\begin{aligned}
 C_0&=w_{20} b_Z-s M_{22} d^2\ell(Z-Y),\\
 C_j&=w_{1j} k_{X_j}+w_{2j} k_{N_j}
     +s a_j t_j M_{12}\ell(X_j-N_j),\\
 w_{1j}&=a_j^2 M_{11}+a_j t_j M_{12},\quad
 w_{2j}=t_j^2 M_{22}+a_j t_j M_{12}.
\end{aligned}\tag{7}
$$
这里 $(T_0 T_0^*)^\beta=M\otimes Y^{q-2}$；以每个小列为单位，两个交叉实部正好配成 (7) 的平方。$w_{20}=d^2 M_{22}+d M_{12}$。

## 3. 主列的定量保留

置 $v=(1,d)^t,\ S_0=vv^t,\ M_0=S_0^\beta=(1+d^2)^{\beta-1}vv^t$。以下假设 $m\le1/2$。由 $0\preceq S-S_0\preceq m^2 I$ 和分数幂算子单调性，
$$
 M_0\preceq M\preceq M_0+m^{q-2}I,\qquad
 M_{12}\asymp h,\qquad
 M_{12}\ge(M_0)_{12}-C d\,m^{q-2}.\tag{8}
$$
后两式不能只用逐元误差。事实上 $M_{12}=h L$，$L$ 是 $x^\beta$ 在 $S$ 两特征值间的差商。大特征值在 $[1+d^2,1+d^2+m^2]$，小者在 $[0,m^2]$，取 $m\le1/2$ 后 $L\asymp1$ 且 $|L-(1+d^2)^{\beta-1}|\lesssim m^{q-2}$，用 $h\ge d$ 即得。特别所有在用权均正。

记 $\mathfrak D_B=\mathfrak D(BB^*,B_0B_0^*)$。先在 (7) 的 $C_0$ 把 $M$ 换成 $M_0$，记作 $C_0^0$。对只有主列的表，(6) 变为
$$
 C_0^0-\mathfrak D_B
  =(1+d^2)^\beta[F(Y)+d^2 F(Z)]
       -\operatorname{tr}(Y^2+d^2 Z^2)^s
  \gtrsim d^2 b_Z.\tag{9}
$$
最后一步用 (4) 取 $P=Z^2,\ Q=Y^2,\ z=d^2/(1+d^2)$，以及 $k_Z\gtrsim b_Z$。由 $C_0^0\lesssim d^2 b_Z$，又有 $0\le\mathfrak D_B\lesssim d^2 b_Z$。从 (8) 及
$C_0=d^2 M_{22}k_Z+d M_{12} b_Z$ 得
$$
 C_0\ge C_0^0-O_q(m^{q-2}d^2 b_Z).
$$
故可先选定足够小的 $\eta=\eta(q)>0$，再令 $m^{q-2}$ 足够小，得到
$$
 C_0-(1+\eta)\mathfrak D_B\gtrsim d^2 b_Z .\tag{10}
$$

## 4. 小列的配方及整包吸收

以下取 $\varepsilon_q\le1$。逐列暂略下标 $j$，令 $c=at M_{12}$。由 (8) 和 (1)，
$$
 w_1\gtrsim a^2+c,\quad w_2\gtrsim t^2d^2+c,\qquad
 w_1\lesssim a^2+c,\quad w_2\lesssim t^2d^2+c.\tag{11}
$$
特别 $w_2$ 的上界用到了 $m^{q-2} t^2\le\varepsilon_q(d^2 t^2+h at)$。

若 $a\ge dt$，则 $w_2\lesssim c\le w_1$，且 $X$ 为正半定。于是 $w_1 k_X\gtrsim w_1 b_X$，同时
$$
 w_2 b_N=w_2(k_N+s\ell(N-Y))
 \lesssim w_2 k_N+c\,\ell(X-N)+w_1 b_X ,
$$
只用了带权平方的三角估计及 $s\ell(X-Y)\le b_X$。若 $a<dt$，则 $w_1\lesssim c\le w_2$，且 $N$ 为正半定，交换两个角色得同样结论。因此
$$
 \sum_{j=1}^n C_j\gtrsim
 R_*:=\sum_{j=1}^n (w_{1j} b_{X_j}+w_{2j} b_{N_j}).\tag{12}
$$
纯槽时无须除以 $c$：另一槽权为零，唯一活跃槽已作正极分解。

还需控制 $\mathfrak D_A=\mathfrak D(AA^*,A_0A_0^*)$。记 $H=A-A_0$。由 L08 式 (7) 沿线段积分，得
$$
 0\le\mathfrak D_A\le\mathcal B(A_0,H)
 \lesssim e_{A_0}(H)+F(H)
 \lesssim m^{q-2}\sum_{j=1}^n(a_j^2 b_{X_j}+t_j^2 b_{N_j}).\tag{13}
$$
说明最后一步：$e_R(H)=\operatorname{tr}|R|^{q-2}H^*H+
\operatorname{tr}|R^*|^{q-2}HH^*$。$A_0$ 是小列标量阵张量 $Y$，标量阵算子范数不超过 $m$，故两侧权可分别用 $m^{q-2} I\otimes Y^{q-2}$ 控制。对 $F(H)$，沿水平拼接在左 Gram 上用 Schatten $q/2$ 三角不等式，再沿每一小列在右 Gram 上使用一次，得 $\|H\|_q^2\le\sum_{ij}\|H_{ij}\|_q^2$。用系数平方作权的标量 Jensen，得到
$$
 F(H)\le m^{q-2}\sum_{j=1}^n
    \big(a_j^2 F(X_j-Y)+t_j^2 F(N_j-Y)\big).
$$
$m=0$ 时此式直接成立。最后每个形状的 $F(U-Y)+e_Y(U-Y)$ 由 L08 式 (7) 被 $b_U$ 控制。这一步无任何维数或列数因子。

现在由 (1)、(8)、(11)，式 (13) 给 $\mathfrak D_A\lesssim\varepsilon_q R_*$。对 (6) 用 (3)，再用 (10) 和 (12)，以已固定的 $\eta$ 将 $\varepsilon_q$ 进一步取小，即得
$$
 \Psi\gtrsim d^2 b_Z+R_*\ge0 .
$$
所有活跃形状由零亏量迫等于 $Y$，反向直接成立。对偶如 L08 §5，在实际支撑 $I$ 上作加权 Schatten 对偶即可，不要求对偶输入在缺失槽为零。至此证明 (2)。

**剩余空白。** 例如在 $2<q\le3$ 范围，$a=t=d\downarrow0$ 的两列表并不满足取足够小常数后的 (1)：$m^{q-2}$ 是 $d^{q-2}$ 量级，第二条件右边除以 $t^2$ 后是 $d$ 量级，在 $2<q\le3$ 不能用小常数吸收。这里特指 $2<q\le3$ 的这一尺度障碍，不作为任何反例。

