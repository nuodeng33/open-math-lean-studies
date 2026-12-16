# R12b：几何中点下方的小谱角，割线换元与两个独立三维域

用 [R12](R12-long-row-compact.md) 的 $q,d=2/q,h=1-d,n=2-d,m=2+d,e=2d-1,\kappa=2m,r=t^2$。**范围**：
$$
 3\le q\le4,\qquad 0<t\le7/320,\quad 6t^m/5\le w\le1/2,\qquad
 J^n=M=w+(1-w)t^{2n},\quad J\le t .
$$
长行可选非负变分组合 $f$ 满足 $p_r>r p_1,\ q_f=0,\ \Pi_{f,b}(x)\ge0$ 对一切 $x\ge0$ 和任意 $b>0$。故对 $3<q\le4$ 可由 [L18 §3](L18-paired-lower.md)、[L19](L19-two-channel-support.md) 排除这里的三射线严格全局最坏点。和 [R12a](R12a-long-row-geometric.md) 于 $J=t$ 重叠；$t=7/320$ 和 R12 表 R0 重叠。这里不处理更小的 $w$（另见 L19b）。经典推导及 [check_r12b.cpp](check_r12b.cpp) 仿射区间证书，未 Lean。

## 1. 割线换元，消去三阶差商

取 R12 §1 的压缩变分 $Z$、伸缩变分 $F$（$c=4/5$, 两极点 $L,ct$），并用 R12 §2 的两组有理下界 $R_Z,R_F$。记 $j=\sqrt J,\ a=t/j,\ B=a^{2n}$。为免混淆，以下 $g=J/t$，割线斜率另记 $G_f=[r,1]f$。由定义
$$
 q_f=-[r,r,1,1]f,\quad K_f=(G_f-f'(1))/(1-r).
$$
对 $Z=B x^d+(1-B)(1-M)Z_j$ 的第一项，$[r,r,1,1]x^d>0$ 由三阶导数。对
$Z_j=x^n(x^d-J^d)/(x^n-J^n)$ 用主支；因 $1<n<2$，割面内唯一可能的极点 $J$ 可去。负轴上唇在 $x=-Ju$ 有
$$
 \mathrm{Im}\,Z_j(-Ju+i0)=J^d\sin(\pi d)
      \frac{u^2-1}{u^n+u^{-n}-2\cos(\pi d)} .
$$
对 $Z_j(x)/[(x-r)^2(x-1)^2]$ 积分，大弧由 $O(|x|^{d-4})$、小弧由 $O(|x|^n)$ 消失。上唇由负无穷往零走，减下唇后除 $2\pi i$，得 $[r,r,1,1]Z_j$ 为
$$
 \frac{J^{d+1}\sin(\pi d)}{\pi}
 \int_0^\infty\frac{u^2-1}{u^n+u^{-n}-2\cos(\pi d)}
                   \frac{du}{(Ju+r)^2(Ju+1)^2}.
$$
将 $(0,1)$ 换元 $u=1/v$：$v^{-2}$ 的 Jacobian 与分子 $-(v^2-1)v^{-2}$ 中的 $v^{-2}$ 正好抵消分母的 $v^{-4}$。故合并为 $u>1$ 上同一正权乘
$$
 [(Ju+r)(Ju+1)]^{-2}-[(J+ru)(J+u)]^{-2}\ \ge0 ,
$$
因前一方括号内积减后一积为 $(J^2-r)(u^2-1)\le0$。故即便 $J=t$，也由 $B>0$ 得 $q_Z<0$。

令 $S=g^{2h},\ \bar Q=-S q_Z>0,\ Q=q_F$。第 2 节核验 $Q>0$，取
$$
 f=QS Z+\bar Q F.
$$
于是 $q_f=0$，$p_r>rp_1$ 由 [R11 §3](R11-pade-lower-jet.md) 的严格导数序。对 $z=\sqrt x>0$，由 R12 (3) 只需
$$
 R_f+K_f(z+\ell)^2\ge0,\qquad \ell=1\ \text{或}\ t .
 \tag{1}
$$
在 $z=0$ 用连续性；消去 $q_f$ 后 $b$ 无关。

## 2. 伸缩侧：$L,V,d$ 盒

写 $V=t/L^2,\ k=t/L=LV,\ T=t^\kappa$。有
$$
 0<L\le.42,\quad 0<V\le.82,\quad k\le.135,\quad a\le.78 .
$$
确实 $w\le M\le t^n<.0062,\ .304<c^\kappa<.328,\ T<10^{-8}$，代 R12 的 $L^\kappa$ 即得首界；
$V^m\le(1-c^\kappa+w c^\kappa)/(1.2(1-T))<.82^{8/3}$，$k^2=tV$。又 $m\le2n$ 给
$B\le1/(1+1.2(1-t^{2n}))<.78^3$。本文有限小数均为有理数。

以下按 $L$ 选分割常数 $s$ 及二次多项式 $P$：
$$
\begin{array}{c|c|c}
 L & s & P(y)\\ \hline
 (0,.23] & 11/5 & .30+.80 y+.64 y^2\\
 [.23,.42] & 7/5 & .22+.64 y+.65 y^2
\end{array}
$$
证书前两域核验
$$
 \begin{aligned}
 K_F&>0,\quad 0<Q\le 2.004-2.37 L^{2d}-V^2(2.18-2.7 k^{2d}),\\
 R_F+K_F(1+z)^2&\ge0 &&(z\ge L/s,\ \ell=1),\\
 y^2 R_F&\ge V^2 P(y)&& (y=t/z\ge sk,\ \ell=t).
 \end{aligned}                                                    \tag{2}
$$
下面列出原公式到证书的换算，免依赖浮点取样。用 R12 (2) 的 $A,B_1$ 和
$$
 H(i)=\frac{1-i^{2d}}{1-i^\kappa},\quad D(i)=
 \frac{d i^{2d}}{1-i^{2d}}-\frac{m i^\kappa}{1-i^\kappa}\ge0.
$$
非负性因 $v/(\exp(\lambda v)-1)$ 对 $v>0,\lambda>0$ 递减。
高段两项 $H$ 权依次为 $H(L),\rho r V^2 H(ct)$，导子 $D(L),D(ct)$；低段依次为 $V^2H(k),V^2\rho H(c)$，导子 $2-D(k),D(c)$。

高段 $X=z/L$，令 $i=L,ct$，$U=i/L$，$D=D(i)$，将 R12 的分子分母同时除 $L^4$，系数按低次在前为
$$
 \begin{aligned}
 Q_i&=(U^4,A U^3,B_1 U^2,A U,1),\\
 P_i&=((D-1)U^4,(D-1)(A+2i)U^3,
 [(D-1)(B_1+2Ai+3i^2)-D i^2]U^2,\ U J_i,-D),\\
 J_i&=\frac{-A-2B_1 i-3A i^2-4i^3+D[A+2(B_1+1)i+3A i^2+2i^3]}{1-i^2}.
 \end{aligned}
$$
乘 $Q_L Q_{ct}$ 后核 $X\ge1/s$；九、十次项只来自 $K_F(1+LX)^2Q_LQ_{ct}$，可删。

低段用 $y=t/z$，两项系数倒序。副极点取上式 $i=U=c$ 再倒序，记 $P_c^*,Q_c^*$。主极点倒序后记
$$
 \begin{aligned}
 Q_*&=(k^4,A k^3,B_1 k^2,A k,1),\quad D=2-D(k),\\
 P_*&=(-D k^4,\ J_* k^3,\ (D-1)(B_1 k^2+2Ak+3)-D,\ (D-1)(Ak+2),\ D-1),\\
 J_*&=-\frac{A+2B_1k+3A k^2+4k^3}{1-k^2}-D(A+2k).
 \end{aligned}
$$
这里 $J_*$ 已删非负项 $2D(k)Q_*(1)/(k(1-k^2))$。核验
$$
 H(k)y^2P_* Q_c^*+Q_*(\rho H(c)y^2P_c^*-P Q_c^*)\ge0
 \quad(y\ge sk).
$$
各 $i$ 次系数先除 $k^{\max(4-i,0)}$。和普通第二因子卷积，第一因子第 $i$ 项乘第二因子第 $j$ 项时须再乘 $k^{\max(4-i,0)-\max(4-i-j,0)}$；Horner 平移时从 $i+1$ 项传给 $i$ 项的乘数在 $i<4$ 为 $s$，其余为 $sk$。平移后各系数均非负。

## 3. 压缩侧：$a,g,d$ 盒

这里 $j=ag,\ t=a^2g,\ 0<g\le1$，沿用 R12a §1 的 $U,A,Z_1,L$（仅将该处 $L$ **改记**为 $L_0'=1-A-Z_1$，区别于伸缩极点），以及 $U_0,D_0,C_0,A_0,L_0,f_0,f_1,N,Q_l$。令
$$
 E=(1-B)(1-j^{2d}),\quad f_*=B+E,\quad F_*=f_0+f_1,\quad T_*=df_0+D_0 f_1.
$$
则 $Z(1)=f_*,\ p_1(Z)=dB+(1-U)E,\ Z(r)/r=F_*/S,\ p_r(Z)=T_*/S$。计算
$$
 G_Z=(f_*-a^4g^{2d}F_*)/(1-r),\quad
 \bar Q=(T_*+S[p_1(Z)-2G_Z])/(1-r)^2 .
$$
全部压缩域先核 $K_Z,A,C_0>0$。

**高段。** 在 R12a (2) 用 $-hB-(1-e)Bz$，乘正分母 $Z_1+L_0'z+A z^2$，则 $R_Z+K_Z(1+z)^2$ 的下界乘分母后为
$$
 \left(Z_1 I,\ (L_0'+2Z_1)I,\ (A+2L_0')I+Z_1[K_Z-E(1+2U)],
  (1+2U)K_Z-2hBA,\ A K_Z\right),
 \qquad I=K_Z-EU-hB .
$$
取 $z_0=1.1a\sqrt g/s\le L/s$，将 $z=z_0 X$ 代入并整体除以 $z_0^3$，使用
$$
 \frac I{z_0^2}=\frac{s^2a^2}{1.1^2}
  \left[g\left(K_Z+\frac{f_*}{1-r}\right)-g^e\frac{F_*}{1-r}\right],\qquad
 \frac{Z_1}{z_0}=\frac{s}{1.1}Aa g^{3/2}.
$$
这是因为 $I=r[K_Z+(f_*-F_*/S)/(1-r)]$。$g^e$ 可上估，因 $L_0'\ge0$（R12a §1）。四次项可删。程序核 $X\ge1$，故与 (2) 合即有高段 (1)。

**低段。** 此时 $S R_Z=N/Q_l$，故由 (2) 实只需
$$
 V^2\bar Q\,P(y)Q_l(y)+Q y^2 N(y)\ge0,\qquad y\ge sk.              \tag{3}
$$
分离两组盒，用
$$
 V_*^m=\frac{(1-c^\kappa)a^{4d}}{(1-c^\kappa)a^{4d}t^m+
      (1-B)g^{2-3d}/(1-MB)},\qquad
 Q^*=2.004-2.37(t/.82)^d-V_*^2[2.18-2.7(.82t)^d].
$$
由 $w=M(1-B)/(1-MB)$ 和 $M/t^m=a^{-4d}g^{2-3d}$，$V^m=t^m/L^\kappa\ge V_*^m$；由 (2) 和 $k^2=tV,\ L^2=t/V$ 得 $Q\le Q^*$。在 $V_*$ 分母中可将 $g^{2-3d}$ 换成其外包上界，使 $V_*$ 更小。于是只须在 $y\ge s\sqrt{tV_*}$ 验 $N\ge0$，或在 (3) 代 $V_*,Q^*$ 验证：后者在 $N<0$ 时为下界，$N\ge0$ 时原式本来成立。三次项 $[y^3]N=e C_0(T_*-F_*)$；对应 (3) 的五次项也含因子 $e C_0$，若余因子非负，均可先删该项，包括 $e=0$。

**小 $a$ 共用端面。** $0<a\le1/50$，高段用 $s=11/5$ 即足。低段核
$$
 4[y]N\ge(1-e)C_0T_*,\quad [y^2]N\ge0,\quad T_*\ge F_*,
 \quad U_0(2D_0-1)+D_0L_0\ge0,\quad D_0\le2.
$$
前三式和 $N(0)=-(1-e)a^2 C_0T_*$ 给 $y\ge4a^2$ 时 $N\ge0$。后两式给 $N/Q_l\ge-2$，因纯幂比值至少 $-d$，另一比值至少 $-D_0$ 且 $F_*\le1$。又 $V\ge.8a$，因 $g^{2-3d}\le1$，$(1-B)/(1-MB)\le1$，$4d\le m$，代入 $V_*^m$ 即得。若 $g\ge1/2$，则 $sk\ge1.4 a\sqrt{.8ag}\ge4a^2$；否则证书核 $\bar Q\ge1/4$。这时若 $y<4a^2$，由
$$
 .8^2 a^2\cdot\tfrac14\cdot .22 >
 2.004\cdot 2\cdot 16a^4
$$
即得 (3)。如此无需给 $g=0$ 或 $a=0$ 赋予真实极值意义。

## 4. 重放和精确域

[check_r12b.cpp](check_r12b.cpp) 须与 [check_r12.cpp](check_r12.cpp) 同目录，按首行命令独立编译。完全沿用 R12 §4 及 [π 澄清](R12-erratum.md) 的 IEEE-754 binary64 外包契约；不调用其 main。$0<x\le1$、幂指数正时，触零或相对宽的盒按 R12a §4 夹在幂端点之间；仅需 $x^p$ 上界且 $p\ge0$ 时，用 $\min(1,x_{\rm hi})^{\max(0,p_{\rm lo})}$ 的上界，包括指数下界为零时的 1。$d\in[1/2,2/3]$ 全部保留。

域 | 两个其余坐标 | 经核叶数 | 最大深度
---|---|---:|---:
R0 | $L\in[0,.23],\ V\in[0,.82]$ | 32543 | 24
R1 | $L\in[.23,.42],\ V\in[0,.82]$ | 226 | 11
R2 | $a\in[.02,.78],\ g\in[0,1],\ L\le.23$ | 22475 | 27
R3 | $a\in[.02,.78],\ g\in[0,1],\ L\ge.23$ | 9904 | 19
R4 | $a\in[0,.02],\ g\in[0,1]$ | 9 | 5

只在 $t>7/320$，前两域 $k>.135$，R2、R3 的 $V_*>.82$，或 R3 的 $.23^2 V_*>t$ 时剪枝。R2 不额外要求 $L\le.23$ 即验该套常数。每条真实参数都进入一对兼容的伸缩盒和压缩盒，交叠处可选任一套。闭盒触零时仅外包相应正参数；没有把 $t=0$ 当作两个不同谱节点。
