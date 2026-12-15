# J43/J44　整条十一低槽的保护：每个一般十五高部上至少两个 B 位移高度

\(Y=X^{32}+\sum_{i=5}^{30}Y_iX^i+Y_3X^3\bmod E\)，
\(E=\langle1,X,X^2,X^4\rangle,\ E_+=\langle X,X^2,X^4\rangle\)。
按 [J44BF](../J44BF/README.md) 分记
\[
 \mathcal H=Y_{16..30},\quad B^+=(\mathcal H,Y_{15}),\quad
 z_m=(Y_7,Y_9,\ldots,Y_{14}),\quad y_l=(Y_3,Y_5,Y_6,Y_8).
\]
一般指删去真代数闭集。闭包和内部都取在**完整 27 维**欧氏空间。B 是有序原图，不再除交换。

**结论。** 对每个一般实 \(\mathcal H\)，有至少两个互异的有限高度 \(Y_{15}\)，各自满足：

* 对**任意** \((z_m,y_l)\in\mathbb R^{11}\)，该点在 B 实像闭包的**内部**。更强地，在它附近，除了这张位移面本身，两侧**每个**目标都有真实正则 B 逆。面上只保证闭包，不以无穷远参数作有限原逆。
* 对任意紧 \(K\subset\mathbb R^7\)，存在包含 \(\{B^+\}\times K\) 的 23 维开邻域 \(\mathcal O\)，使 \(\mathcal O\times\mathbb R^4\subset\overline{\operatorname{im}B}\cup\overline{\operatorname{im}A}\)。这里没有 BF 的中槽例外平面。没有断言宽度对无界 \(z_m\) 一致。

高度由 [J44BC V2](../J44BC/README.md) 的同一组 \(D=j^\circ=0\) 实旗给出，但**不是** BC 的 β 指标切值，也不是 BF 所用的 C 穿越面。一般 \(\mathcal H\) 上新、旧两组高度互不相交。共同开缺口在这种固定高部中不能穿过任一新高度；并未排除相邻高度之间或外侧有缺口，未判定联合稠密性或 \(d(6)\)。

**依赖。** [J44AD §2](../J44AD/README.md)、[J44BE §1](../J44BE/README.md) 及 [上游双除法](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/b-beta-orientation.md) 给 B 回读；BC §5（38e815ae7725fbd27b5cd420369934ed8cf32334）给 60 个一般复旗、每种 h 号都有实旗；BF §1（6d3cabaf9a2adc2552b5e8ef941398e58ae5e5e9）给中心换元。本页让十二次的四次槽、常数槽同时发散，**构造**这些低维高部上的真实解，不是 AD 所排除的一般竖线上的情形。新增之处在于同一十一行的正则化、位移和低部一致性，而非新的边界清单。

## 1　位移

\(\operatorname{res}\) 取无穷远 \(X^{-1}\) 系数，\([\,]_+\) 取多项式部（含常数）。用旗参数 \(A,B\)，并记 \(M=Y_{30},N=Y_{29}\)，
\[
 \begin{aligned}
 k&=(M-3A)/2,&\ell&=(N-3B)/2,&
 \chi&=(5AB-AN-BM)/2+Y_{27}/3-MN/6,\\
 h&=\chi-A\ell-Bk+2k\ell,&(u,v)&=(2k-A,2\ell-B),&
 \Lambda&=2uv-h,\\
 L&=X^4+kX^2+\ell X,& Z&=L-uX^2-vX .
 \end{aligned}
\]
令 \(H_b=X^8+AX^6+BX^5+\chi X^3\bmod E_+\)，由 \(Y-H_b^3 L^2\) 的 \(28,26,25\) 槽为零依次解其 \(4,2,1\) 槽，常数零。按 BF §1，令
\[
 p=(Y-H_b^3L^2)_{23}/3,\quad n=\operatorname{res}(Y/(H_b^2 L)),\quad
 \lambda=p/h,\quad K_0=-n/h-3\lambda^2/4,\quad H=H_b-\lambda Z,\quad J_0=L+3\lambda/2.
\]
用唯一分解
\[
 [Y/H^2]_+=H(J_0^2-K_0)+2J_0 U_0-2N_0,\quad U_0\in E_+,\quad N_0\in E,\qquad
 R=\operatorname{res}(Y/H^2).
\]
记 \(\bar P=(P_2-kP_4,P_1-\ell P_4)\)，\(\Phi=\det((u,v),\bar N_0)\)。用 BF (2)，\(K_0=\Phi=0\) 正是 BC 的 \(D=j^\circ=0\)，因为 \(D=h^2 K_0,\ j^\circ=-4h\Phi\bmod K_0\)。在此处
\[
 \bar N_0=\tau(u,v),\qquad \tau=-\frac{T^\circ}{12h^2(u^2+v^2)},\qquad
 R=R^\circ/h^2 .
\]
只用如下条件：
\[
 K_0=\Phi=0,\qquad hu(u^2+v^2)\tau\Lambda\det\frac{\partial(K_0,\Phi)}{\partial(A,B)}\ne0 .
                                                                         \tag{1}
\]
给定 \(\mathcal H\) 即可检查。每旗的**位移高度**为
\[
                         R+2\tau\Lambda=0 .                              \tag{2}
\]
R 对 \(Y_{15}\) 斜率一；(2) 故在每个横截实旗附近给出光滑面。BC 原位为 \(R=0\)。此处**不**需 \(uv/h\) 的大小条件，也不把 (2) 称为 β 指标的切值。

## 2　真正十一行

未知数**依序**为 \(A,B,x,y,a,b,f,g,z,w,t\)，在 \(h\ne0\) 内。设
\[
 \begin{split}
 \alpha&=t^3a,\qquad \alpha_0=\alpha+2tz/h,\quad J=J_0-\alpha_0/2,\quad \eta=xX^2+yX,\\
 S&=t((fX^2+gX)L+zX^3)+\eta,\qquad P=HJ+S,\\
 s&=1/t,\quad d=w/t^3,\quad \beta=(b-2)/t,\qquad T=P+sJ+d .
 \end{split}                                                             \tag{3}
\]
最后一行只在 \(t\ne0\) 用。对除式 \(U=P,T\) 定义
\[
 \begin{aligned}
 V&=[Y/U^2]_+,\quad Q=[Y/U]_+\bmod U,\quad W=[U/V]_+,\quad L_0=U-VW,\quad K=V-ZW-hX^3,\\
 F&=(L_0)_6,\quad G=(L_0)_5,\quad H_\Psi=(L_0)_3-\ell F-kG,\quad
 \Psi=(V_4-A^2)Q_{11}+BQ_{10}+AQ_9-Q_7,\\
 e&=(Q_{10}+\alpha F)X^2+(Q_9+\alpha(G-Ah))X,\\
 \mathbf C(U)&=\mathbf v\{\alpha(hX^3V-ZL_0)+\alpha^2 ZK-\alpha^3Z^2+(V-\alpha Z)e-Q\}.
 \end{aligned}
\]
其中 \(\mathbf v(D')=(m,n',D'_3-\chi D'_8-\ell m-kn')\)，\(m=D'_6-AD'_8,n'=D'_5-BD'_8\)。下标 P 或 T 表示用哪个除式。以下是恒等式：
\[
 \begin{gathered}
 Q_{11}=h\alpha,\quad (F,G,H_\Psi-Q_{11})=3t(f,g,z),\quad
 \Psi-\alpha H_\Psi=hF_0,\quad F_0=K_0-\alpha^2/4+3t^2z^2/h^2-6t^2fg/h,\\
 \mathbf C(T)=\mathbf C(P)-6st(f,g,z).                                   \tag{4}
 \end{gathered}
\]
**核算。** 先用 P。比较多项式部得 \(V=H+\alpha_0 Z-2t(fX^2+gX)+\text{常数}\)，\(W-J\) 为常数，\(K\in E\)。代入 \(P-VW\) 即得 F、G 和 \(H_\Psi=\alpha_0 h+tz\)。又用 \(P=HJ+S\) 展开
\[
 \operatorname{res}\frac Y{P^2}=h\alpha_0-2tz,\qquad
 \operatorname{res}\frac{YJ}{P^2}
 =\alpha_0 Q_{11}-\Psi=h(\alpha_0^2/4-K_0)-2\alpha_0tz+6t^2fg .
\]
首式是 \(Q_{11}\)；第二式中间等号用 \(J/P=1/H+O(X^{-14})\)，右式依次用 \(J_0=J+\alpha_0/2,\ \operatorname{res}(S/J)=tz\) 和 \((S^2)_{11}=2t^2fg\)，更高项阶数不足。改用 T，V 减 \(2s\)，W 不变，\(L_0\) 加 \(sJ+d+2sW\)，Q 模 E 加
\[
          2s(P-V_PJ)-2d V_P-sQ_{11}X^3 .
\]
这是展开 \(Y/T\) 到二次，\([Y(sJ+d)^2/P^3]_+\in E\)。故 \(Q_{11},\Psi,e,F,G,H_\Psi\) 不变。再用 \(ZJ\equiv ZW\equiv V_P-hX^3\bmod E\)，即得 (4)。

所需前四行及未消极点的七行为
\[
 F_0=0,\quad\mathbf C(P)-3b(f,g,z)=0,\qquad
 \operatorname{res}\frac{Y}{T}(1,X,X^2,J,XJ,X^2J,J^2)=0                  \tag{5}
\]
（向量各分量分别取留数）。七行在余式 \(Y\bmod T\) 的 \(11,10,9,7,6,5,3\) 槽依次有主元 1，且全杀 \(E+\mathbb RV_T\)：\(V_TJ/T=1+O(X^{-4})\) 且 \(V_TJ^2/T=J+\text{常数}+O(X^{-2})\)。故七行等价于余式在该五维空间内。

**原图回读。** 取 \(U=T\) 的量。由 (4) 得 \(\mathbf C(T)=\beta(F,G,H_\Psi-Q_{11})\)。置
\[
 D_*=V-\alpha Z-\beta,\quad Q_b=T+\alpha D_*-\alpha K+2\alpha^2 Z+\beta W+e,\quad
 Q_* = Q_b+([Y/T]_+-D_*Q_b)_8 .
\]
则 \(E_5=[Y/T]_+-D_*Q_*\in E\)：展开未调常数的差模 \(E+\mathbb RV\) 有
\[
 Q-\alpha(hX^3 V-ZL_0)-\alpha^2ZK+\alpha^3Z^2-(V-\alpha Z)e+\beta(L_0-\alpha hX^3).
\]
其 \(11,10,9,7\) 槽依次由 \(Q_{11}=h\alpha,e,\Psi=\alpha H_\Psi\) 消去，余由三行消去。于是取 \(\rho=(Y\bmod T)_8\)，
\[
                  Y=T(D_*Q_*+E_5)+\rho D_*\bmod E,\qquad
                  Q_*-T-\alpha D_*\in E.                                 \tag{6}
\]
这是原六门：先作 \(X^2,X^4\)，第三门的两个首一四次取二、一次槽 \((d',e'),(A-d',B-e')\)，任取 \(2d'\ne A\) 解 \(d'B+(A-2d')e'=\chi\) 后加 E 得 \(D_*\)。第四门取
\((D_*+e_4 X^4+e_2 X^2+e_1 X)L+mD_*+E\)；
\(T_{10}=A+k,T_9=B+\ell,T_7=A\ell+Bk+\chi\)，由 \(8,6,5\) 槽依序解 \(e_4,e_2,e_1\) 后三次槽关于 m 的斜率正是 h，故得 T。余两门由 (6)。全程无需另除 \(\alpha,F,\rho\) 或任何低部读出。

## 3　七行同时约去极点

记 \(L_{ij},M_{ij},N_{ij},O_{ij}\) 分别为 \(YX^i J^j\) 除以 \(P,P^2,P^3,P^4\) 后的留数。置
\(\mu=-3(z+vf+ug)\)，按 \(i=1,2\) 依序记 \(f_i=(f,g)_i,\ a_i=(u,v)_i\)。用到
\[
 \begin{gathered}
 M_{00}=h\alpha,\quad M_{01}=-hF_0-\alpha tz,\\
 N_{00}=N_{10}=N_{20}=N_{01}=N_{11}=N_{21}=N_{02}=0,\quad N_{i2}=-3tf_i,\quad N_{03}=t\mu,\\
 O_{ij}=0\ (0\le i\le2,\ 0\le j\le3),\qquad
 O_{04}=0,\quad O_{i4}=a_i,\qquad O_{05}=\Lambda .
 \end{gathered}
\]
前两项见 §2。N 的前两列次数不足或次高项缺失，第三列比较
\(YJ^2/P^3=J_0^2/J-3S/H+O(X^{-4})\)，其中第一项为多项式加 \(O(X^{-4})\)。对 \(N_{03}\)，\(Y/H^3\) 缺 \(-1\) 次，首修正只需 \(-3SJ/H\)。O 的非零项只读 \(YJ^4/P^4=L^2/H+O(X^{-4})\) 的 \(-2,-3\) 和 \(YJ^5/P^4\) 的 \(-1\)；后者因 \(J-J_0\) 是常数而 \(L^2/H\) 缺 \(-1\) 次，实际为 \(\operatorname{res}(L^3/H)=6k\ell-3kB-3\ell A+2AB-\chi=\Lambda\)。

把 (5) 的七行按 \((sJ+d)\) 展开到三次即止（四次时最高 \(32+8+16-60< -1\)）。分别在第 1、4 行减去 \(hs F_0,hd F_0\)，再依序乘 \(1,t^3,t^3,t,t^3,t^3,t^3\)，得解析七行
\[
 \begin{aligned}
 g_0&=L_{00}-haw+t^3az,\\
 g_i&=t^3 L_{i0}-M_{i0}w-t^2M_{i1}-3t^2 f_i,\quad i=1,2,\\
 b_0&=t L_{01}+t^2azw-M_{02}+\mu,\\
 b_i&=t^3 L_{i1}-(M_{i1}+6f_i)w-t^2M_{i2}+tN_{i3}-a_i,\quad i=1,2,\\
 b_*&=t^3 L_{02}-M_{02}w-t^2 M_{03}+2\mu w+tN_{04}-\Lambda .             \tag{7}
 \end{aligned}
\]
例如第 4 行原为
\(L_{01}-dM_{01}-s M_{02}+s^2N_{03}\)，消去 \(hdF_0\) 后乘 t 即上式。所有等式沿 \(t\ne0\) 是可逆行操作。

## 4　极限和剩余导数

取 \(t=0,F_0=0\)，故 \(K_0=0,J=J_0,P=HJ_0+\eta\)。写 \(\bar N_0=(n_2,n_1)\)。直接比较多项式部和留数，
\[
 \begin{aligned}
 (M_{10},M_{20})&=2(\bar U_0-(x,y)),& (M_{11},M_{21})&=-2\bar N_0,\qquad M_{02}=R,\\
 \mathbf C(P)&=(2n_2,2n_1,-2(vn_2+un_1)-R).                              \tag{8}
 \end{aligned}
\]
具体地，M 的两向量用
\[
 Y/P^2=H+2(U_0-\eta)/J_0-2N_0/J_0^2+
     [Y-H^3J_0^2-2H^2(J_0U_0-N_0)]/(H^2J_0^2)+O(X^{-10});
\]
方括号分子次数至多 15。\(M_{02}\) 中直接用 \(YJ_0^2/P^2=Y/H^2-2\eta J_0+O(X^{-2})\)。
另有 \(V=H+2(U_0)_4\)，以及
\[
 [Y/P]_+\equiv H^2J_0+2HU_0-H\eta-2[HN_0/J_0]_++R X^3 \pmod E .
\]
这里省去的 \((\eta^2-2U_0\eta)/J_0,\ 2N_0\eta/J_0^2\) 的多项式部都在 E。故 \(e=2[(\bar U_{0,2}-x)X^2+(\bar U_{0,1}-y)X]\)，而
\(\mathbf v([HN_0/J_0]_+)=(n_2,n_1,-vn_2-un_1)\)。由此得 (8)。

在 \(b,w\ne0\) 处先用 (5) 的三行解 \((f,g,z)\)，于是 \(\mu=R/b\)。由 \(g_i=0\) 得 \((x,y)=\bar U_0\)，由 \(g_0=0\) 得 \(a=L_{00}/(hw)\)。在 \(b=1\) 旁把 w 换作 \(w'=w(2/b-1)\)。最后四行成为
\[
 b_0=R(1/b-1),\qquad (b_1,b_2)=-2w'\bar N_0-(u,v),\qquad b_*=w'R-\Lambda . \tag{9}
\]
因此给定 (1)–(2)，恰有
\[
 b=1,\quad w=w'=-1/(2\tau),\quad
              (f,g,z)=(2\tau u,2\tau v,-2\tau h)/3.                    \tag{10}
\]
反之在此点旁 \(t=0\) 的解要求 (1)–(2)。按行序 \(F_0,\mathbf C(P)-3b(f,g,z),g_0,g_1,g_2,b_0,b_1,b_2,b_*\)，前十行对除 t 外的十变量可逆：先作上述解，\(b_0\) 用 \(R\ne0\)，\(b_1,b_2\) 等价于解 \(w'\) 和 \(\Phi=0\)（用 \(n_2\ne0\)）；后者和 \(K_0=0\) 横截。消去后最后一行记为 \(\widetilde b_*(Y,t)\)。在 \(t=0\) 处，它对 \(Y_{15}\) 斜率恰 w，不为零。

**关键点：在 (1)–(2) 上 \(\partial_t\widetilde b_*(Y,0)\) 不读任何 \(Y_i,\ i<15\)。** 计算此 Schur 补时，允许在 0 阶和 1 阶同时丢掉 \(g_0,b_0\) 两行对 t 的直接偏导，理由如下。

1. 在 \(t=0\) 先只消去除这两行和末行外的八行，把 \(a,b\) 当参数。由 (8)–(9)，\(A,B,x,y,w'\) 不依赖 \(a,b\)，且末行 \(w'R-\Lambda\) 也不依赖它们。因此这两个参数沿 t 的隐式导数对末行无贡献。虽 a 的初值用到低部，但在所保留九行中它只随 \(t^3a\) 出现。
2. 剩余九行的值及其一阶 t 项只读 \(Y_{15..30}\)。\(F_0\) 和 C 用到的商 \([Y/P]_+\) 最低只取至三次槽；取模减去 \(PV\) 不引入更低系数。式 (7) 中余下的一阶项只可能涉及 \(M_{i0},M_{i1},M_{02},N_{i3},N_{04}\) 及高变量；这些留数最低读到 \(Y_{15}\)。这也说明不能直接删去未消元的 \(tL_{01}\)，它出现在正好已处理的 \(b_0\) 行。

## 5　一般性、异高和全靶量词

(1)–(2) 的带旗关联是不可约有理开片。可取如下 15 个参数：
\[
 A,B,k,\ell,\chi,H_4,H_2,H_1,(J_0)_0,\ (U_0)_4,(\bar U_0)_2,(\bar U_0)_1,\ (N_0)_4,(N_0)_0,\tau.
\]
给 \(H_0=0\)，令 \(N_0=(N_0)_4 L+\tau(uX^2+vX)+(N_0)_0\)，以下式读出 \(Y_{15..30}\)：
\[
                         H^3 J_0^2+2H^2(J_0U_0-N_0)-2\tau\Lambda X^{15}.
\]
反解见 §1：从 \(J_0\) 常数得 \(\lambda\)，以 \(H_b=H+\lambda Z\) 回读，最高各槽、23 槽和 \(K_0=0\) 正是 BF §1 的三角恒等式。因 R 对 \(Y_{15}\) 为 1，最后一槽也恢复。上述参数化涵盖带守卫的每个分支，不只某一实连通分量。

**非零余量。** 取
\[
 (A,B,k,\ell,h)=(4,3,1,3,6),\quad
 H=X^8+4X^6+3X^5+X^4+15X^3+2X^2-3X,\quad J_0=L+7,
\]
\[
 U_0=5L+4X^2+2X,\quad N_0=3J_0+3(uX^2+vX)+1,
\quad Y=H^3J_0^2+2H^2(J_0U_0-N_0)+H(RX^7+X^4+2X^2+X+1)+5X^7+X^{10}
\]
（取 \(R=-2\tau\Lambda,\tau=3\)）。原顺序解为
\((4,3,4,2,280,1,-4,6,-12,-1/6,0)\)。
脚本用 \(\mathbb Q[\epsilon]/(\epsilon^2)\) 直接求十一行 Jacobian 行列式和前十阶主子式，分别为
\[
               -970080,\qquad 27720,\qquad
               \partial_t\widetilde b_*=-8084/231 .
\]
故该斜率在上述 15 维关联上不恒零。清去已列分母后，斜率失败部投影至 \(\mathcal H\) 的闭包维数至多 14；§4 已证明这里无需删去任何低部。结合下段，一般实 \(\mathcal H\) 上每一实旗都通过。

**各旗和各高度。** BC §5 证明了 \(D=j^\circ=0\) 的一般复旗 60 个，全部简单且 \(hT^\circ\ne0\)，并由 \(D=0\) 的每 h 号两端的变号证每号至少一个实点。补检 (1) 的余下守卫以及 (2) 的异高。取相同的 \(Y_*=X^{32}+X^{29}+X^{27}+2X^{15}\)，在 BC 的 \(\mathbb F_{65521}[A]/(\operatorname{Res}_B(D,j^\circ))\) 中用其带号余子式回代 B。脚本复核 60 次首项、平方自由、回代与所有单位，另有 \(uv\Lambda(u^2+v^2)\) 为单位。以当前 \(Y_{15}=2\) 为原点，旧、新位移为
\[
          v_0=-R^\circ/h^2,\qquad v_1=v_0+\frac{T^\circ\Lambda}{6h^2(u^2+v^2)} .
\]
各自 0 到 59 次幂的行列式为 9298、10181；两代数直积中 \((v_0,v_1)\) 的 0 到 119 次幂行列式为 37816。因此一般两组 120 个复位移互异。另核 \(v_1\) 与 BC 中心候选位移 53620 不等。四个 A 守卫沿 BF §4，前三个在此特化为 \(1/2,1/2,-7/64\)，第四个在新高度为 \(291/128+v_1\)，亦为单位。这里 f 的次数达到 BC 普遍上界，非零特化给特征零中的非空开集，不以有限域点数作实根数，也不把这一特化当成斜率在所有旗非零的证明。所有一般性条件是有限个非空代数开的交。

**全空间结论。** 固定任一这样的实高部及实旗，在其位移高度与**任意十一低槽**上，十一行的解析隐函数定理给局部唯一解支；\(t=0\) 恰在所选光滑面，\(\partial_{Y_{15}}t=-w/\partial_t\widetilde b_*\ne0\)。因此两侧任一点都用 (3)、(6) 回读同一目标的真实有序 B 逆。这个局部解析右逆保证 27 维有序图 Jacobian 满秩（七个八次参数，十个十二次参数，\(\alpha\)，两份 E 和 \(\rho\)）。\(T_0\sim w/t^3\)，故面上不由该支给出有限参数，但每点在完整 B 闭包的内部。

最后按 BF §4 所引 [A 外区定理](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-exterior.md)，在 \(\{B^+\}\times K\) 的闭有界邻域内留四守卫，四低槽某个一致闭盒之外在 A 闭包。对含盒边的紧积取上述 B 邻域的有限覆盖，再缩小 23 维开邻域即得结论。不能把逐个有限低部的隐函数半径当成整张非紧平面上统一的宽度。

## 6　复核

同目录只需 python-flint 0.9.0：

~~~text
python3 -B verify-shifted-height.py --cross
~~~

除 §5 两项精确证据外，在示例取 \(t=\pm1/13\) 后，按 (5)、(7) 用 \(19,18,17,15,11,10,9,7,6,5,3\) 槽的三角主元解出对应的不同目标，逐门核 (6) 并从原式直接求 27 阶行列式。两点仅作代数校验，不用来推断任一给定高度的两侧。跨核模式另在八组未解有理输入核 (4)–(7) 和四种整块低部替换核 Schur 导数。相关方向的全称结论来自证明而非样本。日志 crossJ44BG.log。经典证明加精确算术复核，非 Lean。
