# J43/J44　B 的实际切值与 C 的双侧补偿：同靶九行的穿越

设 \(Y=X^{32}+\sum_{i=5}^{30}Y_iX^i+Y_3X^3\bmod E\)，
\(E=\langle 1,X,X^2,X^4\rangle\)，\(E_+=\langle X,X^2,X^4\rangle\)。
沿 [J44BE](../J44BE/README.md) 分为三块实际系数：
\[
 B^+=(Y_{15},\ldots,Y_{30}),\qquad z=(Y_7,Y_9,\ldots,Y_{14}),\qquad
 y=(Y_3,Y_5,Y_6,Y_8).
\]
“闭包”总指完整 27 维实目标空间的闭包。res 是无穷远 Laurent 展开的 \(X^{-1}\) 系数，\([\,]_+\) 含常数。

**结论。** [J44BC V2](../J44BC/README.md) 的 \(D=j^\circ=0\) 实旗在 \(R^\circ=0\) 处切换 B 的 β 转交指标。在下文 (1) 守卫下，**同一位置**有一支 C 从无穷远穿过，给出下列保护。这里没有把 B 指标非零等同于指定目标有 B 逆，也不假定别的图是空的。

1. 每个满足 (1) 的 \(B^+_0\) 及其局部切面，带**全部 11 个**其余系数，都在 C 的实像闭包中。
2. 除去 z 中 (14) 的一张仿射超平面。对剩余部分中任意紧集 \(K_z\) 和任意四低槽紧集 \(K_y\)，\(\{B^+_0\}\times K_z\times K_y\) 有一个完整开邻域落在 C 闭包中；切面的**两侧**，一般点有真正的有序正则 C 逆。更具体的逐点守卫见 §4。切面本身不当作有限原逆。
3. 若另有 BE §5 的四个 A 高守卫，存在 \(\{B^+_0\}\times K_z\) 的 23 维开邻域 \(\mathcal O\) 满足
\[
           \mathcal O\times\mathbb R^4\subset
           \overline{\operatorname{im}C}\cup\overline{\operatorname{im}A}.
\]
因此共同开缺口内若有一列 \(B^+\to B^+_0,\ z\to z_*\)，即便 y 不受限，\(z_*\) 也须在 (14) 上。这不反推该面真有缺口，更不是全局联合稠密性的判定。

**与已有证明的关系。** B 的切面方程、横截和一般异高归 BC §§1,5（38e815ae7725fbd27b5cd420369934ed8cf32334）；[J44AF §§1–2](../J44AF/README.md) 给 C 商的五行，[J44O §3](../J44O/README.md) 给八次常数逃逸的展开和一般位置的排除。特别是 O §3.3 已有本页 (11) 的极限方程；该处研究**一般高部**，从而排除所需的平行关系。本页反过来证明该特殊平行关系恰与 B 的实际切面相接，在同一组全靶变量上加余式、算穿越导数，构造真正的 C 原逆。四守卫的 A 外区沿 BE §5 所引上游。这里只处理能给出同靶保护的情形，不声称分类了所有逃逸。

## 1　B 的实切面，和 C 的中心

取旗参数 \(A,B\in\mathbb R\)（字母也用作图名）。记 \(M=Y_{30},N=Y_{29}\)，
\[
 \begin{split}
 k&=(M-3A)/2,\quad \ell=(N-3B)/2,\quad
 \chi=(5AB-AN-BM)/2+Y_{27}/3-MN/6,\\
 h&=\chi-A\ell-Bk+2k\ell,\quad (u,v)=\mathbf a=(2k-A,2\ell-B),\quad
 \gamma=uv/h,\\
 L&=X^4+kX^2+\ell X,\qquad Z=L-uX^2-vX .
 \end{split}
\]
用 BC 的八次 \(H_b=X^8+AX^6+BX^5+\chi X^3\bmod E_+\)，常数取零，按 \(28,26,25\) 槽依次补 \(4,2,1\) 槽，使 \(\Delta=Y-H_b^3L^2\) 次数至多 24。置
\[
 p=\Delta_{23}/3,\quad n=\operatorname{res}\frac{Y}{H_b^2 L},\quad
 r_b=\operatorname{res}\frac{Y}{H_b^2},\quad \lambda=p/h,\quad
 D=-3p^2/4-hn.
\]
\(\mathbf m^0,\mathbf f^0,\mathbf L\) 分别是 \(Y/(H_b^2 L),Y/(H_b^2L^2),H_b/L\) 乘 \(X^i\) 取留数的二元组（依次 \(i=1,2\)）。定义
\[
 \mathbf m^\beta=\mathbf m^0+\lambda\mathbf f^0/2+
 \frac nh\left(\mathbf L+\frac56\lambda\mathbf a\right),\quad
 j^\circ=2h\det(\mathbf a,\mathbf m^\beta),\quad T^\circ=6h^2\mathbf a\cdot\mathbf m^\beta,\quad
 R^\circ=h^2(r_b-2p\Delta_{24})+p^3+2hpn .
\]
这正是 BC (1) 的三个量。条件为
\[
 \boxed{\quad D=j^\circ=R^\circ=0,\qquad
  hT^\circ\det\frac{\partial(D,j^\circ)}{\partial(A,B)}\ne0,\qquad
       0<\gamma<2,\quad\gamma\ne\tfrac12 .\quad}                       \tag{1}
\]
前三者中，前两式只读 \(Y_{16..30}\)，后一式对 \(Y_{15}\) 斜率 \(h^2\)，故是 16 维中光滑的局部切面。只要 BC 的一般异高条件成立，这个 \(Y_{15}\) 就给 \((d_+-d_-)/2\) 的单位跳变；本页不要异高条件来证明 C 的结论。

转到 C 的物理中心：
\[
 H=H_b-\lambda Z,\qquad J=L+3\lambda/2,\qquad K_0=D/h^2,\qquad
 R=\operatorname{res}\frac Y{H^2}.
\]
在 \(h\ne0\) 邻域定义
\[
 D_2=[Y/H^2]_+-H(J^2-K_0)=2JU_0-2N_0,\qquad U_0\in E_+,\quad N_0\in E.
\]
对 \(P\in E\) 记 \(\bar P=(P_2-kP_4,P_1-\ell P_4)\)。关键联系为
\[
 \boxed{\quad R=R^\circ/h^2,\qquad
 -2\bar N_0=\mathbf m^\beta+2K_0\left(\mathbf L+\tfrac53\lambda\mathbf a\right).\quad} \tag{2}
\]

**验证。** 写 \(W_b=H_b-ZL\in hX^3+E\)，\(a_4=(W_b)_4\)。展开 \(H^3J^2\)，相对 \(H_b^3L^2\) 的一次项 \(3\lambda H_b^2 L W_b\) 正好改 23 槽 \(3p\)；二次项最高 24 且无 23，更高项更低。故 \(Y-H^3J^2\) 次数至多 24 且 23 槽为零。另有
\[
 \operatorname{res}\frac{YZ}{H_b^3L}=3p,\qquad
 \operatorname{res}\frac{YZ^2}{H_b^4L}=-h,\qquad \operatorname{res}\frac H L=h
\]
（代 \(Y=H_b^3L^2+\Delta,\ ZL=H_b-W_b\)）。由此
\[
 \operatorname{res}\frac{Y-H^3J^2}{H^2L}=n+3\lambda^2h-\tfrac94\lambda^2 h=-K_0h.
\]
于是 \(D_2\) 次数至多 8、7 槽及 \(\operatorname{res}(D_2/L)\) 都为零。先用 \(8,6,5\) 槽唯一解 \(U_0\)，留数条件正好令 \(N_0\) 缺三次，故分解存在唯一。

同样代入两项关系，
\[
 \operatorname{res}\left(\frac{YZ}{H_b^3},\frac{YZ^2}{H_b^4},\frac{YZ^3}{H_b^5}\right)
   =(n-h\Delta_{24}-3p a_4,\ 2ha_4+3p,\ -2h).
\]
用 \(1,2,3,4\) 系数展开 \((1-\lambda Z/H_b)^{-2}\) 即得 (2) 第一式。为核另一式，令
\(\epsilon=Z/H_b-1/L=-W_b/(H_b L)\)。在 \(Y/(H^2 J)\) 提出 \(Y/(H_b^2 L)\) 后，乘子至所需阶为
\[
 1+\frac{\lambda}{2L}+\frac{9\lambda^2}{4L^2}+\frac{5\lambda^3}{8L^3}
              +2\lambda\epsilon+\frac{3\lambda^2\epsilon}{L}+O(X^{-16}).
\]
乘回后 \(1/L^2,1/L^3,\epsilon,\epsilon/L\) 对二元留数分别贡献
\(\mathbf L,-\mathbf a,0,-\mathbf L\)（未含各自系数）。而 \(H/J\) 的二元留数是 \(\mathbf L+\frac52\lambda\mathbf a\)：展开 \(1/J\)，并用 \(Z/L\) 的二元留数为 \(-\mathbf a\)。故
\[
 \mathbf m^0+\lambda\mathbf f^0/2-\tfrac34\lambda^2\mathbf L-\tfrac58\lambda^3\mathbf a
  =-K_0(\mathbf L+\tfrac52\lambda\mathbf a)-2\bar N_0 ,
\]
右边由 \(D_2\) 分解。整理即 (2)。

在 (1) 下得到
\[
 K_0=R=\Phi=0,\quad \Phi=\det(\mathbf a,\bar N_0),\quad
 \bar N_0=\tau\mathbf a,\qquad \tau=-\frac{T^\circ}{12h^2\|\mathbf a\|^2}\ne0.
                                                                    \tag{3}
\]
\(dK_0,d\Phi\) 对旗参数独立：在 \(K_0=0\) 沿 \(dK_0=0\) 方向有 \(d j^\circ=-4h\,d\Phi\)。

## 2　同一目标的 C 九行

另取实未知 \(d,r,s,m,\delta,\omega,t\)，共九个未知，\(\delta>0\)。先在 \(t\ne0\) 写
\[
\begin{split}
 V&=dZ+rX^2+sX,\quad \sigma=\operatorname{res}\frac{VL^2}H=us+vr-hd,\qquad
 C=H+t^2 V+t^{-1},\quad K=t^2\delta,\\
 T&=\sqrt{Y/C+K C^2},\quad M_0=[T]_+,\qquad
 S=-(\operatorname{res}TX)X^2-(\operatorname{res}TX^2)X,\\
 I&=Y\bmod C,\quad R_c=[Y/C]_++K C^2-M_0^2,\quad
 \pi(F)=(F_6-AF_8,F_5-BF_8,F_3-\chi F_8),\\
 \mathbf D&=\pi(L^2)=(u,v,2k\ell-\chi),\qquad
 \Theta=(M_0\bmod C)_{6,5,3}.
\end{split}
\]
根号是无穷远的首一形式根。取行
\[
\begin{array}{rl}
 F_0=&-2\operatorname{res}T/h,\\
 G=&2\operatorname{res}(TJ),\\
 \mathcal U=&\pi((mL+S)^2)+K\pi(R_c+2CS-2m(M_0-CL)),\\
 P=&I_7+G/t,\\
 \mathcal Z=&\Theta/t^2-\omega t^3 I_{6,5,3}.
\end{array}                                                         \tag{4}
\]
**九行全零，且 \(h\delta t\omega\ne0,\ \delta>0\)**，则取
\[
 q=\pm t\sqrt\delta,\qquad
 \mathsf M=M_0+m,\quad\mathsf N=q C+(mL+S)/q,\quad
 \beta=1/(\omega t^5).
\]
有
\[
 Y=C(\mathsf M^2-\mathsf N^2+\kappa C+V_e)+\beta\mathsf M\bmod E,
 \qquad V_e\in E.                                                    \tag{5}
\]
确实，\(F_0=G=0\) 即 AF (2) 的两标量行（J 与 L 只差常数）。由展开前五个负次系数，\(R_{c,11}=0,\ R_{c,10}=-2S_2,\ R_{c,9}=-2S_1,\ R_{c,7}-A R_{c,9}-B R_{c,10}=0\)。而 \(\mathsf M_{10}=A+k,\ \mathsf M_9=B+\ell,\ \mathsf M_7=\chi+A\ell+Bk\)，缺 11 次，所以 \([\mathsf M/C]_+\in E\)。
\(\mathcal U=0\) 正好给
\[
 [Y/C]_+-\mathsf M^2+\mathsf N^2
  =R_c+2CS-2m(M_0-CL)+(mL+S)^2/K-m^2\in E+\mathbb R C .
\]
最后 \(I_7=0,\ I_{6,5,3}=\beta\Theta\) 给余式；商中再减 \(\beta[\mathsf M/C]_+\) 解出 \(\kappa,V_e\)。以上所有系数都在同一个 Y 上复原。

头两门 \(X^2,X^4\)，第三、四门按 [J44AS V3 §2](../J44AS/README.md) 恢复 \(C,\mathsf M\)：第三门两首一四次相乘，令 \(a=A/2+1\)，解 \(aB+(A-2a)b=\chi\)，差入 E。第四门用
\((C+e_4X^4+e_2X^2+e_1X)L+w C+E\)，按 \(8,6,5\) 解 \(e_4,e_2,e_1\)，3 槽对 w 主元 h。第五门算 \((\mathsf M+\mathsf N)(\mathsf M-\mathsf N)\)，加 \(\kappa C+V_e\) 后第六门乘 C，最后线性读出。这里不调用 AF 的正域总计数，只用五行等式的充分性，不需 \(\ell-B\ne0\) 或 \(K_0>K\)。

## 3　九行在零处的真实延拓

以下所有 \(O(t^j)\) 指系数解析展开；除注明外不先施加 (4)。为防止视逃逸为有限逆，保留 \(t=0\) 的独立标记。先列式：
\[
\begin{aligned}
 F_0&=K_0-t^2\delta-\tfrac34t^4\operatorname{res}(LV^2/H)/h,\\
 G&=R+\tfrac32 t\sigma+O(t^2),\qquad
 I_7=-R/t+\operatorname{res}(Y/H)-3\sigma+O(t),\\
 t^3 I_{6,5,3}&=-\mathbf D+O(t),\qquad \Theta/t^2=-\tfrac32\pi(LV).
\end{aligned}                                                         \tag{6}
\]
特别是 P 的极点在**不使用其他方程时**已抵消。
\[
\begin{aligned}
 S&=S_*-\tfrac34t(rX^2+sX)+O(t^2),\qquad
 (S_{*,2},S_{*,1})=\bar N_0\quad\text{在 }K_0=0,\\
 \mathcal U(0)&=\pi((mL+S_*)^2)+\tfrac34\delta\mathbf D,\\
 \partial_t\mathcal U(0)&=-\tfrac32\pi((mL+S_*)(rX^2+sX))-\delta\pi(JU_0)
                \quad\text{在 }K_0=0 .
\end{aligned}                                                         \tag{7}
\]

**核算根与商。** \(T^\natural=\sqrt{Y/H}=HJ+U_*+O(X^{-1})\)，
\(U_*=U_0-K_0[H/J]_+/2\in E\)，由 \(D_2\) 分解。因此
\(2\operatorname{res}(T^\natural J)=R\)：\((T^\natural-HJ)^2/H\) 无留数。
在 \(K_0=0\) 上 \(T^\natural=HJ+U_0-N_0/J+O(X^{-4})\)，给 \(S_*\)。
按 AF (5) 以 \(t^2V,c=t^{-1}\) 位移，得 (6) 的 \(F_0\)。也可直接展开 \((1+(t^2V+c)/H)^{-1/2}\)：在 \(\operatorname{res} T\) 中，关于位移的一次项无留数，二次项只留 \(3t^4\operatorname{res}(LV^2/H)/8\)，三次最高为零次且缺下一项；根在 \(K\) 的一次项贡献 \(Kh/2\)，更高过低。

在 G 和 S 中，\(c^2\) 项最高零次缺下一项或更低，纯 c 的项因 \(U_*\in E\) 无留数。\(cK\) 项最高也是零次缺下一项或更低。唯一的 t 一阶项来自 \(3ct^2 JV/(4H)\)；\(\operatorname{res}(J^2V/H)=\sigma\)，而 \(JV/H\) 乘 \(X^i\) 的留数对为 \((r,s)\)，给上述 G、S。

为逐项复查余式，用 O §3.1 的双除，暂置
\[
 \begin{gathered}
 C_b=H+t^2V,\quad T_b=[\sqrt{Y/C_b}]_+=C_bJ_b+U_b,\quad
 R_b=[Y/C_b]_+-T_b^2,\quad I_b=Y\bmod C_b,\\
 (U_b^2+R_b,J_bU_b)=(C_bG_0+I_0,\ C_bG_1+I_1),\qquad \deg I_i<8 .
 \end{gathered}
\]
这里 \(J_b=J-3t^2d/2,\ \deg U_b\le6,\ (U_b)_{6,5,3}=-3t^2\pi(LV)/2\)。从 \(T^\natural\) 展开，\(T_b\) 的一次位移在 \(6,5,3,8\) 槽由 \(-t^2JV/2\) 给出，二次位移至多四次缺三次，更高不影响这些槽。商和余式直接相乘核实：
\[
 \begin{aligned}
 [\sqrt{Y/C}]_+&=T_b-cJ_b/2,\qquad
 M_0=T_b-cJ_b/2+K [C_b^2/T_b]_+/2,\\
 I&=I_b-cI_0+c^2(2I_1+G_0)-c^3(J_b^2-C_b+2G_1)+c^4,\\
 [Y/C]_+-(T_b-cJ_b/2)^2&=R_b-c(J_bU_b+G_0)+c^2(3J_b^2/4+2G_1)-c^3 .
 \end{aligned}                                                        \tag{8}
\]
\([C_b^2/T_b]_+\in E\)。因 \(J_b\in E\)，\(\Theta=(U_b)_{6,5,3}\)。
\(G_0,G_1\) 次数分别至多 \(4,2\)；\((I_0)_7=\operatorname{res}(Y/C_b^2)=R+O(t^2)\)，且
\[
 (I_1)_7=(U_b)_3+(\ell-B)(U_b)_6+(k-A)(U_b)_5=-\tfrac32t^2\sigma.
\]
故 (8) 给 (6) 的两条 I 展开。

在 \(\mathcal U\) 里面，额外 K 修正乘外层 K 后在 \(\pi\) 下为 \(O(t^2)\) 或更低量级，\(cS\) 和 \(m c(J_b/2+L)\) 都入 E。由 (8)，投影只可能留下 \(3Kc^2\mathbf D/4\) 和 \(-Kc\,\pi(J_bU_b+G_0)\) 这两项至一阶。\(t=0,K_0=0\) 时 \(U_b=U_0\)，\(R_{b,11}=0\)，于是 \(G_0\) 至多二次；这给 (7) 末式。由此 (4) 均为可去极点的解析式。

## 4　求穿越，控制全部低槽

先不取 G，在 \(t=0\) 解另八行。由 (6) 得
\[
 F_0=K_0,\qquad \mathcal Z=-\tfrac32\pi(LV)+\omega\mathbf D,\qquad
 P=\operatorname{res}(Y/H)-\tfrac32\sigma .                           \tag{9}
\]
在 \(Z,X^2,X\) 基上，\(V\mapsto\pi(LV)\) 的三列为
\((0,0,-h),(1,0,\ell),(0,1,k)\)。因此
\[
 V=\tfrac23\omega L,\quad
 \tfrac32\sigma=\omega(2uv-h),\quad
 \omega_0=\frac{\operatorname{res}(Y/H)}{2uv-h}.                       \tag{10}
\]
用 \(\parallel\) 表前两槽，\(F(z')=z'_3-\ell z'_6-kz'_5\)，则 \(F(\mathbf D)=-h\)。在 (3) 上，
\[
 \mathcal U_\parallel(0)=(m^2+3\delta/4+2m\tau)\mathbf a,\qquad
 F(\mathcal U(0))=-h(m^2+3\delta/4)+2\tau^2uv.                         \tag{11}
\]
故
\[
 m_0=-\tau\gamma\ne0,\qquad \delta_0=\tfrac43\tau^2\gamma(2-\gamma)>0 .
\]
这八行对 \(A,B,m,\delta,d,r,s,\omega\) 的导数可逆。先用 \(dK_0=0\)，
在此切空间上用 \(\det(\mathbf a,\mathcal U_\parallel)\) 给 \(2m_0\,d\Phi=0\)，于是旗参数不动。
(11) 对 \(m,\delta\) 的两行标量独立（加上末式除以 h 后出现 \(2m\tau\)）；(9)–(10) 解最后四个，一切主元由 (1) 保证。

由此八行随 t 和完整 Y 局部解析可解。以 \(a_*\) 表在**固定目标**下旗参数对 t 的导数，则
\[
 dK_0(a_*)=0,\qquad
 d\Phi(a_*)=\frac{\delta_0}{2m_0}\det(\mathbf a,\bar U_0).             \tag{12}
\]
因为在 (10) 有 \((r,s)\parallel\mathbf a\)，(7) 对应的第一项前两槽与 \(\mathbf a\) 平行，第二项用 \(\pi(JU_0)_\parallel=\bar U_0+(U_0)_4\mathbf a\)。故消去后 G 的 t 导数为
\[
                         \mathfrak g=dR(a_*)+\operatorname{res}(Y/H) .  \tag{13}
\]
\(dK_0,d\Phi,dR\) 均为对旗 \(A,B\) 的微分。固定 \(B^+_0\) 后，唯一要除去的中槽仿射超平面是
\[
                      dR(a_*)+\operatorname{res}(Y/H)=0.                \tag{14}
\]
第一项只读 \(B^+_0\)，第二项对 \(Y_7\) 斜率 1，因 H 缺七次而不读 \(Y_8\)，也不读更低的 y。

在 (14) 外，九行全 Jacobian 可逆。解得的 \(t=0\) 局部恰对应所选高切面：由 \(F_0,\mathcal U\) 和 \(m\ne0\) 先得 \(K_0=\Phi=0\)，再由 G 得 \(R=0\)；反之用同一支的 (9)–(11)。等价地，若 \(\rho(B^+)\) 表在局部唯一的 \(D=j^\circ=0\) 上取 R，则 \(t=-\rho(B^+)/\mathfrak g\) 至一阶，\(\partial_{Y_{15}}\rho=1\)。因而沿 \(Y_{15}\) 两侧都有实 \(t\ne0,\delta>0\) 的同靶解，而非一个平方根侧。

**真实守卫。** 在 \(\omega\ne0,\ t\ne0\) 时，(5) 给有序原 C 参数对目标的局部解析右逆，故原 Jacobian **正则**。参数数为八次 C 的 7 个自由数，十二次 \(\mathsf M\) 的 10 个，\(\mathsf N\) 的 4 个，\(\kappa,V_e,\beta\) 的 6 个，共 27。两种 q 是有序的两个解，互换因子后不再重复计。若中心 \(\operatorname{res}(Y/H)\ne0\)，则在足够小邻域内 \(\omega\ne0\) 自动成立，两侧**每点**都可读。

即便中心 \(\omega_0=0\)，在 \(t\ne0\) 的解上 \(\omega=0\) 也只给可去的薄集。此时 \(\mathcal Z=0\) 强迫 \(V=0\)。固定 \(V=\omega=0\)，其余六行在全关联上独立：\(F_0,G\) 对 \(Y_{19},Y_{15}\) 为三角主元 \(-1/h,1\)；\(S,M_0\) 不读 \(Y_{14},Y_{13},Y_{11}\)，\(\mathcal U\) 对这三槽为三角主元 K；P 对 \(Y_7\) 主元 1。固定后的未知只剩 \(A,B,m,\delta,t\) 五个。因此像维至多 \(27+5-6=26\)，可删去真代数闭集。这没有把 \(\omega=0\) 强作有限 \(\beta\)。由稠密扰动得整个邻域的 C 闭包；再扰动 \(Y_7\) 也得切面上 (14) 本身的闭包保证。

**一致性。** 对 (14) 外的紧集 \(K_z\) 与任意紧 \(K_y\)，在 \(\{B^+_0\}\times K_z\times K_y\) 上取有限子覆盖，局部均可保持同一切面分支，得到开邻域。若还有四个 A 守卫，在 \(\{B^+_0\}\times K_z\) 周围先取闭有界邻域保四守卫。由 [BE §5](../J44BE/README.md) 引用的 [A 外区定理](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-exterior.md)，在此高紧集上 y 的一个固定闭盒外全在 A 闭包。这里 \(S^s=[\sqrt Y]_+\)，\(R^s=Y-(S^s)^2\)，所需非零量为
\[
 S^s_{13},\quad S^s_{11}-3S^s_{13} S^s_{14}/4,\quad
 -2[v'^9]\sqrt{v'^{16} S^s(1/v')},\quad R^s_{15}
\]
（\(v'\) 是级数变量）。\(R^s_i-Y_i\) 在紧集中有界，冻结的其他平方根坐标也在紧集。取该闭盒为 \(K_y\)，用上段含盒边的开邻域，最后才缩小至某个 \(\mathcal O\times K_y\)。这没有断言对无界 z 的统一宽度。

## 5　可独立核查的非空性和一条真原图弧

**已有 B 切点。** 取 BC 的 \(Y_*=X^{32}+X^{29}+X^{27}+2X^{15}\)；
沿 BC 原六个实盒按中心 A 递增，分别把 \(Y_{15}\) 平移 \(-R^\circ/h^2\)。盒上由有理系数绝对值界，\(\gamma\) 分别在
\[
 (1.74,1.75),\quad(118,119),\quad(38,39),\quad(1.50,1.51),\quad
 (1.77,1.78),\quad(2.61,2.62).
\]
因此第 **1、4、5** 个过 (1)，并保四个 A 守卫；其余三个未过本页条件，不反推 C 无逆。严格不等式、横截、异高在小扰动下保持，故也可取 BC 所需的一般 \(Y_{16..30}\)。

**原图校准。** 取 \(A=B=-1,\ k=\ell=0,\ h=\chi=2/3,\ L=J=X^4\)，
\[
 H=X^8-X^6-X^5+X^4+\tfrac23X^3+2X^2-3X,\quad U_0=4X^2-2X,\quad N_0=X^2+X.
\]
以下式给出高槽 \(Y_{15..30}\)：
\[
                  H^3L^2+H^2(2LU_0-2N_0).
\]
再取
\[
 (Y_7,Y_9,Y_{10},Y_{11},Y_{12},Y_{13},Y_{14})
 =(-968/9,-94,125/3,-2075/18,1013/9,47/6,86/3),\quad
 y=(-566/9,5/4,157/2,832/9).
\]
此时 \(\tau=1,\gamma=3/2,\delta_0=\omega_0=1,\ m_0=-3/2\)，且
\[
 \frac{\partial(D,j^\circ,R^\circ)}{\partial(A,B)}
 =\begin{pmatrix}-4/3&8/3\\80/3&8/3\\16/9&16/9\end{pmatrix},\quad
 a_*=(-4/21,-2/21),\quad
 \mathfrak g=-8/7+4/3=4/21.
\]
首两行行列式 \(-224/3\)，四个 A 守卫为 \((-3/2,1/16,65/256,-140455/18432)\)。

脚本另取 \(q=t,\ \beta=t^{-5},\ m=-3/2+2t,\)
\[
 V=\tfrac23X^4+t(-\tfrac{16}3X^2+\tfrac83 X)+t^2(21X^4-\tfrac{29}3X^2-\tfrac{74}3 X),
\]
\(Y_{18},Y_{17}\) 沿 t 斜率 \(3,-1\)，由 (4) 依次解 \(Y_{19},Y_{15},Y_{14},Y_{13},Y_{11},Y_7,Y_6,Y_5,Y_3\)，其余不动。插值得候选后，在 \(\mathbb Q[X,t]\) 中直接逐系数核实 (5)：以
\[
 c=tC,\quad m'=t\mathsf M,\quad n'=t\mathsf N,\quad w'=t^5(\kappa C+V_e)
\]
验 \(c(t^3(m'^2-n'^2)+w')+m'=t^6Y\bmod E\)，并检验各列规范、\(n'-tc\in E_+\)、\(w'\) 的分解和弧中心。这一步不靠插值次数上界保证恒等。除 \(Y_{18},Y_{17}\) 外，高槽一阶仅 \(Y'_{15}=-16/3\)。故固定旗时 \((D,j^\circ,R)'=(0,-16/3,-4/3)\)；为留在 \(D=j^\circ=0\) 上应加旗速度 \(-a_*\)，得到 \(\rho'=-4/21\ne0\)。弧确实穿过所述切面；\(t=0\) 处 \(C_0=1/t\) 发散，不是给出的有限逆。另在 \(t=\pm1/64\) 以六门回读并直接求有序图秩 27。此弧只作校验，任意低部和一般切面的结论来自 §§1–4。

## 6　复核

同目录、无需网络或其他目录，仅用 python-flint 0.9.0：

~~~text
python3 -B verify-cut-crossing.py --cross
~~~

普通模式复核压缩盒、弧恒等式、有理导数及实际原门；跨核模式另在八组有理输入用原始平方根递推核 (2)、(4)、(6)–(7) 的相应系数。固定 V 时 (4) 已消极点，t 次数至多 24 即够：\(C-H\) 至多二次、最高 X 次为四，每次在无穷远级数至少降四阶；\(K C^3/Y\) 用去至少八阶、K 本身二次。取 T 至 \(X^{-5}\) 即够，故其各所用系数 t 次至多 8，平方商加 K 后至多 18。直接 \(Y\bmod C\) 每用一次变系数至少降四阶，乘 \(t^3\) 后也至多 19。脚本的 26 点插值在此界内，有限例不替代一般恒等式的证明。日志 crossJ44BF.log。全部为经典推导和有理核验，不是 Lean 形式化。
