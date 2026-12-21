# 有序 B 只有 p 发散、q 趋零时的两端排除

沿 B-END-INDEX，A,B,k,l,χ 属于原旗，沿 B-ANGLE-EVEN 的普通 P 系数。
目标有界，假设 \(Y_{29}\) 与 \(H_0=S_{14}S_{13}-4S_{11}/3\) 的模离零。
**结论** 在 \(|p_{\rm old}|\to\infty,\ q_{\rm old}\to0\) 的实弧上，
梯度七行、\(\sigma=h\alpha\)、第八行及 \(M_5=0\) 只余 B-ANGLE-ESCAPE 的 51 个实方向；每个第三槽非零，所以无原图端。
无需 \(h_{\rm old}\) 离零，新增排除均不用第三槽或固定标签维数。
脚本 b_angle_pzero.py 用 B-ANGLE-EVEN 同一环境，另引 b_angle_out、b_angle_escape。

## 1　统一记录和有界图

置 \(a^2=p_{\rm old}/8,\ \epsilon=Y_{29}/(8a^3)\)，先按 a 作物理伸缩。
所有奇量另除以 \(\epsilon\)，两个奇项相乘须补回 \(\epsilon^2\)。
a 纯虚不影响记录量为实。此后
\[
 p=8,\quad q=8q_{\rm old}/Y_{29},\quad
 h=5q-32H_0/(p_{\rm old}Y_{29}),\qquad h,q\to0.
\]
极限 \(A=2,k=-3,B=2,l=1,\chi=2\)，目标奇部只余 \(Y_{29}=8\)。
记 \(P_{8,6,4,2,0,5,1}=(u,v,w,s,t,d,e)\)，
\(P_3=o+k d+l(v-2ku)\)，o 是伸缩记录后的 \(\theta\)。取
\[
 X=v-Au,\quad Y=d-Bu,\quad r_0=s-kw,\quad j_0=e-lw.
\]
\(L_{\rm pol}=X_{\rm raw}^4+kX_{\rm raw}^2+lX_{\rm raw}\) 中奇项按约定恢复。
将 \(\Phi=\operatorname{res} Y_{\rm raw}\log(P/X_{\rm raw}^{12})\) 也除一次奇因子。
以 \(u,w,X,Y,r_0,j_0,t\) 求七梯度。记
\[
 \Phi=-\sigma t^2/2+tg+\varphi,\quad
 \sigma=2(o_*-o)=h\alpha,\quad
 o_*\to-2,\quad o_0=\theta_0\to18.
\]
沿 B-EIGHT-POLES，\(-g_w=m(L_{\rm pol})\)，故在解上有精确式
\[
 g=\sigma t,\qquad g_w=(o-o_0)\alpha,\qquad
 h\varphi_w+(o-o_0)g=0.                                      \tag{1}
\]
\(g_w\) 的二次部 \(3hu^2-6XY\)，一次部的系数是有界量加
\(-6ou\)（此处指这一项以外有界）。所以
\[
 |o|=O(1+|hu|+\sqrt{|h|(1+|u|+|X|+|Y|+|XY|)}).               \tag{2}
\]
也可由 \(m(L_{\rm pol})\) 的 13 阶卷积直接读出。商的比例向量为
\(C=\pi(D_0 L_{\rm pol}-P)\)，\(W=\pi G''\)，
\(M_5=C_6W_5-C_5W_6\)。两个精确中心
\(X_c=-C_6/3=X-c_6,\ Y_c=-C_5/3=Y-c_5\) 满足
\(c_6\to1/3,\ c_5\to1\)。直接取 \(m(L_{\rm pol})\) 的 X,Y 一次项，或用
B-FIFTEEN 的中心二次型，可得
\[
 g_w=-6X_cY_c+3hu^2+(40+o(1)+3\sigma)u+O(1+|\sigma|).
                                                               \tag{3}
\]
这里以及下文 \(o(1)\) 为小量，单独的 o 是参数。

物理 P 有界而奇记录无界时，B-ANGLE-EVEN §§7.1、7.2 仍适用。
具体地，\(h\to0\) 只使 (2) 更强。若物理 d 非零，M5 的三次项迫
\(\alpha\) 有界，故物理 \(m(L_{\rm pol})\to0\)，再同该页
\(v=2u+1/3\) 的有理排除。若物理 d 零而 e 非零，同页用 \(\nabla U=0\)；
两者都零、但记录无界时由 (2) 知 o 相对最大记录量消失，仍得同页 (3)。

若记录也有界，第八行首先迫 \(o\to-2\) 或 \(o\to18\)。
此时按形式 \(\epsilon^2=0\) 取极限。
倒序 P 的系数是
\[
 (1,0,-1,3,u,-2,v,d,w,o-3d+v+6u,s,e,t).
\]
\(C_6=6u-3v+1,\ C_5=6u-3d+3\)。
当 \(o=-2\)，由 \(g_w\) 行有 \(\alpha=m(L_{\rm pol})/20\)。
当 \(o=18\)，必 \(|\alpha|\to\infty\)，第 6、5 槽的 \(\alpha^3\) 系数趋
\(8,0\)，故 \(d=2u+1\)。
两个有理多项式系统只留七梯度及前者的 M5 或后者的 d 等式。
程序 bounded 在模 65521 上核验两张仿射图的确定性首项理想均含 1。
它用 B-ANGLE-EVEN 令该处 \(m,d,e,o\) 同比例增长，取奇项一次部。
第一图 W 先置该页 \(o=22-2m-20\alpha\) 后再取项。

**特征零的补充。** 两系统若有复解则有代数数解，固定在 65521 上的延拓绝对值。
下文一并处理此非阿基米德情况。记录 \(\epsilon=0,\ h=q=0\)，只使用七梯度
以及第一图的 \(\alpha=m(L_{\rm pol})/20,M_5=0\) 或第二图的 \(d=2u+1\)。
第二图不能直接用 (1)，只保留 \(g=\sigma t\)、七梯度和 \(o=18\)。
所有比较改读成剩余类等式及严格大小，尺度可取代数闭包中所需绝对值的元素。
凡借用 B-ANGLE-OUT 的实或复分类处，另述所需模检验。

## 2　第一次物理无界缩放

取 B-ANGLE-OUT §1 的
\[
 T=\max(1,|u|^{1/2},|v|^{1/3},|w|^{1/4},|s|^{1/5},|t|^{1/6},
              |\epsilon d|^{2/7},|\epsilon e|^{2/11}).
\]
在剩余域论证中若 \(T=1\)，而 d,e 有一非整，同 B-ANGLE-EVEN §6 的
最后一图，o 有界。故只需 \(T\to\infty\)。
再按 \(\sqrt T\) 物理伸缩，以撇号记实际物理量，\(\delta=\epsilon/T^{3/2}\)。
由 (2)，\(o'=\epsilon o/T^{9/2}\to0\)。
若 \(d'\ne0\) 且 \(v'\ne0\)，则 \(m(L_{\rm pol})'\sim6v'd'\)，
第八行给 \(|\alpha'|^2\asymp1/|h'|\)，其中 \(h'=h\delta/T\)，
故 \(p'\alpha'\) 无界，M5 矛盾。这里若 h 为零则 \(\sigma=0\)，
\(o=o_*\) 有界，\(|\alpha'|\gg1/|p'|\) 可从第八行直接看出。
其余 \(d',e'\) 非零图与 B-ANGLE-OUT §1 完全相同，故两者皆零。
剩余域中没有实际物理 d,e 项。

置 \(N=\max(1,|d|/T^2,|e|/T^4)\)。
将奇部的一阶记录按 N 归一，和 B-ANGLE-OUT §2 同样得到
\[
 U=R=0,\qquad \nabla(a_1J+b_1R+c_1U)=0,\qquad a_1J=0,
\]
其中 \(B_0=1+uZ^2+vZ^3+wZ^4+sZ^5+tZ^6,\ H_i=[Z^i]B_0^{-1}\)，
各偶量用第二次伸缩值，\(U=H_{11},R=H_{13}\)，
\((a_1,b_1,c_1)\) 是 \((1,d/T^2,e/T^4)/N\) 的极限。
新项为
\[
 J=3H_{15}+vH_{12}+8[Z^{15}]\log B_0.
\]
由 (2) 有 \(o/(NT^3)\to0\)。当 \(v=0,s\ne0\) 时 J 的 \(s^3\)
系数为 \(-1/3\)，B-ANGLE-OUT 同一排除照用，包括剩余域。

当 \(v\ne0\)，取 \(l_1=s/v,j_1=v^2\)，把 U,R,J 各除以 v 加波浪号。
有精确式
\[
 \frac{\widetilde J+2u\widetilde R+w\widetilde U}{j_1}
 =-l_1^3/3+3l_1^2u-6l_1u^2+3l_1 w+t+10u^3/3-4uw-2j_1/5=:K_* .
\]
先按旧页解两约束 \((j_1,t)=(N_0,P_0)/\Delta\)。
\(\Delta\ne0\) 时，\(f=\Delta K_*((N_0,P_0)/\Delta)\) 必奇异。
程序 first 在有理及剩余域核验 \(u=1\) 时 \(f,f_{l_1},f_w\) 无公共根，
\(u=0,l_1=1\) 时 f 无重根。
若 \(\Delta=0\)，在 \(u=1\) 上 \(N_0=P_0=0\) 时
\(\widetilde U_t,\det d_{w,l_1}(\Delta,N_0)\) 非零，故两约束独立，
但 \(K_*\) 限于所余直线斜率非零，矛盾。
\(u=0,l_1=1\) 则 \(\Delta,N_0\) 互素。
\(u=l_1=0\) 时 \(N_0=-18w^3\)，余 \(w=0\) 时同旧页，
因 \(\widetilde J_t=j_1\ne0\)，只可
\(b_1\ne0,a_1=c_1=0,\ t=2j_1/3\)。

在最后候选上回第一次记录，\(|v|\asymp T^3,\ |d|\gg T^2\)。
第二个非整图 \(d=2u+1\) 已矛盾。其余 \(m(L_{\rm pol})\sim6vd\)；
由 (2)、第八行得 \(|\alpha'|^2\gg |d|/T\)，
这里 \(\alpha'=\alpha/T^2\)，非整图直接由 \(\alpha\asymp vd\)。
按 B-ANGLE-OUT §2 的高槽系数，第六、五槽在第二缩放下为
\[
 C=(-3v'+O(1/T),-3d'+O(\delta)),\quad
 [(\alpha')^2]W=(-v'+O(1/T),-d'+O(\delta)),\quad
 [(\alpha')^3]W=(8/T,q\delta).
\]
奇槽可同时理解成除 \(\delta\) 后的记录，\(d'/\delta=d/T^2\)。
M5 二次系数除 \(\delta\) 后是 \(O(1+N/T)\)，更低为 \(O(N)\)。
若 \(N\gtrsim T\)，三次系数的 \(d'/T\) 项独大，因 \(q\to0\)，矛盾。
故 \(N\ll T\)。于是 \(1/T,\ |o|/(NT^3),\ |\delta N|^2\) 皆为 \(o(1/N)\)，
其余有界高系数漂移在 J 首次出现时只有 \(o(1/N)\)。
按上面一阶系统对实际归一偶量用 Euler，U、R 余项及五行误差均
\(o(1/N)\)，得 \(15J/N=o(1/N)\)。但此处
\(\widetilde J=4j_1^2/15\ne0\)。故 \(v/T^3,s/T^5\to0\)。

最后沿 B-ANGLE-OUT §3 的 \(A_*=\max(1/T,|v'|,|s'|)\)，
\(D_*=|\delta|N\)。若 \(D_*^2/A_*\) 不趋零，
则 \(\delta/D_*\to0\)，该页三次奇部的排除逐字适用。
因为 \(p'=8/T,q'=q\delta\)，h 的相对项也消失，剩余域没有这一图。
故 \(D_*^2=o(A_*)\)。

## 3　偶面缩放及统一的支撑界

本节以后 \(R,L,D\) 是正尺度，不再表示上节的多项式。
先取 \(R=T^2\)，置
\[
 L=\max(1,|X|/R,|r_0|/R^2),\quad
 D=\max(|h|/L,|q|,L^2/R,|Y|/R,|j_0|/R^2).
\]
非整图选同样大小的域元素代替正实尺度。
则 \(L\ll\sqrt R,\ |\epsilon|^2D^2\ll RL\)。记
\[
 (U,W,b)=(u/R,w/R^2,t/R^3),\quad
 \mathbf X=(x,r)=\left(X/(8RL),r_0/(8R^2L)\right),\quad
 \mathbf Y=(y,j)=\left(8Y/(RD),8j_0/(R^2D)\right),
\]
\[
 H=h/(LD),\quad Q=8q/D,\quad K=512L^2/(RD),\quad
 V=-\alpha/(2R),\quad c=1/L.
\]
\(H,Q,K,y,j\) 不全零，\(L\gg1\) 时 \(\mathbf X\ne0\)。
由 (2) 及 \(D\ge1/R\)，\(|o|=O(RLD)\)。
极限复用同名。以下 H 是此比值，\(H_*,L_*,M,g_*,R_0\)
用 B-ANGLES §1 的 \((U,W,b)\) 齐次式，矩阵 M 与向量 \(g_*\) 分别对应
该页 M,g。定义
\(\Psi=\psi_{\rm escape}/256\)，即 B-ANGLE-ESCAPE §1 的
\(\Psi_{\rm there}-L_*/256\)，在 U 上齐次化。
按 X 方向取其三次部为
\[
 C=-r^3/3+3r^2Ux-6rU^2x^2+3rx^2 W+b x^3+10U^3x^3/3-4Ux^3 W.
\]
此节 \(L=O(1)\) 时改取 \(L=1\)，D 仍按上式重定。

**支撑。** 把势除 \(R^7LD\)。
七权部就是 B-ANGLES；六权无 \(Y,j_0,o\) 的部分在
\(L=1\) 时贡献 \(K(\Psi+L_*/256)\)，在 \(L\gg1\) 时只留 KC。
其余严格消失。逐项说明如下。对形状单项式记角权
\(i\)（按 \(u,X,Y,w,r_0,j_0,t,o\) 为 \(1,1,1,2,2,2,3,1\)），
用 n 数 X、\(r_0\)、o，用 m 数 Y、\(j_0\)、o。则
\(4i+2n+3m\le33\)，等于 32 不可能。
归一项至多
\[
 R^{i-7}L^{n-1}D^{m-1}|\epsilon|^{2\lfloor m/2\rfloor}.
                                                               \tag{4}
\]
因一个奇项至少花一次 \(\epsilon\)，总余次为奇，卷积的界在
\(v=Au+X,\ d=Bu+Y,\ s=kw+r_0,\ e=lw+j_0\) 下保持。
若 \(m=0,i\le5\)，用 \(D\ge L^2/R,\ L^2\ll R\)，注意 \(i=5\) 时 \(n\le5\)。
若 \(m\ge1\)，用 \(\epsilon^2D^2\ll RL\)；奇数 m 余界至多
\((L^2/R)^{7-i-(m-1)/2}\)，指数为零时已有严格小因子。
偶数 m 类似且另带一次 \(\epsilon\)。因此所述均为系数收敛，可求导。
同法对商，第六槽除 \(8R^3L\)、第五槽乘 \(8/(R^3D)\)，在
V 有界时用 B-ANGLE-ESCAPE (3)，大 L 时额外保留的唯一项
是第五槽的 \(-3Kx^2\)。具体六槽相对下一阶的 \(X\) 增长至多 \(O(L/R)\)，
两个 Y 的项至多 \(O(|\epsilon|^2D^2/(RL))\)，
五槽两 X 项正是上述项，因它的物理余次 15 只容两个 X。
商最高三次 \(\alpha\) 系数精确是 p、q，无须对 V 一致有界作假设。

### 3.1　\(L\gg1\) 的非塌缩角

假设 \(U,W\) 不全零。因 \(RLD\to\infty,\ o_*,o_0\) 有界，
(1) 和 (2) 给 \(H\to0\) 时 \(o/(RLD)\to0\)，即 \(HV\to0\)；
H 离零时 V 有界。所余势为
\[
 F=H(H_*+VL_*)+Q g_*^t\mathbf X+\mathbf X^t M\mathbf Y+KC.
\]
七式是固定 V 的七个梯度，若 H 非零还要
\[
 6xy+H(6VU-3U^2-2V^2)=0,\qquad
 QxF_0+2V(xj-ry)-3Kx^3=0,\quad
 F_0=-8V^3+20V^2U-18VU^2+5U^3.
\]
这里第二式来自 M5，V 引起的线性 \(F_1xy\) 相消。
程序 big 对 U 或 W 的首非零元、x 或 r 的首非零元分别归一，
后者可用 \(\mathbf X\) 伸缩、\(\mathbf Y,Q\) 逆伸缩和 K 负三次伸缩。
第一对梯度 \(M\mathbf X=0\)。H 零时其余五行对 \(Q,K,y,j\)
须秩小于四，用五个四阶子式直接排除；剩余域 \(H=Q=0\) 则按 K,y,j
首个非零分三图。H 非零时同除 H，四图除 \(U=x=1,r\ne3\) 外全是小单位理想。
余图由 extra 核验。取五行及上面二式对 \(Q,K,y,j,H\) 的七行五列阵，
取五行子式。先用 \(M\mathbf X=0\) 第二行消 b，主元 \(2r-6\)，
第一行清分母后得关于 W 的三次 f。各子式对 f 取余，按脚本顺序第一式
和其后五式对 V 取结式，再模 f，与 f 对 W 取结式。
去掉 r−3 幂后公因子次数已由 87 降至 26 再至 0。

### 3.2　L 有界且 \(H\to0\) 的非塌缩角

取 \(L=1\)。由 (2) 有 \(HV=O(1)\)。若 V 有界，\(HV\to0\)，
否则将 \(g_w=(o-o_0)\alpha\) 除以 \(R^2D\) 得
\(HV-10K/256\to0\)。故七式来自
\[
 P=Q(R_0+g_*^t\mathbf X)+(g_*+M\mathbf X)^t\mathbf Y+K\Psi',
 \qquad
 \Psi'=\Psi\quad\text{或}\quad \Psi+10L_*/256
\]
（依次 V 有界、无界）。非整两图也完全相同，直接用 \(o=-2,18\)，
无需有 V。程序 small 在 \(H=Q=0\) 的模素数两图中按
\(K,y,j\) 首个非零归一，仅七式即矛盾。
在特征零，若 \(U=0,W=1\) 以同一五行四阶子式法也已排除。

余下 \(U=1\)，记 \(\Delta=\det M\)。
若 \(\Delta=0\)，由 \(M\mathbf X+g_*=0\) 及 B-ANGLES §2，
W 满足
\[
 f_9=(3W^3-6W^2+9W-4)
 (12W^6-48W^5+95W^4-104W^3+78W^2-36W+7)=0.
\]
程序 singular 由 \(\Delta,\operatorname{adj}(M)g_*\) 的字典序基恢复 b，
用 \(M_{22}\) 恢复 r，余项均模 \(f_9\)。五个四阶子式同 \(f_9\)
在 \(\mathbb Q[x,W]\) 生成单位理想。

若 \(\Delta\ne0\)，写
\[
 \mathbf X=-M^{-1}g_*,\quad \mathbf h=M^{-1}\nabla_{\mathbf X}(256\Psi'),
 \quad \mathbf Y=Q\mathbf X-d_0\mathbf h,\qquad d_0=K/256.
\]
代回七式是两列
\(A=(7P_0,\partial_W P_0,\partial_b P_0)\)，
\(B=(6P_1,\partial_W P_1,\partial_b P_1)\)
的 \(QA+d_0 B=0\)，
其中 \(P_0=R_0+g_*^t\mathbf X,\ P_1=256\Psi'\) 已代入 \(\mathbf X\)。
程序 finite 证明 \(A\ne0\)，故 \(d_0\ne0\)。
若 V 无界，由 M5 三次项需 \(h_1+4=0\)（\(L_*\) 与 X 无关）。
若 V 有界，B-ANGLE-ESCAPE (4) 在未除 h 的形式给
\[
 6Qx^2+d_0(20V-20-24x-6xh_1)=0,
\]
以及该页 (5) 的 \(M_0/d\) 为零。故用 \(A_1\) 消去 \(Q/d_0\)
后线性解 V，代入三次式清分母得到 p。即使 \(A_1=0\) 也有
\(B_1=0\)，清分母式自动成立。
两列分别乘 \(\Delta^2,\Delta^4\) 清分母，三子式除尽 \(\Delta\) 因子。
以前一子式分别与后两式及额外 p（或 \(h_1+4\) 的分子）对 b 取结式，
公因子整除 \(f_9^{24}\)。对 A 的三个分量同算也只余 \(f_9\) 根。
在两个 W 数域中，分别取前两子式或 A 的前两式对 b 的公因子，
均整除 \(\Delta\) 的幂，故无根。以上皆为有理算术。

### 3.3　L 有界且 H 离零的非塌缩角

此时 V 有界。改以 H 作单位，回到 B-END-INDEX §1 的
\(p_{\rm old}\to\infty,q_{\rm old}\to0\) 非塌缩情形。
该页假设 \(h_{\rm old}\) 离零在此自动满足：
\(|q|=O(|h|)\)，而 \(h-5q=-32H_0/(p_{\rm old}Y_{29})\)。
该页非塌缩只列出 51 个实方向，**仅凭前十行不能将这 51 个全删去**。
每个上面 \(M_3\ne0\)，故对真实 B 无解；若只作前十行端点计数，
这些方向应按 B-ANGLE-ESCAPE 计入，不能漏计。
这一区没有剩余域问题。

## 4　常数项独大时的第二缩放

剩下 \(|t|=T^6\)，\(u\ll T^2,w\ll T^4\)。
保留 §3 的 L,D 定义，改取满足下列条件的最小 R：
\[
 R\ge\max(1,|u|,\sqrt{|w|}),\quad L\le R,\quad
 |\epsilon|D\le\sqrt{RL},\quad RL\le\eta\sqrt{|t|},
\]
其中 \(\eta\to0\) 充分慢。确实先把 \(T^2\) 乘一个趋零充分慢的因子，
由 §3 初始严格界，全部仍可满足。再取极小者，故
\(R^3,R^2L^2\ll |t|\)。剩余域时这些条件是赋值数的分段线性不等式，
可选充分接近 1 的 \(\eta\) 作严格比较，最小值可由代数闭包的取值群实现。
若 L 有界，必要时只把 L 和 D 按 \(L=1\) 重置，R 保持。

先令 R 发散，用 \(t\) 行有
\[
 o=o_*+O(R^4LD/|t|).
                                                               \tag{5}
\]
再将 \(\Phi+\sigma t^2/2\) 除 \(R^4LD t\)，求六个偏导。
除去严格低项，保留 §3 七权势与相应 \(\Psi\) 的 b 系数，
但此时 \(o\) 应取 \(o_*\)，故 \(HV=0\)。另有
\[
               -3 (L/R)(8x)^2(y/8) -\omega(y/8)^3,
 \qquad \omega=\epsilon^2D^2/(RL),                              \tag{6}
\]
因 \(t X^2Y\) 系数趋于 −3，\(tY^3\) 系数为 \(-\epsilon^2\)。

**界和 (6) 的核对。** 对角权 \(\le6\) 的项仍用 (4)。
t 一次项中，先用 \(|o|=O(RLD)\) 仅有 \(tX^2o\) 可能超界；
移至左侧 o 的主元 \(2t\)，因 \(X^2=o(|t|)\) 可吸收，
且 \(X^2=O(R^4LD)\)，得 (5)。
故在 (4) 每有一个 o，另乘 \(\min(1,R/L^2)\)；L 发散时还严格小，
因 \(RLD\ge L^3\)。t 零次项再乘 \(R^3/|t|\ll\min(1,R/L^2)\)；
故只须在这个附加因子取非严格上界时验证有界。
把 \(R,L,D,|t|,|\epsilon|\) 取对数，生成射线是
\[
 (4,i,j,\max(12,8+2i),0),\quad i=0,2,4,\quad
 j=2i-4\ \text{或}\ 2+i/2,
\]
及 \((0,0,1,0,-1),(0,0,0,1,0),(0,0,0,0,-1)\)。
程序 support 验这组比较。
在 t 一次项中，\(m=0\) 只有六权，
\(m=1\) 除已述 o 项只可能是 \(tX^2Y\)。
\(m=2\) 至多 \(O(\epsilon^2D/R)\)，\(m=3\) 只有 \(tY^3\)。
特别 \(m=1\) 的 \(tX^2Y\) **在普通坐标系数为 −3**：
倒序余二次给 \(-3(Y_{30}-4(A+k)+k)\to-3\)。
这里使用普通 w 坐标，未平移 w。

**消去。** 从 b 系数先求 r,j 驻点，混合主元 2。
若 \(L\gg1\)，得到 \(r=3Ux,\ j=3U(Q U+2y)/2\)。
记 \(\lambda=L/R\)。约化 t 系数是
\[
 G=H(-2U^4+3U^2W)-5Q U^3 x-6(U^2+W)xy+Kx^3
                 -24\lambda x^2y-\omega(y/8)^3.
\]
有 \(\partial_{U,W,x,y}G=0\)。因 \(L\gg1\)，有 \(x\ne0\)
（否则 r 也为零），所以最小 R 的最后一项不能取等，
先令 \(\eta\gg|X|/\sqrt{|t|}\) 即可。
若 \(\omega\ne0\)，D 严格大于 \(L^2/R,|q|,|h|/L\)，
故 \(H=Q=K=0,\ (y,j)\ne0\)，与 W 行迫 y 零矛盾。
若 \(\lambda\ne0\) 亦有 \(H=Q=0\)，故 \(y=0\) 后 x 行迫 K 零，矛盾。
故 \(U,W\) 不能皆零。若 \(U=0\)，W 行迫 y 零，y 行迫 W 零。
若 \(U\ne0\)，y、W、U、x 行依次给
\[
 W=-U^2,\quad xy=HU^2/2,\quad Qx=-4HU/3,\quad Kx^3=-20HU^4/9 .
\]
H 必非零。此时 \(|h|\asymp LD\gg1/R\)。
由 (5) 有 \((o-o_0)/(hR)\to0\)，故 (1) 末式迫 \(\varphi_w\)
在尺度 \(R^5LD\) 的首式消失。
对此断言须核 \(\varphi\) 的有界性；今 \(L^2/R\asymp D\to0\)，
因 \(Q\ne0,q\to0\)，故 §3 的 \(L\ll\sqrt R\) 界可用。
以 \(U=x=H=1\) 归一，\(\varphi_w\) 的该项却是 \(-49/9\)，
见 pole，矛盾。

若 \(L=1\)，令
\[
 P=H H_*+Q(R_0+g_*^t\mathbf X)+(g_*+M\mathbf X)^t\mathbf Y+K\Psi.
\]
取横向驻点
\(r=3U(U+2x)/2,\quad j=3U(-K+32QU+64y)/64\)。
用 \(\langle\cdot\rangle\) 表此代入并置 b 零。令
\(G=\langle P_b\rangle-\omega(y/8)^3\)。
同样 \(U,W,x,y\) 四行是 \(\nabla G=0\)。
若 \(\omega\ne0\)，则 \(H=Q=K=0,\ y\ne0\)；
W、x 行给 \(x=0,W=-U^2\)，U 行给 U 零，y 行矛盾。
故现在 \(U,W\) 至少一个非零。若 \(H=Q=K=0\)，相同前三行已矛盾。

由 (1) 及 (5) 有
\[
            H\langle P_W\rangle-(10K/256)G=0.                      \tag{7}
\]
确实 \(R^5LD\) 阶的 \(\varphi_w\) 可以直接用 §3，因为 \(L=1,\omega=0\)。
非整图 \(H=Q=0\)，此时 K 若不为零，第一图 \(o=-2\) 由 (1)
给 \(G=0\)，第二图 \(o=18\) 与 (5) 矛盾。

若 \(H\ne0,\ U\ne0\)，再取 M5 乘 b。令
\[
 \begin{aligned}
 A_6&=-18U^2-6Ux+2r,\\
 A_5&=-18QU^2-6Uy+2j-456KU/256,\\
 B_6&=2H\langle P_y+3U P_j\rangle-G\langle A_6\rangle,\\
 B_5&=2H\langle P_x+3U P_r+(3K/8)P_j\rangle-G\langle A_5\rangle .
 \end{aligned}
\]
则
\[
                     xB_5-(y-K/64)B_6=0.                          \tag{8}
\]
不能直接在 V 零时使用 M5，它会自动消失。
核对 (8) 时，以 \(m_{-i}=[X_{\rm raw}^{-i}]Y_{\rm raw}/P^2\)，
在商中先取 \(\alpha=0\) 的部分。比较
\([Y_{\rm raw}/P]_+=[P(Y_{\rm raw}/P^2)]_+\) 得
\[
 \begin{aligned}
 W_6|_0&=-g_Y-l g_{r_0}-(u-D_4-Ak)g_{j_0}+\sigma O(1),\\
 W_5|_0&=-g_X-(A+k)g_w-(u-D_4-k(A+k))g_{r_0}+kl g_{j_0}
                   +\sigma O(1+|u|+|X|).
 \end{aligned}                                                     \tag{9}
\]
\(D_4=[X_{\rm raw}^4]Y_{\rm raw}/P^2=-2u+O(1)\)，
隐含常数只用有界高位。这里 \(m_{-1}=\sigma\)，
\(m_{-2}=-g_{j_0},m_{-3}=-g_{r_0}\)，
\(m_{-5}=-g_w+k g_{r_0}+l g_{j_0}\)，
\(m_{-6}+k m_{-4}=-g_Y,m_{-7}+l m_{-4}=-g_X\)。
先以 \(tg_i=-\varphi_i\) 代入，按 §3 归一再乘 b，
(9) 里的 \(kl\) 项给 \(3K/8\)，绝不能直接删去。
由 \(bV\to-G/(2H)\)，只需补两槽对 V 的一阶系数，即上述 \(A_6,A_5\)。
两比例坐标归一后是 \(x,y-K/64\)，得 (8)。

脚本 pole 对 \(U=1,H=1\) 用四梯度及 (7)、(8) 验证单位理想。
对 \(H=0,K=1\) 在 \(U=1\) 及 \(U=0,W=1\) 已由 (7) 和四梯度
验证单位理想，\(Q=0\) 特例另验模 65521。
对 \(H=K=0,Q=1\) 的 \(U=1\) 同理。
仅余 \(U=0,W\ne0\) 时
\[
          x=y=K=0,\qquad (H,Q)\ne(0,0).
\]
非整域不会到此图。

**R 有界。** 此时 u,v,w,s 有界，\(\epsilon D\) 有界。
若 D 有界，\(o\to-2\)，(1) 给 \(g=\nabla g=0\)，
脚本 bounded 核验有理及剩余域均不可能。若 D 无界，由 (2) 有 \(o=o(D)\)，
同 B-ANGLE-OUT §§6、7 的 d 一次部计算完全不变。
具体第 1、2 行先消 s 及 \(e/d\)，给 \(|d|\asymp D\)，
\(e/d\to3u+3\)。再令 \(\lambda=\lim\epsilon^2d^2\)。
同一三元多项式 \(P_0\) 满足 \(\nabla P_0=0,\ P_0=3\lambda\)，
必 \(\lambda\ne0\)。若在剩余域，直接用 B-ANGLE-EVEN §6，
\(\lambda=0\) 已矛盾。其余
\(g/d\to 2\lambda,\ \varphi_w/d=O(1)\)，(1) 迫 \(o\to18\)。
于是 \(|\alpha|\to\infty\)，而物理 \(C_5\not\to0\)，
同 §1 的最高 \(\alpha^3\) 项矛盾。

## 5　四次槽独大

只余 \(|w|\asymp R^2,\ R\gg1\)，
\[
 \Gamma=\max(|h|,|q|),\quad \Gamma R\to\infty,\qquad
 Z_0=\max(1/\Gamma,|u|,|X_c|,|Y_c|/\Gamma,|\rho|,
                         \sqrt{|r_0|},\sqrt{|j_0|/\Gamma})\ll R,\qquad
 \rho=w^2/t .
\]
最后两项的严格界来自 §4 的横向驻点 \(r=j=0\)。
沿 B-ANGLE-QOUT §5 同一证明，交换两槽并保留 h 很小的可能。
用 (2) 有 \(o=O(\Gamma Z_0)\)，
\(g=O(|w|\Gamma Z_0^2)\)，所以 \(\sigma=o(\Gamma Z_0)\)。
取
\[
 S=3hu^2-6X_cY_c+40u,\qquad J=hu+qX_c+8Y_c+20/3.
\]
w 行及三形状行给
\[
 \begin{aligned}
 S+3\rho J&=o(\Gamma Z_0^2),\\
 6hu+40+h\rho&=o(\Gamma Z_0),\quad
 -6Y_c+q\rho=o(\Gamma Z_0),\quad -6X_c+8\rho=o(Z_0).
 \end{aligned}                                                      \tag{10}
\]
核对时以 §3 的 \(R=Z_0,L=1,D=\Gamma\) 作支撑界，
将 w 的次数单独保留。g 线性于 w，w 系数精确为 (3)；
\(\varphi\) 至多三次，三次系数是
\(hu+qX_c+8Y_c+20/3+o(\Gamma Z_0)\)。
其三形状偏导恰为 h,q,8，常数项可从 §3 的
\(K\Psi\) 中 \([W^3]\Psi=-1/384\) 及 \(Y-Y_c\to1\) 看出。
三次项不读 \(r_0,j_0\)，故其两行除 t 后低次项误差
分别至多 \(O(\Gamma Z_0|\rho|),O(Z_0|\rho|)\)。

若 h 与 \(\Gamma\) 同阶，(1) 末式给 \(J=o(\Gamma Z_0)\)，
因为第二项除 \(|h w^2|\Gamma Z_0\) 至多 \(O(Z_0^2/|w|)\)。
于是 \(S=o(\Gamma Z_0^2)\)。同 B-ANGLE-QOUT §5，
\[
 (h-16q)\rho=o(\Gamma Z_0),\quad
 -400/(3h)+(h-16q)\rho^2/12=o(\Gamma Z_0^2).
\]
故 \(\Gamma Z_0\to\infty,\ |\rho|\asymp Z_0\)。
确实 \(\rho=o(Z_0)\) 会由 (10) 和两个横向行使所有量严格小。
所以 \(8q/h\to1/2,\ u\sim-\rho/6\)。
该页最后的 M5 计算在此原样适用，归一角使用
\(\beta=8q/h,\ d_*=2/(hu)\to0,\ V=-\alpha/(2u)\to0\)。
说明误差的统一性：令 \(w/u^2=z,\ t/u^3\sim-z^2/6\)，
用 \(X/(8u),r_0/(8u^2),Y/(qu),j_0/(qu^2)\)。
因 \(\Gamma\to0\)，六权系数除 \(hu^7\) 是
\(d_*(256\Psi)+o(d_*)\)，其中 \(o_*\) 已吸收，五权及以下为 \(o(d_*)\)，
与 \(Y_{29}\) 以外高次逐项消失相容。两对横向导数第一、二坐标除
\(z^3,z^2\) 的误差仍为 \(o(d_*)\)，因为 \(b^2\) 不读它们，
\(bz\) 不读第二坐标。M5 不依赖 t 或沿 \(L_{\rm pol}\) 的纯 w 变动，
故商可先把 z,b 设零。于是 B-ANGLE-QOUT §5 的同一矩阵、同一
\(h_1\to-4\) 及同一非零数 528 给矛盾。

### 5.1　\(h=o(q)\) 的新层

由 (10) 得 \(1/\Gamma=o(Z_0)\)，
\(X_c=8\rho/6+o(Z_0),Y_c=q\rho/6+o(\Gamma Z_0)\)。
代回 w 行迫 \(\rho=o(Z_0)\)，横向行迫
\(r_0=o(Z_0^2),j_0=o(\Gamma Z_0^2)\)，所以 \(|u|=Z_0\)。
以原 u 作为带符号单位，令
\[
 z=w/u^2,\quad b=t/u^3,\quad Z=1/z,\quad c=z^2/b,\quad
 \eta=h/(8q),\quad d_*=2/(8q u),\quad V=-\alpha/(2u).
\]
\(Z,c,\eta,d_*\to0\)。取
\[
 x=X/(8u),\quad y=Y/(qu),\quad x_c=X_c/(8u),\quad y_c=Y_c/(qu),
 \quad r=r_0/(8u^2),\quad j=j_0/(qu^2).
\]
有 \(x_c,y_c\to0\)，
\(x=x_c+o(d_*),\ y=y_c+4d_*+o(d_*)\)。
以下 \(U,W\) 是以原 u 的数值为单位的两个自变量，取导后才令
\(U=1,W=z\)。势除 \(8q u^7\) 的系数展开为
\[
 R_0+g_*^t(\mathbf X+\mathbf Y)+\mathbf X^tM\mathbf Y+
        \eta H_*+\eta V L_*+256d_* \Psi+o(d_*).
                                                               \tag{11}
\]
此处 \(\eta V\to0\) 先由 \(\sigma=o(\Gamma Z_0)\)。
(11) 系数误差与前段同算，\(\theta=o_*-h\alpha/2\)。
其中 \(b^2\) 系数精确是 \(\eta V\)；
bW 的横向部分和 \(W^3\) 两个横向斜率须用精确中心，
依次是 \(-6x_c y_c\) 和 1,1，无系数误差。取
\(N=\max(|\eta|,|d_*|,|Z|,|c|^2)\)。

**展开。** r,j 行除 b，
因 W 三次项不读 r,j，先得 \(r,j\to3/2\)，
且两者偏离 \(3/2\) 至多 \(O(|x_c|+|y_c|+|d_*|+|c|)\)。
x,y 行除 bz，主项各为 \(-6y_c+c,-6x_c+c\)，
误差 \(O(|Z|)\)，所以 \(x_c,y_c=c/6+O(Z)\)。
t 行有
\[
 |\eta V|=O(|cZ|(N+|\eta V|)),\qquad \eta V=O(|cZ|N),
\]
因为 b 一次项的系数至多 \(O(1+|z|(N+|\eta V|))\)。
由 U 行除 bz、w 行除 b 得
\[
 6\eta+20d_*-10Z=o(N),\qquad
 3\eta+20d_*+5c^2/6=o(N).                                      \tag{12}
\]
第一式的常数 −10 来自 (11) 置 \(x=y=0,r=j=3/2\) 的 \(bU\) 导数。
第二式有 \(-6x_cy_c+3c(x_c+y_c)\)；两式中余下
w 二次及以下的导数项分别是 \(O(|c Z|)\)，
三次项的其余系数是 \(O(N)\) 再乘 c。
按 (3) 及 (1)，第八行精确至
\[
 0=6x_c y_c-3\eta-20d_*+(6\eta+20d_*+o(d_*))V-2\eta V^2+o(N).
                                                               \tag{13}
\]
若 \(\eta=o(N)\)，(12) 迫 \(c^2\asymp N,\ d_*\sim-c^2/24\)，
(13) 因 \(\eta V=o(N)\) 先迫 V 有界再给 \(V\to6/5\)。
否则 \(|\eta|\asymp N,\ V=O(cZ)\)，(12)、(13) 给
\(c^2=o(N),\ \eta\sim10Z/3,\ d_*\sim-Z/2\)。

**梯度差的强式。** 对两支同时，先将 (11) 的 r,j 梯度相减除 b，
再将 x,y 梯度相减除 b。三次 W 项的两个导数精确相同，
故各式来自不含 b 部分的差至多
\(O(|c|(|x_c-y_c|+|j-r|+|d_*|))\)。
含 b 部分逐项为
\[
 \begin{aligned}
 0&=2(j-r)-6(y_c-x_c)+o(d_*),\\
 0&=6z(x_c-y_c)+12(y_c-x_c)-6(j-r)-240d_*+o(d_*),
 \end{aligned}
\]
右侧均还允许刚述误差。系数 −240 是 \(12\cdot4-288\)。
所以 \(j-r=o(d_*),\ x_c-y_c\sim40d_*Z\)。

**先排 \(\eta=o(N)\)。**
按第六、五槽分别除 \(8u^3,qu^3\)，记商为 \(F_6,F_5\)。
利用 B-ANGLE-QOUT §5 的纯 w 恒等式，测试
\(x_c F_5-y_c F_6=0\) 时可先把 z,b 设零。
B-ANGLE-ESCAPE (3) 给 \(F_i=O(1)\) 及
\[
 F_5-F_6=d_*(320V^2-480V+240)+o(d_*).
\]
这里用 \(y-x=4d_*+o(d_*)\)，系数为 \(A+4F_1\) 在 \(x=z=0\) 值。
因 \(x_c\sim c/6,\ x_c-y_c=O(d_*Z)=o(d_*c)\)，
该正二次式排除 M5。

**再排 \(|\eta|\asymp N\)。**
这时 c 可任意小，不能用上段余量强行除 c。
保留实际 z，改用 (9) 把两商同乘 b，得
\[
 bF_6=z^3+O(z^2),\qquad b(F_5-F_6)=O(d_* z^2)+O(z).
\]
具体地，\(-b g_i\) 的归一替换给 (11) 的非 b 部分的 x,y 偏导，
并加 \(3U\) 倍的 r,j 偏导；两式中 \(W^3\) 系数精确同为 1，
余下差由 \(y-x,j-r=O(d_*)\) 至多 \(O(d_*z^2)\)。
(9) 中 \(kl\) 项多一个 \(O(d_*)\) 因子，
其余低项系数至多 \(O(1/|u|)=o(d_*)\)，即使乘 w 行导数也只到 \(z^2\)。
含 V 的项在两槽都至多 \(O(|bV|)=O(z)\)，因为沿纯 w 变动只加比例向量
且该比例向量不含 V，(9) 的 \(\sigma\) 项也满足此界。
于是
\[
             b(x_c F_5-y_c F_6)\sim40d_*z^2,
\]
因 \(x_c\to0,\ |d_*|\asymp |Z|\)。矛盾。至此所有新图排完。

## 6　核验

用 B-ANGLE-EVEN 同一 Python 环境和 MSOLVE_CMD，三个依赖脚本所在目录在
PYTHONPATH。运行 python -B b_angle_pzero.py，末行 B-ANGLE-PZERO PASS。
程序覆盖文中的有限消元及 t 尺度的支撑枚举，§5 的极限比较是上面的手算，
并未以数值样本代替。物理有限图只须两套模 65521 仿射系统，
从模无解到特征零无解所需的非整排除由 §§2–4 的相应分支完成。
