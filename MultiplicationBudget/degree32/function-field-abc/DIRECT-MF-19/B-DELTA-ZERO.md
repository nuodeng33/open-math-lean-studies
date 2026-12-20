# B 十五次切面的两种速度及真实有序定向

记号沿 [B-FIFTEEN](B-FIFTEEN.md)。第一个切面与 J44BG 的位移高度相同，
此处不将该高度本身当作新结果。在第一种切面附近 σ 为三阶或更小。
以下给出 σ 为二阶或更小的第二种墙、单芽真实转交符号和有界旗的部分穷尽。
两种墙都不要求 Y₁₆、Y₁₄..Y₃（略去 4）满足任何大小限制。
所算是这些芽的贡献，不声称其它来源的极点必已排完。

## 1. 有序原图的 11 行体积

取 J44BA §2 的原 31 行次序，以 \(J_{31}\) 记其有序 Jacobian determinant。
设 h 非零，沿 B-FIFTEEN §1–2 的中心坐标
\(A,B,z=(u,x,y),v=(v_1,v_2),w,t,\sigma,\zeta\)，
其中 \(V=v_1 X^2+v_2X\)。取 11 行次序
\[
  (r+\zeta s,\ S,\ \Phi_z,\Phi_v,\Phi_w,\Phi_t),\qquad
  s=-\mathcal D z/2,\quad S=-G''_7 .
\]
三维 r,s 均按 \((\bar3,5,6)\) 次序，\(\bar3=\pi_3-\ell\pi_6-k\pi_5\)。
则在任一有限原逆（无须正则）有
\[
 J_{31}=-24 h\,J_{11}.                                                   (1)
\]

验证。固定原 BA 剩余列 \(F,G,j,A,B,\alpha,x_b,y_b,s_b,d_b,\beta\)，
固定其余二十个目标标签，即在 BA 目标中删去 18、17、15 和末八个。
用 BA §2 公式按序消二十列。首七列的主元积为 \(2^2 3^4(2h)=648h\)，
余均一。首七列具体地，在固定 F,G,j 时 28,26,25 各给 H 低槽主元 3，
23 槽加的项 \(2(j-\ell G-kF)\) 不含 BA 的 a，a 主元仍为 2h。
24,22,21,20,16,14,13,12,8,4,2,1,0 槽依序定 \(C,e_2,e_1,P_8,P_4,
P_2,P_1,P_0,R_8,R_4,R_2,R_1,R_0\)。剔除行列的位置同步，故不引入置换号。

由 P 的高槽与 \(D_0=[Y/P^2]_{>0}-\alpha U\) 直接比较得
\[
 F=3x,\ G=3y,\ j=-3hu+3\ell x+3ky,\quad
 a_{\rm BA}=a+3u,\quad H_{\rm BA}=H_0-2\delta H,\quad\alpha=\sigma/h.
\]
具体 \(P=H_{\rm BA}(J+3u)+s_b(J+3u)+x_bX^2+y_bX+d_b+
FX^6+GX^5+jX^3\)，故新 \(v,w,t\) 到 \(x_b,y_b,s_b,d_b\)
是行列式一的三角平移。\(\beta=\zeta+C-G_{12}\)，由原门八次因子的常数项。
于是 11 新列到刚才 11 旧列行列式为 \((-27h)/h=-27\)。
这一步不读被删目标，因 \(G_{12},C\) 最低读至 24。

将余 11 个输出视为独立量，11 行对它们的矩阵行列式为 −1。
确实 S 对 19 主元 −1，商三行除 19 外对 \(18,17,15\)
在 \((6,5,\bar3)\) 次序为单位下三角，改为现次序乘 −1。
七个余式梯度对 \(11,10,9,7,6,5,3\) 的主元为一，
所取行序对应 \(3,5,6,9,10,7,11\)，置换为奇。
故隐式求导给 \(648h(-1)^{11}J_{11}/((-1)(-27))\)，即 (1)。
b_fifteen_orient.py 导入 J44BA 的双数程序，直接对有限原图和 11 行作四个精确交叉核验。

## 2. 第二墙的形式

令 \(n=(h,q,p),\ d=(1,-p,-q),\ \gamma=(h-2pq)/6,\ \mathcal Dd=6n\)。
定义 \(\sigma=0\) 处的约化势
\[
 M(z)=\operatorname{crit}_v L_0(z,v;0),\qquad
 W(u)=p M_x(ud)-q M_y(ud).
\]
这里两个 v 的 Hessian 是非对角 2 的交换阵倍数，故有唯一驻点；
以下直接给出主部。
实际公式由 J44V (5) 在 α=0、W_V=−3δH 上给出：
\[
 Z=\tfrac32\big[\operatorname{res}((\delta H)^2X/H_0)X^2+
              \operatorname{res}((\delta H)^2X^2/H_0)X\big],\quad
 \bar V=V-Z-v_0,\qquad L_0=M(z)+B_0(\bar V,\bar V).
\]
在此 \(B_0(T,T')=\operatorname{res} TT'/L\)。
由 J44V §4 的四次项，\(J_0=2xy-hu^2\) 时
\(2M_4=-5u^3((pq+2h)u+2py+2qx)-6u^2J_0\)。
沿 \(\gamma=0\)，\(M_4(ud)=-5pq\,u^4/2\)；
W 的三次项为零。

取候选面
\[
 \gamma=R=0,\qquad u\ne0,\qquad W(u)=0,\quad d^\top M'(u d)=0.         (2)
\]
前两式只用高至 19，第三式只用高至 17，最后一式对 \(Y_{15}\) 主元 −1；
一律不读 16。后二式等价于 \(M'(ud)\parallel n\)，因
\((0,p,-q),d\) 独立且同时垂直 n。在 \(pq\ne0\) 处取
\(\rho=-6u,\ \mathcal D z=-\rho n,\ \xi \rho n/2=M'(z)\)。

## 3. 留数的约化

令 \(\epsilon=1/w,\ t=1/(\rho\epsilon^2),\ \sigma=\epsilon^2\eta,\
\zeta=-2/\epsilon+\xi\)，在 \(\rho\ne0\) 附近。保留 S 行。
原七行的 z、v 行依次乘 \(\rho\epsilon^3,\rho\epsilon^2\)，
w、t 行先减 tS、wS，w 行再乘 \(\epsilon^2\)。
给出解析方程
\[
 \begin{aligned}
 0&=S_z+\rho (J_3)_z+\epsilon((L_0)_z+\rho C_z)+O(\epsilon^2),\\
 0&=(L_0)_v+\rho C_v+\epsilon\rho (C_1)_v+O(\epsilon^2),\\
 0&=3J_3+2\epsilon C+\epsilon^2 C_1,\qquad
 0=L_0-\eta/\rho.
 \end{aligned}                                                        (3)
\]
按 B-FIFTEEN (2)，二个 v 行没有 \((J_3)_v\) 项。

最关键是商三行的正规化。固定 \(A,B,z,v,\sigma\) 而变 w、t，
向量 \(r-2ws\) 精确不变。可由 J44BG (4) 得到，因其
\(J_{\rm BG}=J+u\)，两者只差常数，且 \(\zeta-\beta=G_{12}-C_{\rm BA}\)
不读 w、t（给 \(G_{12}\) 和 \(C_{\rm BA}\) 的 w 项均为 −2w）。
也可直接由 \(G=[Y/P]_+-D_0 P-\alpha D_0^2\) 展开：
\(\delta_w G\equiv-w(2D_0+\alpha U)J-w\sigma X^3\bmod E\)，
\(\delta_w G_{12}=-2w\)，代入 \(G'\) 后
\(\delta_w G'\equiv2w(P-D_0J)-w\alpha UJ-w\sigma X^3\bmod E\)；
注意 \(UJ\equiv D_b-hX^3\bmod E\)，此时已计入
\([Y/P^2]_{-1} X^{-1}\cdot J\) 的三次项 \(-w\sigma X^3\)，
与 \(w\alpha hX^3\) 抵消，故 \(\delta_w r=2ws\)。
t 项为 \(-t(2D_0+\alpha U)\) 模 E，在 π 下为零。

于是商三行可在 w=t=0 处计算 r，再加 \(\xi s\)。
在 \(\sigma=0\) 有
\[
 r=-M'(z) \pmod S.                                                      (4)
\]
这里及下文允许从三行减 S 的解析倍数，行列式不变。
确实在 \(S=0\) 时以 \(\operatorname{res} G''JE_i/P\) 代 r，
其中 \(E_i=(U,X^2,X)\)，得
\[
 r_i=-(L_0)_{z_i}+3\operatorname{res} N\delta H E_i/H_0 .
\]
这是因为 \(\operatorname{res}D_0NJE_i/P=
-3\operatorname{res}N\delta H E_i/H_0\)，次数允许忽略 V；
\(N=\mathfrak m(X)X^2+\mathfrak m(X^2)X=-2\bar V\)。
而 \((L_0)_{z_i}=M_i'-6\operatorname{res}\bar V\delta H E_i/H_0\)，证明 (4)。
这些计算不需要在 S 上除任何变量。
因此三行在本坐标下为 \(-M'(z)+\xi s+O(\epsilon^2)\) 模 S。

## 4. 真实原图的翻号

令 \(J_\epsilon\) 为新 11 行 determinant，按 §1 次序换列
\(w,t,\sigma,\zeta\) 为 \(\epsilon,\rho,\eta,\xi\)。
在 \(\epsilon=0\) 解 (3) 先取 \(z=-\rho d/6\)，
\(C_v\) 独立 v，由 \(2C=d^\top (L_0)_z+cS\) 可知；
故 v、η 唯一。S 和第三式成为 \(R+\rho^2\gamma/2=0,-3\rho\gamma=0\)，
余三行即 (2) 和 ξ 的定义。

在 \(\epsilon=0\) 以 \(Y_{15}\) 替 \(\epsilon\) 列的 determinant 是
\[
 J_{15}=-216h\rho\det\partial_{A,B}(R,\gamma)\,W'(u).                  (5)
\]
确实先消 z,v,η，主元积为 \(\det\mathcal D\,(-4)(-1/\rho)=-864h/\rho\)，
对应行 5,6,7,8,9,11 和列 3,4,5,6,7,10 引入负号。
再消 S 和 w 行，得 \(-3\rho\det\partial_{A,B}(R,\gamma)\)。
末三行对 \(Y_{15},\rho,\xi\) 的首列为 \((1,0,0)\)，
后两列在 x,y 行上的 determinant 为 \(\rho W'(u)/12\)。
由源坐标更换和 (3) 的乘数，\(J_\epsilon=\rho^3\epsilon^{13}J_{11}\)。
故只要 \(J_{15}J_\epsilon\ne0\)，邻域隐解有
\(d\epsilon/dY_{15}=-J_{15}/J_\epsilon\)。
结合 (1)，就得原门有序 Jacobian 右侧号
\[
              -\operatorname{sgn}\big(\det\partial_{A,B}(R,\gamma)W'(u)\big).
\]
左端反号。每旗若有两实根，两处的转交符号相反，尾部合计零。
原逆提升用 B-FIFTEEN §3 的回读，只在 \(\epsilon\ne0\) 处，
同侧的主元全不为零；壁上保证全空间闭包内点。
\(J_\epsilon\) 不读 16 和 15 以下项：
z,v,w 行一阶只读 S、\(L_0\) 的 z,v 导数、C 和 \((C_1)_v\)，
后者是 \(-\mathfrak m(JX^2),-\mathfrak m(JX)\) 在 w=t=0 的值。
t 行虽读更低项，但 η 只参与这一行。故同一切值允许全部十二低项，
并在任意紧低项集上有共同双侧宽度。

## 5. 一般性和 24 个高度的分离

(2) 的总带旗关联不可约：先解 \(Y_{27}\) 使 \(h=2pq\)，
再由 \(Y_{19}\) 解 R。给定 u 和标量 \(\xi\)，
用 \(Y_{18},Y_{17},Y_{15}\) 解 \(M'(ud)=\xi\rho n/2\)，
这三行都是三角且对角 −1。守卫皆在此有理开片上。
deltazero.py 用有理双数复算样本
\[
 A=B=1,\ Y_{30}=Y_{29}=3,\ Y_{27}=12,\quad Y_{19}=-3313/24,\
 Y_{18}=-657953/1728,\ Y_{17}=-239189/1728,\ Y_{15}=-60149/48 ,
\]
其它次首项为零。在 \(u=1\)，有 \(\rho=-6,\xi=-1/3,\)
\(W(u)=-14u^2+109u/6-25/6,\ \det\partial_{A,B}(R,\gamma)=1199/144,\)
\(J_{15}=-212223,\ J_\epsilon=39795715383232787/24576\)。
故各坏部投到 \(Y_{30..17}\) 都可通过一般性剔除。
这些非零主元还保证此类实旗在非空开集中存在，未保证每个高部都有。

沿 \(\gamma=0\)，\(p q\) 为高部决定的非零常数，以 p 为坐标。
由 J44BB §5，\(D=hR\) 为 p 的 Laurent 式，支撑 \([-6,6]\)，
极端系数均非零：B 趋无穷来自纯 \(B^6\)，A 趋无穷来自
\(A^6\) 乘 B 与 \(Y_{29}\) 的负定二次型，\(B\to Y_{29}/4\)。
故一般有 12 个不同复旗。无对旗 p,−p 同时命中：
R 对 \(Y_{19}\) 的斜率为 −1，反数点 R 的差非恒零，
上面样本的反数旗 \((1/2,1/2)\) 有 \(R=-229577/24576\)。
总关联不可约和维数下降即给一般无此重合。
W 的二次项不恒零，故给 24 个复中心。

固定至 19 的一般高部，取 \(Y_{17},Y_{18}\) 为独立变量。
W 在每个旗的常数项含 \(-pY_{17}+qY_{18}\)，另两系数不读它们。
各旗判别式是方向不同的仿射式，故给两两不同的二次扩张。
切值由 \(d^\top M'(ud)=0\) 求 \(Y_{15}\)，
在 u 中的三次项为 \(-10p q u^3\)，二、一次系数不读 17、18。
模 W 后 u 的系数仍是非恒零仿射式，所以每一切值确实生成相应二次扩张。
故 24 个切值一般全异。BG 的 60 个切值由 BG §5 的不可约关联给出，
一般彼此不同，故也与这 24 个不同。此步只辨两组高度，
未据此断言没有其它来源在同高给出抵消。

## 6. 第一墙保号

取 B-FIFTEEN §3 同一 BG 实中心。仍由 (1) 起步，
置 \(z=\epsilon Z,\quad w=1/\epsilon,\quad t=1/(\lambda\epsilon^3),\quad
\sigma=\epsilon^3\eta,\quad\zeta=b/\epsilon\)。
列的新次序为 \(A,B,Z,v,\epsilon,\lambda,\eta,b\)，
旧列对新列的 determinant 为 \(1/\lambda^2\)。
前四行不变，后七行按 B-FIFTEEN §3，故新 determinant 为
\(\lambda^3\epsilon^{16}J_{11}\)。
在中心 \(\lambda=\tau,b=-1\)。先消后三组 \(Z,v,(\lambda,\eta)\)
的七行，列置换偶，得 \(2592 h\gamma/\tau\)。
再消首行的 b 主元，位置在第四列，给 \(-\tau h\)，
另两行正是 B-FIFTEEN 的 \(b B_i/2\)。
记 \(J_3^*\) 为那里的 (6),(7) 对 \(A,B,\epsilon\) 的三阶 determinant，
含 \(-5\tau/3\)，得
\[
 \lim_{\epsilon\to0}\epsilon^{16}J_{31}
   =15552h^3\gamma J_3^*/\tau^3 .
\]
所以该芽通过此面两端同号。

## 7. 何时穷尽

假定 \(A,B,z,\sigma\) 均有界，极限 \(hpq\ell\ne0\)；
目标收敛到除 \(Y_{15}\) 外一般的标签。只列 w 无界情形。
B-EIGHT-POLES §1 给 t 严格主导，\(v=O(1),w=O(\sqrt{|t|})\)：
其坐标与本页的 w 相差有界，t 之差为 \(O(1+|w|)\)，
v 之差有界。令 \(\epsilon=1/w,\rho=w^2/t\)。
按 S 和 t 行，\(\sigma=\rho\epsilon^2 L_0\)。
式 (3) 前六行适用于任意 \(\rho\) 趋有界极限。
若极限非零，必有 \(\gamma=R=0,z=-\rho d/6\) 于极限，
故 s 非零，(4) 给 \(\xi=\zeta+2/\epsilon\) 有界及 (2)。
一般性和唯一延拓随 §4–5。

若 \(\rho\to0\)，(3) 给 \(z\to0,v\to v_0,R\to0\)。
由七驻点行、B-FIFTEEN §2 所用精确留数及
\(\mathfrak m(X),\mathfrak m(X^2)=O(\rho)\)，
不论 \(\rho\) 多小均有
\[
  r=\frac{\rho}{\epsilon}(n+O(\epsilon)),\qquad
  -\mathcal D z=\rho n+\epsilon b+o(\epsilon),\quad b=(L_0)_z(0,v_0;0).
\]
确实 \(\mathfrak m(J E_i)=\partial_{z_i}\varphi/t\) 的 J₃ 项给首项，
其余至多 \(O(\rho)\)，\(\alpha\) 项至多 \(O(\sigma/\epsilon)\)，
N 项至多 \(O(\rho)\)。第二式用 \(S_z=\mathcal D z+O(\sigma)\) 和 (3)。
二者平行，叉积除去 \(\rho\) 即给极限 \(b\parallel n\)。
一般资料已排除这组的 \(\gamma\tau=0\)，故仅余 BG 条件。
代入 w 行
\(3J_3+2\epsilon C+O(\epsilon^2)=0\) 得
\(3\rho\gamma=\epsilon d^\top b/2+o(\epsilon)\)，即 \(\rho/\epsilon\to\tau\)，
这正落在 §6 的唯一逆图中。

不由此推及 \(z,\sigma\) 或二旗无界、\(hpq\ell=0\) 等其它端。

## 8. 去掉 p,q,ℓ 守卫并处理 ℓ=0

仍假定 h 极限非零，A,B,z,σ 有界。这节分析所有
\(w,V_1,V_2,t\) 无界而 t 不严格主导的情况。
B-EIGHT-POLES §1 的三次首项若允许 w 为主，则
\(V_1/w\to p/3,V_2/w\to q/3,pq\to0\)；此时原 u 行首项除以 \(w^3\)
为 h，矛盾。直接在中心坐标，沿 \(\delta H=uU+xX^2+yX\)
求导三次项，给 \(h-6V_1V_2/w^2\)。
w 次阶时，V 的三次部为 \(V_2^3/3-kV_1^2V_2-\ell V_1^3/3\)，
另有 \(2tV_1V_2\)，故仅余 \(\ell\to0,\ s:=V_1\to\infty,\
 V_2=o(s),\ t=ks/2+o(s)\)，这里趋无穷均指绝对值。
如 t 严格主导，可直接续用 §7，不再需要 \(pq\ell\ne0\)，
因为 \((J_3)_z=n\ne0\) 仍保证 \(w=O(\sqrt{|t|})\)。
一般资料下 BG 和 (2) 的旗均不遇 \(pq\ell=0\)。

令 \(e=V_2,\ T=t-ks/2,\ K=X^2+k/2,\ \kappa=k^2/4-c\)，
\(P_0=(H_0+\delta H)J+eX,\ m(f)=\operatorname{res}Y f/P_0^2\)。
相应 \(P=P_0+sK+wJ+T\)。以下 A,B 仍指两旗，使用书法字作系数。
有精确式
\[
 \Phi=-\ell s^3/3+s^2(S+\ell m(X)-\kappa\sigma)/2+
 s(\mathcal A T-3y w^2+\mathcal E w+\mathcal F)+\Phi_0,\quad
 \mathcal A=-m(K),\quad\mathcal E=-m(JK),\quad
 \mathcal F=\operatorname{res}YK/P_0 .
\]
\(\Phi_0\) 指 s 置零。(2) 的 S 和 \(J_3\) 此处精确为
\(S=R-h\alpha^2/4+z^\top\mathcal D z/2,\ J_3=n^\top z\)。
这些公式按 \(K^2=J-\ell X+\kappa\) 以及
\(\operatorname{res}Y J^2K/P_0^3=-3y\) 给出。后式从
\(YJ^2/P_0^3=J+\alpha-3J\delta H/H_0+O(X^{-4})\)
求得；S 的 z 线性项为零，因
\(YJ^2/(H_0J)^3=J+\alpha+O(X^{-4})\) 缺负五次。
另有 \(\mathcal A_e=2,\ m(X)_e=0\)。
商三行用
\[
 r-2ws=r|_{w=t=V_1=0}-\alpha s(q,0,1)
\]
时，左边第二个 s 仍指三维向量，右边是标量 \(s=V_1\)。
确实加 \(sX^2\) 时 \(\delta G\equiv-(2D_0+\alpha U)sX^2\bmod E\)，
N 改 \(-2sX^2\)，故只留 \(-\alpha s\,\pi(U X^2)\)，即上式。

### 8.1 渐近约束

S=0 后 T 行给 e 有界，因为 \(\mathcal A_e=2\)，
\((\Phi_0)_T=-\sigma T+L_0(z,(0,e);\sigma)=o(s)\)；
此处 \(L_0\) 对 e 是仿射式。
e 行给 \(T=O(1+|w|+|w|^2/|s|)=O(1+|w|)\)。
y 行中的 \(-3sw^2\) 若 \(|w|^2/|s|\to\infty\) 会独自占优，
故 \(w^2=O(s)\)；s 行给 \(L:=\ell s=O(1)\)。
于是 z 行给 \(\mathcal D z=-\tau \mathcal D e_x+O((1+|w|)/|s|)\)，
\(\tau=w^2/s,\ e_x=(0,1,0)\)。这里用
\((\Phi_0)_z=O(1+|w|^3)\)。
极限 \(z=-\tau e_x\)，由 S 行得 \(R=h\alpha^2/4\)。
\(\ell\to0\) 时 \(q\to Y_{29}/3\ne0\)。

若 \(\alpha\) 极限非零，商三行强制 \(\mathcal D z\) 的方向趋于
\((q,0,1)\)，而若 w 无界，前段估计会强制 \(\mathcal D z\)
方向趋于 \((0,0,1)\)。故 w 有界，\(Z=sz\) 有界。

若 \(\alpha\to0\)，则 \(\ell=R=0\) 于极限。
取 \(b_1=M_x(0)\)，在这些旗处一般资料可设 \(b_1\ne0\)，
因 \(\ell,R,b_1\) 对 \(B,Y_{19},Y_{17}\) 各有非零主元。
若 \(\tau\to0\)，由 \(y w=O((|w|+|w|^2)/|s|)=o(1)\) 和 w 行除 s，
得 \(\mathcal E=b_1=0\)，矛盾。
若 \(\tau\) 极限非零，商向量比较迫 \(\alpha s\) 有界，
因 \((q,0,1)\) 与 \(\mathcal D e_x\) 不平行；于是商 x 行在极限给
\(M_x(-\tau e_x)=0\)。这里 (4) 与 s 的精确变化式合用。
在 \(\ell=\alpha=R=0,z=-\tau e_x\) 有
\[
 \mathcal E=M_x(z)=b_1+3B\tau^2,\qquad
 \mathcal E_x=-6B\tau,\qquad\mathcal A_x=0.
\]
确实 \(\mathcal E=(L_0)_x+kS/2\)，与 M 的校正因
\(\deg(\bar V\delta H X^2)\le6\) 为零。
M 的纯 x 二次项为零，因为 \(\operatorname{res}Y J^2 X^4/(H_0J)^3=0\)
且校正项 \(Z_{\rm J44V}\) 在此轴为零。纯 x 三次项是
\((B-\ell)x^3\)，\(\mathcal A_x=2\operatorname{res}YJKX^2/P_0^3=0\)
由次数或展开得到。
将 x 行乘 \(w/s^2\) 得
\[
 -3yw+\tau\mathcal E_x+q\tau^2\longrightarrow0 .
\]
这里 \(\Phi_0\) 的 \(w^3 J_3\) 项不可漏掉。
而 w 行除 s 给
\(-6yw+\mathcal E+3\tau n^\top z\to0\)。
两式结合 \(\mathcal E=0,\ q=B,\ n^\top z=-B\tau\)，
得 \(7B\tau^2=0\)，矛盾。

### 8.2 剩余有限旗端保号

置 \(\epsilon=1/s,\ L=\ell s,\ \xi=(\zeta+2w)/s^2,\ Z=s z\)。
先不假定 ξ 有界，保留乘积 \(\xi\mathcal D Z\)。
七行及商三行除 s，S 不动。其余量均有界，
在 \(\epsilon=0\) 按 \(B=Y_{29}/3,\ z=0\) 读右式得
\[
 \begin{gathered}
 0=S=\mathcal A=\mathcal E,\quad
 0=2T+\mathcal E_e w+\mathcal F_e,\qquad L=-\kappa\sigma,\\
 0=\mathcal D Z/2+G,\qquad
 G=\tfrac L2m(X)_z+\mathcal A_z T-3 e_y w^2+\mathcal E_z w+\mathcal F_z,
 \qquad 0=-\alpha(q,0,1)-\xi\mathcal D Z/2 .
 \end{gathered}
\]
\(e_y=(0,0,1)\)。
最末式要求 \(G_x=G_u-qG_y=0\)，即使 ξ 发散（此时 G=0）。
前式在 \(\mathcal A_x=\mathcal E_x=0,\ m(X)_x=-2\alpha\) 下给
\(-m(J^2)-\alpha L=0\)，对 \(Y_{15}\) 主元 −1；
后式对 w 为二次，首项 \(3q\ne0\)，常数项对 \(Y_{13}\) 主元 −1。
前置 \(S,\mathcal A,\mathcal E\) 分别以 \(Y_{19},e,Y_{17}\) 为主元，
不读 16 及以下。以一般光滑性，删除不支配部分和降秩部分，
一般冻结下其对 \(A,e,\sigma\) 的有限解都横截。
w 的二次重根条件可由 \(Y_{13}\) 剔除。
附加 \(G_y=0\) 由 \(Y_{16}\) 主元 −1（先留 w 自由，最后用 \(Y_{13}\) 解）
也可剔除，故 ξ 必有界且唯一。
因此所有这种极限都由横截解析图唯一延拓，以 \(Y_{15}\) 换
\(\epsilon\) 后为非零主元。即使只用解析图的曲线参数 ε，
其体积奇偶仍可逐芽判断：源变量替换总阶
\(1+3-2-2=0\)，十行各乘 ε，故源体积在 ε 的阶为 10。
若 \(Y_{15}(\epsilon)\) 在零处有奇数阶偏差，两侧对应且原图保号；
若为偶数阶，实支同侧成对逆号，对局部总指标的跳量仍为零。
\(Y_{15}(\epsilon)\) 恒值的一般情形由原图泛有限和正维纤维像余维至少二排除。

## 9. 复算与范围

在本目录顺次运行 `python -B b_fifteen_orient.py` 和 `python -B deltazero.py`。
脚本使用 python-flint 以及 J44BA 的有理双数算术，输出见 [日志](b-fifteen-replay.txt)。
式 (1)、(5) 的恒等式由消元证明，样本只检验符号和非退化性。
这是经典证明。没有据单个局部翻号推断整条纤维已穷尽，也没有 Lean 全形式化。
