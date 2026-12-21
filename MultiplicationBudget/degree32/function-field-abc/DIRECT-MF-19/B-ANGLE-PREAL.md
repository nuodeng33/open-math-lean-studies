# p 发散、q 趋非零常数时 B 的物理无界端

沿 [B-ANGLE-OUT](B-ANGLE-OUT.md)（下称 OUT）记号。
设实目标有界，\(|p|\to\infty,\ q\to q_0\ne0\)。
在 B 的七个余式和三个商式同时成立的条件下，
OUT §1 的 T 一致有界。因此不可能有**物理无界端**。
本页不对物理有界端下结论。下文所有大小比较按模，
\(\ll,\gg\) 各指严格小、严格大一个量级，按需取子列。
复验用 [b_angle_preal.py](b_angle_preal.py)，新增消元在有理数上完成。

## 1　记录量与正规坐标

仍取 \(a^2=p/8,\ \epsilon=q/(8a^3)\)，用 a 作物理伸缩，
再将奇数次系数除以 \(\epsilon\) 作记录，参与实际乘法时须乘回。
令 \(m=\lim Y_{29}/q\)，其中 \(Y_{29}\) 是**伸缩前**目标。
倒序第三个目标系数的记录趋于 \(8m\)。
由 [B-ANGLE-EVEN](B-ANGLE-EVEN.md)（下称 EVEN）§1，
\[
  A\to2,\ k\to-3,\ B\to2(m+1),\ \ell\to m-3,\ h\to40,\quad
  p=8,\ q=8
\]
（后两项指伸缩后的记录）。这里 \(h\) 的误差包含原 H 项，
因 \(24h_{\rm old}=15p_{\rm old}q_{\rm old}+8Y_{27}-7Y_{30}Y_{29}\)，
除以 \(a^5\epsilon\) 后这部分趋零。低槽记录全趋零。
记原 P 的记录为 \(u,v,w,s,t,d,e,o\)，次序同 OUT。
由 OUT (2)，
\[
 |o|^2=O((1+|u|+|v|)(1+|d|+|u|)),\quad
 \alpha=\sigma/h,\quad o=o_* -h\alpha/2,\quad o_*\to22-2m .
\]
现在 \(|q_{\rm old}|\) 离零，此处只须有界的 m。
反设 \(T\to\infty\)。

以下还会用 [B-HZERO](B-HZERO.md) 的正规势和精确商式。
在这些段落，另记该页 \(x,y\) 为 \(V,D\)，其余变量为
\(u,W,S,E,\mathcal T,\alpha\)（W 是该页 w，\(\mathcal T\) 是平移的 t）。
这里 V、D **包括**原页的常数校正，
\[
 V=v-Au+O(1),\qquad D=d-Bu+O(1),\qquad W=w+O(|u|+|v|).
\]
最后两个奇槽 D、E 和参数 \(B,\ell,h,\theta\) 都用记录值，\(\alpha\) 为偶。
对正规势除一次 \(\epsilon\)，得到
\[
 -h\alpha\mathcal T^2/2+\mathcal T(2SE+G)+\Psi,\qquad
 \Psi=\epsilon^2 E^3/3-k S^2 E-\ell S^3/3+C S^2+P S+Q E+J.
\]
在低槽变量求导时 \(\alpha\) 固定。记商向量 \(r=(r_0,r_1,r_2)\)
为该页 \(r_* -2W s_*\)（前两项除一次 \(\epsilon\)，末项原样），
\(s_*=(b-3hu-3h\alpha/2,3D,3V)\) 同样记录。
物理平行条件逐项除去相应 \(\epsilon\) 后仍为 \(r\parallel s_*\)。
特别有
\[
 \begin{split}
 & b\to100-20m,\quad
 G_W=3hu^2-2bu-6VD+g_0=\alpha(b-3hu-h\alpha/2),\quad g_0\to-4m-12,\\
 & (C_u,C_V,C_D)=-s_*,\qquad
 [W^3]J=-(s_*)_0/3+8V+8D.                                      \tag{1}
 \end{split}
\]
这些都是先用精确恒等式再取极限，故即使 D 极小也无需忽略乘 V 的偏差。

**支撑的通用约定。** 在 b_hzero 的剪切及 \(\theta\) 代入后，
将 \(x,y\) 精确移为 \(V,D\)，脚本的 normal 即此变换。
每个单项式按 \(D,E,\theta,B,\ell,h\) 和奇目标的总次数乘 \(\epsilon\)
的相应幂。除去记录所需的零次或一次后只余非负偶次。
故可先对**未特化**的完整支撑估计，再在保留的权面取记录极限。
例如取 \((u,V,D,W,S,E,\mathcal T,\alpha)\) 的权
\((2,3,2,4,5,4,6,2)\)，三项平移的上界是 \(5,4,6\)，
其中 S 的首部为 \(3uV\)，E 的首部只含 \(u^2,uD\)；
平移依赖 \(\alpha\) 至多为有界系数的一次项。
这些界也适用于 \(\alpha=O(T^{5/2})\) 时的首层比较。

## 2　首层非偶图

沿 OUT §§1–2 再除以 \(\sqrt T\)，带撇变量、\(\delta=\epsilon/T^{3/2}\)
和 \(D_0=\max(|\delta|,|d'|,|e'|)\) 同该页。
\(d',e'\) 物理非零的排除逐字适用，因为新高目标仍趋零，
\(p'=8/T,\ q'=8\delta,\ h'\sim40\delta/T\) 未变。
当 \(d',e'\to0\)，若 \(\delta=o(D_0)\)，OUT (3) 的 \(a_0=0\)
情形仍将非偶图限至 \(v'\ne0,t'=2v'^2/3\)，
且 \(d'\asymp D_0,\ e'=o(D_0)\)。
OUT 的 \(M_5\) 三次项比较仍给 \(d/v\to1\)，其中高槽误差只用有界性。
此处可直接用余下商式。令 \(c=\lim\alpha/v\)，则 (1) 和
\((s_*)_2 r_0-(s_*)_0 r_2=0\) 分别给
\[
 6-20c^2=0,\qquad 12c(8c+3)(5c^2+4c+1)=0.
\]
确实 \(V/v,D/v\to1\)，且 \(r_0/v^3\to4c(52c^2+20c+3)\)，
\(r_2/v^3\to c^2(8c-1)\)。两式互素。
权核验在脚本 exceptional，取 \((2,3,3,4,5,5,6,3)\)。

若 \(|\delta|\asymp D_0\)，改用 \(d/T^2,e/T^4\) 的极限并重记 d,e，
以下暂把偶量的撇号省去。沿 OUT §2 的 \(B(Z),H_i,U,R,J\)（此段 J
专指 \(H_{15}+3vH_{12}\)），有
\[
 U=R=0,\qquad \nabla_{u,v,w,s,t}(-J+mK+dR+eU)=0,\qquad
 K=8[Z^{15}]\log B+3H_{15}+vH_{12}.                                  \tag{2}
\]
这里 \([Z^{15}]\log B\) 项来自目标，另两项来自 P 的倒序 3、9 槽
记录中的 \(3m-1,(m-3)v\)。因为 \(o=O(T^{5/2})\)，它不进 (2)。
若 v 非零，还须
\[
                            d=2(m+1)u .                             \tag{3}
\]
事实上先回原记录量。若 \(\alpha\gg T^2\)，则 \(r_1\sim8\alpha^3\)，
\(r_2=O(|\alpha|^3+|\alpha|^2T^3)\)，而 \(D/V=O(1/T)\)，与平行矛盾。
故 \(\alpha=O(T^2)\)，由 (1) 得 \(VD=O(T^4)\)，即 (3)。

给出 (2)–(3) 的消元细节。\(v=0,s=1\) 和 \(u=0,v=1\)
两图在有理数上计算基，分别得
\[
 \begin{array}{c|l}
 m=3&s=1,\quad u=v=w=t=d=e=0,\\
 m=-5&v=1,\quad u=w=s=d=e=0,\quad t\text{ 任意}.
 \end{array}                                                       \tag{4}
\]
表中每个指定为零的差的四次幂已在理想内。
余下 \(uv\ne0\) 取 \(u=1,\ \lambda=s/v,\ j=v^2\)，复伸缩足够。
将 \(U,R,J,K\) 分别除 v 得带波浪号的四式。
先对
\[
 -\widetilde J+m\widetilde K+2(m+1)u\widetilde R+e\widetilde U
\]
在 \(u,w,\lambda,j,t\) 求导，再置 \(u=1\)；
另列 Euler 所给 \(-\widetilde J+m\widetilde K=0\) 为第零行。
OUT 的 \(\Delta,N,P,A_8\) 仍由前两约束给出。
若 \(\Delta=0\)，则 \(N=P=0\)，故 \(A_8=0\)
（\(\lambda=3,w=-1\) 时 \(P\ne0\)）。用 \(\Delta\) 消 w，
\(\widetilde U\) 消 t，分母均与 \(A_8\) 互素，六行连同 \(A_8\)
在 \(e,m,j,\lambda\) 的有理基为 1。
若 \(\Delta\ne0\)，代入 \((j,t)=(N,P)/\Delta\) 后六行均为
\((m,e,1)\) 的线性式。逐行乘 \(15\Delta^2\)，取按字典序排列的二十个
三阶子式，剔除各自的 \(\Delta\) 因子。
首个子式与其余子式对 w 取结式，公因子略常数为
\[
 (\lambda-1)^2 A_8^3
 (7\lambda^8-148\lambda^7+1300\lambda^6-6276\lambda^5+17542\lambda^4
 -28804\lambda^3+27284\lambda^2-13524\lambda+2583).
\]
三个因子各与前三个子式生成的理想都含 \(N^3\)，不容 \(j\ne0\)。
脚本 initial 完成这些核验。

## 3　m 为 −5 的轴

先给一个后文也要用的排除。令 \(R_0=|V|\to\infty\)，若
\[
 D=o(R_0),\quad u,\alpha=o(R_0^{2/3}),\quad W,E=o(R_0^{4/3}),
 \qquad S=o(R_0^{5/3}),\qquad m=-5,                                  \tag{5}
\]
则矛盾，\(\mathcal T\) 无须有界。
这是 [B-THETA-BELL](B-THETA-BELL.md) §§1–3 在记录量上的直接推论，
说明其假设的改动以免误用原定理。
该页的 \(X,Y'\) 与 V,D 分别只差有界常数。
其 \(\ell\to-8,\ q=8,\ B-\ell\to0,\ h\to40\) 全按记录理解。
取该页的 Z，因含 \(\sqrt{|h|R_0}\)，
\[
 R_0^{1/3}\ll Z\ll R_0^{2/3},\qquad R_0=O(Z^2),\quad
 \theta=O(Z)=O(Z^3/R_0).
\]
原证明使用 \(|\theta|\to\infty\) 的大小结论已全部满足，
有界 \(\theta\) 也可取 \(\theta V/(\ell Z^3)\to-a'H'/2\)
（\(a'=\lim\alpha/Z,\ H'=\lim hV/(\ell Z^2)\)）。
该页支撑估计中的奇因子按 §1 作记录，除去一次 \(\epsilon\) 后
不会产生负幂。保留的首势与两个商式中，
\(\ell F\) 的归一前各项、\(r_0,r_1\) 的主项各只含**一个**奇因子
（含 \(B-\ell,h,E,\theta\) 者也计入），\(r_2\) 的主项无奇因子；
该页 §1 用到的 \(\Psi_{Y'}\) 的三次 W 系数仍恰为 p。
故较低项的上界与全部保留项均未改变。
当 \(\mathcal T/R_0^2\) 有界，沿用该页 §2 的七式单位理想。
无界时沿用 §3 的导数消去，特别 \(D_u\) 的首项
\(-15\ell u X\) 是单奇项，\(D_y=O(R_0 Z)\) 无需除奇量，
\( (\theta-\theta_0)(u-2Ak)=O(Z^2)\) 仍严格低。
故两种情形均已排除。

在 (4) 的 \(m=-5\) 图，\(R_0\asymp T^3\)，由三角平移立即得
(5) 除了 \(\alpha\) 的界。若 \(|\alpha|\asymp T^2\)，
\(r_0\sim 40\alpha^2V,\ r_2=O(T^7)\)，而 \((s_*)_0/V\to0\)，矛盾。
故 (5) 适用。

## 4　m 为 3 的轴

(4) 的另一图在正规坐标给
\[
 |S|\asymp T^5,\quad V=o(T^3),\quad u,D=o(T^2),\quad W,E=o(T^4).
\]
若沿子列 \(|\alpha|\gtrsim T^2\)，(1) 迫 \(VD\sim10\alpha^2/3\)，
所以 \(V\gg\alpha,\ D\ll\alpha\)。由 §1 的正规商三次部
（也见 [B-HZERO §1](B-HZERO.md)），
\[
 r_0=40\alpha^2 V-8\alpha S+o(|\alpha|^2|V|+|\alpha S|),
 \qquad r_2=O(|\alpha|^2|V|+|\alpha S|).
\]
此处 \(V^2=o(|\alpha|^3)\)，故 \(r_1\sim8\alpha^3\)。
由 \((s_*)_0/V\to0\)，先得 \(8\alpha S\sim40\alpha^2V\)，
继而 \(D r_2/V=o(\alpha^3)\)，矛盾。

### 第一层比较

令
\[
 U_0=\max(1,|u|,|D|,|\alpha|,\sqrt{|W|},|V|^{2/3})\ll T^2.
\]
脚本 exceptional 在 §1 的权下核对 \(G,P,Q,J\) 的次数至多
\(9,10,11,15\)。故按 \(U_0\) 的相应上界为 \(9/2,5,11/2,15/2\)
次幂，求导减去变量的权的一半。由 E 行和 \(\mathcal T\) 行，
\[
 \mathcal T=O(|S|+U_0^{11/2}/|S|),\qquad
 E=O(U_0+U_0^{9/2}/|S|).
\]
因 \(U_0^{5/2}=o(|S|)\)，D 行除 S 给 \(VS=O(U_0^4)\)，
V 行除 S 给 \(DS=O(U_0^{7/2})\)。例如 D 行中
\(\mathcal T G_D/S=O(U_0^{7/2}+U_0^9/S^2)\)，
\(J_D/S=O(U_0^{13/2}/|S|)\)，且 \(Q_D=O(U_0^3)\)。
若 \(U_0\) 有界，则 \(V,D\to0\)，u 行除 \(S^2\) 后只剩 \(C_u=0\)，
其与 (1) 分别给 \(\alpha=2/3-2u\)、\(45u^2-30u+47=0\)，无实根。

故 \(U_0\to\infty,\ V=o(U_0^{3/2}),\ D=o(U_0)\)。
W 行除 S 只有 \(P_W\) 可达 \(U_0^3\) 阶，首部为
\(-40u^3-6D(u^2+W)+24V^2\)，故 \(u=o(U_0)\)。
若 \(|\alpha|\asymp U_0\)，则 \(r_0:r_2\to8:1\)
（两项分别等价于 \(-8\alpha S,-\alpha S\)），迫 \(V=O(U_0)\)，
与 (1) 的 \(VD\sim10\alpha^2/3\) 冲突。于是
\[
 |W|=U_0^2,\qquad VS\sim-W^2 .
\]
最后一式由 D 行得出，因为 \(P_D\) 在该层只保留 \(-3W^2\)；
\(\mathcal T G_D/S,J_D/S,Q_DE/S\) 皆为 \(o(U_0^4)\)。

### 第二层比较

取
\[
 N=\max(1,|u|,|\alpha|,|V|^{2/3},|DW|^{1/3})\ll U_0,\qquad
 \rho=U_0/N\to\infty.
\]
则
\[
 |W|=N^2\rho^2,\quad D=O(N/\rho^2),\quad |S|\gtrsim N^{5/2}\rho^4.
\]
对 \(G,P,Q,J\)，除上述 N 的次数界外，按
\((u,V,D,W,\alpha)\) 权 \((0,0,-2,2,0)\) 对 \(\rho\) 的次数界
依次为 \(2,2,4,6\)。两种上界逐项同时成立。
因此重做 E、\(\mathcal T\) 行得
\[
 \mathcal T=O(|S|+N^3),\qquad E=O(N+N^2/\rho^2).
\]
若 N 有界，u 行除 \(S^2\) 仍只剩 \(C_u=0\)；
因 \(VD\to0\)，与前述同一实二次式矛盾。

设 \(N\to\infty\)。对 V、W 行除 S，依次有
\[
 \begin{split}
 -3DS+48VW+8W^3/S&=o(N^{3/2}|W|),\\
 -6DW-40u^3+24V^2+24VW^2/S&=o(N^3).
 \end{split}
\]
具体地，\(P_V,J_V,P_W,J_W\) 依次只保留两种权都达到上界的项。
\(G_V,G_W\) 关于 \(\rho\) 都至多零次，
\(\mathcal T/S=O(1+N^{1/2}/\rho^4)\)，这两项严格低。
\(Q_V,Q_W\) 至多 \(O(N^4\rho^4), O(N^{7/2}\rho^2)\)，
乘 E/S 后也各严格低。由 \(W^2/S\sim-V\)，前式乘 \(W/S\) 即得
\[
             3DW=-40V^2+o(N^3),\qquad 6DW=-40u^3+o(N^3).             \tag{6}
\]
若 \(|\alpha|\asymp N\)，则 \(|\alpha S|\gg N^{7/2}\)，
故仍 \(r_0:r_2\to8:1\)，迫 \(V=O(N)\)。由 (6) 得 \(u=o(N)\)，
又与 (1) 矛盾。所以 \(\alpha=o(N)\)，(6) 与 N 的定义迫
\(|V|\asymp N^{3/2}, |u|\asymp N\)。
此时 \((s_*)_0/V\to0\)，故 \(\alpha S=O(N^{7/2})\)，否则比例仍趋 \(8:1\)。
于是 \(r_2=O(N^{7/2})\)，\(r_1=Dr_2/V=o(N^3)\)。
但 \(r_1=40u^3-24V^2+o(N^3)\)，与 (6) 冲突。

## 5　偶图和常数项独大

现在只余首层 \(v',s'\to0\)。OUT §3 的全部分类不变。
确实剪切用真实 \(A,B,k,\ell\)，权七部分只读 \(p,q,h,\theta\)
（[B-ANGLES §1](B-ANGLES.md)），三奇项仍用 \(q_0=0\) 时的原极限。
由此只有 OUT §4 的 \(T^6=|t|\) 独大。

沿 OUT (5) 取最小 \(R\) 及 \(L,D_1,T_1\)，与其同样记
\[
 U=u/R,\ X=v/L,\ \mathcal W=w/R^2,\quad
 a_1=R/L,\ b_1=R/D_1,\ c=L/R^2,\
 \delta=L^2/(R^2D_1),\quad\omega=\epsilon^2D_1^2/(R^2 L).
\]
为区别正规变量，本段 \(v,w,d,e,s\) 仍是原记录。
当 \(R\to\infty\) 时把 \(d\) 改作 \(\widetilde d=d-2mu,\ Z=\widetilde d/D_1\)。
设 \(F_i\) 依次为 OUT 的 \(t,e,s,w,d,v,u\) 梯度行，从零计。
OUT §4 的支撑和 (6) 适用，但 \(o_*\to22-2m\)。
前两消元改为
\[
 s=6u^2+3uv-3w+o(RL),\qquad
 e=3\widetilde d u+6u^2+(m-3)w+o(RD_1).
\]
将 \(F_6\) 换成 \(F_6+2m F_4\)，
[EVEN §4](B-ANGLE-EVEN.md) 的四行首式对
\((U,X,\mathcal W,Z,a_1,b_1,c,\delta)\) 只须作两处改动：
第二行加 \(-3\omega Z^2\)，第三行将 \(15\delta X^2\) 改为
\(3(m+5)\delta X^2\)。
脚本 t_dominant 检查各行 t 系数。第三、四行额外的
\(-12muv,-6mv^2\) 分别除以 \(R^2D_1,RLD_1\) 后消失，
因为 \(L/(RD_1)\le\min(L/R^2,R/L)\to0\)；
第四行因换行引入的 \(\epsilon^2 d^2/(RLD_1)\) 也消失，
用 \(b_1\omega\to0\)。其余严格低项的支撑不依赖 m。

因此 OUT §4 的排除同样适用，除以下三点。

* \(a_1\ne0,b_1=0\) 的新三次项情形仍是 OUT (8)。
  此时 \(d\gg u\)，故换回 d 不改首项。OUT §5 中
  \(o_0\to18m-198,\ell\to m-3\) 仍有界；
  含 m 的改变只在严格低项。具体地，奇变量 \(d,e\) 的一次部用
  EVEN 的 \(F_4,F_1\)，均与 m 无关，\(\ell\partial_e\) 在该比较中
  相对降低 \(u/d\)；三次奇部与第六商槽的零奇部也未改变。
  故同样得 \(o/u\to220,\ W_6/u^3\to-6468\)，违反 \(M_5=0\)。
* \(a_1=b_1=0\) 时 \(X\ne0,\ Z=0,\ \delta\ne0\)，
  第三式只迫 \(m=-5\)。此时
  \[
     |v|\asymp L\gg R^{3/2},\quad L\le R^2,\quad
     D_1\asymp L^2/R^2\le O(L),\quad d=o(D_1).
  \]
  用 §1 正规坐标，\(V\sim v,\ D=o(L),\ W=O(R^2),\
  S=O(RL),\ E=O(RL)\)，且 \(|\mathcal T|\sim T_1\gg L^2\)。
  平移量按 \(u=O(R), V,D=O(L), W=O(R^2)\) 估计，
  分别为 \(O(RL),O(RL),O(L^2+R^3)\)。
  由 (1) 先得 \(\alpha=o(L)\)；若 \(|\alpha|\gg R\)，
  则 \(D=o(|\alpha|)\)，因而 \(r_0\sim40\alpha^2 V,\ r_2=O(|\alpha|^2 L)\)，
  与 \((s_*)_0/V\to0\) 矛盾。故 \(\alpha=O(R)\)，再得 \(D=O(R)\)。
  此时须加强到 \(E=O(R^2)\)。
  [B-GROWTH §1](B-GROWTH.md) 的双权表给 \(C=O(RL)\)，
  \(P=O(R^2L^2)\)。其中 \((4,1)\) 部为原 d 方向的量乘
  \(7u^4-6u^2W-3W^2\)，故至多 \(O(R^5)\)，
  \((1,3)\) 部含 \(u\) 与原 d 方向，至多 \(O(R^2L^2)\)；
  \((0,3)\) 部用 \(L\le R^2\)。由 S 行
  \((2\mathcal T-2kS)E=\ell S^2-2CS-P\)
  即得所需加强。这正满足 (5)，由 §3 排除。
* \(a_1 b_1\ne0\) 时可能留下 w 独大，见下节。

## 6　w 独大与常数极点

若 \(|u|,|v|,|d|\ll\sqrt{|w|}\)，重用 OUT §6 的
\(s'=s-kw,\ e'=e-\ell w\) 和
\(K=\max(1,|u|,|v|,|d|,|w|^2/T_1)\)。同一支撑论证给
\(s',e'=O(K^2),\ o-o_*=O(|w|K^2/T_1)=o(K)\)。
故正规 \(S,E=O(K^2), W\sim w,\ \mathcal T\sim t,\ \alpha=o(K)\)。
令 \(z=(u,V,D),\ \rho=W^2/\mathcal T\)，
\[
 f=120u^2-2(100-20m)u-6VD-4m-12,\qquad
 j=40u-(100-20m)/3+8V+8D .
\]
由 (1) 及 W、z 三方向的驻点行，
\[
 f=o(K^2),\quad f+3\rho j=o(K^2),\qquad \nabla f+\rho\nabla j=o(K).
\]
这里按 \(K^2\ll |W|\) 只读 \(G_W,[W^3]J\)；
其余项用 [B-GROWTH](B-GROWTH.md) 的支撑表或 OUT §6 的三射线。
中心 \(z_*=((5-m)/6,0,0)\) 满足
\[
 f(z_*)=-2(5m^2-44m+143)/3<0,\quad j(z_*)=0,\quad
 \nabla j^t(\nabla^2 f)^{-1}\nabla j=-44/3 .
\]
故 \(\rho=o(K), z-z_*=o(K)\)。若 K 发散则违反定义，
有界则违反 \(f(z_*)<0\)。

以下 \(R\) 有界，\(u,v,w,s\) 有界。分两种。

**\(D_1\) 有界。** 正规 \(|\mathcal T|\to\infty\)，
\(S,E,\alpha\to0\) 由 E、S、\(\mathcal T\) 行得到。
设 \(g,j_0\) 是 \(G,J\) 的记录极限，变量为 \(u,V,D,W,m\)。
记 \(L_i\) 为 B-HZERO (1) 到 (2) 中的精确多项式，次序 \(0,1,2\)，
下式用其记录极限（前两项除 \(\epsilon\)）。
因为 \(\mathcal T\alpha\to g/40\)，取驻点式和第 5、6 槽比例式乘
\(\mathcal T\) 的极限，必须有
\[
 \begin{split}
 &\nabla_{u,V,D,W}g=0,\qquad
 (j_0)_W+(100-20m-120u)g/40=0,\\
 &V((j_0)_V+gL_1/40)-D((j_0)_D+gL_2/40)=0 .
 \end{split}
\]
这里用未扣 \(2Ws_*\) 的商向量及
\(r_*=\Psi_z/\mathcal T+\alpha L\)，
W 行用 \(G_W=\alpha((s_*)_0+h\alpha)\)。
脚本 finite 在变量 \(D,m,u,W,V\) 上计算 grevlex 有理基为 1。

**\(D_1\to\infty\)。** OUT §§6–7 直到 \(3\lambda=P\) 的比较不变，
因 \(o=O(\sqrt{D_1})\)，原 d、e 的一次部及三次部均不读 m。
因此原记录满足
\[
 v\to2u+1/3,\quad w\to-u^2+3u+2/3,\quad
 30u^2-50u-3=0,\quad \lambda=\lim\epsilon^2d^2\ne0
\]
（右边重用极限 u），且 \(e/d\to3u+3\)。
回到**物理量，不除奇因子**，记 \(\lim\epsilon d=d_*\ne0\)。
第六、第五商比例向量两项分别趋于 \(0,3d_*\)；
若 \(\alpha\) 无界，原商两槽除以 \(\alpha^3\) 分别趋于 8、0，矛盾。
故 \(\alpha\) 有界。按物理正规势，
\(\mathcal T\sim t,\ S,E\to0,\ G\to2\lambda d_*\ne0\)
（最后一式也由 OUT §7 的 \(g/d\) 给出）。
于是 \(\mathcal T h_{\rm phys}\alpha\to2\lambda d_*\)，
故 \(|\mathcal T\alpha|\to\infty\)。这在 \(\alpha\to0\) 时仍成立。
原商向量除以 \(\alpha\) 后由 B-HZERO (2) 趋于 L，
而法向趋于 \((0,3d_*,0)\)。
脚本 compact 以 B-HZERO 的未作常数校正的 \(X=1/3,Y'=d_*\)
代入，得到
\[
 0=L_0=20d_*(6u+2\alpha-5),\qquad
 0=L_2=\tfrac43\alpha(30u+6\alpha-25).
\]
两式迫 \(6u=5\)，与 u 的二次式矛盾。至此排完物理无界端。

复验时在同目录运行 `python -B b_angle_preal.py`。脚本使用 SymPy、python-flint，
并导入 b_angle_out、b_angle_even、b_growth 和 b_hzero。
