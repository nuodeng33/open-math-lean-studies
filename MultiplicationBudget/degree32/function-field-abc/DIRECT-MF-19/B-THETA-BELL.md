# 第三旗无界的 B=ℓ 退化轴

沿 [B-H-BELL](B-H-BELL.md) 的变量，\(X=v_{\rm old}-(A-k)u,\ Y'=d_{\rm old}-(B-\ell)u\)，
\(S,E,T\) 为 B-GROWTH 的平移量。假设目标、两旗有界，
\(Y_{29}\) 离零，\(B-\ell\to0,\ |\theta|\to\infty\)。
不对 h 作下界或规定其极限，p 亦可趋零。
本页排除 \(R=|X|\to\infty,\ Y'=o(R)\) 且
\[
 u,\alpha=o(R^{2/3}),\qquad w,E=o(R^{4/3}),\qquad S=o(R^{5/3})        \tag{1}
\]
的商余全解。T 不设界。复列、实列均适用，所有估计按模。

## 1. 支撑与 w 的界

取
\[
 b=B-\ell,\quad
 Z=\max(R^{1/3},|u|,|\alpha|,\sqrt{|h|R},|S|/R,\sqrt{|E|}),\qquad
 K=\max(R,Z^2).
\]
因 \(\sigma=h\alpha=-2\theta+O(1)\)，
\[
 R^{1/3}\ll Z\ll R^{2/3},\qquad
 |\theta|=O(\min(Z,Z^3/R)).
\]
此处两个 \(\ll\) 都指小量。还有 \(\ell\to Y_{29}^{\rm lim}/5\ne0\)，
\(q=B-2\ell\) 离零，后文按子列取极限。

记 \(\Psi=\Phi+\sigma T^2/2-T(2SE+G)\)，
\(3(H,-y,-x)=\partial_{u,X,Y'} C_{\rm pot}\)。
按 B-HZERO (1) 和 B-H-BELL，
\(H=O(Z),\ x=X+O(1),\ y=Y'+O(1)\)；
首商行给 \(G_w=\alpha(m+\sigma)=O(Z^2)\)。
由 \(G_w=3hu^2-2b_{\rm high}u-6xy+g_0\)
得 \(y=O(Z^2/R),\ Y'=O(K/R)\)。这里 \(b_{\rm high}\) 指 B-HZERO 的 b。
商向量 \(r=(r_0,r_1,r_2)\) 平行 \((-H,y,x)\)，
可将 w 置零而不改平行性。与 B-H-BELL 相同，有
\[
             b=O(Z^3/R^2),\qquad w=O(K).                              \tag{2}
\]

具体地，用 B-H-BELL §1 的三列尺度权。将 I,II,III 上的 θ 权
依次改为 \(0,1,2\)，其余不动。未获得 (2) 的 b 界前将 b 权置零。
先按 \(w=0\) 读出 \(r_2=O(RK), r_1+3bX^2=O(Z^3)\)，
故由 \(r_1=yr_2/x\) 得首界。
按预计的 \(w=O(K)\) 逐系数估计
\[
 \Psi_{Y'}=O(R^2K^2),\qquad \Psi_w=O(RK^2),\qquad G_{Y'}=O(RK).
\]
\(G_{Y'}\) 对 w 仿射，斜率 \(-6x\)。
\(\Psi_w\) 二次系数为 \(3q X+o(R)\)，
\(\Psi_{Y'}\) 三次项系数**恰为 p**，即使它为零也无需改变估计。
因此若 \(|w|/K\to\infty\)，则
\[
 |\Psi_{Y'}|=O(R^2|w|^2+|w|^3),\qquad
 |T|=O(R|w|+|w|^2/R)=O(R|w|).
\]
最后一步用 (1)；于是 \(T G_w=O(R|w|Z^2)=o(R |w|^2)\)，
w 行只剩 \(3q X w^2\) 达首阶，矛盾。
不能只把三次项系数粗估为 \(O(R^2/K)\)。

## 2. T 的比例有界

用 B-H-BELL §2 同样的归一极限
\[
 U=u/Z,\quad a=\alpha/Z,\quad s=S/(XZ),\quad e=E/(\ell Z^2),
 \quad t=T/X^2,\quad H'=hX/(\ell Z^2),\quad b'=bX^2/(\ell Z^3).
\]
现在 \(aH'\) 不必为零，\(\theta X/(\ell Z^3)\to-aH'/2\)。
求首式时，将 III 的 h 权放宽至 1，θ 权相应放宽至 3，
使用 \(|h|\le Z^2/R\) 与 \(|\theta|=O(Z^3/R)\)。
按两段插值，只保留 I、II、放宽后 III 同时等重的项；
附脚本核对两段的公共等重项完全相同。
如 B-H-BELL，令 \(X\mapsto X\xi\)，先取偏导再置 \(\xi=1\)。
将势除 \(\ell Z^3 X^3\) 的结果为
\[
\begin{split}
 F={}&-5U\xi^3e+s(15U^2\xi^2/2+H'\xi^3)-s^3/3\\
 &+t(5U^3\xi+3H'U\xi^2+b'\xi^3+2se)
     +55U^3\xi^3/3+11H'U\xi^4/2+11b'\xi^5/10\\
 &+aH'(5\xi^4/8-t^2/2).
\end{split}
\]
末项来自 \(-5\theta X^4/4\) 及 \(-\sigma T^2/2\)。
相应商两式为
\[
\begin{split}
 E_0 &=15U^2+15Ua+3H'+5a^2-sa,\\
 E_1 &=5U^3+15U^2a/2+6UH'+5Ua^2+3b'+3H'a+ea+a^3 .
\end{split}
\]
\(E_1\) 的 \(3H'a\) 中额外的 \(2H'a\) 来自 \(4X\theta\)。
这里取 \(r_0+Hr_2/x,r_1-yr_2/x\) 除以 \(-\ell X Z^2,-\ell Z^3\)，
其中涉及 \(r_2\) 的校正均为 \(O(K/(RZ))=o(1)\)。

因 \(Z\gg R^{1/3}\)，\(U,s,e,H',a\) 至少一个非零。
取七式
\[
           F_U,F_\xi,F_s,F_e,F_t,E_0,E_1
\]
全部为零。按 \(U,s,a\) 权一，\(e,H'\) 权二，\(b'\) 权三，t 权零，
在复数上作归一。若 \(a\ne0\)，令 \(a=1\)，
再依次用 \(F_e,E_0,F_U,E_1\) 消 \(U,H',e,b'\)，主元都是非零常数。
余三式对 s,t 的有理 Gröbner 基为 \([1]\)。
若 \(a=0\)，令 \(U,s,e,H'\) 中每个分别为一，四片同样都是单位理想。

## 3. T 的比例无界

设 \(|T|/R^2=\mathcal T\to\infty\)。
与 B-H-BELL §2 同，由 S、E 两行得
\(E=O(Z^2/\mathcal T), S=O(RZ/\mathcal T)\)。
T 行给 \(\sigma T=O(RZ^3)\)，故这时确有 \(a H'=0\)。
由 u 行除 T 及两商行，依次得
\(15U^2+3H'=0,\ a=0,\ U\ne0,\ b'=25U^3/3\)。
于是 \(\sigma T\sim-5\ell u^3 X/3\)。

令 \(D_u,D_y\) 同 B-H-BELL §2 的精确多项式。脚本的 du 验算下面括号中的差，包含首商式校正。
在首商式上，
\[
 r_0+G_u=\alpha(D_u-(u-2Ak)(\theta-\theta_0)),\qquad
 r_2+G_{Y'}=\alpha D_y.
\]
权表给 \(D_u\sim-15\ell u X,\ D_y=O(RZ)\)，
而 \((u-2Ak)(\theta-\theta_0)=O(Z^2)=o(RZ)\)。
故沿 \(\partial_u+(H/x)\partial_{Y'}\) 求导，含 T 部
\[
 T\alpha\{D_u-(u-2Ak)(\theta-\theta_0)+(H/x)D_y\}
                           \sim-5\ell u^2 X^3.
\]
这里 \((H/x)D_y=O(Z^2)\)。
不含 T 部按首式给 \((55/2)\ell u^2 X^3\)，
其中 \((H/x)\Psi_{Y'}=O(R Z K^2)=o(R^3 Z^2)\)，
因为 \(K^2/(R^2 Z)\to0\)。
不能相消，证毕。

## 4. 有限 α 与 Ω 的高度

在本页 \(|\theta|\to\infty\) 的假设下必有 \(|\alpha|\to\infty\)。
另外，若第一因子和 \(\alpha\) 都有界，余下的原 B 逃逸只可能
是 J44AD §6 的 \(\beta\) 极点，即 J44BA 的 \(\Omega\)。
其边界再加 \(h=0\) 时一般的 \(Y_{15}\) 直线不遇。
对不限制 h 的整个 Ω，按 J44BA 原种子 0 和同页顺序，
\(\Delta_{31}\) 及删 \(Y_{15},\tau\) 的 \(\Delta_{30,15}\)
模 65521 为 \(42332,31148\)；因此一般 \(Y_{15}\) 线上每点横截。
第十五槽行位为 15，\(\tau\) 为第 31 列，故由 BA 的体积因子
\(-\tau\) 得右侧原有序号 \(-\operatorname{sgn}\Delta_{30,15}\)。
左侧反号。

J44BC §6 从完整目标和唯一余法向恢复 Ω 源，
其一般单射结论不依赖删哪一行。故不存在同高的第二个 Ω 抵消。
若另一类实逃逸沿一般 \(Y_{15}\) 线与 Ω 同高，
只能在同一不可约超曲面上。Ω 支配忘掉 \(Y_3\) 的投影，
所以仍可用 J44AD 的一般 \(Y_3\) 线穷尽。
其中 α 和常数极都保号，不能抵掉 Ω 跳量。
甚至 α 与 Ω 两张超曲面不同：
α 端面上固定第一因子 T 后可自由改 \(P_0,\ldots,P_{10}\)
和 \(V_0\)（由 \(L_0,L_1,L_2,L_4\) 补偿），
故 \(\lambda(T X^i)=0\) 对 \(0\le i\le10\) 以及 \(\lambda(T^2)=0\)。
又 \(\lambda(H)=0\) 由 \(R_8\) 得到。这使 BC (9) 的两个多项式
有公共根零，与 Ω 一般点的唯一非零公共根冲突。
常数极的分离由该面的一般余法向恢复另行检查；前述保号已足以判这里的跳量。这里未把不同高度的转交作无符号相加。

复核脚本 b_theta_bell.py 调用 b_growth、b_hzero，
并读 J44BA 的有理双数图。见 [复算记录](b-theta-replay.txt)。
