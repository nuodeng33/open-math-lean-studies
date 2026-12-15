# J43/J44　跨 \(\tau=0\) 的 A 全图有向跳跃与同靶实像保护

本页只用 A 的同一个有序源及其可提升半差无序计数，不把 B、C 的有向量加入它。结论是对整个四低槽的保护，**不是** MF-25 的判定。以下为承接原有向定理的计算机辅助经典证明，不是 Lean 端到端证明。

## 1　结论与适用域

沿 [BJ](../J44BJ/README.md)、[BK](../J44BK/README.md)，在
\(E=\langle1,X,X^2,X^4\rangle\) 模掉的 27 维首一中心化目标中写
\[
 Y=S^2+R,\qquad S=[\sqrt Y]_+=X^{16}+\sum_{i=0}^{14}S_iX^i,
 \quad \deg R<16,\quad \tau=R_{15}.
\]
这里正部保留常数。固定
\(F=(S,R_{14},R_{13},R_{12},R_{11},R_{10},R_9,R_7)\) 共 22 项，令
\(l=(R_8,R_6,R_5,R_3)\)。写
\[
 x=S_{14},\quad y=S_{13},\quad j=S_{11}-3xy/4,\quad
 I=R_{14},\quad J=R_{13},\quad P=IJ,\quad p=3(xJ+yI)/4-R_{11},\quad
 Q(\alpha)=\operatorname{res}\sqrt{S-\alpha(R-\tau X^{15})}.
\]
res 取无穷展开的 \(X^{-1}\) 系数。符号 \(c_s=\operatorname{sgn}c\)，记 \(a_s=\operatorname{sgn}(-Q(0))\)，**不含** \(\tau_s\)。用 \(\mathcal A,\mathcal B\) 表原门的真像。

**全四槽推论。** 对所有 F，包括特殊标签，有
\[
 \boxed{\quad P\,Q(0)\ge0
      \quad\Longrightarrow\quad
       (F,0,\mathbb R^4)\subset\overline{\mathcal A}.\quad}                 \tag{1}
\]
闭包取在全 27 维目标中，不把 F、\(\tau\) 强行冻结在逼近序列上。配合 BK，联合闭包若在 \(\tau=0\) 外漏，则必同时
\(P Q(0)<0,\ 13p^2+12Pj<0,\ 2B_*^2<C_*^2\)，其中后两系数见 BK (12)。它们并非充分条件。

**有向跳跃。** 先在 Zariski 一般的 \((F,l)\) 计算。记 \(\mathcal I_\pm\) 为 A 全图有向数 \(I_A\) 在同一组 \((F,l)\)、\(\tau\to0^\pm\) 上的最终常值。取 BK (10) 的函数 \(\mathcal H(t,v)\)，其旗变量 \(u=(t+2p/3)/P\)。原 BK 的真实极限要求 \(u\ne0\)；这里仅在公式消掉 u 分母后代 \(u=0\)，绝不把此点作真逆。则
\[
 \boxed{\quad
 \mathcal I_+-\mathcal I_-
  =3(a_s-P_s)+
  \sum_{v^2=p^2+Pj/3,\ v\in\mathbb R}
       \operatorname{sgn}\!\left(R_7-\mathcal H(-2p/3,v)\right).\quad}     \tag{2}
\]
一般时两边的 \(\mathcal I_\pm\) 各自只依赖 F。特别，\(P Q(0)>0\) 时绝对跳量至少 4，必有一侧 \(|\mathcal I_\pm|\ge2\)。在该侧、任取一般的 l 后所有充分小的一般 \(\tau\) 至少有两对 A 实正则有序逆（每对为半差两号），从而 (1) 成立。一般好集上取普通图到真门的双有理守卫，坏源的像维数较小；这里用的是有向数给出的**下界**。再由闭性消去一般性：\(Q(0)\) 对 \(S_7\) 斜率 \(1/2\)，I、J 可独立动，所以所有等号点都能由严格成立的一般点逼近。

**更强的单侧保护。** 若 F 一般、\(P Q(0)>0\)，且 \(I>0\)、Q 恰有一个正实根，则有符号 \(\sigma\)、F 邻域 U 及 \(\delta>0\)，使
\[
   U\times\{0<\sigma\tau<\delta\}\times\mathbb R^4
               \subset \operatorname{int}\overline{\mathcal A\cup\mathcal B}.
                                                                          \tag{3}
\]
这比在每个普通 l 各取一个小宽度更强。无额外要求 \(\Gamma>0\) 或 BK 实角；若 \(I<0\) 或 Q 有三个正根，本页还给 (3) 唯一可能失效的指标窄窗，不无条件断言 (3)。不由 (3) 推出零面在内部或另一侧也有保护。具体证明及与 BI、BK 的分离例在 §6。

## 2　输入公式和记号

本页使用固定原证明版本 [ebd7f530](https://github.com/nuodeng33/open-math-lean-studies/tree/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis) 的 [总式与符号勘误](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-index-audit.md)：
\[
 2I_A=21-I_s+2a_s\tau_s-L_{51}-n+2\chi+J_5+J_6+2G_0+2Z_9.               \tag{4}
\]
原式中 \(a_s\) 指本页的 \(a_s\tau_s\)。\(L_{51},n,\chi\) 只读 S。下文逐项取差，记 \([C]=C_+-C_-\)。所有参数 z、w、h 只在所在式组中作为独立哑变量。原式适用于一般靶；有限个非零多项式对 \(\tau\) 展开，一般 \((F,l)\) 删去其系数同灭处即可在两侧足够小的穿孔区间使用。极限依赖于一般性，但本页没有把已特化的 \(\tau=0\) 往一般公式里直接代入。

## 3　九次支：不能把第四个远根直接代号

按固定原稿的 [九次判号](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-index-zero.md) 和 [低位依赖](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-index-lines.md)，取
\[
 h_i(w)=[Z^i]\sqrt{Z^{16}S(1/Z)-(w/\tau)Z^{16}R(1/Z)},\quad
 f=h_9,\qquad D_9=3(4h_{11}-2wh_{10})^2-50w^2h_{10}^2.
\]
\(Z_9\) 在 \(f(w)=0,\ w/\tau>0\) 上求 \(\operatorname{sgn}(f'(w)D_9)\) 之和，且 (4) 只有这一项随 l 变化。

1. \(w=\tau\alpha\) 时，\(f(\tau\alpha)\to Q(\alpha)\)。Q 首项 \(-5I^3J/32\)，简单无零根由 \(S_7\) 的平移保证。四个根各唯一延拓。每个正根上 \(h_{11}\) 的极限对 \(R_5\) 斜率为 \(-\alpha/2\)，所以一般时 \(D_9>0\)。沿正半轴按越零方向求和得 \(\tau_s(a_s-P_s)/2\)。

2. \(w\ne0\) 有限时，\(\tau^4 f\) 首式
\[
     -5I^3w^4(8J+7Iw)/256 .
\]
在唯一非零根 \(w_0=-8J/(7I)\) 导数负。\(\tau^5h_{10}\to-7I^5w_0^5/256\)，\(4h_{11}/h_{10}-2w\to-3w_0/2\)，所以 \(D_9<0\)，合计 \((1-P_s\tau_s)/2\)。

3. \(w=V/\tau\)，换 \(Z\mapsto\tau Z\) 后，在极限令
\(c_i=[Z^i]\sqrt{1-VZ-IVZ^2}\)，即 \(\tau^ih_i\to c_i\)。
在 \(V=-Ir\) 处
\[
 c_9=I^9 r^5(r-4)(715r^3-4004r^2+6160r-2240)/65536 .
\]
三次式有三个相异根在 \((0,4)\)，与 \(c_{10}\) 互素；这三处 \(22c_{11}=19V c_{10}\)，从而 \(D_9<0\)。

在 \(r=4\) 有 \(c_{10}=c_{11}=0\)，须另证。置 \(d_i=\tau h_i\ (1\le i\le8)\)、\(d_9=0\)，设 \(w=V/\tau\)，要求
\[
 2\tau d_i+\sum_{m=1}^{i-1}d_m d_{i-m}
       =\tau^2 S_{16-i}-V R_{16-i},\qquad i=1,\ldots,9.
\]
第一式先除 \(\tau\) 得 \(2d_1=-V\)。第二式在极限解出非零根 \(V=-4I\)，斜率 \(-I\)。其余七式以 \(2d_1=4I\) 依次解 \(d_2,\ldots,d_8\)。故本支解析，且所有 \(h_1,\ldots,h_8=O(1/|\tau|)\)。第十式由 \(h_9=0\) 得 \(\tau^2h_{10}\) 有极限，对 \(R_6\) 斜率 \(-V/2\ne0\)；一般 \(D_9<0\)，因为 \(4h_{11}-2wh_{10}=O(\tau^{-2})\) 而 \(wh_{10}\) 恰三阶极点。

以上恰 9 个简单根。四个远根全在同一半轴，要么全取要么全不取，且在远区相邻，导数交替故相消。于是
\[
       2Z_9=1+\tau_s(a_s-2P_s),\qquad [Z_9]=a_s-2P_s .                 \tag{5}
\]
注意此式对一般固定 l；§6 才会容许 l 在紧集内任意移动。

## 4　五次和六次的抵消

使用固定原稿 [小 K 页 §§2–3](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-zero-pencil.md) 的 \(N(z),M(z)\) 以及 \(F(z),G_6(z)\)，后两式改记
\(F_*=\tau z^3 F,\ G_*=\tau z^4G_6\)。于是
\[
 J_5=\sum_{N(z)=0}\operatorname{sgn}(-\tau z N'M),\qquad
 J_6=\sum_{F_*(z)=0}\operatorname{sgn}(z F_*'G_*),
\]
只取实根。脚本从七行重算以下各系数的最低 \(\tau\) 项：表中 \(t=\tau\)，0 表恒零。设
\[
 D=-128S_{12}y^2+192S_9 y+48j^2-120jxy+11x^2y^2.
\]
\[
\begin{array}{c|rr}
i &[z^i]N &[z^i]M\\\hline
0&125It^4&625t^7\\
1&-60J^2t^2&1500yt^6\\
2&-30J^2yt&-1440J^3t^2\\
3&12J^2y^2&-1440J^3yt\\
4&-13yDt/8&-432J^3y^2\\
5&-y^2D/4&63JyDt\\
6&0&9Jy^2D
\end{array}
\]
* \(z\sim125It^2/(60J^2)\) 时 \(M\) 号为 \(-J_s\)，\(N'<0\)，贡献 \(-P_s t_s\)。
* \(z\sim wt/y\) 的两个非零根由 \(12w^2-30w-60=0\) 给出。此时 \(N'>0\)；\(M\) 的符号仍为 \(-J_s\)，因 \(1440+1440w+432 w^2>0\)，两根抵消。
* 另两个有限非零根满足极限 \(z^2=48J^2/D\)。必须计入 \(M\) 的消项：
\[
 W=(M+36JzN)/t
\]
为多项式，\(W|_{t=0}\) 对 \(S_7\) 的斜率为 \(-1728z^6y^3\)。故一般时两根上 W 非零，两侧实根数和有向贡献相同。

再看
\[
\begin{array}{c|rr}
i &[z^i]F_* &[z^i]G_*\\\hline
0&-100j^3t/27&0\\
1&0&-25j^3xt/27\\
2&-32Ij^2/9&-5j^3t/3\\
3&0&-8Ij^2x/9\\
4&-8Jj/3&-32Ij^2/9\\
5&5jt/2&-2j(Jx-4p)/3\\
6&25yt/64&4Jj/3\\
7&0&5(-32j+15xy)t/768\\
8&0&5yt/256
\end{array}
\]
* 有限非零两根 \(z^2\to-4Ij/(3J)\)，代入 \(G_*\) 的极限为
\(4jJz^6(1+2p/(3Jz))\)，一般非零。故此对不跳。
* 小两根 \(z^2\sim-25jt/(24I)\)。在其上 \(G_*-xz F_*/4\sim-88 Ij^2 z^4/45\)，与 \(zF_*'\) 同号。若实，二根共贡献 2。
* 大两根 \(z^2\sim512Jj/(75yt)\)。在其上 \(G_*/z^6\to(4/3+2/15)Jj\)，与 \(zF_*'\) 同号。若实也共贡献 2。

每一非零初始根简单，小、大根在各侧用 \(\sqrt{|t|}\) 缩放，次数已满。综上
\[
 [J_5]=-2P_s,\qquad [J_6]=2j_s(J_s y_s-I_s).                        \tag{6}
\]

## 5　倒数 g 的两类切口：一类消去，另一类读到 BK

沿固定原稿 [六次、九次公式 §§1–3](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-g-boundary.md)；以下 H 和 h 都是本节局部记号，不是 BK 的旗守卫或角读出。记
\[
 H=-4j/3,\quad q=H/h,\quad a=(x-h)/4,\quad b=(y-q)/4,\quad e=X^4+aX^2+bX,
\]
\[
 B=\operatorname{res} S/e^2,\quad M=\operatorname{res} S/e,\quad
 A=\operatorname{res}(eR/S)=A_0+\tau(-S_{12}+hx/4+3x^2/4),\quad
 A_0=-p-(Jh+Iq)/4,\qquad N=h^4(AB+\tau M).
\]
\(G_0=2+J_*+J_{\rm cut}\)。
在 \(B'=0,\ B\tau<0\) 的实根上，
\(J_*=-H_s\sum \operatorname{sgn}(B'' N)\)。在 \(N=0,\ K=-\tau/B>0\)
的实根上，取原稿的 \(C=C_0=q F_1-h F_2,\ Y_*=F_3\)，均为 \(\ell\) 的多项式。逐个实 \(\ell\) 根而非先合并一对根时
\[
 J_{\rm cut}=-\sum_{C=0}\operatorname{sgn}(hN'\,C_\ell\,Y_*) .          \tag{7}
\]
撇号对 h，\(C_\ell\) 只对 \(\ell\)。先在一般数据使用，远离清分母坏像。

**导数项。** \(B\sim-yh^3/64\) 于无穷，\(B\sim-4j^3/(27h^3)\) 于零。一般时，\(B,B',A_0\) 各无重、两两无公共根：\(S_7\) 平移 B，\(S_9\) 平移 \(B'\)（\(B\) 中 \(S_9\) 系数 \(-2a\)），p 平移 \(A_0\)；\(h=0\) 不是根。于是
\[
\begin{split}
 [J_*]
 &=H_s\sum_{B'=0}\operatorname{sgn}(B'' A_0)\\
 &=H_s\left(J_s y_s-I_s-\sum_{A_0=0}\operatorname{sgn}(A_0' B')\right).
\end{split}                                                              \tag{8}
\]
第二行只需沿两个实半轴求 \(A_0B'\) 的越零方向，零的左右端号为 \(\mp I_s\)，正负无穷的端号分别为 \(J_s y_s,-J_s y_s\)。

**九个切口根。** \(M\sim-yh^5/2048\) 于无穷，在零处 \(M=O(h^{-3})\)。因此 \(N|_{\tau=0}\) 次数八、常数非零。它有六个 B 根、两个 \(A_0\) 根；余下的一根 \(h\sim8J/\tau\)。三群如下。

* B 根上用 \(K=A/M\)，极限有限非零（M 可由 \(S_3\) 平移）。\(C\) 二次项 \(2hKB'\) 不消，常数项对 \(R_{10}\) 的斜率 \(qK^2\ne0\)，且 \(R_7\) 只平移 \(Y_*\)，斜率 \(K^2\)。故一般时选取条件和实切口贡献两侧相同。
* 无穷根上 \(K\sim512J/(yh^4)\)。置 \(\ell=L/h^2\)，则
\[
 \frac hK C\ \longrightarrow\
        -3y L^2/32+4JL-48J^2/y.
\]
这是系数逐项收敛，判别式 \(-2J^2<0\)，故不贡献。为复核这个尺度，先在原式令 \(\tau=-KB\)，用 \(A=KM\) 解 p。于是 C 的 \((\ell,K)\) 支撑与每项的 h 最高次为
\[
\begin{array}{c|rrrrrr}
(i,k)&(2,1)&(1,2)&(1,1)&(0,4)&(0,3)&(0,2)\\\hline
 [\ell^i K^k]C\text{ 首项}&-3yh^3/32&5yh^5/512&-Jh&-3yh^3/128&-5yh^7/16384&Jh^3/16 .
\end{array}
\]
* 最后在 \(A_0=0\) 的有限实根上，\(K\to0\)，恰 \(\tau_s=-B_s\) 的一侧贡献。仍在上述两式消 p、\(\tau\) 后，令
\[
 v=(Iq-Jh)/4=hA_0',\quad c=2hB',\quad e_0=[K^2\ell^0]C.
\]
此处 \(v^2=p^2+Pj/3\)，且 \(h=-2(p+v)/J\) 逐根双射。实际切口的两根为
\[
 \ell_b\longrightarrow-4v/c,\qquad
 \ell_d/K\longrightarrow-e_0/(4v),
\]
因为 \(C/K=c\ell^2+4v\ell+K(e_0+O(\ell))+O(K^2)\)。在 \(\ell_b\) 上
\(Y_*\to 2H(-4v/c)^3\)；在 \(\ell_d\) 上
\[
   Y_*/K^2\longrightarrow
    [K^2\ell^0]Y_*-(Iq+Jh)e_0/(4v)
    = R_7-\mathcal H(-2p/3,v)=:U_v .                                  \tag{9}
\]
这里 \(c,v,e_0\) 可先用移动 h 的值，最后代根的极限。式 (9) 是多项式代换，不使用 BK 在 \(u=0\) 的真门可逆性。明确地，设
\[
 d=x-a,\ f=y-b,\ g=S_{11}-af-bd,\quad
 c_0=R_{12}-Id,\quad r_1=R_{10}-Jf-c_0d,\ r_2=R_9-Ig-c_0 f,
\quad m=S_{12}-ad,\ \omega=(-hr_2+qr_1)/(4v).
\]
则
\(\mathcal H=I(S_9-ag-mf+q\omega)+J(S_{10}-bf-md+h\omega)+c_0g+2ar_2+2br_1\)。
\(R_7\) 可排除 \(U_v=0\)。两根的 \(C_\ell\) 在所取侧分别为 \(-v_s,v_s\) **的符号**，而 \(\operatorname{sgn}(hN')=v_s B_s\)。故 (7) 对两侧之差的贡献是
\[
    H_s\operatorname{sgn}(A_0'B')+\operatorname{sgn}U_v.
\]
合并 (8) 即
\[
 [G_0]=H_s(J_s y_s-I_s)+\sum_v\operatorname{sgn}U_v .                  \tag{10}
\]
它的第一项恰抵掉 (6) 的六次项的一半。将 (5)、(6)、(10) 代回 (4) 得 (2)。所有上述极限项都可在 F 的一般开集判定；唯一需额外删一般 l 的是 §3 正根的 \(h_{11}\) 首项和远根的 \(h_{10}\) 首项。因此两个最终有向数各自只依赖 F。

## 6　统一小宽度，而不是逐个 l 选宽度

取一般 F，\(P Q(0)>0\)。若有 BK 实角，已由 BK §3 的同靶逆、普通守卫和联合外区得 (3)，不必再验本节的窗。否则 (2) 末项必为零。确实，若两实 v 存在且两个 \(U_v\) 同号，则 BK (13) 的消角四次式在 \(t_0=-2p/3\) 取正值 \(v^2 U_v U_{-v}\)。一般无实角时首项严格负（首项正则 BK 必有实角），故会有根，矛盾。

所以在无角时，设
\[
 b=(\mathcal I_++\mathcal I_-)/2\in\mathbb Z,\qquad e=\tau_s P_s,\qquad
 \mathcal I_{\tau_s}=b-3e .
\]
这里 b 不是 §5 的四次参数。Q 正实根数 m 为 1 或 3，按递增排序。取任一固定紧 l 集。当 F 微动、\(\tau\to0\)、l 也允许移动时，(5) 不能直接用。按 §3，只有两类号可变：

* 第 i 个正实根的贡献若从 \(D_9>0\) 翻成负，则 \(I_A\) 改变 \(2e(-1)^{i-1}\)，因为 \(Q(0)\) 的符号是 \(P_s\)。记是否翻号为 \(n_i\in\{0,1\}\)，令 \(c=\sum_i(-1)^{i-1}n_i\)。
* 第四个远根（平方首式）只有在 \(I<0\) 时满足 \(w/\tau>0\)。它在该半轴最外，导数为负，因为 f 的九次首项是负常数。若 \(D_9\) 从负翻成正，对 \(I_A\) 的改变量是 \(-2\)。记翻号为 \(n_\infty\in\{0,1\}\)，若 \(I>0\) 强制 \(n_\infty=0\)。

所有其它判号稳定：§§3–5 中所读取的非零首项在 F 的一个小闭邻域内保持，使用的每个非零简单初始根由隐函数给出交叠的同尺度解；式 (4) 余下的纯 S 项也在一般点局部常值。低位只以有界参数进入各式，故对紧 l 集可统一。一般靶上由此有
\[
                I_A=b-3e+2ec-2n_\infty.                               \tag{11}
\]
明确量词：在足够小的统一乘积邻域、任意一个指定的有界开 l 球内，所有满足原一般开集及 \(D_9\ne0\) 等条件的靶均如此。不要求在例外点本身定义 (4)。

取 \(c\in\{0,1\}\) 或 \(c\in\{-1,0,1,2\}\) 分别对应 \(m=1,3\)，即使**放开**各翻号之间的相容性，两侧都容许 (11) 为零也必须
\[
\begin{array}{c|cc}
 & I>0 & I<0\\\hline
 m=1&\varnothing& b=1\\
 m=3& b\in\{-1,1\}& b\in\{-1,1,3\}.
\end{array}                                                              \tag{12}
\]
这是把 \(b=3e-2ec+2n_\infty\) 在 \(e=1,-1\) 两列的数值集合取交。故表外至少一侧在一般点强制有逆；b 偶则两侧均强制。由 BJ §1，\(yjQ(0)\ne0\) 可先取紧高邻域，给统一半径之外的联合闭包内点。再将比该半径大的闭球用于 (11)，在保证非零的一侧以一般点稠密取全目标闭包，得到 (3)。若两侧均强制，则连零面在内的整开片乘 \(\mathbb R^4\) 都在联合闭包内部。此论证不从一个有向数为零推出无实逆；(12) 也不是存在零区的断言。

**与两个既有模板的分离。** 令
\[
 I=J=x=y=1,\qquad j=-1,\quad p=0,\qquad
 S_{12}=S_{10}=S_9=R_{12}=R_{10}=R_9=0,\quad S_7=5/16,\quad R_7=19/32.
\]
则
\[
 64Q(\alpha)=1-3\alpha-15\alpha^2+18\alpha^3-10\alpha^4.
\]
唯一正根在 \((0,1/4)\)，有 \(\Gamma=15\alpha^2/2-1<0\)，BI 的充分条件不适用。BK 取 \(t=u\)，有 \(v^2=2t^2-1/3\)，且
\(\mathcal H-19/32=-11(t^2+1/3)/(8v)\)；即无普通实角，连清分母后的实射影根也无。四次首项不降，两种失败和 \(P Q(0)>0\) 都在一个开邻域维持。(1) 覆盖该中心及其附近的整个零面四低槽；(3) 在其中的一般 F 适用。没有把特化中心硬算成满足所有一般守卫的点，也没有宣称这两条模板以外此前从未有其它可用逆。

## 7　复验边界

运行 `python3 -B verify-index-jump.py --cross`，只用 SymPy 和 python-flint，不联网、不取临时缓存。快核（去掉 `--cross`）核九次根首项、符号拼合及例子；全核由多项式除法独立复建七行，并按固定版本 `a_shift_high.ee` 的系数指纹复核，然后提取五次、六次和切口的未特化首项，验证 (9) 的 BK 读出。指纹约定：每个多项式按指数向量配有理数字符串排序，逐行取列表，整个列表的 Python repr 取 UTF-8 的 SHA-256；行变量次序为 `K,u,w,l,g,b,a,S0..S14,R3..R15`。依赖的 (4)、全图取向、从一般源恢复真门及 BJ 外区均为已有证明，不是由本脚本重新穷尽。**尚未解决** \(P Q(0)<0\) 的剩余区域、一般非零 \(\tau\) 的全片补偿，或者三图共同的严格开缺口。
