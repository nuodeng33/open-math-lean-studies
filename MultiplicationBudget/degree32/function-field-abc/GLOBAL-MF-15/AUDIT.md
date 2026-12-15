# 五槽审计及加强定理　均值和半差都局部有界

沿[正文](README.md)和[无界均值页](ESCAPE.md)的 22 个一般冻结量
\(\Xi'\)，始终先在全空间取闭包。本文仅涉及原 A 图。

**加强定理。** 对 Zariski 一般的 \(\Xi'\)，任意原目标列趋于具有此冻结的有限目标时，
均值 \(M\) 和去常数半差 \(N\) 都有界。逼近列的 27 槽都可移动。
因而在截面的任一紧集附近有统一界。按[双点页](../DOUBLE-WALL-15/README.md)
的记号，两个读出系数 \(r_{\rm old},s_{\rm old}\) 和多项式
\(r_{\rm old}T+s_{\rm old}D\) 也有界，且
\(\|(N_{12},N_{10},N_9,N_7)\|\) 有局部统一正下界。
**每个速度及其同时取得的八次方向都能保留有限的 M、N**，包括零速度。
不保证两个读出乘积各自有界，也不保证四次、八次或十二次旗的原参数有界。

先用 ESCAPE 的结论把问题归到原半差十二次系数趋零，再沿用固定上游
[degree32/synthesis](https://github.com/nuodeng33/open-math-lean-studies/tree/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis)
的首式分类。关键补充是直接对六个半差系数求最低阶。
某些旧的排除依赖独立的 \(R_8\)，在五槽中须把这些中心放回来。
本页允许它们存在并证明系数仍有界。末节给出九组精确展开的复算代码。

## 1　归约和有限四次因子

若结论失败，取子列使两范数之和趋于无穷。和 ESCAPE 一样，可在原稠密开集上任意小扰动，
再用半代数曲线选择，以趋零参数的 Puiseux 级数比较阶。可要求 \(\Xi'\) 的极限坐标代数独立，
因为例外投影半代数。所有低标签只须有界，未参与的 E 槽可随意取有界值。
记 \(Q_0=N_{12},\ K_0=Q_0^2\)，可设列上 \(Q_0\ne0\)。

若 M 无界，ESCAPE 给 \(K_0\to0\)。若 M 有界而 \(K_0\) 不趋零，
则取 \(K_0\) 有正下界的子列，由 \(v\) 有界先定有界的四次系数，
再由 \(C_{20},C_{18},\ldots,C_{13}\) 限制全部 N，矛盾。故下文均有 \(K_0\to0\)。
此时速度必趋零，M 有界的情形用正文 §1。这里用 ESCAPE 时仅需其八次速度结论。

若四次因子的两系数都有界，取 a-shift-zero.md 的未缩放字母。
由 a-shift-high.md 的多项式商式，写 \(e=X^4+aX^2+bX,\ h=M-S\)，有
\[
\begin{aligned}
 h_4&=K_0[X^4](S/e^2)/2-\ell,\\
 h_2&=K_0[X^2](S/e^2)/2-\ell(S_{14}-3a)+u,\\
 h_1&=K_0[X](S/e^2)/2-\ell(S_{13}-3b)+w .
\end{aligned}
\]
因为多项式部中清去的 4 次及以下项乘十二次式，除 S 后不贡献正次。
其余正次由零速度及高部有界性控制。故 \(u,w,\ell\) 有界时 M 也有界，
否则归一均值只有常数项，违反 ESCAPE §1。

逐支使用 a-shift-zero.md §§1–4 中的阶比较。以下说明不需该文的除子假设。

* 三头量 \(u,w,\ell\) 同时趋零时，§1 的两张权表只需 \(\bar R_{15}\ne0\)。
  余下量级用 §2 的 \(G\) 有界性，仅需 \(S_{14}S_{13}-4S_{11}/3\ne0\)。
* 若 \(\ell\) 取最大量级，令 \(G=g/\ell^2\)。\(G\to0\) 的排除在 §2.1
  只用 \(S_{10},S_7\) 等高位独立性。\(G\) 极限非零时，由 §2 式 (1)，
  \(G\to-1/2,\ R_{15}/\ell\) 有非零有限极限。故三个头量有界，M 有界，
  \(g\) 有非零有限极限。由 \(Q_0^3N_4=g\) 和 a-shift-high.md 的 \(Q_2,Q_1\) 式，
  抽子列后 \(Q_0^3 N\) 的极限恰为带非零四次项的 \(P\in\langle X^4,X^2,X\rangle\)。
  在原半差加 \(Q_0^3 V\)，\(V\) 在同一空间任取，输出增量趋于 \(-2PV\)。
  这在 \(8,6,5\) 槽为满秩，七次不动。又因零速度，可独立任移 \(S_0\)，仍保留半差逃逸。
  这违反 [AE §§1–2](../J44AE/README.md) 的一般竖线上半差有界性。
  具体说，半差无界集忘掉三次的投影至多 25 维，在一般 \(\Xi'\) 上至多三维，
  而上述投影含 \(S_0,R_8,R_6,R_5\) 四个自由量。
* 若 \(\ell\) 严格较小，§3.1 只需最高余式与上述高部非零量，
  §3.2 的无穷轴最后用 \(S_9\)。最后有限轴中，按 §4 的权
  \((K_0,u,w,\ell,g)\colon(1,0,1,1,1)\) 取最低项。第 1 行定 \(g/K_0\)，
  第 2、3、4、5、6、0 行依次定 \(R_{15},R_{13},w/K_0,S_9,S_7,R_{11}\)。
  只余 \(a,b,u,\ell/K_0\) 四个量去定五个冻结量，矛盾。
  直接查七个最低项，只用 \(S_{14},S_{13},S_{12},S_{11},S_{10},S_9,S_7\)
  及 \(R_{15},R_{14},R_{13},R_{11}\)。

这一步并未在特殊五槽点直接使用一般除子的正规位结论。

## 2　物理缩放及须保留的中心

以下四次因子至少一个系数发散。用 ESCAPE §2 和上游的物理缩放，
\(a=\rho^2 a_{\rm raw}, b=\rho^3 b_{\rm raw}\)，
\(K=\rho^8K_0\to0\)。物理标签 \(S_j,R_j\) 等于原标签乘
\(\rho^{16-j},\rho^{32-j}\)，原标签加横线。
二次主导取 \(a=1\)，允许纯虚 \(\rho\)，一次严格主导取 \(b=1\)。
取 \(p=S_{14}-4a,\ q=S_{13}-4b\)，这里 q 已与 \(Q_0\) 分开。
位移用 a-uniform-axis.md 的 \(U,W,L,G,\epsilon,\delta,r\)。
特别 \(r=R_{15}/\alpha,\ \delta=K^3/\alpha^2,\ \epsilon=K/\alpha\)。
下面的 \(\asymp\) 指同阶，\(\ll\) 指严格小阶。

仍用 a-real-physical.md §2 到位移上界为止。正性只用实原量
\(K_0^3/\ell_{\rm raw}^2>0\)。**不使用**该页由三次法向得出的估计。
因 \(K\to0\)，若 \(R_{15}\) 严格大于 \(K,\ell\) 则无解。其余只须两种振幅，
\(\alpha=\ell\) 时 \(\epsilon\to0,\ L=1\)，或 \(\alpha=K\) 时 \(\epsilon=1,\delta=K\)。
下面归纳保留的中心与实际用到的上游步骤。

1. **两项同阶。** 用 a-joint-amplitude.md §§2–4。取 \(a=1,\ b\) 极限非零。
   \(\alpha=K\) 由八行整数证书排除。只余 \(\alpha=\ell\)，
   \(\ell\asymp\rho^{17},\ \epsilon\asymp\rho,\ (G,U,W,r)\to (0,-2,-2b,4b)\)。
   用到 §4.2 的两个端系数，停在同阶结论，未用奇偶性。
2. **一次严格主导。** \(\alpha=\ell\) 用 a-linear-quartic.md §§1–3 到
   \(\epsilon p\asymp\rho,\ r\sim-p\)。其余用 a-linear-complete.md §§2–3
   排除 \(R_{15}\) 严格主导与 \(G\) 极点，后者要 \(\bar R_{14}\ne0\)。
   \(\alpha=K\) 的有限 G 用 a-linear-head.md §1，
   \(U\to-1,\ W+2L,G,r\to0\)。其中非实二次根由原实尺度排除。
   L 极限非零时，§2 给 \(r\asymp\rho\)。
   L 趋零时，令 \(m=\max(|L|,|\rho|,\sqrt{|a|},|r|^{1/3})\)。
   若 \(|\rho|\ll m\)，§§3–4 给
   \[
     |L|\asymp m,\qquad \rho/L,\ a/L^2,\ r/L^3\to0,\qquad
                       r/L^3\asymp \rho/L .
   \]
   若 \(m\asymp|\rho|\)，则 \(r=O(\rho^3)\)，还必须有 \(r\asymp\rho^3\)。
   否则用 \(\rho\) 归一时 \(r/\rho^3\to0\)，所有余式输入在对应权的首式消失，
   \(P,D,B\) 三行对 \(\bar S_6,\bar S_4,\bar S_3\) 三角、主元 \(-2,2,2\)，
   只余 \(L/\rho,a/\rho^2\) 两量，矛盾。
3. **二次严格主导。** 对 \(\alpha=\ell\) 用 a-quadratic-quartic.md §§1–4，
   小 \(q\) 排除，大 \(q\) 只取到 \(\rho\asymp\epsilon q,\ r\sim-q\)。
   其余用 a-quadratic-line.md §§1–3 排除 \(R_{15}\) 严格主导、\(G\) 极点，
   并在 \(\alpha=K\) 时得到 \(U+2L-1,W,r,G\to0\)。
   设 \(x=L-1\)。当 x 极限非零，a-quadratic-regular.md §§1–2
   小 \(q\) 排除，大 \(q\) 留下 \(\rho\asymp q,\ r\sim-xq\)。
   当 \(x\to0\)，置 \(y=U+1+2x\)，按 a-quadratic-endpoint.md §2
   的权 \((\rho,x,y,q,r,\delta)\colon(1,2,4,3,5,12)\) 定义最大尺度 m。
   若 \(m\asymp|\rho|\)，有 \(K=O(\rho^{12})\)。若 \(|\rho|\ll m\)，用 §§2–4 到两端同阶为止。
   令 \(t^2=x\)，有
   \[
       \rho=t h,\quad y=t^4 y',\quad q=t^3 q',\quad r=t^5 r',
                   \quad \delta=t^{12}\delta',\quad r'\delta'=h^{17}\bar R_{15},
   \]
   五个新量均趋零。小 \(q'\) 排除，大 \(q'\) 留下
   \(h\asymp q',\ r'\sim-q'\)。

上述关于 \(R_{15}\) 严格主导的排除分别取自 a-joint-amplitude.md §4.1、
a-linear-complete.md §2、a-quadratic-line.md §1。
这些首式及两端比较只用 \(\bar R_{15},\bar R_{14},\bar S_{13}\) 和高部的非消失量，
包括九阶式对 \(\bar S_7\) 的非零主元。两端同阶后**不能**继续把用到
\(\bar S_6,\bar S_5\) 独立于其余标签的证明套到五槽。
例如 \([z^9]\sqrt{z^{16}\bar S(1/z)-wz^{16}\bar R(1/z)/\bar R_{15}}\)
已可能含 \(\bar R_8\)。同理，a-horizontal-index.md §1 用三次法向
将无界半差归到四次主项的那一步也不能在这里直接用。

## 3　六个系数的直接权界

沿 a-shift-high.md 的 \(F,Q\)，令 \(I=\{1,2,4\}\)，对 \(1\le i\le6\) 置
\[
 B_i=
 \begin{cases}
  Q_i/\alpha^2&i\in I,\\
  F_i/\alpha&i\notin I.
 \end{cases}
 \qquad
 T_i=8-i,\quad H_i=T_i+\mathbf1_{i\in I},\quad C_i=T_i+1,\quad D_i=T_i+2 .
\]
这里 \(B_i,C_i,D_i\) 都是本节局部记号。其定义只用已知的多项式除法。
\(B_i\) 是与八行相同振幅变量中的多项式。由
\((\rho^4 Q_0)N^{\rm phys}=F+Q/K\) 有
\[
 |N_i|=\frac{|\alpha|}{\sqrt{|K|}\,|\rho|^{16-i}}
                   \frac{|B_i|}{|\epsilon|^{\mathbf1_{i\in I}}}.
 \tag{5}
\]
左边始终为原半差，\(i\ge7\) 时同样用 \(F_i/\alpha\)，没有最后的除数。

下表是六个 \(B_i\) 的最低阶。与上游一样，\(\rho\) 的次数计入 \(S_j\) 的权
\(16-j\) 和余式比值 \(\bar R_j/\bar R_{15}\) 所带的权 \(15-j\)。
行号从零起。表中未列为小量的自由参数作为系数。线性大位移用 a-linear-quartic.md 的 \(F_5\) 组合行，
它与半差第五槽的同名字母分开。三张二次大 q 图的前四行除第 1 行外都先除 q，
取 \(W/q,r/q\) 为未知，计算 \(B_i\) 本身不除 q。

|代号|解的行|主元行列式|赋权或代换|六项最低阶|
|---|---|---|---|---|
|J|4,1,2,0|\(16b\)|\(\rho,\epsilon\) 各一，\(\delta=0\)|H|
|LP|0,1,2,\(F_5\)|\(-64\)|\(\rho,p\) 各一，\(\delta=0\)|T|
|LE|0,1,2,4|\(-4p\)|\(\rho,\epsilon\) 各一，\(\delta=0\)|H|
|LL|0 至 4|\(64L^8\)|\(\rho,r\) 各一|T|
|LS|0 至 3|\(-8\)|\(L,\rho,a,r\) 取 \(1,1,2,3\)|C|
|QL|0 至 3|\(-4x^6\)|\(\rho=qz,\ q\) 权一，\(\delta=0\)|T|
|QP|0 至 3|\(-4(1-\epsilon)^6\)|\(\rho=qz,\ q\) 权一，\(\delta=0\)|T|
|QE|0 至 3|\(-4\)|\(\rho=\epsilon qz,\ \epsilon\) 权一，\(\delta=0\)|H|
|QS|0,1|\(4\)|\(\rho,x,y,q,r,\delta\) 取 \(1,2,4,3,5,12\)|D|

表中解 LL 的未知量是 \(U,W,G,a,K\)，LS 为 \(U,W,G,K\)，QS 为 \(W,G\)。
J 用 \(G,U,W,r\)，LP、LE 用 \(U,W,r,G\)，QL、QP、QE 用 \(U,W/q,r/q,G\)。
每步在首项处解可逆线性系统到所列阶，算法及系数环见 §6。
非零最低阶指通用多项式，实际代入只使用其下界。

### 3.1　\(\alpha=\ell\)

此时 \(L=1\)。两项同阶的 J 图中 \(\epsilon\asymp\rho\)，
\(\ell\asymp\rho^{17}\)。一次、二次严格主导的大位移图中分别有
\(\rho\asymp\epsilon p,\ \rho\asymp\epsilon q\)，均给 \(\ell\asymp\rho^{16}\epsilon\)。
故三种都有 \(\ell\asymp\rho^{16}\epsilon,\ K\asymp\rho^{16}\epsilon^2\)。
放回 \(\delta=\ell\epsilon^3=O(\rho^{16}\epsilon^4)\) 只使各 \(B_i\)
改变 \(O(|\delta|)\)，因为实际使用的主元在极限处可逆
（一次用 LP，二次先置 \(\rho=\epsilon qz\) 再用前四个除过的行）。
由 J 图直接得 \(B_i=O(|\rho|^{T_i}|\epsilon|^{\mathbf1_{i\in I}})\)。

一次图，用 LP 在 \((p,\epsilon,\rho)=(0,0,0)\) 解普通幂级数，
再反演 p 重排。a-linear-quartic.md §2 已核对 LE 的解到十阶满足 LP 的全部主行，
且相应行列式在 \(p=0\) 非零，故所得系数与 LP 的同阶部分相同。
于是单项 \(p^j\epsilon^k\rho^n\) 有 \(j+n\ge T_i,\ k+n\ge H_i\)。
用 \(\rho\asymp\epsilon p\) 即得同一界。二次图先置 \(\rho=\epsilon qz\)，
以 q 和 \(\epsilon\) 为独立小变量，z 有界。QP 的解中再把 z 换成
\(\epsilon z\)，与 QE 在共同原点的可逆主元解相同。故可同时提取
\(q^{T_i}\epsilon^{H_i}\)，也给同一界。

由 (5) 得低六项有界。指标 \(8,9,10,11,12\) 直接由 \(F/\alpha\) 有界可知。
第 7 项另用
\((F/\alpha)_7=\epsilon(S_{11}-a(S_{13}-b)-b(S_{14}-a))\)。
在 J、一次、二次三图，这分别是 \(O(\epsilon),O(\epsilon p),O(\epsilon q)\)，
均为 \(O(\rho)\)。故 N 有界。

### 3.2　\(\alpha=K\) 的一次主导

若 L 极限非零，\(r\asymp\rho,\ K\asymp\rho^{16}\)。LL 给 \(B_i=O(\rho^{T_i})\)。
若 \(L\to0,\ m\asymp|\rho|\)，有 \(K\asymp\rho^{14}\)，LS 给
\(B_i=O(\rho^{C_i})\)。两者代 (5) 均合格。

若 \(|\rho|\ll m\)，在 LS 解中令
\[
           s=\rho/L,\quad A=a/L^2,\quad R=r/L^3 .
\]
按 LS 权界，\(B_i/L^{C_i}\) 是普通幂级数。
按 a-linear-head.md §4，继续用第 4 行除 \(L^{10}\) 解 A，主元 8。
反演 L 重排后，解与 LL 相同。LL 已在 \((\rho,r)\) 总次数 \(T_i\) 前消失，
故 \(B_i/L^{C_i}\) 对 \((s,R)\) 同样消失到该阶以前。
这里用的是普通系数环嵌入 Laurent 系数环的单射性。
因 \(s\asymp R\)，有
\(B_i=O(|L|^{C_i}|s|^{T_i})=O(|L||\rho|^{T_i})\)，
而 \(K\asymp\rho^{16}/L^2\)。仍由 (5) 得界。

在这三图 \((F/K)_8=O(L,\rho^4,a^2)\)，
\((F/K)_7=O(a,\rho^2)\)。特别在穿孔图中 \(a=O(\rho L)\)，
由 a-linear-head.md §4 的 A 在 \(s=R=0\) 沿 L 轴恒为零及 \(s\asymp R\) 即得。
故这两项也合格，九次以上直接有界。

### 3.3　\(\alpha=K\) 的二次主导

若 x 极限非零，\(q\asymp\rho,\ K\asymp\rho^{16}\)，QL 使低六项有界；
放回 \(\delta\) 的误差为 \(O(\rho^{16})\)。
若 \(x\to0,\ m\asymp|\rho|\)，有 \(K=O(\rho^{12})\)，QS 使低六项有界。

在 \(x\to0,\ |\rho|\ll m\) 的穿孔图中，
\(h\asymp q',\ \delta'\asymp h^{16}\)。
由 QS 知 \(B_i/t^{D_i}\) 是普通幂级数。
按 a-quadratic-endpoint.md §4，用 \(q'=d^3,\ h=ds\)，
以 \(H_2/q',H_3/q'\) 解 \(r'/q',y'\)，主元行列式 \(-1\)。
这里只用 \(h=q'z\) 且 z 有界。可直接置 \(s=d^2z\)，
所得方程中 d 仅以 \(d^3\) 出现。令 \(\delta'=0\)，
在反演 t 的系数环中，解与 QL 的前四行相同。
确实 \(E_2=0\) 时 \(E_3+2E_2=0\) 等价于 \(E_3=0\)，
\(\rho/q=z/t^2\) 为系数，\(r/q\) 的常数项正是 \(-t^2\)。
因此 \(B_i/t^{D_i}\) 对 \(q'\) 的次数至少 \(T_i\)，
且这一消失在未反演 t 的普通级数环中仍成立。
放回 \(\delta'\) 对该商只引入 \(O(h^{16})\) 的误差。故
\[
 B_i=O(|t|^{10-i}|h|^{8-i}),\qquad
 K\asymp t^{12}h^{16},
\]
正好抵消 (5) 中分母。三种二次图的高项用
\((F/K)_8=O(|x|+|\rho|^2),\ (F/K)_7=O(|q|+|\rho|^3),\
(F/K)_9=O(|q|+|\rho|^3)\) 即得。这里下标 8 的精确式为
\(S_{12}-S_{14}+1-L\)。十次以上用有界 \(F/K\)。

至此 N 有界。由 \(M=S+[N^2/S]_+/2-Q_0^4/8\) 得 M 有界，
与反设冲突。局部统一界由紧集取子列。两个读出系数直接为
\((Y-M^2+N^2)_{12,8}\)。若 \(N_{12,10,9,7}\) 同时趋零，则 N 极限至多八次且缺七次，
\(M-S\) 极限至多常数，十五次给 \(\bar R_{15}=0\)，矛盾。

## 4　局部支撑与临界速度

**零速度附近的上下界。** 在目前的紧集上存在常数 \(0<c<C\)，对每个极限标记有
\[
                     c v_8\ \le\ \|v\|^2\ \le\ C v_8 .
\]
确实，恢复正文的 \(x=S_{14},y=S_{13},z=S_{11}\)，由原式有
\[
 v=Q_0\big(Q_0,\ 2N_{10}-xQ_0,\ 2N_9-yQ_0,\
             3N_7-yN_{10}-xN_9+(2xy-2z)Q_0\big).
\]
括号内是 \((N_{12},N_{10},N_9,N_7)\) 的三角可逆变换，行列式 12。
上下界遂由加强定理及 \(Q_0^2=v_8\) 得到。
对原参数还可读出
\[
   |Q_0|(1+|a_{\rm raw}|)(1+|b_{\rm raw}|)\asymp1 .
\]
因为 \((1,d,f,g)\) 是 \((1,a_{\rm raw},b_{\rm raw},a_{\rm raw} b_{\rm raw})\)
的可逆三角变换，而 \(Q_0(1,d,f,g)\) 正是上面的四个半差槽。
所以沿趋近列速度趋零当且仅当四次因子系数的范数趋于无穷。
特别，非零速度趋零时，\(v/\|v\|\) 的每个极限 u 均有
\(u_8=u_6u_5=0\)，由上述界和正文 \(Q(v)=0\) 即得。
对正文的反向竖射线证人可把任意 \(\epsilon\) 估计加强为
\[
 \|L_p-L_-\|^2\ \le\
    C(s_p-s_-)\big((L_p)_8-(L_-)_8\big).
\]
这是因为 \(L_p-L_-=rv_-\)，且 \(0<r<s_p-s_-\)。上侧同理。
所以趋近八次极值层时四低槽距相应切换基点至多为高度差的平方根乘统一常数，
无需事先选择误差参数。

在正文 §3 的五槽分支 U 上，固定一次选择链 T，令 \(H\) 与正文同义。
记 \(\mathcal V_T(Y)\) 为 T 的闭支撑在 Y 上的标记。
以下加强与 §§1–3 的系数界独立，只用正文已证的紧性、方向与纤维界。

**局部结论。** 设 \(f\) 为五槽上的 \(C^1\) 实函数，\(Y_0\) 为
\(\overline U\) 上的局部极值点，\(df(Y_0)\ne0\)。有下列至少一种情形。
\[
 Y_0\in H,\qquad
 \text{或}\quad
 \exists v\in\mathcal V_T(Y_0),\quad df(Y_0)(1,v)=0 .              \tag{6}
\]
若第二项不成立，则在 \(Y_0\) 的某一邻域有常数 C 使
\[
             \operatorname{dist}(p,H)\le C|f(p)-f(Y_0)|
                         \quad (p\in\overline U).
\]
这里允许同一接触的不同速度对 f 的导数有正有负。
特别地，对任意局部极值 \(s+c R_8\)，当 \(c\ge0\) 时第一项必成立，
当 \(c<0\) 且不在 H 时必有 \(v_8=-1/c\)，由 §§1–3 该标记有有限 M、N。
纯八次局部极值若不在 H 则带零速度，因而保留整条常数平移线。
这包括非光滑接触，不要求空球或同时提升两个接触的法向。

**证明。** 变 f 的符号使之为局部极小。反设没有临界速度。
在 \(Y_0\) 附近，按 \(df(Y_0)b(v)\) 正负分割 T 的支撑。
由紧性可在某个小闭球内使两组分离，且对任意球内 z 和球内基点上的标记，
\[
 df(z)\big(\sigma b(v)\big)\ge c_0>0,\qquad
     \sigma=\operatorname{sgn}(df(Y_0)b(v)).
\]
取常向量 d 满足 \(df(z)d\ge c_0\)，若 \(df(Y_0)(1,0)\ne0\) 可令
\(d=\pm(1,0)\)。否则附近根本没有零速度。
在小球中 \(\overline U\) 上有 \(f\ge f(Y_0)\)。
先把 T 截到一个更小的同心闭球，两组分别用各自的 \(\sigma\) 扫出
\(0\le r\le r_0\)，\(r_0>0\) 足够小，整段均在原球内。
沿扫线 f 至少增加 \(c_0r\)。取一般截球半径，使新切口只在截球面上；
再缩 \(r_0\)，切口的扫出不会进入最内层的同心小球。
末端 \(r=r_0\) 的像上 \(f\ge f(Y_0)+c_0r_0\)。

对充分近的一般 \(p\in U\)，沿 \(p-td\) 走到 f 严格低于 \(f(Y_0)\) 为止，
全段取在最内层，且严格低于上述末端的 f 下界。
两张五链的起讫重数和均为零，局部 \(\Gamma\) 的交数绝对值为 1。
两组的零长度端合起来仍是同一个 \(-\Gamma\)，因为分组沿局部闭支撑分离，
没有引入速度改号处的新切口。于是侧链的总交数绝对值也是 1。
与正文同样对直线段整体做一般位置选择，线段长度可以取常数小上界。
一般 p 可避开低秩、低维及零速度的贡献，后一项在有零速度时用 \(d=\pm(1,0)\)。
一次非零贡献遂给 \(Y\in H\)，
\[
         p=Y+\sigma r b(v)+t d,\qquad
         c_0(r+t)\le f(p)-f(Y_0).
\]
由方向有界得估计，再取连续延拓。证明中 \(f\) 只用于局部不等式，
切口、分组及直线碰撞映射仍是半代数的。H 的闭包点可能只剩一个速度，
式 (6) 不将这种点误认作两个速度仍然分开的点。

**关于八次支撑面的补充。** 若 \(Y_0\) 在 \(\overline U\) 上达到八次全局最小值，
正文 §3 的两个方向要分开使用。由下侧证人取极限得
\(Y_0=Y_-+t(1,0)\)，\(Y_-\in H,\ t\ge0\)。这里用了 \(rv_8\to0\)
必有 \(rv\to0\)。若 \(Y_0\notin H\)，则 \(t>0\)。
若为最大值，则得到 \(Y_0=Y_+-t(1,0)\) 的相应结论。
不能单凭这一极限把 s 坐标也断成相等，(6) 给出此时另须保留的临界标记。

## 5　原证明及检查范围

* 正文 §1 的三角递推须保留 18 次的 e，不能将 18 次和其余行统一按更小阶截掉。
  \(g/P^5=2\alpha\beta+O(P^{-3}+|\beta|P^{-2})\)；
  \(q^2P^5\) 有正下界已足以使 e 趋零，其余归一误差如正文。
  极限 \(\alpha=0\) 时必须使用 \(F_9/\beta\) 的多项式商，避免在
  \(\beta=0\) 处直接除值。未发现此处漏支。
* §2 的有限还原在 \(J=0,h=0,uwD\ne0\) 时要取 \(V=2uw/D\)。
  \(J\to\infty\) 的两个额外图要先保留 \(Ju,Jw,JD\) 的极限。
  检查脚本中最后两图分别删 \(5,7\) 和 \(6,7\) 两行，均得到 21592。
  F0、F1、F2 的四个子式都达到所列权上界且共同 gcd 为 1。
  这一步看完整 27 槽。若只在五槽截面中做余维估计，不能据此推出全空间图的界。
* §3 的侧链 B 需先按相同 \((Y,v)\) 合并权。若其非零三面投影只有至多二秩，
  在一般纤维上便正维，矛盾于正维速度纤维的**关联**至多二维。
  三秩时投影权相消迫同靶不同标记。反向竖线和固定非锥斜线都确实离开相应扫链，
  前者用首坐标，后者用方向紧性。两个扫出方向不能都把同向竖线当作漏向。
  §4 的驻点法向公式只在光滑横截双面交会假设下使用，不能从无内切球的支撑极值
  直接得到共同 Fréchet 法向。上节的局部交数避开了这一问题。
* ESCAPE 中两次更换 q 的含义要分开。八次主导时 \(K=Q_0^2\) 是原平方，
  后面的物理 \(K=\rho^8K_0\)。一次端点中应把各余式写为
  \(r\rho^{15-j}\bar R_j/\bar R_{15}\)，则 \(r/\rho^3\to0\) 时首式中的
  所有这类输入都消失。二次端点的奇标签理想允许第二次除小量。
  这些核对未发现阻断原速度结论的问题。

复跑了本目录两份检查。另在上述固定上游用 Python、SymPy 和 python-flint，
将 synthesis 与 a_exchange/boundary_chart 放入 Python 搜索路径，
运行下列同名 .py 文件，均开断言。

~~~text
a_shift_high  a_shift_zero  a_real_finite_flag
a_uniform_axis  a_quadratic_axis  a_real_physical
a_linear_large  a_quadratic_large  a_joint_211
a_joint_certificate  a_joint_jet
a_linear_quartic  a_linear_small  a_linear_head  a_linear_endpoint
a_quadratic_quartic  a_quadratic_line  a_quadratic_regular  a_quadratic_endpoint
~~~

上游 211 点重放给 1716 列、1505 主元，八行整数证书为 3109 项。
这些与下段代码均为系数、理想和消元复算。正文借用的纤维分层、实曲线选择、
上游的阶比较、形式重排与拓扑交数仍由经典论证承担。
本页没有把求得的临界方向证明为充分条件，也未判定 \(d(6)\)。

## 6　九组新展开的复算

在同一环境将以下代码交给 Python，勿关闭断言。
按表中主元逐次求形式解。程序以槽 36 表示系数参数的倒数，
逐项消去一对互逆幂。输出顺序为图、主元行列式、\(B_1,\ldots,B_6\) 的最低阶。
运行前须保留上游的生成器及其分子整除断言。

~~~python
from functools import lru_cache
import sympy as sy
import a_shift_high as a
from a_uniform_axis import V,v,E,sub,eps,U,W,L,G,r,delta,p,q,J,o,zz
from a_linear_quartic import F5
from a_quadratic_quartic import phys
from a_joint_certificate import amplitude
F=a.minus(a.times(a.K,a.D),a.times(a.l,a.Z))
F[6]+=a.u
F[5]+=a.w
F[3]+=a.L+a.b*a.u+a.a*a.w
_,rem=a.div(a.mul(F,F),a.S)
for j,c in [(2,a.a),(1,a.b)]:
    F[j]=c*a.g+a.K**3*(a.S[12+j]-4*c)/8-rem[12+j]/2-a.K*a.R[12+j]/2
F[4]=a.g
def lift(P,d):
    out={}
    for m,c in P.to_dict().items():
        k=amplitude(m)-d
        assert k>=0 and m[0]>=3*k
        key=(m[0]-3*k,*m[1:],k,0,0,0,0,0)
        out[key]=out.get(key,0)+c
    return V.from_dict(out)
I=(1,2,4)
B=[lift(F[i],1+(i in I)) for i in range(1,7)]
R={j:r*v[j] for j in range(22,34)}
P=[sub(f,R) for f in E+B]
Z=sy.Symbol('z')
def jet(name,polys,init,wt,base,free=0):
    ids=list(init)
    n=len(ids)
    cut={**init,**{i:zz for i in wt}}
    def norm(f):
        out={}
        for m,c in f.to_dict().items():
            e=list(m)
            t=min(e[free],e[36])
            e[free]-=t
            e[36]-=t
            out[tuple(e)]=out.get(tuple(e),0)+c
        return V.from_dict(out)
    def entry(f,j):
        y=sub(f.derivative(j),cut)
        assert all(sum(m)==m[free] for m in y.monoms())
        return sum(sy.Rational(str(c))*Z**m[free] for m,c in y.to_dict().items())
    A=sy.Matrix([[entry(f,j) for j in ids] for f in polys[:n]])
    def back(z):
        terms=sy.Poly(sy.cancel(Z**16*z),Z).terms()
        return norm(sum((o*int(c.p)/int(c.q)*v[free]**int(k[0])*v[36]**16
                         for k,c in terms),zz))
    inv=[[back(z) for z in row] for row in A.inv().tolist()]
    N=max(base)
    parts=[]
    for f in polys:
        dd={}
        for m,c in f.to_dict().items():
            d=sum(m[j]*w for j,w in wt.items())
            if d>N:continue
            key=(tuple(m[j] for j in ids),d)
            dd.setdefault(key,{})[tuple(0 if j in ids else h for j,h in enumerate(m))]=c
        parts.append([(u,d,V.from_dict(a0)) for (u,d),a0 in dd.items()])
    vals=[[y]+[zz]*N for y in init.values()]
    @lru_cache(None)
    def power(u,k):
        if not any(u):return zz if k else o
        j=next(i for i,b in enumerate(u) if b)
        b=tuple(h-int(i==j) for i,h in enumerate(u))
        return sum((vals[j][t]*power(b,k-t) for t in range(k+1)),zz)
    def coeff(i,k):
        return norm(sum((f*power(u,k-d) for u,d,f in parts[i] if k>=d),zz))
    for k in range(N+1):
        if k:
            y=[coeff(i,k) for i in range(n)]
            for i in range(n):
                vals[i][k]=-norm(sum((a*b for a,b in zip(inv[i],y)),zz))
            power.cache_clear()
        assert all(not coeff(i,k) for i in range(n))
        for i,d in enumerate(base):
            if k<=d:assert bool(coeff(n+i,k))==(k==d),(name,i,k)
    print(name,A.det().factor(),base)

T=[8-i for i in range(1,7)]
H=[d+(i in I) for i,d in enumerate(T,1)]
C=[d+1 for d in T]
D=[d+2 for d in T]
joint=[sub(P[i],{3:o,6:o,35:zz}) for i in (4,1,2,0,8,9,10,11,12,13)]
jet('J',joint,{4:zz,1:-2*o,2:-2*v[5],34:4*v[5]},{**phys,0:1},H,5)
li=[sub(f,{3:o,5:o,6:(v[21]-p)/4,35:zz}) for f in P]
jet('LP',li[:3]+[F5.subs({35:0})]+li[8:],{1:-eps,2:-2*o,34:zz,4:zz},{**phys,37:1},T)
jet('LE',li[:3]+[li[4]]+li[8:],{1:p/2,2:-2*o,34:-p,4:zz},{**phys,0:1},H,37)
li=[sub(f,{0:o,5:o}) for f in P]
jet('LL',li[:5]+li[8:],{1:-o,2:-2*L,4:zz,6:zz,35:zz},{**phys,34:1},T,3)
jet('LS',li[:4]+li[8:],{1:-o,2:zz,4:zz,35:zz},{**phys,3:1,6:2,34:3},C)
qu=[sub(f,{6:o,5:(v[20]-q)/4,18:J+3*v[20]*v[21]/4}) for f in P[:4]+P[8:]]
def stretch(mode):
    out=[]
    for i,f in enumerate(qu):
        z=sub(f,{0:o} if mode==0 else {3:o})
        dd={}
        for m,c in z.to_dict().items():
            if m[35]:continue
            k=sum(m[j]*w for j,w in phys.items())
            h=m[38]+m[2]+m[34]-int(i<4 and i!=1)
            assert k+h>=0
            key=(m[0]+k*(mode==2),*m[1:38],k+h,*m[39:])
            dd[key]=dd.get(key,0)+c
        out.append(sub(V.from_dict(dd),[{3:o+eps},{0:o-eps},{}][mode]))
    return out
jet('QL',stretch(0),{1:-o-2*eps,2:(2*eps-o)/4,34:-eps,4:zz},{38:1},T)
jet('QP',stretch(1),{1:-o-eps,2:(3*eps-o)/4,34:-eps,4:zz},{38:1},T)
jet('QE',stretch(2),{1:-2*o,2:o/2,34:-o,4:zz},{0:1},H)
qs=[sub(f,{0:o,1:-1-2*eps+v[5],3:o+eps}) for f in qu]
jet('QS',qs[:2]+qs[4:],{2:zz,4:zz},{**phys,0:2,5:4,35:12,38:3,34:5},D)
~~~
