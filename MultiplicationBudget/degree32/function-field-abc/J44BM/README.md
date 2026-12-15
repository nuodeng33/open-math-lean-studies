# J43/J44　同靶失效：BI 的有限 q=0 模板无解、没有 BK 实角、A 两侧有向数都为零

沿 [J44BI](../J44BI/README.md)、[BK V2](../J44BK/README.md)、[BL](../J44BL/README.md)，固定同一个 27 槽目标
\[
 Y=S^2+R\bmod E,\quad E=\langle1,X,X^2,X^4\rangle,\quad S=[\sqrt Y]_+,
 \quad F=(S,R_{14},R_{13},R_{12},R_{11},R_{10},R_9,R_7),\quad
 \tau=R_{15},\quad l=(R_8,R_6,R_5,R_3).
\]
res 仍取无穷远的负一次系数。这里的 A 有向数采用[原完整公式及勘误](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-index-audit.md)的无序计数。一般指原有向式允许的 Zariski 一般目标。

**结论。** 对下列整条有理射线的每个中心 \(T\ge100\)，都有 F 的开邻域，满足：

* 在 \(\tau=0\)，BI 的四次式没有正根，BK 的角方程也没有实根；
* 任意预取紧 l 集，在充分小的 \(0<|\tau|\) 和该集内的一般目标上有 \(I_A=0\)。正侧 \(\tau>0\) 还可将 l 集换成任意预取的半空间 \(R_8\ge -C\)，不限制 \(R_6,R_5,R_3\)。邻域和宽度可依赖 T 及所取紧集或 C。不对零面本身套用一般有向式。
* 但 \(T\ge10^{264},\ |\tau|\le1,\ \|l\|_\infty\le1\) 时，射线上的这些**同靶**都各有 A、B、C 三图的正则真逆，并在开邻域继续存在。这里用已有的 [J15](../J15/README.md)，阈值很保守。

所以「有一个 BI 正根，或有 BK 实角，或两侧至少一边 A 有向数非零」连在零面的一般高部也不是必然的。这**不是**实像有洞：前两项只是特定模板，第三项允许正负相消。也不由上述三图保护推断任意高部覆盖。是经典推导和精确算术证书，非 Lean；未定 \(d(6)\)。

## 1　同时封住 BI 与 BK

中心为
\[
 \begin{split}
 (S_0,\ldots,S_{14})&=(-1,1,1,47/64,-1/2,-1/8,-9/16,39/32,7/8,-39/16,-9/32,-3/4,-4,1,0),\\
 R_{14}&=9/32,\quad R_{13}=1,\quad R_{12}=0,\quad R_{11}=307/640,\\
 R_{10}&=27T/100,\quad R_9=T,\quad R_7=2647T/4000-8776603603/7962624000 .
 \end{split}
\]
最高 \(S_{16}=1,S_{15}=0\)。沿用 \(x=S_{14},y=S_{13},j=S_{11}-3xy/4,\ I=R_{14},J=R_{13},P=IJ,\ p=3(xJ+yI)/4-R_{11}\)，这里 \(j=-3/4,p=-43/160\)。选取此射线是为了让 §3 中六个实 B 根的三个切口方向一致，而不是以某个小非零 \(\tau\) 代替两侧极限。

在 BI 的 \(Q(w)=\operatorname{res}\sqrt{S-w(R-\tau X^{15})}\) 中 \(Q(0)=-1/128\)，用 \(w,T-1\) 展开，七个非零系数全负，四次到常数每次都出现。因此在 F 邻域上仍无正根，特别是排除了 BI 的 \(q=0\) 普通 A 逆，不是排除 A。

在 BK (8)–(12) 中 \(t=Pu-2p/3,\ v^2=2t^2+\Delta,\ \Delta=p^2/9+Pj/3<-p^2/4\)，
\[
 R_7=g_0,\qquad B_*=-28622821/16588800,\qquad
 C_*=-T/25-75474139/16588800 .
\]
故必须有
\[
 \Psi(t)=C_*^2(t^2-pt-\Delta)^2-B_*^2t^2(2t^2+\Delta)=0 .
\]
这是乘 v 后的必要式，在 \(v=0\) 也不会产生被漏掉的有守卫角。于 \(T=100\) 此式首项正，Sturm 实根数为零；以后第一项随 T 增大且首项仍正。故在实射影直线上严格正。一般扰动把 \(B_*t\) 改成 \(g_0-R_7+B_*t\)，紧性保持严格号。此步只排 BK 角式。

## 2　51 次项的单根式重写及其余小项

按[原竖除子](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-vertical-degree.md)与[原 A 零区](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-index-zero.md)，取平面变量 \(a,\lambda\)。以下恒等式**未特化 S**。令
\[
 k=S_{14}/2,\quad H=4a-S_{14},\quad
 C_i=\operatorname{res}\left(X^i\sqrt S\,\sqrt{(X+\lambda)^2-H}\right)
 \quad(0\le i\le3),
\]
两根均取首一展开。原端点的四行恰为
\[
\begin{aligned}
 P_e&=-4C_0,\qquad Q_e=2(C_1+\lambda C_0),\\
 D_e/4&=C_2-\lambda C_1+(k-3H/2-2\lambda^2)C_0,\\
 B_e/4&=C_3+3\lambda C_2+(5H/4-7\lambda^2+k/2)C_1+
 (5H\lambda/4-9\lambda^3+k\lambda/2)C_0 .
\end{aligned}                                                        \tag{1}
\]
证明用随附脚本：沿原线性端点换元先以 \(b=1\) 并令 R 振幅为零，前四行按 \(u=U-1,w=W-2\lambda\) 展开，\((U,W,g,K)\) 的一次阵各行为
\((0,-2,0,0),(0,0,-2,-1/2),(-2,0,0,0),(0,0,4,2)\)。
逐权至 13；第 4 行权 10、K 权 11、第 6 行权 12、第 5 加两倍第 4 行权 13 为四行（从 0 数）。程序逐阶断言前四行已消且这四项逐系数等于 (1)。例如
\(V=\operatorname{res}(\sqrt S ((X+\lambda)^2-H)^{3/2})\) 给
\(V_H=-3C_0/2,\ V_\lambda=3(C_1+\lambda C_0),\
D_e/4=V-\lambda V_\lambda+(k-H/2)C_0\)；故在非零 \(\lambda\) 上，前后二式 \(P_e=D_e=0\) 等价于 \(V/\lambda\) 的临界点。这里不由临界点推实逆。

代入中心，\(P_e,D_e\) 对 a 的消去式关于 \(\lambda\) 恰 51 次、无重，第一子结式的一次系数与它互素。二式关于 a 首系数非零常数，故每个投影根唯一回代；在七个实根依 \(\lambda\) 递增隔离，\(\lambda Q_e\ne0\)，
\[
 \operatorname{sgn}\bigl(B_e\,\det\partial_{a,\lambda}(P_e,D_e)\bigr)
                 =(-,+,+,+,+,+,+),\qquad L_{51}=5 .
\]
程序用有理端点宽至多 \(10^{-27}\) 的盒和有理区间 Horner 计算。这些性质在一般附近保持（一般次数上界 51）。[原极轴](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a_polar_axis.py)的例外二次式为 \(-(37d^2+71)/96\)，故 \(\chi=0\)。

* [BL §4](../J44BL/README.md) 的五次项 \(D=71\)，有限非零一对 \(z^2=48/71\)，在该关系下
\[
 \left.(M+36JzN)/\tau\right|_{\tau=0}
       =-3456(806560z-653923)/1789555
\]
与 z 反号；且 \(zN'\) 也与 z 反号。故各贡献 \(-1\)，其余三个给 \(-\operatorname{sgn}\tau\)，即 \(J_5=-2-\operatorname{sgn}\tau\)。
* 六次的有限非零一对 \(z^2=9/32\)，\(1+2p/(3Jz)>0\)，各贡献 \(-1\)。小一对只在正侧实，大一对只在负侧实，各侧补 2，所以 \(J_6=0\)。
* [BL §3](../J44BL/README.md) 中九次式的四个有界 \(\alpha=w/\tau\) 极限因 Q 全系数负而均不在非负轴；即使复根重合也不入选。四个远根 \(w/\tau\) 均负（\(I>0\)）；中间根 \(w\to-8J/(7I)<0\) 只在负侧入选，贡献 \(+1\)。故 \(2Z_9=1-\operatorname{sgn}\tau\)。上述根的尺度与初式对预取紧 l 集一致，惟负侧的中间根需判 \(D_9\)，其首式也一致严格负。在正侧还有一个加强：按[原低位依赖](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-index-lines.md)，由 BL §3 的平方根第九项直接得到
\[
 f(w)=f(w)|_{R_8=0}-w^2R_8/(4\tau)
\]
且不含 \(R_6,R_5,R_3\)。在 \(R_8=-C\) 固定时，充分小正侧无入选根且 \(f(0)=Q(0)<0\)，故在整个正 w 轴严格负。增大 \(R_8\) 保持严格负，故可取任意预定下界而无须上界；不对无下界的 \(R_8\) 作此推断。

## 3　两侧相同的三对负切口

用 [BL §5](../J44BL/README.md) 的字母，改以 h 为变量，\(H=-4j/3=1,\ q=1/h,\ e=X^4-hX^2/4+(1-1/h)X/4\)。在极限
\[
 A_0=-\frac{(h-9/20)(h-5/8)}{4h},\quad
 B=\operatorname{res}S/e^2=-\frac{h^6+4h^5-18h^4+h^3+21h^2-4}{64h^3},
 \quad M=\operatorname{res}S/e .
\]
六个实 B 根和四个实 \(B'\) 根都简单；以下表由实根隔离和有理 Horner 严格给出，每行按根递增。
\[
\begin{array}{c|rrrrrr}
 B=0&1&2&3&4&5&6\\\hline
 A_0&+&+&+&+&-&-\\
 M&+&+&+&+&+&+\\
 B'&-&+&-&-&+&-\\
 27/100-h^2&-&-&+&+&-&-
\end{array}
\qquad
\begin{array}{c|rrrr}
 B'=0&1&2&3&4\\\hline
 B&-&+&-&+\\ B''&+&-&+&-\\ A_0&+&+&-&-
\end{array}
\]
所以 \(n=6,\ J_*=0\)（每个 B 号内抵消）。沿 \(N=h^4(AB+\tau M)=0\) 求 \(J_{\rm cut}\) 时：

1. 六个 B 根只取 \(K=A_0/M>0\) 的前四个。于极限将 BL 的二次、三次切口写作
\(C=c\ell^2+d\ell+e_0,\ Y_*=y_3\ell^3+y_2\ell^2+y_1\ell+y_0\)，
令 \(g\ell+r=c^2Y_*\bmod C,\ V_*=c(cr^2-dgr+e_0g^2)\)。
有 \(c=2hKB'\ne0,\ y_3=2,\ [T]e_0=(27/100-h^2)K^2/h\)。
在有理商环 \(\mathbb Q[h]/(64h^3B)\) 内，直接从 BL 的七行代 \(u=w=g_{\rm shift}=\tau=0\)，用上式 K，得
\[
\begin{array}{c|ccc}
 &d^2-4ce_0&g&V_*\\\hline
 1&--&--&++++\\
 2,3,4&++&++&----
\end{array}
\]
每格为关于 \(T-100\) **各系数**的号；程序先验分母可逆，再把 h 放在宽至多 \(10^{-115}\) 的有理隔离盒逐项验证。因此 \(T\ge100\) 不需要数值抽点。第一处无实根；后三处各有两个实根，\(V_*<0\) 使三次值异号，合并贡献
\(-2\operatorname{sgn}(hN'cg)=-2\)，因 \(N'=h^4A_0B'\)。这是 [原切口公式](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-g-boundary.md)，不是把 \(\tau=0\) 的无意义 \(-\tau/B\) 直接代入。
2. 两个有限 \(A_0\) 根，\((B,B',v)\) 的号分别 \((+,-,+),(-,-,-)\)，其中 \(v=(I/h-Jh)/4\)。[BL (9)](../J44BL/README.md) 的 \(U_v=R_7-\mathcal H(-2p/3,v)\) 与 v 同号：由 §1 严格四次不等式，\(C_*<0,\ t^2-pt-\Delta>0\)，有理项严格支配 \(B_*t\)。在入选的那侧，\(\ell_b\to-4v/(2hB')\) 同 v 号，\(Y_*(\ell_b)\to2\ell_b^3\) 同号；另一根 \(Y_*(\ell_d)/K^2\to U_v\) 也同号，故两项相消。
3. 余下无穷根的极限二次判别式 \(-2J^2<0\)，由 BL 无贡献。

得 \(J_{\rm cut}=-6,\ G_0=2+0-6=-4\)。结合 §2，
\[
 2I_A=21-1+2\operatorname{sgn}\tau-5-6+0-2-\operatorname{sgn}\tau+0-8
                   +1-\operatorname{sgn}\tau=0.
\]
所有使用的极限分离和不等式严格，系数连续，分离实根按隐函数继续；非实部分按次数及根的连续性不产生额外实贡献。各缩放只在 BL 规定的侧使用。除 \(Z_9\) 外各项与 l 无关；故每个固定 T 能在 F 小闭邻域、相应 l 范围和充分小穿孔半区一致取得这些值，原完整式本身仍只对一般目标使用。

## 4　为什么这不是共同开缺口

在普通系数中 \(|Y_{10}|\ge T/4\)，\(|Y_i|\le 10^3\ (i>10,\ i\le30),\ |Y_i|\le 2T\ (i<10,\ X^i\notin E)\)，这里 \(T\ge10^{264},|\tau|\le1,\|l\|_\infty\le1\)，用 \(\|S\|_1^2<900\)。故相对第十轴的其余加权比值至多
\[
 \max\{10^3(T/4)^{-1/11},\ 2T(T/4)^{-23/22}\}<5\cdot10^{-10}.
\]
由 J15 (1) 得三图同靶正则真逆，分别至少 4、2、4 个有序解；不把它们加作一图的根数。因不等式严格，可和上面的一般开集同时使用。此项不说明 \(T=100\) 等有限部分的实际计数。

**复核。** 保留相邻目录 J44BL 的脚本（SHA-256 为 `deb2324dd22419064e53cd3e5de0330a4d19727a91db006352fe9699e0ccb2f6`）。运行 `python3 -B verify-combined-obstruction.py --cross`，依赖 SymPy、python-flint。无参数为较短隔离核验；完整复演含未特化 (1)、极轴、五次余项及原三对切口。上游有向式与 J15 轴证书为所引结果，非本程序重复证明。
