# U37：一条混合列的全维比较及平衡四槽的独立对数势证明

**范围。** 对两块行的上界，若至多一条块列上下都非零，所有尺寸、任意行长比的比较可由 Davis 团队已有的中间 max–min 定理推出。这里先说明该接口，再给 $2<p<4$ 一个平衡区域内不依赖该输入的短证明，可保留两条显式的形状亏量。经典推导，未 Lean，不主张首创；不处理两混合一纯或三混合。

## 1. 已有 max–min 引理给出的不限比例上界

令 $p>2$。将所有纯上列水平并为 $A$，所有纯下列并为 $D$，余下一条混合列为 $(B;C)$。先证
$$
 T=\begin{pmatrix}A&B&0\\0&C&D\end{pmatrix},\qquad
 V=\begin{pmatrix}a&b&0\\0&c&d\end{pmatrix},\qquad
 (a,b,c,d)=(\|A\|_p,\|B\|_p,\|C\|_p,\|D\|_p)
 \quad\Longrightarrow\quad
 \|T\|_p^p\le\|V\|_p^p. \tag{1}
$$

只需 $a,b,c,d>0$。引用 [Davis 团队 Opposite，固定版本 7ab4f7d，§§1–5](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d8784064866316540d42d7ca482fd7b85b/results/audenaert-norm-compression/opposite.md) 的**中间**结论，不是把该文开头的低指数比较直接当作上界。其 $q$ 取此处 $p$，$\epsilon=0$，将该文 $B,U$ 两个待补格**都规定为零**，该文的 $A,C_0,D,V$ 分别取此处 $A,B,C,D$。于是对每个 $\mu>1$，
$$
 \|T\|_p^p-\mu d^p\le
 \max_{z\ge0}\left\{
 \left\|\begin{pmatrix}a&b&0\\0&c&z\end{pmatrix}\right\|_p^p-\mu z^p
 \right\}. \tag{2}
$$
所引 §5 末明确包括矩形块；也可统一补成方块，以第一列右酉和第二行左酉使 $A,C$ 正半定，$B$ 保持为任意定块。

令 $s=p/2,\ L=VV^T$，取 $\mu=(L^{s-1})_{22}/d^{p-2}$。若 $s-1\ge1$，由谱测度 Jensen 得 $(L^{s-1})_{22}\ge(c^2+d^2)^{s-1}>d^{p-2}$。若 $0<s-1<1$，由 $L\succeq d^2 e_2e_2^T$ 及正权积分表示 $x^{s-1}$ 为 $x/(x+t)$ 的积分，得同一严格比较：各 $t>0$ 的第 $22$ 元差非负，充分大 $t$ 时为 $c^2/t+O(t^{-2})>0$。所以 $\mu>1$。(2) 右端括号作为 $z^p$ 的函数凹，见该文 §2 在两格规定零、标量情形的论证（亦直接由 Epstein 凹性）。其对 $z$ 在 $d>0$ 处的导数为 $p d(L^{s-1})_{22}-p\mu d^{p-1}=0$，故最大值在 $d$ 处。两边抵消同一罚项即得 (1)。

零块由补零到相同方块后取非零格逼近，也可在 $2<p<4$ 用 U33 §2 的三角比较。若无混合列，直接逐行用三角不等式。合并纯上列后 $\|A\|_p^2=\|\sum A_i A_i^*\|_s\le \sum\|A_i\|_p^2$，纯下同理，故合并的 $VV^T$ 不超过原标量 Gram（只损失对角量），迹幂比较使 (1) 推回任意多纯轴列。$p=2$ 为恒等式。

## 2. 平衡窗口内的独立引理

以下只用 $1<s=p/2<2$。取 $a,b,c,d>0$，记
$$
 H(z)=\frac{b^2}{z+a^2},\quad L(z)=\frac{c^2}{z+d^2},\quad
 F(z)=1+H(z)+L(z),\quad
 u(z)=\frac{H(z)}{\sqrt{F(z)}},\quad v(z)=\frac{L(z)}{\sqrt{F(z)}} .
$$
**假设** $u,v$ 在 $z>0$ 都不增。特别地，
$$
 \tfrac12\le a^2/d^2\le2\tag{3}
$$
足够，$b,c$ 完全不受比例限制。事实上 $u'\le0$ 等价于
$2+H+2L\ge L(z+a^2)/(z+d^2)$，另一条交换上下。该条件未在第 1 节使用。

对任意矩形 $\mathcal R,\mathcal E$（同形），正定 $P$，若 $\mathcal R^*\mathcal E\succeq0$，则
$$
 \log\det(I+\mathcal R^*P^{-1}\mathcal R)
 \ge \operatorname{tr}\psi(\mathcal R^*\mathcal E)-
       \operatorname{tr}\mathcal E^*P\mathcal E,\qquad
 \psi(x)=\inf_{h>0}\left\{\log(1+h)+x^2/h\right\}. \tag{4}
$$
先设 $\mathcal A=\mathcal R^*P^{-1}\mathcal R$ 可逆。由正交投影到 $P^{-1/2}\mathcal R$ 的列空间，
$\operatorname{tr}\mathcal E^*P\mathcal E\ge\operatorname{tr}\mathcal A^{-1}(\mathcal R^*\mathcal E)^2$。将 $\mathcal A$ 和 $\mathcal R^*\mathcal E$ 各自的谱基重叠模方展开，利用标量的 $\log(1+h)+x^2/h\ge\psi(x)$ 逐对求和即可。一般情形可在 $\mathcal R,\mathcal E$ 下方分别加上 $\epsilon I,0$，同时 $P$ 直和一个单位阵，再令 $\epsilon\downarrow0$。

极小点满足 $x=h/\sqrt{1+h}$，故 $\psi'(x)=2/\sqrt{1+h}$，$\psi$ 递增凹，$\psi(0)=0$。写 $u_1=u,\ u_2=v$，
$$
 f_i(z)=-\int_z^\infty\psi'(u(w)+v(w))u_i'(w)\,dw .
$$
则 $f_1+f_2=\psi(u+v)$，且对任意 $x,y>0$，
$$
 \psi(u(x)+v(y))\ge f_1(x)+f_2(y). \tag{5}
$$
固定 $x$，差对 $y$ 的导数为
$v'(y)[\psi'(u(x)+v(y))-\psi'(u(y)+v(y))]$，
在 $y>x$ 非负，在 $y<x$ 非正，且对角线上差为零。对正定 $Z_1,Z_2$，由 Lidskii 的和谱主序和 $\psi$ 凹性，$\operatorname{tr}\psi(u(Z_1)+v(Z_2))$ 不低于把两者特征值同序配对后求 $\psi$ 之和；逐对用 (5) 得
$$
 \operatorname{tr}\psi(u(Z_1)+v(Z_2))\ge
 \operatorname{tr} f_1(Z_1)+\operatorname{tr} f_2(Z_2). \tag{6}
$$
不要求两矩阵可交换。

## 3. 代入块表和精确积分

统一补成方块。由行酉变换使 $B=bY_1,C=cY_2$ 正半定，再分别以第一、第三列右酉使 $A=aX_1,D=dX_2$ 正半定；极分解在核上补酉。各 $X_i,Y_i$ 的 Schatten $p$ 范数为一。先取 $Y_i\succ0$，最后作归一化逼近。记 $(a_1,a_2)=(a,d), (b_1,b_2)=(b,c)$。

令 $\mathcal R=(b_1Y_1;b_2Y_2)$，
$$
 P(t)=\bigoplus_i(tI+a_i^2 X_i^2),\qquad
 \mathcal E_i(t)=b_i^{-1}Y_i^{-1}u_i(tY_i^{-2}),\qquad
 \mathcal E=(\mathcal E_1;\mathcal E_2).
$$
于是 $\mathcal R^*\mathcal E=\sum_i u_i(tY_i^{-2})\succeq0$。由行列式引理和 $x^s=k_s\int_0^\infty t^{s-1}[x/t-\log(1+x/t)]\,dt$，$k_s>0$，
$$
 \|T\|_p^p-a^p-d^p
 = k_s\int_0^\infty t^{s-1}
 \left[\frac{\operatorname{tr}\mathcal R^*\mathcal R}{t}-
        \log\det(I+\mathcal R^* P(t)^{-1}\mathcal R)\right]dt .
$$
用 (4)(6) 给被积式上界并在 $Y_i$ 的每个正谱点 $y$ 换元 $t=y^2 z$，得
$$
 \|T\|_p^p-a^p-d^p
 \le\sum_{i=1}^2\left[ A_i+B_i\operatorname{tr}Y_i^{p-2} X_i^2\right], \tag{7}
$$
其中
$$
 \begin{aligned}
 A_i &= k_s\int_0^\infty z^{s-1}
 \left[\frac{b_i^2}{z}-f_i(z)+\frac{z}{b_i^2}u_i(z)^2\right]dz,\\
 B_i &= k_s\,\frac{a_i^2}{b_i^2}\int_0^\infty z^{s-1} u_i(z)^2\,dz>0 .
 \end{aligned}
$$
这里 $A_i$ 的积分在无穷端合并后收敛：$u_i=b_i^2/z+O(z^{-2})$，$f_i=2b_i^2/z+O(z^{-2})$。零端括号 $O(z^{-1})$，$B_i$ 两端亦收敛。没有把不收敛的分项单独积分。

在标量取 $X_i=Y_i=1$，此时 $\mathcal E=P^{-1}\mathcal R/\sqrt F$，$h=H+L$ 使 (4) 取等，(6) 也等号，故 $a^p+d^p+\sum_i(A_i+B_i)=\|V\|_p^p$。代回 (7) 即得
$$
 \boxed{\quad
 \|V\|_p^p-\|T\|_p^p
 \ \ge\ \sum_i B_i\big(1-\operatorname{tr}Y_i^{p-2}X_i^2\big)\ \ge0 .\quad} \tag{8}
$$
最后一步由 Hölder。$Y_i$ 有核时，先以同尺寸正定矩阵归一逼近，(8) 两侧连续即可。$a_i=0$ 或 $b_i=0$ 的边界比较已由第 1 节说明；(8) 本身只在四个标量参数正且满足单调性条件时陈述。它是独立可复查的定量余量，不把既有不限比例比较误报为新解。
