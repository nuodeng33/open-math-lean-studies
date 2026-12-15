# L06：两列对角起点的尖锐二阶比较及取等刚性

**结论。** 固定 $2<q\le3$。对任意相容复矩形块写
$$
 T(t)=\begin{pmatrix}A&tC\\ tB&D\end{pmatrix},\qquad
 V(t)=\begin{pmatrix}a&tc\\ tb&d\end{pmatrix},\quad
 (a,b,c,d)=(\|A\|_q,\|B\|_q,\|C\|_q,\|D\|_q),\qquad
 \Delta(t)=\|V(t)\|_q^q-\|T(t)\|_q^q .
$$
实数 $t$ 的符号不影响两项。则
$$
 \boxed{\quad\Delta''(0)\ge0;\qquad
 \Delta''(0)=0\ \Longrightarrow\ \Delta(t)=0\quad\text{对所有实数 }t.\quad} \tag{1}
$$
因此**每条固定射线**在某个 $|t|\le\epsilon(A,B,C,D,q)$ 上满足上界；非恒等情形对充分小的 $0<|t|$ 严格成立。若 $a,d>0$、$b+c>0$，取等当且仅当补零和两行、两列各自的酉变换后，四块同为一个公共半正定阵乘以对应的非负标量。这也包括 $b,c$ 中一个为零。

这是局部结论，不给与矩阵、维数无关的正半径，不排除改变形状同时趋近对角或在有限 $t$ 处的反例。不是一般两列解。经典证明，未 Lean。

## 1. 两个差商及 Hessian

将每个块行和块列补零至同一个尺寸，独立左右酉变换使 $A,D$ 为非负对角阵，谱元分别记 $a_i,d_j$。定义
$$
 L(x,y)=\frac{x^q-y^q}{x^2-y^2},\qquad
 K(x,y)=xy\frac{x^{q-2}-y^{q-2}}{x^2-y^2},\qquad
 E(x,y)=\begin{pmatrix}L(x,y)&K(x,y)\\K(x,y)&L(x,y)\end{pmatrix}.
$$
按连续性取值，特别 $L(x,x)=\frac q2 x^{q-2},\ K(x,x)=(\frac q2-1)x^{q-2}$，原点均为零。令 $z_{ij}=(C_{ij},\overline{B_{ji}})^t$。则
$$
 \frac1q\left.\frac{d^2}{dt^2}\right|_{0}\|T(t)\|_q^q
 =\sum_{ij} z_{ij}^* E(a_i,d_j) z_{ij} . \tag{2}
$$
对正定对角块，微分 $\operatorname{tr}(TT^*)^{q/2}$：第 $ij$ 对的项为
$$
 a_i^{q-2}|C_{ij}|^2+d_j^{q-2}|B_{ji}|^2+
 \frac{a_i^{q-2}-d_j^{q-2}}{a_i^2-d_j^2}
 |a_i\overline{B_{ji}}+d_j C_{ij}|^2 ,
$$
展开即 (2)。奇异情形用 Hermitian dilation：$\operatorname{tr}|T|^q$ 等于 $\operatorname{tr}|\left(\begin{smallmatrix}0&T\\T^*&0\end{smallmatrix}\right)|^q/2$，标量函数 $|x|^q$ 为 $C^2$，有限维迹函数的二阶导连续，故由正定逼近可得。标量 $V(t)$ 同式仅一项。

## 2. 关键标量引理：加权差商的最大谱值

设 $r=1-2/q\in(0,1/3]$，$s=1-r$。任给正对角二阶阵 $G$，则
$$
 \Phi(U,V)=\lambda_{\max}\big(G E(U^{1/q},V^{1/q})G\big)^{1/r},
 \qquad U,V\ge0 \tag{3}
$$
是一次齐次凹函数，且正象限任一切平面仅在同射线上取等。相同结论适用于 $L(U^{1/q},V^{1/q})^{1/r}$。

**证明。** 对正 $U,V$ 置 $x=\frac12\log(U/V)$，于是
$$
 L=(UV)^{r/2}\ell(x),\quad K=(UV)^{r/2}k(x),
 \quad \ell(x)=\frac{\sinh x}{\sinh(sx)},\quad k(x)=\frac{\sinh(rx)}{\sinh(sx)}.
$$
设 $G^2=\operatorname{diag}(g_1,g_2)$，$e=|g_1-g_2|/(g_1+g_2)\in[0,1)$。由二阶特征值公式，去掉正的常数后
$$
 \Phi(U,V)=\sqrt{UV}\,\psi(x)^{1/r},\quad
 \psi=\ell(1+v),\quad u=k/\ell,\quad v=\sqrt{e^2+(1-e^2)u^2}.
$$
$L^{1/r}$ 对应 $e=1$，只差正的常数。所有零点处的双曲函数比按连续延拓取值。记 $H=\psi^{1/r}$。由齐次性，只需验 $\Phi(U,1)$ 的二阶导，符号同 $H''-H$，因
$$
 \frac{d^2}{dU^2}\big(\sqrt U\,H(\tfrac12\log U)\big)
 =(H''-H)/(4U^{3/2}).
$$
下文在 $x>0$ 证明严格小于零；偶性和连续性即可完成正象限的严格切平面结论，边界由连续性和沿任一非径向线段的内部严格凹性处理。

写
$$
 m=\coth x-s\coth(sx),\quad n=\coth x-r\coth(rx),\quad
 w=\frac{(1-e^2)u^2}{v(1+v)}.
$$
有 $0<u\le r,\ u\le v\le1,\ 0\le w\le u$，$u'=-nu$，且
$$
 (\log\psi)'=m-wn,\qquad w'=-nw[2-w(2+1/v)].
$$
展开得到
$$
\begin{aligned}
 r^2(1-H''/H)
 &=r^2-m^2-rm'\\
 &\quad +w(2mn+rn'-2rn^2)+w^2n^2(-1+2r+r/v). \tag{4}
\end{aligned}
$$

第一行严格正。事实上
$$
 L(U^{1/q},V^{1/q})^{1/r}
 =s^{-1/r}\left(\int_0^1(tU+(1-t)V)^{-r}\,dt\right)^{-1/r}.
$$
此负阶幂平均对 $U$ 的二阶导在固定 $V>0$ 时严格负：令 $z=tU+(1-t)V,\ I=\int z^{-r}$，则去掉正的常数后二阶导是
$$
 (1+r)I^{-1/r-2}\left[(\int t z^{-r-1})^2-I\int t^2z^{-r-2}\right]<0
$$
（$t/z$ 非常数）。代入上述 $H''-H$ 判据的 $\psi=\ell$ 情形即得。

第二行非负的关键是
$$
 n>0,\quad n'>0,\qquad 2(m-rn)\ge un. \tag{5}
$$
前两条由 $z\coth z$ 递增和 $\sinh(rx)<r\sinh x$ 得到。证明最后一条，先用
$$
 \frac{m-rn}{u}
 =r^2\frac{\sinh x\cosh(rx)}{\sinh^2(rx)}-\frac s{\sinh(sx)}.
$$
若 $0<rx\le1$，对 $y=rx$，有 $(\sinh y/y)^2\le(1+y^2/5)^2\le1+y^2/2\le\cosh y$（正项级数的尾部用首项 $y^2/6$、公比上界 $1/20$ 控制）。故
$$
 \frac{2(m-rn)}{u}\ge\frac{2(\sinh x-x)}{x^2}\ge x/3\ge n.
$$
最后一步用 $r\coth(rx)\ge1/x$ 和 $\coth x\le 1/x+x/3$；后者将 $x\cosh x$ 与 $(1+x^2/3)\sinh x$ 逐项比较即得。
若 $rx\ge1$，用 $\sinh x/\sinh(rx)\ge e^{sx}$、$s/\sinh(sx)\le1/x\le r$ 得
$$
 \frac{2(m-rn)}{u}\ge2r^2 e^{1/r-1}-2r\ge1-r>n.
$$
这里 $2e^{z-1}\ge z^2+z$ 对 $z=1/r\ge3$ 成立（在 $3$ 处及一、二次导数直接比较），而 $n$ 严格递增至 $1-r$。这就证明 (5)。因此 (4) 第二行至少为 $wn^2(u-w)+wrn'\ge0$，引理得证。

## 3. 从标量切平面到整个矩阵

先设 $a,d,b,c>0$，置
$$
 H_1=L(a,d)+(b/c)K(a,d),\qquad H_2=L(a,d)+(c/b)K(a,d),
 \qquad G=\operatorname{diag}(H_1^{-1/2},H_2^{-1/2}).
$$
则 $\operatorname{diag}(H_1,H_2)-E(a,d)\succeq0$，核恰为 $(c,b)^t$ 所张直线，故 $\Phi(a^q,d^q)=1$。由 (3) 的切平面和齐次性，存在 $0<\theta<1$ 使
$$
 E(a_i,d_j)\preceq
 \big(\theta u_i+(1-\theta)v_j\big)^r\operatorname{diag}(H_1,H_2),
 \qquad u_i=a_i^q/a^q,\quad v_j=d_j^q/d^q . \tag{6}
$$
切平面系数都正，因为 $\Phi$ 在两条正半轴上都严格正。若 $u_i\ne v_j$，(6) 严格正定地比较。若 $b,c$ 有且仅一个为零，用 $L^{1/r}$ 的切平面同理，仅保留非零槽的对角系数 $L(a,d)$。

对任意概率向量 $(u_i),(v_j)$，$0\le\theta\le1$ 及矩阵 $F$，有
$$
 \sum_{ij}(\theta u_i+(1-\theta)v_j)^r|F_{ij}|^2\le\|F\|_q^2 . \tag{7}
$$
证明：归一 $\|F\|_q=1$，奇异分解 $F=U_0\operatorname{diag}(\sigma_k)V_0^*$。取条带上的解析族
$$
 F(z)=U_0\operatorname{diag}(\sigma_k^{q(1-z)/2})V_0^*,\qquad
 M(z)_{ij}=(\theta u_i+(1-\theta)v_j)^{z/2} F(z)_{ij}
$$
（零奇异值和零权重恒置零）。实部 $0$ 时 $\|M(z)\|_2\le\|F(z)\|_2=1$；实部 $1$ 时 $\|F(z)\|_\infty\le1$，故 $\|M(z)\|_2^2\le\theta\sum_i u_i+(1-\theta)\sum_j v_j=1$。对任意固定 Hilbert–Schmidt 单位向量作配对，用三线引理后于 $z=r$ 取上确界即得 (7)。

将 (6) 代入 (2)，对 $C$ 和 $B^*$ 分别用 (7)，就得
$$
 q^{-1}(\|T(t)\|_q^q)''(0)\le H_1 c^2+H_2 b^2
 = L(a,d)(b^2+c^2)+2K(a,d)bc=q^{-1}(\|V(t)\|_q^q)''(0).
$$

## 4. 取等、零块与射线结论

先设 $a,d>0,\ b+c>0$。若二阶取等，则 (6) 的严格性给出 $C,B^*$ 只在 $u_i=v_j$ 时可能非零。因此对每个非零 $F\in\{C,B^*\}$，(7) 取等且可分别改写为
$$
 \operatorname{tr}U^r FF^*=\|F\|_q^2=\operatorname{tr}V^r F^*F,\qquad
 U=\operatorname{diag}(u_i),\quad V=\operatorname{diag}(v_j).
$$
由 Schatten Hölder 取等（指数均严格大于一），
$$
 FF^*=\|F\|_q^2 U^{1-r},\qquad F^*F=\|F\|_q^2 V^{1-r}. \tag{8}
$$
因而在两端零谱处均无支持。若 $b,c>0$，则 (6) 的核条件同时要求 $C/c=B^*/b$；只一块非零时以该块归一化。记所得公共归一化阵为 $N$。由 (8)，$N=(A/a)J=J(D/d)$，其中极分解的部分等距可延拓成酉阵 $J$。把第二块行左乘 $J$、第二块列右乘 $J^*$，四块即为 $A/a$ 乘相应标量。故整条射线取等，反向由张量积即得。

若 $a>0,d=0$，则 $K=0$，(2) 只余 $\operatorname{tr} A^{q-2}(CC^*+B^*B)$。Hölder 直接给出比较，取等时对非零 $C,B$ 分别有 $CC^*/c^2=A^2/a^2,\ B^*B/b^2=A^2/a^2$。此时可独立改变第二列和第二行酉基，使它们与 $A$ 成比例，因为 $D=0$ 不限制酉基。$a=0,d>0$ 同理。若 $a=d=0$ 或 $b=c=0$，两项本就恒等。

最后 $\Delta$ 为偶 $C^2$ 函数，$\Delta(0)=0$，故非恒等情形有 $\Delta(t)=\frac12\Delta''(0)t^2+o(t^2)>0$ 对充分小的非零 $t$ 成立。若考虑固定 $A,D$ 和一列收敛的有界归一化扰动 $(B_k,C_k)$，$t_k\to0$ 仍违例，则其极限必须落入上面的取等族；这是有限维 $C^2$ 余项在紧集上一致的直接推论。

**来源和边界。** [Audenaert 原题](https://arxiv.org/abs/math/0702186)；[Davis 团队讨论](https://github.com/1337isnot1337/solved-conjectures/issues/213) 有正表张量点的稳定性、带惩罚角的 Hessian 方法，也链接 [Ma 局部稿](https://doi.org/10.5281/zenodo.24860975)。这里是块对角起点、两个独立交叉方向，未完成穷尽查重，不主张首创。局部射线结论没有排除方向同时趋近等号族或尺度、维数变化的情形。
