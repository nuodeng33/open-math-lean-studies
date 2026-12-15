# G01：共同左 Gram 与相干度缺陷

## 命题（经典证明，非全题）

设 $T=[A_1\ \cdots\ A_N;B_1\ \cdots\ B_N]$。对同一组 PSD 矩阵 $X,Y$、非负数 $a_j,b_j$，设
$$A_jA_j^*=a_j^2 X,\qquad B_jB_j^*=b_j^2Y.$$
固定 $1\le p<\infty$，$s=p/2$；零行可直接用比例 Gram 等式处理。其余情况下将 $X,Y$ 分别按 Schatten $s$（准）范数归一，并相应重标 $a_j,b_j$。于是 $a_j=\|A_j\|_p$，$b_j=\|B_j\|_p$。记
$$u=\sum_j a_j^2,\quad v=\sum_j b_j^2,\quad c=\sum_j a_j b_j.$$
取支持空间上的伪逆平方根，定义
$$M=X^{\dagger/2}(\sum_j A_jB_j^*)Y^{\dagger/2},\quad d=\|M\|_{\rm op},\quad H_h=\begin{pmatrix}u&h\\h&v\end{pmatrix}.$$
则 $0\le d\le c\le\sqrt{uv}$，且
$$
\begin{aligned}
\|T\|_p^p&\le \operatorname{tr}H_d^s\le \operatorname{tr}H_c^s&&\quad(p\ge2),\\
\|T\|_p^p&\ge \operatorname{tr}H_d^s\ge \operatorname{tr}H_c^s&&\quad(p\le2).
\end{aligned}
$$
末项是 $\|C_p(T)\|_p^p$。若 $d<c$ 且 $p\ne2$，末级不等式严格。

## 证明

由极分解或直接计算，$X^{\dagger/2}A_j$ 的算子范数不超过 $a_j$，$Y^{\dagger/2}B_j$ 的不超过 $b_j$。用乘积和三角不等式得到 $d\le c$，最后一界是 Cauchy–Schwarz。支持投影分别恒等作用在各 $A_j,B_j$ 的像上，因此
$$TT^*=D^{1/2}\begin{pmatrix}uI&M\\M^*&vI\end{pmatrix}D^{1/2},\qquad D=X\oplus Y.$$
必要时在两个行空间各补零至相同维数。$d>0$ 时，收缩 $M/d$ 是酉矩阵的有限凸组合：对其 SVD 的各个奇异值 $\sigma\in[0,1]$，用随机符号（取 $+1$ 概率 $(1+\sigma)/2$）的期望表示，对角独立取值，最后乘回两侧酉矩阵。$d=0$ 时可取任一酉矩阵并乘零。

故 $TT^*$ 是若干 $D^{1/2}L_U D^{1/2}$ 的凸组合，其中 $L_U$ 的对角块为 $uI,vI$，非对角块为 $dU,dU^*$。所有这些矩阵半正定。对 $s\ge1$ 用 $Z\mapsto\operatorname{tr}Z^s$ 的凸性，对 $0<s\le1$ 用其凹性；再对每一项用 Araki–Lieb–Thirring（ALT），按 $s\ge1$ 或 $s\le1$ 得到
$$\operatorname{tr}(D^{1/2}L_U D^{1/2})^s
\ \lessgtr\ \operatorname{tr}(D^{s/2}L_U^sD^{s/2}).$$
右侧与 $U$ 无关：$L_U$ 酉相似于 $H_d\otimes I$，相似变换块对角，故 $L_U^s$ 的对角块是 $(H_d^s)_{ii}I$；再用 $\operatorname{tr}X^s=\operatorname{tr}Y^s=1$。ALT 的同一形式已见 [Audenaert, §4.3](https://arxiv.org/html/math/0702186#S4.SS3)。

最后，$H_h$ 的两特征值为 $(u+v\pm\sqrt{(u-v)^2+4h^2})/2$。定迹下，$h$ 增大等价于两个特征值更加分离。$x^s$ 的严格凸性/凹性给出第二级比较和严格性，包括半正定边界，$s=1$ 时恒等。

## 区别、诊断和下一问

- 原文 §4.3 让每一行的块作为矩阵本身成比例；此处只要求左 Gram 比例，允许每个块的右方向独立变化。相对 §4.3 是严格弱化，不是声称文献中从无此推广。
- 例：$D_0=\operatorname{diag}(2,1)$，$U=\left[\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right]$；$A_1=D_0,A_2=2D_0,B_1=3D_0,B_2=D_0U$。第二行不成比例。$p=4$ 时三个量由 $\operatorname{tr}(TT^*)^2$、收缩上界、压缩上界分别给出 $2495<2567<2975$；用未归一的左 Gram $D_0^2$ 时归一贡献为 $17$。这只复核算术方向，不是证明对原题成立。
- 重要边界：不能假装任意一行左 Gram 可用同一酉变换变成相互比例；变换保持它们的相对差异。一般情形中倒谱必然面对不相同的对角矩阵，ALT 的对角块不再是标量，因而不能沿用本证明。
