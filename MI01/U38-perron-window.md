# U38：任意尺寸的 Perron 开邻域精确增量

**定理。** 固定 $2<p<4$，$s=p/2,\ \alpha=s-1\in(0,1)$。设 $W$ 为两块行、任意列数及任意尺寸的复矩形块表，$R$ 是一条待添加的混合块列，记
$$
 P=C_p(W)C_p(W)^T\succ0,\quad r=C_p(R)>0,\quad
 c_i=\operatorname{tr}P-\frac{(Pr)_i}{r_i},\quad c_+=\max(c_1,c_2),
$$
$$
 b(P)^2=
 \frac{\int_0^\infty z^{s+1}\det(zI+P)^{-2}\,dz}
      {\int_0^\infty z^{s-1}\det(zI+P)^{-2}\,dz} .
$$
两个积分均有限且正。存在仅依赖 $p$ 的 $\epsilon_p>0$，若
$$
 |c_1-c_2|\le \epsilon_p\sqrt{c_+^2+b(P)^2},\tag{1}
$$
则
$$
 \boxed{\ 
 \|[W,R]\|_p^p-\|W\|_p^p
 \le \operatorname{tr}(P+rr^T)^s-\operatorname{tr}P^s .\ } \tag{2}
$$
无需基表已满足上界。若基表已有上界，添加这样的列仍有上界。特别地，两条输出支持各至多二维、三列时可用 [U33](U33-two-column-small-support.md) 处理其余两列（$2<p<3$）。对 $P\succ0$ 且其 Perron 向量严格正时，(1) 覆盖该方向的开邻域，而非只检测精确特征向量。$c_+$ 总为正，因为 $\min_i(Pr)_i/r_i\le r^TPr/\|r\|_2^2\le\lambda_{\max}(P)$。条件并未要求两个 $c_i$ 都为正。

以下证明不取极值、不假设谱隙或块可交换。常数允许依赖 $p$，不显式求邻域半径。经典证明，未 Lean，非任意方向的三列排除。

## 1. 跨谱核的扰动引理

令 $Y,Z$ 为同阶正定矩阵，$\operatorname{tr}Y^{2s}=\operatorname{tr}Z^{2s}=1$。$F,G$ 为实 $L^2(\mathbb R)$ 单位函数，$\|F'\|_2+\|F''\|_2\le L$（弱导数亦可）。令
$$
 k(v)=\int_{\mathbb R} F(t)G(t+2v)\,dt,\qquad
 \mathcal S_k=\sum_{y,z} k(\log(y/z)) E_y F_z ,
$$
其中 $E_y,F_z$ 是 $Y,Z$ 的谱投影，与函数符号分开。存在仅依赖 $s,L$ 的 $\epsilon>0$，使得 $\|F-G\|_2\le\epsilon$ 时 $k(0)>0$，并且对任意两个同形矩阵 $M,N$、$\|M\|_{2s}=\|N\|_{2s}=1$，
$$
 \operatorname{Re\,tr}(Y^\alpha M)^* \mathcal S_k (Z^\alpha N)\le k(0).
 \tag{3}
$$
可在右侧补零列使 $M,N$ 至少有与行数一样的列数，或在本引理的应用中直接取方块。下面设 $M,N$ 已有足够列数。

**基核的亏量。** 记 $A=Y^\alpha M,\ B=Z^\alpha N$，
$F_Y(t)=F(tI-2\log Y)$，$F_Z$ 同理，$k_0(v)=\int F(t)F(t+2v)\,dt$。则
$$
 \mathcal S_{k_0}=\int F_Y(t)F_Z(t)\,dt,\qquad
 \int F_Y(t)^2\,dt=\int F_Z(t)^2\,dt=I .
$$
由 Hölder，$\|A\|_2,\|B\|_2\le1$。令
$$
 D=1-\operatorname{Re\,tr}A^*\mathcal S_{k_0}B,\qquad
 \Delta=\|Y^s-Z^s\|_2^2 .
$$
有
$$
 2D=(1-\|A\|_2^2)+(1-\|B\|_2^2)
        +\int\|F_Y(t)A-F_Z(t)B\|_2^2\,dt . \tag{4}
$$

写 $M=H U,\ H=(MM^*)^{1/2},\ UU^*=I$，$N$ 同样用 $V$ 表示右侧余等距。则
$$
 \|A-Y^s U\|_2^2\lesssim_s 1-\|A\|_2^2,\qquad
 \|B-Z^s V\|_2^2\lesssim_s 1-\|B\|_2^2. \tag{5}
$$
第一式只需在 $Y,H$ 的两谱基上按重叠模方求和，用
$$
 y^{2s-2}(h-y)^2\lesssim_s
 \frac{s-1}{s}y^{2s}+\frac1s h^{2s}-y^{2s-2}h^2 .
$$
除以 $y^{2s}$ 后由 $h/y=1$ 处的二重零点、其余严格 Young 不等式及两端极限即得。第二式同理。

由 (4)(5)，$\int\|F_Y Y^s U-F_Z Z^s V\|_2^2\lesssim_s D$。对任意同形矩阵 $J,K$ 有
$\||J^*|-|K^*|\|_2^2\le2\|J-K\|_2^2$：对 Hermitian dilation 用标量绝对值的 Lipschitz 性在两谱基上展开，再只保留左侧的一个对角块。应用到这两个被积矩阵，得
$$
 \Delta\ \le\ \int\||F_Y|Y^s-|F_Z|Z^s\|_2^2\,dt
 \ \lesssim_s D . \tag{6}
$$
第一个不等式是逐对谱点对两次平移后的 $|F|$ 用 Cauchy，内积不超过一。

此外 $\|A-B\|_2^2\lesssim_{s,L}D$。事实上
$$
 \int\|(F_Y-F_Z)Y^s\|_2^2\,dt\lesssim_{s,L}\Delta
$$
由 $\|F(\cdot-2v)-F\|_2\le\min(2,2L|v|)$ 及
$y^s\min(1,|\log(y/z)|)\lesssim_s|y^s-z^s|$ 逐对得到。把 $Y^s U$ 换回 $A$ 的平方误差由 (5) 控制，再将
$F_Z(A-B)=(F_Y A-F_Z B)+(F_Z-F_Y)A$
取平方积分即可。

**非对称核的一次项。** 设 $\|F-G\|_2=\varepsilon\le1/2$。
令 $H_0=G/k(0)-F$，则 $\langle F,H_0\rangle=0,\ \|H_0\|_2\lesssim\varepsilon$。写
$$
 \eta(v)=k(v)/k(0)-k_0(v)=\int F(t) H_0(t+2v)\,dt .
$$
$\eta(0)=0$，且 $\|\eta\|_\infty+\|\eta'\|_\infty+\|\eta''\|_\infty\lesssim_L\varepsilon$，导数移到第一因子即可。由积分表示 $\mathcal S_\eta=\int F_Y(t)(H_0)_Z(t)\,dt$ 的向量 Cauchy，
$\|\mathcal S_\eta\|_{\rm op}\le\|H_0\|_2$。并且
$$
 \|\mathcal S_\eta^*Y^s\|_2+\|\mathcal S_\eta Y^s\|_2
 \lesssim_{s,L}\varepsilon\sqrt{\Delta}. \tag{7}
$$
第一项逐对使用 $|\eta(\log(y/z))|y^s\lesssim_{s,L}\varepsilon |y^s-z^s|$；同理有第二项改为 $\mathcal S_\eta Z^s$ 的估计，再用算子范数界换为 $Y^s$。

因 $\operatorname{tr}Y^{2s}=\operatorname{tr}Z^{2s}$，
$$
 |\operatorname{tr}\mathcal S_\eta Y^{2s}|
       \lesssim_{s,L}\varepsilon\Delta . \tag{8}
$$
逐对证明时，在 $y^{2s}\eta(\log(y/z))$ 中减去
$\eta'(0)(y^{2s}-z^{2s})/(2s)$，总和不变；所得绝对值不超过
$C_{s,L}\varepsilon(y^s-z^s)^2$。近比值一处用二阶 Taylor，远处用有界性。

将 $B$ 写成 $A+(B-A)$，由 (5)–(7) 得
$\|\mathcal S_\eta^* A\|_2\lesssim_{s,L}\varepsilon\sqrt D$，故 $B-A$ 部分贡献 $O_{s,L}(\varepsilon D)$。余下部分是 $\operatorname{tr}\mathcal S_\eta A A^*$。在 $A=Y^s U+(A-Y^s U)$ 下展开：常项用 (8)，两次交叉用 (5)(7)，二次项用 (5) 和算子范数界，合计仍为 $O_{s,L}(\varepsilon D)$。因此
$$
 \operatorname{Re\,tr}A^*\mathcal S_{k/k(0)}B
 \le 1-D+C_{s,L}\varepsilon D\le1
$$
只要 $\epsilon$ 足够小。引理得证。这里不需要 $\eta$ 对称，更没有假设非对称核本身是正定核。

## 2. 两个 resolvent 分量的统一接近性

记 $f(z)=(zI+P)^{-1}r$，则
$$
 f_i(z)=r_i\frac{z+c_i}{\det(zI+P)},\qquad
 L_i^2=\int_0^\infty z^{s-1} f_i(z)^2 dz,\qquad
 F_i(t)=e^{st/2} f_i(e^t)/L_i .
$$
$L_i$ 有限且正，$F_i$ 为实 $L^2$ 单位函数。交换行使 $c_1=c_+>0$。在测度 $z^{s-1}dz$ 上，$f_1/r_1,f_2/r_2$ 的差范数与第一项的范数之比至多
$$
 \frac{|c_1-c_2|}{\sqrt{b(P)^2+c_+^2}},
$$
因为 $(z+c_+)^2\ge z^2+c_+^2$。归一化距离至多是此比值的两倍，故 $\|F_1-F_2\|_2\le2\epsilon_p$。另外 $\|F'_1\|_2+\|F''_1\|_2$ 由绝对常数控制：对数一阶导数是
$$
 s/2+\frac{e^t}{e^t+c_1}-\sum_{j=1}^2\frac{e^t}{e^t+\lambda_j(P)},
$$
它与其导数都一致有界。由此可仅依赖 $p$ 地取足够小的 $\epsilon_p$，使第 1 节适用于这两个函数。

## 3. 导数的精确标量比较

先统一补零至相同方块尺寸，整表与各格的非零奇异值不变。可作行酉变换使 $R_i=r_iY_i,\ Y_i\succeq0,\ \|Y_i\|_p=1$，同一行的 $W_{ij}$ 跟随此变换。先假设 $Y_i\succ0$。对 $t>0$ 取矩阵试探列
$$
 D_i(t)=Y_i^{-1} f_i(tY_i^{-2}),\qquad D(t)=(D_1(t);D_2(t)).
$$
令 $A_0=WW^*$。由完成平方，
$$
 \operatorname{tr}R^* A_0(tI+A_0)^{-1}R
 \le \|R-tD(t)\|_2^2+t\|W^*D(t)\|_2^2. \tag{9}
$$
事实上右侧的最小点是 $(tI+A_0)^{-1}R$，即使 $A_0$ 奇异也成立。令 $k_\alpha=\sin(\pi\alpha)/\pi$；积分权 $k_\alpha t^{\alpha-1}\,dt$ 使左边成为 $\operatorname{tr}R^*A_0^\alpha R$。

在 $Y_i$ 的正谱点 $y$ 上用 $t=y^2 z$，由 $\operatorname{tr}Y_i^{2s}=1$，
$$
 \int_0^\infty t^{\alpha-1}\|R-tD(t)\|_2^2\,dt
 =\int_0^\infty z^{\alpha-1}\|r-z f(z)\|_2^2\,dz. \tag{10}
$$
零端括号有界，无穷端平方是 $O(z^{-2})$。

展开 $\|W^*D\|_2^2$。逐个列 $j$ 的对角项满足
$$
 \int_0^\infty t^\alpha\|D_i(t) W_{ij}\|_2^2 dt
 =L_i^2\operatorname{tr}Y_i^{2\alpha} W_{ij}W_{ij}^*
 \le L_i^2 C_{ij}^2,\qquad C=C_p(W).
$$
交叉项所用的标量核为
$$
 \begin{aligned}
 \int_0^\infty \frac{t^\alpha}{yz}
      f_1(t/y^2) f_2(t/z^2)\,dt
 &= (yz)^\alpha L_1 L_2\, k(\log(y/z)),\\
 k(v)&=\int_{\mathbb R} F_1(u)F_2(u+2v)\,du .
 \end{aligned}
$$
此式用 $t=y^2 e^u$；$y,z$ 分别来自 $Y_1,Y_2$ 的谱。于是由第 1 节 (3)，取 $M=W_{1j}/C_{1j},\,N=W_{2j}/C_{2j}$，
$$
 \operatorname{Re}\int_0^\infty t^\alpha
       \operatorname{tr} W_{1j}^* D_1(t)D_2(t)W_{2j}\,dt
 \le C_{1j}C_{2j} L_1L_2 k(0)
 = C_{1j}C_{2j}\int_0^\infty z^\alpha f_1(z)f_2(z)\,dz .
$$
若有零格则两边为零，不作除法。所有交叉积分亦由对角积分的 Cauchy 收敛。合并得
$$
 \int_0^\infty t^\alpha\|W^*D(t)\|_2^2 dt
 \le \int_0^\infty z^\alpha \|C^T f(z)\|_2^2 dz. \tag{11}
$$
由 (9)–(11) 得
$$
 \boxed{\operatorname{tr}R^*(WW^*)^\alpha R\le r^TP^\alpha r.} \tag{12}
$$
因为在标量表上 $f(z)$ 是 (9) 的精确最小点，故积分恰为右侧，不是另一个上界。若 $Y_i$ 有核，以同阶正定且 Schatten $p$ 范数一的矩阵逼近，保持 $P,r$ 不动，(12) 连续成立。

## 4. 加列过程中不离开窗口

令 $P_u=P+u rr^T,\ 0\le u\le1$。直接代入得 $c_i(P_u,r)=c_i(P,r)$。并且 $b(P_u)\ge b(P)$：由行列式引理，定义二阶矩的未归一化密度之比为
$$
 \big(1+u r^T(zI+P)^{-1}r\big)^{-2},
$$
随 $z$ 不减。它和 $z^2$ 在原概率测度下的协方差非负，由两独立样本之差的乘积取平均可见。故 (1) 始终成立。

对基表 $[W,\sqrt u R]$ 和试探列 $R$ 应用 (12)，得到
$$
 \frac{d}{du}\operatorname{tr}(WW^*+uRR^*)^s
 \le \frac{d}{du}\operatorname{tr}(P+u rr^T)^s .
$$
即使左边有零谱也适用 $s>1$ 的连续一阶导数。积分即 (2)。

**边界。** 条件只依赖标量表，对新列的整体长度没有限制。$P$ 奇异、$r$ 含零不在这个开窗口的陈述内；精确特征方向仍可用 [U36](U36-perron-increment.md)。$2<p<3$ 时一般非邻近的斜率及一般两列基表仍未排尽。
