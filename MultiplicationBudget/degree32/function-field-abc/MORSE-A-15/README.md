# 截断半差平方后的 A 图实指数与两角匹配

只讨论 [J14 §2](../J14/README.md) 的原 A 图，模 \(E=\langle1,X,X^2,X^4\rangle\)。令 \(S=[\sqrt Y]_+\)，\(R=Y-S^2\)，固定除 \(c=R_3\) 以外的 26 个一般实标签。末门半差的十二次系数取 \(q>0\)，记 \(K=q^2\)。一个这样的解计一个无序解，换序给两个有序解。

**结论。** 选任意正的正则截值 \(k\)。在 \(K=k\) 上，只匹配高位和六、五两槽，第三槽留空。§1 用高位势的 Morse 指数及两角微分给每个部分解一个符号 \(\nu=\pm1\)，再用径向微分给它一个高度 \(r\)，即其实际输出的 \(R_3\)。定义
\[
        D_\sigma(k;c)=\sigma\!\!\sum_{\sigma(r-c)>0}\nu,\qquad
                         \sigma\in\{1,-1\}.
\]
§§3–5 给出两个**不读 \(R_6,R_5,c\)** 的整数 \(B_\sigma(k)\)。除了六次、九次及以下的端点式，只需在 \(K=k\) 解长度为 **108 和 60** 的两个三元系统。对一般完整实靶，精确地有
\[
 \boxed{\quad I_{>k}(c)=B_+(k)-D_+(k;c)=B_-(k)-D_-(k;c).\quad}          \tag{1}
\]
左端只计**同一目标**的完整 A 逆中 \(K>k\) 的有向数，符号采用[固定上游的原始定向](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-orientation.md)。\(\nu\) 是部分投影的符号，和完整逆的符号有区别。

* **两角投影的全局度。** 记 \(j=S_{11}-3S_{14}S_{13}/4,\ \epsilon=\operatorname{sgn}j\)，\(n\) 为 §3 的六次式实根数。部分解的 \(\sum\nu\) 只依赖 [五槽页](../FIVE-EXTERIOR-15/README.md) 的 22 个冻结量和 k。它在充分小 k 为 \(-2\epsilon\)，充分大 k 为 \((n-4)\epsilon\)，中间由 §5 的 60 点截面及端点给出。非零时，对任意一般 \(S_0,R_8,R_6,R_5\) 都能同时匹配这四槽，且半差平方可指定为 k。这一步不含第三槽。§7 还给出一个远端开区，部分解数比度的绝对值至少多四。
* **总体零指数仍可作检验。** 设 \(I_A\) 为完整有向数。真有序解至少有 \(2(|I_{>k}|+|I_A-I_{>k}|)\) 个。多个截值可按相邻差的绝对值累加。一般靶上取所有截值的总变差，恰等于无序实解数。于是无 A 逆当且仅当两侧的部分解符号和在每个正则截值都等于各自的 \(B_\sigma\)。
* **例。** §6 在已知 \(I_A=0\) 的开集内给出七道截面。\(k=16\) 时 \(B_+=B_-=12\)，而 \(\sum\nu=0\)。若目标没有完整 A 逆，这道截面上必须有至少 12 个高度较大的正号部分解、至少 12 个高度较小的负号部分解。\(k=1\) 时则有 \(\sum\nu=6\)，且无完整逆要求两侧分别至少 4 和 2 个**正号**部分解。全部约束作用在同一目标上。

**范围。** 本文未证明任意一般实靶都违反某个截面的缺解条件，未判定 MF-25。示例只核算 \(B_\sigma\) 和部分投影的度，没有将其算作已求出的完整逆数。下文的“正则截值”允许在给定一般冻结后排除有限多个 k。先指定有限多个正 k 再取一般靶亦可，见 §2。

[独立复核与加强](AUDIT.md)直接隔离 244 个倒数 g 点，复核七个截值。
在特定远端开区，\(k=1\) 时至少有 40 个无序部分解。
另有两参数趋于远端的一族完整目标，四种符号组合各自保证
80、96、84 或 108 个有序实逆，见该页 §7。

## 1　从高位驻点到两角的有向数

### 1.1　函数及槽位

记 \(x=S_{14},y=S_{13},z=S_{11}\)，取 \(e=X^4+aX^2+bX\)。把末门读出中十二次项用平移半差常数吸收，称平移后半差为 Z。用
\[
 Z_{12,11,10,9,7}=q(1,0,x-a,y-b,z-a(y-b)-b(x-a)),\qquad
 W=\langle1,X,\ldots,X^6,X^8\rangle
\]
留下 Z 的 W 槽自由。置
\[
 U=\sqrt{Y+Z^2},\qquad M=[U]_+,\qquad P=Y+Z^2-M^2,
 \qquad \mathcal L=2\operatorname{res}\int_0^Z\!\sqrt{Y+t^2}\,dt .
\]
根取无穷远正首项，\(\operatorname{res}\) 取负一次系数。只作有限阶 Laurent 计算。势的推导及与上游高位计数的接口见 [SEPTIC-15 §§1–4](../SEPTIC-15/README.md)。下文只用这个势的微分，和 [J44N §5](../J44N/README.md) 一样要保留旗方向。

\(d_Z\mathcal L(\delta Z)=2\operatorname{res}U\delta Z\)。在 W 上为零，等价于 P 的 \(15,14,13,12,11,10,9,7\) 次为零。事实上 \(2(U-M)=2P/(U+M)\)，从 15 到 9 次逐个三角比较，最后一次比较不读 8 次，因为 M 缺 15 次。余下的微分为
\[
 d\Psi=P_{\rm lo}\cdot dn,\qquad
 n=q(2ab,-b,-a,1),\qquad P_{\rm lo}=(P_8,P_6,P_5,P_3),
\]
其中 \(\Psi\) 是 W 驻点上的临界值。确实 \(\operatorname{res}P\,\delta Z/M\) 只用 M 的前五阶和 Z 的头，逐项展开即得。高位站点不依赖四低槽。

在高位驻点处，W 方向的 Hessian 为
\[
 \mathcal H_{i j}=2\operatorname{res}X^{i+j} Z/M,\quad i,j\in W.
\]
分母 U 换 M 合法，因为 \(U-M=O(X^{-8})\)。若非退化，则负指数 \(\mu\) 只能是 **3、4、5**。确实 \(Z/M=q X^{-4}(1-aX^{-2}-bX^{-3}+m X^{-4}+2abX^{-5}+\cdots)\)。前三次及常数构成惯性 \((2,2)\) 的反三角块。\(e+(a^2-m)\) 和该块正交且自配对零，故四维正交补至少各有一个正负方向。

### 1.2　两角及剩余高度

使用[上游七行](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-shift-high.md)的未缩放坐标 \(K,u,w,\ell,g,b,a\)。为免 q 重名，把该页的小 q 写为 \(\beta\)。置
\[
 \begin{gathered}
 p=x-4a,\quad\beta=y-4b,\quad H=xy-4z/3,\quad
 T=\operatorname{res} S/e^3=3(p\beta-H)/4,\quad
 B=\operatorname{res} S/e^2,\quad \tau=R_{15},\\
 L=T\ell-KB/2-\tau/2,\qquad d=L-\beta u-pw,\qquad t_3=L+bu+aw,\\
 D_*=(1,x-2a,y-2b,z-2ay-2bx+6ab),\\
 D=(1,A_6,A_5,\chi_D)=D_*+\frac d{2uw}(0,u,w,t_3).
 \end{gathered}
\]
在一般开图上 \(uwd\ne0\)，\(D\) 为真实八次旗。具体地，记 \(D_{12},Z_8^*\) 为 \([S/e]_+,[S/e^2]_+\) 各自清除 E 后的多项式，可由
\[
 (qZ)\bmod E=K D_{12}-\ell Z_8^*+uX^6+wX^5+t_3X^3,\qquad g=q^3Z_4
\]
确定上面的变量。最后一个三次系数用高位的 15 行得到。旗公式来自 \(Vd=2uw,\ V(D-D_*)=(0,u,w,t_3)\)，见七行页和 [J44AE §2](../J44AE/README.md)。

在每张 \(\mathcal H\) 非奇异的局部高位分支上，定义
\[
 \begin{aligned}
 \mathcal B_b&=\Psi_b+q(A_6-2a)P_8=-q(P_6-A_6P_8),\\
 \mathcal B_a&=\Psi_a+q(A_5-2b)P_8=-q(P_5-A_5P_8),\\
 \mathcal B_q&=\Psi_q-(\chi_D-b A_6-a A_5+2ab)P_8 .
 \end{aligned}                                                          \tag{2}
\]
不假设这些分量仍是某个势的梯度。固定 \(K=k\)，只求 \(\mathcal B_b=\mathcal B_a=0\)，即得本文的部分解，\(r=c-\mathcal B_q\) 是它的实际三次槽。因为此时 \(\mathcal B_q=P_3-\chi_D P_8\)，只将 \(c\) 改到 r，便有 \(P=P_8D\bmod E\)。这些部分解及 r 独立于 c。取
\[
 \boxed{\quad\nu=(-1)^\mu\operatorname{sgn}\!\left(
        uw\det\frac{\partial(\mathcal B_b,\mathcal B_a)}{\partial(b,a)}
                                           \right).\quad}                \tag{3}
\]
这里偏导沿高位分支，必须含站点随角度的变化。

### 1.3　核对符号

用七行页的 \(E_0,\ldots,E_6\)，其中 \(E_3\) 已作减行。先看高八行。驻点梯度对八个 P 槽的微分按 §1.1 是对角为一的三角矩阵。以 \(Z_0,Z_1,Z_2,Z_3\) 解前四行，导数为反三角，反对角 \(2q\)，行列式正。平移常数前七行页的余式记作 \(\mathfrak r\)，对应 \(K^3(Y-M^2+N^2)\)，此处 N 是无常数半差。平移常数即扣掉 \(\mathfrak r_{12}N/q\) 并忽略常数。所以在前四行解出后，
\[
 K^3(P_{11},P_{10},P_9,P_7)=
       (K^2E_0,KE_1,KE_2,K(E_3+2bE_1+2aE_2)).
\]
最后四个变量 \(Z_4,Z_5,Z_6,Z_8\) 对 \(u,w,\ell,g\) 的换元符号为负，依次以 \(g,w,u,\ell\) 为主元，斜率 \(q^{-3},q^{-1},q^{-1},-q^{-1}\)。故
\[
 (-1)^\mu=-\operatorname{sgn}\det\partial_{u,w,\ell,g}(E_0,E_1,E_2,E_3).
\]
再由同一平移，
\[
 E_4=2wK^3(P_6-A_6P_8),\qquad E_5+E_4=2uK^3(P_5-A_5P_8).
\]
故 (3) 恰为
\[
 \nu=-\operatorname{sgn}\det\partial_{u,w,\ell,g,b,a}(E_0,\ldots,E_5).
\]
在六行曲线上 \(E_6=2uK^3(c-r)\)。用其余六列消去第一列的上六个元素，再除原定向分母 \(K^{12}u\)，即得
\[
                  \nu=\operatorname{sgn}\mathcal J\,
                       \operatorname{sgn}\frac{dr}{dK}.                   \tag{4}
\]
这也给一个不必局部选高位分支的六行算法。这里未用高位总度作为完整度；已有的固定旗高位度和两叶定理可见 [J44AP](../J44AP/README.md)。

## 2　沿第三槽改变目标的证明

一般性的具体使用如下。由 [J44AK §1](../J44AK/README.md) 在 A 删除三次槽行和 q 列的非零余子式，原有序图到“26 个冻结量和 q”的投影支配且一般有限可分。其源上的各个真闭坏集，包括不能回读、\(uwd=0\)、原完整 Jacobian 为零和 \(\det\mathcal H=0\)，在此投影下都可删除。最后一个确为真闭条件，因为固定 \(q,a,b\) 的高部总图按七行页有独立标签主元，一般有 22 个不同的驻点，见[上游二次曲面页](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-quadric-infinity.md)。高部一般点可任取低读出而得到原图点。由 J44AK 的分离定理再删去原完整目标上的例外集的原像，各部分解高度亦互异。若只在七行图求解，均取可逆换元的开部，不纳入清分母虚根。

在一般的第三槽直线上取无序域的正规射影曲线，记高度函数为 r。除去有限多个 k，实点上 \(K=k\) 都在刚才的开部，且避开 r 的极点。确实有限仿射 r 上任一缺失的中心或分歧仅遗失有限个点，r 的极点亦有限。高部泛性同理。若先指定 k，按 \(X\mapsto tX\) 后首一化的正权伸缩，任何正 k 可转为任意另一个正值。故上述一般性对每个指定 k 都只须在冻结上删去真闭坏集，有限多个 k 可同时使用。下文辅助曲线也采用相同约定。

记 \(I_{>k}(c)\) 为高度为 c、\(K>k\) 的 \(\operatorname{sgn}\mathcal J\) 之和。改变 c 经过有限例外值时，若处处 \(K\ne k\)，该和不跳。具体地，[上游整轴证明 §5](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-horizontal-index.md)的抵消是逐正规点的。每个有限正 K 中心附近，\(K>k\) 选中整组或整组舍去；零端没有被选中。有限 c 不会有实 \(K\to+\infty\)，也可由[双有界性](../GLOBAL-MF-15/AUDIT.md)直接得出。这个论证不从整条线的总数恒定反推各组恒定。

c 递增越过一个 \(K=k\) 的部分解高度时，\(I_{>k}\) 的跳量为 (4) 的 \(\nu\)，而 \(D_\sigma\) 两者的跳量都为 \(-\nu\)。所以 \(I_{>k}+D_\sigma\) 对 c 恒定。令 \(c\to\sigma\infty\)，\(D_\sigma=0\)。于是这个常数 \(B_\sigma\) 就是该端仅保留 \(K>k\) 的极点贡献。这证明 (1)，也说明为何有限正 K 的极点不能省略。

由 [J44AK](../J44AK/README.md) 一般靶中不同无序 A 逆的 K 互异，都是简单点。因此 \(k\mapsto I_{>k}\) 在每个这样的值只跳一次，绝对跳量为一，在其它地方不跳。其两端极限为 \(I_A,0\)。对任意递增正则截值列，加上这两个端点值，各相邻差绝对值之和的两倍均为真有序逆数下界。避开有限例外即可任意分开所有跳点，所以取上确界就是实际数目。此结论只用正则截值上的数据，包括不在已知总有向数中显现的成对实逆。

## 3　极点按 K 分类

以下引用固定提交 [ebd7f530 的 synthesis](https://github.com/nuodeng33/open-math-lean-studies/tree/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis)，下表及后文的上游短文件名均在该目录。采用 `a-index-audit.md` 的更正符号，逐项保留原半差平方趋无穷的组。记
\[
 n=\#\{p\in\mathbb R^\times:p^3 B(p)=0\},\qquad
 B(p)=B\big|_{a=(x-p)/4,\ b=(y-H/p)/4}.
\]
令 \(\chi\) 是 `a-polar-axis.md` §3 二次式判别后的 0 或 1，具体为该节两个 c 根都实且 \(Y_6\) 异号时为一。设
\[
 \rho={\bf1}_{2x^2-5S_{12}>0},\qquad C_\infty=9+\chi+\rho .
\]

|原半差平方 \(K\to+\infty\) 的组|上游依据|高度符号 \(\epsilon\)|高度符号 \(-\epsilon\)|
|---|---|---:|---:|
|有限四次因子，含均衡及两轴|`a-polar-axis.md` 总结及其前页|\(n-6+\chi\)|\(\chi\)|
|同尺度 211|`a-joint-211.md`|2|2|
|二次主导 113|`a-quadratic-113.md`|7|7|
|两组 25|`a-polar-25.md`|4|0|
|两个十二阶|`a-strict-quartic.md` §2|0|2|
|一次直线外九阶|`a-linear-outer.md` §3|\(\rho\)|\(\rho\)|
|二次直线七阶|`a-quadratic-line-ends.md` §1 两个点相消|0|0|

注意一次直线外 §3 只取 \(K\sim z/t^2\) 的九阶部分，五阶的 \(K\sim t^2\tau/z\to0\)。两个十二阶的 K 极阶为三，同页三次代数的 K 则有三阶零点。严格主导的其余各组，两个早先的 56、148 组及同尺度 149 与两个十八阶的 K 都趋零，具体阶见 `a-cubic-ends.md`、`a-positive-ends.md`、`a-joint-ends.md`、`a-strict-quartic.md`、`a-strict-hankel.md`、`a-strict-off-line.md` 和上述直线两页。完备性沿用上游的实穷尽。两端留下的和为 \(2C_\infty+n\)，正端减负端为 \((n-4)\epsilon\)。

有限正 K 还剩两组。`a-critical-potential.md` 的 W 组是简单极点，两端各有相同贡献；记其中 \(K>k\) 的单端和为 \(W^{>}\)。`a-reciprocal-g.md` 的倒数 g 组每点有两个实侧，都在 \(\operatorname{sgn}T\) 一端，各贡献 \(\operatorname{sgn}(T J_4)\)，其中 \(J_4\) 的约定见 §5。置
\[
 G_0^{>}=\sum_{K>k}\operatorname{sgn}(T J_4),\qquad
 G_1^{>}=\sum_{K>k}\operatorname{sgn}J_4 .
\]
则后一组在 \(\sigma\) 端加 \(G_0^{>}+\sigma G_1^{>}\)。下节给 \(W^{>}=-n-\Xi(k)\)。于是
\[
 \boxed{\quad B_\sigma(k)=C_\infty-\frac n2-\Xi(k)+G_0^{>}
       +\sigma\left(\frac{n-4}{2}\epsilon+G_1^{>}\right).\quad}             \tag{5}
\]

特别
\[
 \sum\nu=D_+-D_-=(n-4)\epsilon+2G_1^{>}.
\]
由 `a-g-boundary.md` (1)，全部实正倒数 g 点的 \(2G_1=(2-n)\epsilon\)。即得开头两端的部分度。\(G_1^{>}\) 的四行只读 22 个标签，见 §5。四个低余式均未进入，\(S_0\) 的变动只影响八次及以下而不及七次，亦可用[五槽平移](../FIVE-EXTERIOR-15/README.md)核对。

## 4　W 组的 108 张驻点

取 \(K=k,\lambda=\ell/K\)，七行的 \(F_i=E_i|_{u=w=g=0}\)，注意 \(F_3\) 已减行。令 \(h=\mathfrak r_8-(D_{12})_8\mathfrak r_{12}+\ell\mathfrak r_{12}/K\)，保留 g 的变化。按 `a-critical-potential.md` §3，
\[
 \Phi=\operatorname{res}\left[
 \frac{(e+\lambda)^2R}{2S}
 -\frac K2 S\log\frac{(e+\lambda)^2-K/4}{X^8}\right],
\quad \nabla_{\lambda,b,a}\Phi=
 \left(\frac{F_0}{K},\frac{F_1}{K^2},\frac{F_2}{K^2}+(a-x)\frac{F_0}{K}\right).
\]
对每个实驻点取 \(g=-F_3/(2L)\)。在正则截值处
\[
 \Xi(k)=\sum_{\nabla\Phi=0,\ h|_{u=w=0}<0}
             \operatorname{sgn}(L\det\operatorname{Hess}\Phi).
\]
上游证明在每个 W 极点的 K 处，该函数从左向右的跳量正好是该极点的单端有向数。其它有限正 K 横截不跳，且 \(\Xi(+\infty)=-n\)。所以可从任何 k 截起得到 \(W^{>}=-n-\Xi(k)\)，无须找到整条 W 曲线上所有的极点。`a-critical-zero.md` §1 的次数为 108。此处的 \(\Phi\) 只在 \(u=w=0\) 校正极点，和 §1 的高位势用途不同。

## 5　倒数 g 组的 60 点截面

本节截断 `a-g-boundary.md` 的三式曲线。记
\[
 M_e=\operatorname{res}S/e,\qquad A_e=\operatorname{res}(eR/S),\qquad
 \begin{aligned}
 F&=T(\lambda^2-K/4)-M_e+A_e/K,\\
 D_0&=2T\lambda-B-\tau/K,\\
 C&=(\beta F_1-p F_2)/K^3,\qquad Y_g=F_3/K^3 .
 \end{aligned}
\]
则 \(J_4=\det\partial_{K,\ell,b,a}(F_0,L,\beta F_1-pF_2,F_3)\)。在 \(K>0\) 的四式零点，其符号和 \(\det\partial_{K,\lambda,b,a}(F,D_0,C,Y_g)\) 相同，因为 \(F=F_0/K^2+\lambda D_0,\ D_0=2L/K\)，各对角因子都正。

**截面次数。** 在 \(F=D_0=C=0,\ K\ne0\) 的复曲线上，K 映射的一般纤维长度是 60。由 `a-g-boundary.md` §§4–6 的全部端点和主元，在正规射影模型上数 K 的极阶即可。

* \(a,b\) 有限给 \(B'=0\) 及 \(B=0\) 各六根，每处局部参数 \(1/\lambda\)，K 极阶二。这里两种符号都计复次数。
* 同尺度发散的 \(r=0\) 图给三根，每根极阶八。二次主导 \(R=0\) 图给三根，每根极阶四，局部参数已降到 \(\rho^2\)。
* 其余没有 K 极点。总和 \(12\cdot2+3\cdot8+3\cdot4=60\)。独立地，K 零点阶数为 \(4\cdot9+4\cdot3+12=60\)。

用上游三式图的一般光滑性，在 K 非常数的每个分量上取次数；常数分量不贡献。正则截值避开无穷端的有限 K 值、常数值及分歧值。特别，下面的实符号和是在精确的三式纤维上求取。

**截断公式。** 在 \(K=k\) 的实三式点取
\[
 J_3=\det\partial_{\lambda,b,a}(F,D_0,C),\qquad
 U_0=\tfrac12\sum\operatorname{sgn}(J_3T Y_g),\qquad
 U_1=\tfrac12\sum\operatorname{sgn}(J_3Y_g).
\]
在 \(T=0\) 上仍同 §3 用 p 表示 \(a,b\)，设
\[
 \kappa(p)=-\tau/B(p),\qquad N(p)=p^4(A_eB+\tau M_e).
\]
下面第一、二式只用 \(p^4 B'\) 的六个根和 N 的九个根，各自取实非零者，另加二次式 \(C\) 的实根。
\[
\begin{aligned}
 G_0^{>}(k)
   &=U_0+1-\!\!\sum_{B'=0,\ \kappa>k}\operatorname{sgn}(H B''N)
      -\!\!\!\sum_{\substack{N=0,\ \kappa>k\\ C(\kappa,\lambda,b,a)=0}}
                          \operatorname{sgn}(pN' C_\lambda Y_g),\\
 G_1^{>}(k)
   &=U_1+(n-2)\operatorname{sgn}H
        +\!\!\sum_{B'=0,\ \kappa>k}\operatorname{sgn}(H B B'').
\end{aligned}                                                          \tag{6}
\]
第一式末和中 \(Y_g\) 也取 \(K=\kappa\)。

为证 (6)，沿 \(F=D_0=C=0,\ K>k\) 定向，将局部参数 z 的正向符号取作
\(\operatorname{sgn}\det\partial_{K,\lambda,b,a}(F,D_0,C,z)\)。对 \(TY_g,Y_g\) 数有向越零，对第一函数再扣除 T 的越零。各实开弧只需右端符号减左端符号除二，闭圈为零。

1. \(K=k\) 切口以 \(z=K-k>0\) 作参数，定向符号为 \(-\operatorname{sgn}J_3\)。故切口贡献是 \(U_0,U_1\)。
2. \(K\to+\infty\) 时，有限 \(a,b\) 的 \(B'=0\) 图给第二函数 \(-\sum_{B'=0}\operatorname{sgn}(HBB'')=(n-2)\operatorname{sgn}H\)，第一函数两侧相消。\(B=0\) 图的 K 负，不能入和。发散部分仅二次主导第一图有实正 K 端，第一函数得 1，第二函数得 0。这里直接取上游 §4 和 §6.2 的**分端**符号，不能使用包含 \(K\to0\) 的合计。
3. \(\lambda\) 发散而 K 趋正有限值的端点只在 \(B'=0,\ K=\kappa\)。按上游 §4，每根的两项合计分别为 \(-\operatorname{sgn}(HB''N)\) 和 \(\operatorname{sgn}(HBB'')\)，取 \(\kappa>k\) 即可。
4. 最后 T 越零要求 \(N=0,\ K=\kappa,\ C=0\)，上游 §3 的四行主元符号是 \(\operatorname{sgn}(pN'C_\lambda)\)。乘 \(Y_g\) 符号后扣掉，给 (6) 的第二个负和。

因此不必先解 244 点四式系统再筛选 K。

## 6　零总度开集上的数值约束

取 `a-index-zero.md` 第一组的中心，依次
\[
 \begin{aligned}
 (S_0,\ldots,S_{14})&=(-1,1,1,-1,-3,-1,-1,8,3,1,-3,-3,-1,-3,-1),\\
 (R_3,\ldots,R_{15})&=(3,3,-3,2,-3,-2,-1,3,-2,-2,-3,1,-3).
 \end{aligned}
\]
该页已给 \(I_A=0,\ \chi=0,\ n=4\) 在邻域内一般点成立。这里 \(\epsilon=-1,\rho=1\)。表中第二列仅计 108、60 两个辅助截面的实点。

|k|实点数|\(\Xi(k)\)|\(G_0^{>}\)|\(G_1^{>}\)|\(\sum\nu\)|\(B_+\)|\(B_-\)|
|---:|---:|---:|---:|---:|---:|---:|---:|
|1|14, 8|8|1|3|6|4|−2|
|2|14, 10|7|2|2|4|5|1|
|4|10, 10|2|1|1|2|8|6|
|8|10, 8|0|1|1|2|10|8|
|16|10, 8|−2|2|0|0|12|12|
|32|8, 8|−2|1|1|2|12|10|
|64|6, 6|−3|0|0|0|11|11|

表中 \(\sum\nu\) 不读五个自由量。两个 \(B_\sigma\) 只额外读 \(S_0,R_8\)，在每个 k 仅以 \(R_8-kS_0\) 进入，这是因为 §4 的 h 除 \(K^3\) 后，移 \(S_0\) 的斜率是 \(-K\)。固定其余标签看此组合，\(\Xi(k)\) 为阶梯函数，最多有 108 个跳跃位置。这些位置从驻点的 h 直接取得。表内各数对中心附近的一般点同时成立，故可任取一般的 \(R_6,R_5,c\) 而不改变表内各数。凡另用 \(I_A=0\) 时，仍在上游所证的零总度开集内。

举例，\(k=16\) 时若部分解不足 24 个，则这条直线上的一般 c 都有 A 解，整线在实像闭包内。因为没有完整逆会迫 \(D_+=D_-=12\)。即使部分解更多，缺解高度也必须低于正号部分解中第 12 大的高度，并高于负号部分解中第 12 小的高度。具体而言，若 c 右侧只有 m 个正号部分解且 \(m<12\)，则至少有 \(2(12-m)\) 个 \(K>16\) 的完整有序实逆。若 \(I_A=0\)，再加上反向贡献，至少有 \(4(12-m)\) 个完整有序实逆。左侧负号同理。这里只是可检验的蕴含，未假定部分解总数小于 24。

### 复验

运行 `python -B slices.py` 核对七行，或 `python -B slices.py 1 16` 只验两行。使用 python-flint 0.9.0，不依赖上游源码。程序以七行页的长除法在 \(u=w=0\) 重建式子。对每个三元系统用 \(\lambda\) 结式、b 结式及伪除法得到 a 上一个无重多项式及恢复候选。对 W 取两种结式的 gcd；对 G 先除去 T 因子再取单根部分。**完备性不依赖这些消元步骤自动无增根。** 程序对全部 108 或 60 个不同 a 在有理商环内检验分母可逆，恢复的 \(\lambda,b\) 代入三式逐个为零。复根用 Arb 球隔离，逐根验证三阶 Jacobian 非零，判别实根时要求虚部精确为零或严格离零；有关实符号都用区间严格判别。于是所有这些简单点在开邻域持续存在，数量已达一般几何次数，对邻域的一般数据没有漏点。六次、九次及二次切口同样带严格判号。

这是经典证明与精确算术复核。极点穷尽、定向规范及原有零总度算例沿用上游，未在本目录重做这些分类。没有进行 Lean 形式化。

## 7　指定 K 的远端还必须有另一批实角度解

把总度与 [SEPTIC-15 §§4–6](../SEPTIC-15/README.md) 的高位定理合用，可以给出不依赖 \(I_A\) 的实际部分解下界。对任意一般的 22 个冻结量和指定的正则 \(k>0\)，记 \(\mathfrak d=\sum\nu\)。在三槽斜率的某个非空开集上，\(s=S_0\to+\infty\) 或 \(-\infty\) 时，若
\[
 (R_8,R_6,R_5)/s\longrightarrow k(1,x-2a_0,y-2b_0)
\]
且取下述一般角度 \((a_0,b_0)\)，则对充分远的一般目标，**至少有 \(|\mathfrak d|+4\) 个不同的无序部分解**。其中至少 \(|\mathfrak d|+2\) 个的角度留在 \((a_0,b_0)\) 的某个固定邻域外。这里三槽只指定极限，\(R_3\) 由每个部分解自己给出。把第一斜率 k 也放宽到一个小区间时，数目及分组的下界仍成立，近处的极限角度会相应移动。

先说明总能选择所需角度。取
\[
 a_0=-t^2,\qquad b_0=\eta t^3,\qquad \eta=\pm1,\qquad t\to+\infty.
\]
在本文 §1 的 \(2uw=T\ell^2-(KB+\tau)\ell+TK^3/4+K^2 M_e-KA_e\) 上，记右侧关于 \(\ell\) 的判别式为 \(\Delta\)。由直接二项式展开，
\[
  T/t^5\to-12\eta,\qquad B/t^9\to-24\eta,\qquad
  M_e/t^{13}\to-16\eta,\qquad
  \Delta/(k^2t^{18})\to 576-4\cdot192=-192.
\]
确实 \(B\) 最高权为 \(20a^3b-4b^3\)，\(M_e\) 最高权为 \(6a^5 b-10a^2b^3\)，\(A_e\) 权至多三。又 \(T/(p\beta)\to3/4\)。所以可先取 t 充分大再作一般扰动，保留 \(\Delta<0\)，并任选 \(\operatorname{sgn}T\)。若 \(\mathfrak d\ne0\)，选 \(\operatorname{sgn}T=\operatorname{sgn}\mathfrak d\)。

在该角度附近用 22 张正则 W 分支。由于次数已用完，缩小邻域后，一般部分解在这片上必由它们给出。只变 s 时，P 的低四槽加上 \(-s k D_*\)，另加对应低余式的改变量。这由 \(M\mapsto M+s\) 及 \(2(M-S)_{\rm lo}=kD_*\) 得到，Z 与 D 均可固定。把两角方程 \(P_6-A_6P_8,\ P_5-A_5P_8\) 除以 s，在给定极限斜率下得到
\[
                      2k(a-a_0),\qquad 2k(b-b_0).
\]
按 \((b,a)\) 排序的行列式为 \(-4k^2\)。因此每张实支恰有一个附近解，非实支保持非实。这里可以把 \(1/s\) 和三条实际斜率独立作小参数，隐函数定理给同一个开邻域，并在角度邻域的闭环带上用极限非零排除额外点。

因 \(\Delta<0\)，这些解的 \(uw\) 符号相同，恰为 \(\operatorname{sgn}T\)。高位实 Hessian 符号和为 2。按 (3)，这一局部批次的部分有向数为 \(-2\operatorname{sgn}T\)，故其余部分解的有向数为 \(\mathfrak d+2\operatorname{sgn}T\)，绝对值为 \(|\mathfrak d|+2\)。加上局部至少两个解即证。沿极限斜率恰为上述三元组的序列，额外一批不可能在任意远离坏角度的正则高位紧集上保持有界，否则两条极限方程迫其回到局部批次。

例如 §6 的 \(k=1\) 在这样的两个远端至少各有 10 个无序部分解，其中至少 8 个在局部批次之外。此处的两批都是真实的有限参数逆，只是各自的第三槽可能不同，尚不能据此给同一完整靶加上这些数目。
