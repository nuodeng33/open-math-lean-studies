# U40：向任意尺寸近正交基表添加一条固定正列的精确增量

**定理。** 设 $2<p<4$，$s=p/2,\ \alpha=s-1,\ q=s/\alpha>2$。$W$ 是复矩形块构成的两行基表，列数及尺寸任意，$R$ 为新增一列。记
$$
 P=C_p(W)C_p(W)^T=
 \begin{pmatrix}a_1&h\\ h&a_2\end{pmatrix},\qquad
 r=C_p(R)=(b_1,b_2)^T .
$$
固定正象限中任一紧集 $\mathcal K$，若
$(a_1,a_2,b_1,b_2)\in\mathcal K$，则存在只依赖于 $p,\mathcal K$ 的 $\epsilon,c>0$，当 $0\le h/\sqrt{a_1a_2}\le\epsilon$ 时
$$
 \boxed{\quad
 \|[W,R]\|_p^p-\|W\|_p^p
 \ \le\ \operatorname{tr}(P+rr^T)^s-\operatorname{tr}P^s-c\delta .
 \quad} \tag{1}
$$
这里 $\delta$ 如 [U39](U39-layer-increment.md) §1：先将各格补零至同阶方块，分别作行左酉变换使 $R_i=b_iY_i,\ Y_i\succeq0$；相应地
$$
 WW^*=\begin{pmatrix}X_1&K\\K^*&X_2\end{pmatrix},\qquad
 T_i=(X_i/a_i)^{1/2},\qquad
 \delta=\sum_i(1-\operatorname{tr}Y_i^{2\alpha}T_i^2)+\|Y_1^s-Y_2^s\|_2^2 .
$$
由逐行三角和 Hölder，$\|X_i\|_s\le a_i,\ \|K\|_s\le h$。此定理不要求基表已满足上界，也不需要限制各条基列的斜率、数量或秩。

**推论。** 固定 $2<p<3$，结合 [L08k 推论 B](L08k-dominant-row.md) 的近正交基表上界（必要时缩小 $\epsilon$），得
$\|[W,R]\|_p\le\|C_p([W,R])\|_p$。这里近正交的是**删除指定混合列后**的基表，不要求整表近正交、指定列近 Perron 或整表近秩一。例如 $a_1=1,a_2=4,b_1=b_2=2$ 固定，$h\downarrow0$ 时整表行余弦趋于 $4/\sqrt{40}$，整表 Gram 趋于正定阵，新增列也不是极限基表的特征向量。该推论不排除任意两列或三列。以下是经典证明，未 Lean。

## 1. 两个无维估计

记 $\|\cdot\|_r$ 为 Schatten 范数。下文常数只依赖固定指数、$\mathcal K$ 及固定的小标量阵尺寸。

**幂的插值。** 若 $U,V\succeq0,\ d>0,\ 0<\theta<1$，则
$$
 \|U^{d\theta}-V^{d\theta}\|_{2/\theta}^{2/\theta}
 \lesssim_\theta \|U^d-V^d\|_2^2 .\tag{2}
$$
正定时用 $F(z)=e^{z^2}(U^{dz}-V^{dz})$ 在 $0\le\operatorname{Re}z\le1$ 上插值。左边界算子范数至多 $2$，右边界 Hilbert–Schmidt 范数至多 $C\|U^d-V^d\|_2$：逐对谱点用 $|x^{1+it}-y^{1+it}|\le |1+it||x-y|$。Schatten 三线插值即得 (2)；亦可将 $F$ 与对偶单位矩阵 $J$ 配对，在 $J$ 的奇异值分解中将奇异值 $v$ 换成 $v^{(1-z/2)/(1-\theta/2)}$，固定左右奇异向量，直接用标量三线定理。半正定取极限。

**改权与 Taylor。** 对任意 Hermitian $H,E$、$m>2$，
$$
 \sup_{0\le u\le1}\operatorname{tr}|H+uE|^{m-2}E^2
 \ \lesssim_m\ \operatorname{tr}|H|^{m-2}E^2+\operatorname{tr}|E|^m .\tag{3}
$$
当 $2<m<4$ 时，令 $\beta=(m-2)/2$。对 $U,V\succeq0$ 有
$\operatorname{tr}V[(U+V)^\beta-U^\beta]\le\operatorname{tr}V^{1+\beta}$。
事实上在 $x^\beta$ 的正权 resolvent 表示中，乘 $V$ 后要比较的是
$$
 \operatorname{tr}V[(tI+U)^{-1}-(tI+U+V)^{-1}]
 =\operatorname{tr}J^2(I+J)^{-1},\qquad
 J=V^{1/2}(tI+U)^{-1}V^{1/2}\preceq V/t .
$$
按特征值单调性，右边不超过将 $U$ 换零的值。积分即得。现在用
$(H+uE)^2\preceq2(H^2+E^2)$、Löwner–Heinz 及上式得 (3)；$m=4$ 直接。

当 $m>4$，令 $D=H+uE,\ G(u)=\operatorname{tr}|D|^{m-2}E^2$。在 $D$ 的谱基上，$|x|^{m-2}$ 的一阶差商绝对值至多是常数乘 $|x|^{m-3}+|y|^{m-3}$，故 Cauchy 给出
$$
 |G'(u)|\lesssim_m G(u)^{1/2}
       (\operatorname{tr}|D|^{m-4}E^4)^{1/2}
 \le C_m G(u)^{(m-3)/(m-2)}(\operatorname{tr}|E|^m)^{1/(m-2)} .
$$
末步在 $D,E$ 两谱基上按重叠模方用 Hölder。对 $(G+\varepsilon)^{1/(m-2)}$ 积分再令 $\varepsilon\downarrow0$ 即得 (3)。

由 $x\mapsto m x|x|^{m-2}$ 的一阶差商绝对值至多为 $C_m(|x|^{m-2}+|y|^{m-2})$，沿直线的二阶迹导数由 (3) 控制两次积分，得
$$
 \operatorname{tr}|H+E|^m\le
 \operatorname{tr}|H|^m+m\operatorname{tr}H|H|^{m-2}E+
 C_m\left(\operatorname{tr}|H|^{m-2}E^2+\operatorname{tr}|E|^m\right). \tag{4}
$$
对一般方阵可作 Hermitian dilation $\mathcal D(B)=\left(\begin{smallmatrix}0&B\\B^*&0\end{smallmatrix}\right)$。尤其当基点是 $H\succeq0$、扰动 $E$ 任意时，(4) 的一次项变成 $m\operatorname{Re\,tr}H^{m-1}E$，二次权用 $\operatorname{tr}H^{m-2}(EE^*+E^*E)$，常数吸收因子。

## 2. 四形状与锚的统一估计

置 $Z=Y_1$，先设 $Z\succ0$。任取 $H_i\in\{Y_1,Y_2,T_1,T_2\}$，写 $D_i=H_i-Z$。由 U39 (2) 和三角，
$$
 \|H_i^s-Z^s\|_2^2+1-\operatorname{tr}H_i^{2s}\lesssim\delta .
$$
因此
$$
 \|D_i\|_p^p+\operatorname{tr}Z^{p-2}D_i^2+
      |\operatorname{tr}Z^{p-1}D_i|\lesssim\delta . \tag{5}
$$
第一项用 (2)；第二项用 $z^{p-2}(x-z)^2\lesssim(x^s-z^s)^2$；第三项用
$|x^p-z^p-p z^{p-1}(x-z)|\lesssim (x^s-z^s)^2$
在两谱基按重叠模方相加，并用归一化差。特别地
$$
 \big|\operatorname{tr}Z^{2\alpha}(H_iH_j-Z^2)\big|\lesssim\delta , \tag{6}
$$
只需展开并用 $\|D_i Z^\alpha\|_2^2\lesssim\delta$。

考虑一个两行、固定有限列数的小实表 $V$，系数有界且 $M=VV^T$ 在正定紧集内。记大块表 $B$ 的每一格是 $V_{ij}$ 乘上述四形状之一，允许各格选择不同，$L=BB^*,\ L_*=M\otimes Z^2,\ U=L^\alpha-L_*^\alpha$。将证
$$
 \begin{aligned}
 \|U\|_q^q+\operatorname{tr}(I\otimes Z^{2-2\alpha})U^2&\lesssim\delta,\\
 \big|\operatorname{tr}Z^2 U_{12}\big|&\lesssim\delta .
 \end{aligned}\tag{7}
$$
先取 $H=\mathcal D(V\otimes Z),\ E=\mathcal D(B)-H$。由 (5)，$\operatorname{tr}|H|^{p-2}E^2+\operatorname{tr}|E|^p\lesssim\delta$；第一项因 $|H|^{p-2}=|\mathcal D(V)|^{p-2}\otimes Z^{p-2}$，第二项用固定格数三角。在 $H+E,H$ 两谱基上用
$(|x|^s-|y|^s)^2\lesssim (|x|^{p-2}+|y|^{p-2})(x-y)^2$
及 (3)，保留左上角，得
$$
 \|L^{s/2}-L_*^{s/2}\|_2^2\lesssim\delta .
$$
再用 (2) 取 $d=s/2,\theta=2\alpha/s$，并逐对谱点用
$y^{1-\alpha}(x^\alpha-y^\alpha)^2\lesssim(x^{s/2}-y^{s/2})^2$
及 $L_*^{1-\alpha}\succeq c(I\otimes Z^{2-2\alpha})$，得 (7) 首行。

为处理一次项，写 $f(x)=x^\alpha$、$\mathcal L=Df(L_*)$。由算子凹性
$J=\mathcal L(L-L_*)-U\succeq0$。因
$$
 0\le y\big(\alpha y^{\alpha-1}(x-y)-x^\alpha+y^\alpha\big)
 \lesssim (x^{s/2}-y^{s/2})^2\qquad(x\ge0,\ y>0),
$$
在 $L,L_*$ 两谱基上展开得 $\operatorname{tr}L_* J\lesssim\delta$，故
$|\operatorname{tr}Z^2 J_{12}|\lesssim\delta$，用 $L_*\succeq c(I\otimes Z^2)$ 和正块矩阵的 Cauchy。另一方面，差商公式给出 $\mathcal L$ 在迹配对下自伴，并且对任意 $2\times2$ 矩阵 $N$，
$$
 \mathcal L(N\otimes Z^2)=Df(M)[N]\otimes Z^{2\alpha}.
$$
因为同一 $Z$ 谱点内的差商按齐次性缩放，异谱点之间的输入为零。取 $N$ 为矩阵单位，用 (6) 控制 $L-L_*$ 逐格乘 $Z^{2\alpha}$ 的迹即得 (7) 次行。以上标量幂的比较均由非负两变量齐次化、比值一处二阶展开和两个端点得到。

## 3. 交叉梯度的两个同时估计

对 $0\le u\le\epsilon$ 引入
$$
 P_u=\begin{pmatrix}a_1&u\sqrt{a_1a_2}\\u\sqrt{a_1a_2}&a_2\end{pmatrix},
 \qquad A_u=\operatorname{diag}(T_1,T_2)(P_u\otimes I)\operatorname{diag}(T_1,T_2),
$$
$$
 C_u=[(A_u+RR^*)^\alpha-A_u^\alpha]_{12},\qquad
 c_u=[(P_u+rr^T)^\alpha-P_u^\alpha]_{12}.
$$
$c_0>0$，因正的 $b_1 b_2$ 乘 $x^\alpha$ 在 $P_0+rr^T$ 两个特征值上的正一阶差商即为 $c_0$。紧性保证缩小 $\epsilon$ 后 $c_u$ 一致离零且正。我们断言
$$
 \boxed{\quad \|C_u\|_q\le c_u+C\delta,\qquad
   |\operatorname{Re\,tr} C_u^*T_1T_2-c_u|\le C\delta .\quad} \tag{8}
$$
事实上，分别用 $V=P_u^{1/2}$ 和 $V=[P_u^{1/2},r]$ 作 (7) 的小表，前两列逐行乘 $T_i$，新增列逐行乘 $Y_i$。两者的大 Gram 正是 $A_u,A_u+RR^*$。于是 $E=C_u-c_u Z^{2\alpha}$ 满足
$$
 \|E\|_q^q+\|Z^{1-\alpha}E\|_2^2+\|E Z^{1-\alpha}\|_2^2+
 |\operatorname{tr}Z^2 E|\lesssim\delta .
$$
在 $c_uZ^{2\alpha}$ 处用 (4) 的一般方阵版，$m=q$，因
$2\alpha(q-1)=2,\ 2\alpha(q-2)=2-2\alpha$，有
$\|C_u\|_q^q\le c_u^q+C\delta$，给出 (8) 首式。次式先用 (6) 和上式的迹项，再将
$T_1T_2-Z^2=(T_1-Z)Z+Z(T_2-Z)+(T_1-Z)(T_2-Z)$
与 $E$ 逐项配对。前两项用
$\|E Z^{1-\alpha}\|_2\|(T_1-Z) Z^\alpha\|_2$
和对应的左乘版本；末项用 $\|E\|_q\|T_1-Z\|_p\|T_2-Z\|_p$，由 $1/q+2/p=1$ 均为 $O(\delta)$。若 $Z$ 奇异，以正定、$p$ 范数一的矩阵逼近并用连续性，(8) 仍成立。

## 4. 在移动切点比较，而非在零交叉处丢掉二阶量

令 $\eta=h/\sqrt{a_1a_2}$。由 $s>1$ 的连续迹导数和 (8)，
$$
 \left|\frac{d}{du}\big(\mathcal F_R(A_u)-\mathcal F_r(P_u)\big)\right|
 =2s\sqrt{a_1a_2}\,|\operatorname{Re\,tr} C_u^* T_1T_2-c_u|
 \ \lesssim\ \delta .
$$
积分并用 U39 (1) 得
$$
 \mathcal F_R(A_\eta)-\mathcal F_r(P_\eta)\le -c_0'\delta+C\eta\delta,\qquad c_0'>0 .
$$
固定 $R$ 时 $\mathcal F_R$ 在正半定锥上凹：它是
$s\int_0^1\operatorname{tr}R^*(A+tRR^*)^\alpha R\,dt$
而 $x^\alpha$ 算子凹。故可在 $A_\eta$ 处对实际 $A=WW^*$ 取凹切，边界点取线段的右导数即可。二者对角块相同，交叉块差为 $K-h T_1T_2$，于是
$$
 \begin{aligned}
 \mathcal F_R(A)-\mathcal F_R(A_\eta)
 &\le 2s\operatorname{Re\,tr} C_\eta^*(K-h T_1T_2)\\
 &\le 2sh(\|C_\eta\|_q-\operatorname{Re\,tr}C_\eta^*T_1T_2)
 \ \lesssim\ h\delta .
 \end{aligned}
$$
第二步只用 $\|K\|_s\le h$；并未假设 $K$ 有整块极分解的统一相位。合并且令 $\epsilon$ 充分小即得 (1)。

**尚未覆盖。** 本稿不能把基表删列后的行余弦门槛去掉，亦未在 $b_i$ 或 $a_i$ 趋零时给出统一半径。没有从小交叉估计推断一般三列或一般两列的解。
