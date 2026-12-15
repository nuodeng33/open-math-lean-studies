# U39：纯基表的全比例精确增量和无维严格形状亏量

**范围。** 这是 [U37](U37-one-mixed-legendre.md) 之外的独立证明。用层积分和惯性代替 U37 §2 的单调性假设，不需 Davis 的 max–min 引理。至多一条混合列的原上界已有 U37 §1 的外部推论；本稿关注更强的**增量和定量亏量**，不主张原上界首创。这里 $2<p<4,\ s=p/2,\ \alpha=s-1$；经典证明，未 Lean。

## 1. 命题

取 $a_i,b_i>0$，$P_0=\operatorname{diag}(a_1,a_2)$，$r=(b_1,b_2)^T$。设同阶复方阵满足
$$
 X_i,Y_i\succeq0,\qquad \|X_i\|_s\le a_i,\qquad \operatorname{tr}Y_i^{2s}=1.
$$
令 $A_0=\operatorname{diag}(X_1,X_2)$，$R=(b_1Y_1;b_2Y_2)$，
$$
 \mathcal F_R(A)=\operatorname{tr}(A+RR^*)^s-\operatorname{tr}A^s,\qquad
 d_i=1-a_i^{-1}\operatorname{tr}Y_i^{2\alpha}X_i,\qquad
 \Delta=\|Y_1^s-Y_2^s\|_2^2,\qquad \delta=d_1+d_2+\Delta .
$$
则对某个 $c>0$ 有
$$
 \boxed{\quad \mathcal F_R(A_0)\ \le\ \mathcal F_r(P_0)-c\delta .\quad} \tag{1}
$$
$c$ 在 $p$ 固定、$(a_1,a_2,b_1,b_2)$ 遍历正象限的任一紧集时可统一，与矩阵尺寸和最小非零谱值无关。$a_i$ 是基表行能量的上界，**不是**行长；$b_i$ 是新增列格长。补零为同阶方块、分别用左酉作新增列的极分解，即可容纳原矩形块表。基表只需整行 Gram 为 $A_0$，不要求实际各列都是纯列。

先记 $T_i=(X_i/a_i)^{1/2}$。有
$$
 d_i\gtrsim_s \|T_i^s-Y_i^s\|_2^2+1-\operatorname{tr}T_i^{2s}\ge0. \tag{2}
$$
因为 $d_i$ 是 $(1-\operatorname{tr}T_i^{2s})/s$ 加上两谱基按重叠模方求和的 Young 余差
$$
 \frac{s-1}s y^{2s}+\frac1s x^{2s}-y^{2s-2}x^2\asymp_s (x^s-y^s)^2 ,
$$
其中 $x,y$ 来自 $T_i,Y_i$。齐次化后由比值为一处的二重零点、其余严格正性和两个端点即得。因此 $\delta=0$ 当且仅当 $T_1=T_2=Y_1=Y_2$，这时 (1) 两侧确实相等。

## 2. 对数势的标量配对与非交换损失

设 $h_i(z)=b_i^2/(z+a_i)$，$M_i=h_i(0)$，取 $L=1+\max_i a_i$。在 $0\le x\le M_i$ 定义
$$
 m_i(x)=\frac{x}{b_i^2+(L-a_i)x},\qquad
 \phi_i(0)=0,\qquad
 \phi_i'(x)=\frac{1}{1+x+h_{3-i}(h_i^{-1}(x))},
$$
端点按单侧极限，$x>M_i$ 时两个函数均延为常数。于是
$$
 m_i(h_i(z))=(z+L)^{-1},\qquad
 \sum_i\phi_i(h_i(z))=\log(1+h_1(z)+h_2(z)).
$$
后式由求导和 $z\to\infty$ 处为零得到。对所有 $x,y\ge0$，
$$
 \log(1+x+y)-\phi_1(x)-\phi_2(y)
       \ \gtrsim\ (m_1(x)-m_2(y))^2 .\tag{3}
$$
先把 $x,y$ 分别截在 $M_1,M_2$，只会缩小左侧且不变右侧。置 $u=m_1(x),v=m_2(y)$；左侧作为 $u,v\in[0,1/L]$ 的函数，在对角线上为零且两一阶导数为零，混合二阶导数为
$-(m_1^{-1})'(u)(m_2^{-1})'(v)/(1+x+y)^2$，一致小于某个负常数。由对角线出发两次积分即得 (3)。

对任意正半定 $H_1,H_2$，有
$$
 \operatorname{tr}\log(I+H_1+H_2)-\sum_i\operatorname{tr}\phi_i(H_i)
 \ \gtrsim\ \|m_1(H_1)-m_2(H_2)\|_2^2. \tag{4}
$$
事实上由 Golden–Thompson，
$\operatorname{tr}e^{-u(H_1+H_2)}
 \le\operatorname{tr}e^{-uH_1}e^{-uH_2}$。
代入 $\log(1+x)=\int_0^\infty e^{-u}(1-e^{-ux})\,du/u$，
左侧的对数迹不低于两谱基按重叠模方求和的 $\log(1+x+y)$。逐对用 (3) 即得；这里保留的是实际两谱基的相对位置，而非仅比较排好序的特征值。

## 3. 层积分逐行凸切

令
$$
 H_i(t)=b_i^2Y_i(tI+X_i)^{-1}Y_i,\qquad
 H_i^0(t)=b_i^2Y_i(tI+a_iY_i^2)^{-1}Y_i .
$$
由行列式引理及
$x^s=k_s\int_0^\infty t^{s-1}[x/t-\log(1+x/t)]\,dt,\ k_s>0$，
$$
 \mathcal F_R(A_0)=
 k_s\int_0^\infty t^{s-1}\left[
 \frac{\operatorname{tr}R^*R}{t}-\operatorname{tr}\log(I+H_1(t)+H_2(t))\right]dt .
$$
将对数迹换成 $\sum_i\operatorname{tr}\phi_i(H_i^0(t))$ 得到的积分**恰为** $\mathcal F_r(P_0)$：逐个正谱点 $y$ 换元 $t=y^2z$，用 $\operatorname{tr}Y_i^{2s}=1$ 和第 2 节的标量配对恒等式。零谱点贡献为零；无穷端逐行的 $b_i^2/z-\phi_i(h_i(z))=O(z^{-2})$，零端为 $O(1/z)$，合并后才积分。

固定一行暂省下标。惯性给出
$$
 \#\{\lambda(H(t))>v\}
 =\#\{\lambda(b^2Y^2/v-X)>t\}\qquad (t,v>0),
$$
因为 $Y(tI+X)^{-1}Y$ 与 $(tI+X)^{-1/2}Y^2(tI+X)^{-1/2}$ 同谱。逐层积分得
$$
\begin{aligned}
 I&=\int_0^\infty t^{s-1}\operatorname{tr}\big[\phi(H(t))-\phi(H^0(t))\big]\,dt\\
 &=\frac1s\int_0^M\phi'(v)
 \left[\operatorname{tr}(b^2Y^2/v-X)_+^s-
       \operatorname{tr}\big((b^2/v-a)Y^2\big)_+^s\right]dv .
\end{aligned} \tag{5}
$$
严格地，先各自与 $X=0$ 的情况作差，计数差同号可用 Tonelli；$t\to\infty$ 处两者迹差为 $O(t^{-2})$（有限维、$\phi$ 为 Lipschitz），零端有界。然后相减，未单独积分发散的主项。

在 $B=(b^2/v-a)Y^2\succeq0$ 对凸函数 $\operatorname{tr}(B_+)^s$ 取支撑面，其梯度为 $sB^\alpha$，故
$$
 I\ \ge\ (a-\operatorname{tr}Y^{2\alpha}X)
           \int_0^M\phi'(v)(b^2/v-a)^\alpha\,dv\ \gtrsim\ d_i . \tag{6}
$$
积分正且有限，$\alpha<1$。由 (4)–(6)，标量增量与矩阵增量之差至少为常数乘
$$
 d_1+d_2+
 \int_0^\infty t^{s-1}\|m_1(H_1(t))-m_2(H_2(t))\|_2^2\,dt . \tag{7}
$$

## 4. 从实际 resolvent 回到两条锚形状

记 $G_i(t)=Y_i^2(tI+L Y_i^2)^{-1}=m_i(H_i^0(t))$。我们证明
$$
 \int_0^\infty t^{s-1}\|m_i(H_i(t))-G_i(t)\|_2^2\,dt\ \lesssim\ d_i . \tag{8}
$$
再省下标。先不截断 $m$，写 $g(x)=x/(b^2+(L-a)x)$。则
$$
 g(H(t))=Y(tI+X+(L-a)Y^2)^{-1}Y .
$$
这是推移恒等式 $B^*(I+cBB^*)^{-1}B=B^*B(I+cB^*B)^{-1}$。因为 $m=\min(g,1/L)$ 且 $G=g(H^0)\le I/L$，在两谱基上展开平方，截断不增 Hilbert–Schmidt 距离。置 $E=tI+X+(L-a)Y^2$，则
$$
 g(H(t))-G(t)=Y E^{-1}(aY^2-X)(tI+L Y^2)^{-1}Y,\qquad
 E^{-1}Y^2 E^{-1}\preceq (L-a)^{-1}(tI+X)^{-1}.
$$
因此 (8) 的左侧至多为常数乘 $X,Y$ 两谱基按重叠模方求和的
$$
 (a y^2-x)^2 y^2\int_0^\infty
       \frac{t^{s-1}\,dt}{(t+x)(t+L y^2)^2}
 \ \lesssim\
 (a y^2-x)^2 \frac{y^{2s-2}}{x+y^2}
 \ \lesssim\ \big((x/a)^{s/2}-y^s\big)^2 .
$$
这里 $x$ 是 $X$ 而非 $T$ 的谱点。$y=0$ 时直接取零；$y>0$ 时令 $t=y^2u$，分别用 $u+x/y^2\ge u$ 和 $\ge x/y^2$，两积分靠 $1<s<2$ 收敛。末步由齐次比值判别。用 (2) 即得 (8)。

最后
$$
 \int_0^\infty t^{s-1}\|G_1(t)-G_2(t)\|_2^2\,dt\ \gtrsim\ \Delta .
$$
逐对谱点取 $m=\max(y_1^2,y_2^2)>0$，只积分 $m\le t\le2m$，被积的标量差绝对值至少是常数乘 $|y_1^2-y_2^2|/m$，得下界 $\gtrsim (y_1^s-y_2^s)^2$；$m=0$ 无贡献。与 (8) 及平方三角不等式合用，(7) 控制整个 $\delta$，证毕。

**边界。** (1) 的常数未宣称在参数趋零或无穷时一致。非零交叉基表另需处理，不由 (1) 直接推出。若 $2<p<4$ 下只求至多一条混合列的原上界，合并纯轴后应用 (1) 再用逐行三角即可，缺格边界由连续性得到。
