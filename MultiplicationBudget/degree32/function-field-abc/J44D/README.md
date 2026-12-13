# J43/J44：原 B 三个余式约束的 proper 度

[J44V](../J44V/README.md) 的度只解共同商，不能迫出原余式。这里改为先从曲面反求斜率；在一个对**每个 Y 非空**的双叶旗域里，对原 B 的三个余式约束一起算度。直接同伦会在无穷远丢根；度正来自这批穿越，不能删掉。

**结论。** 每个首一中心化 Y 都有一个非空开旗域，在其上每个 \((A,B,c)\) 都有一叶的实相对度为 +2，其零点匹配原 B 的 30 至 7 槽（包含 8，另可用自由 E 读出），只差 **6、5、3**。更一般的逐叶公式见 (3)。这里说度，不说每个靶都有两个不同原像。解族对旗域内紧参数集 proper，能作下一步低余式相对度的底；**没有**证明最后三项同时能配平，更没有把 A、B、C 的度相加。新内容是非紧旗纤维上原方程的全称度，不是又选一个局部可解靶。

## 1　从共同商到原 B 的三维映射

沿 J44V (2)–(7) 的 \(H_0,L,J,H=H_0-W/3,h,\alpha,K_0,Q_*,B_0,C_3,\ell=\mu+\alpha\rho\)。置
\[
 u=2k-A,\quad v=2l-B,\quad n=uX^2,\quad m=vX,\quad
 p=uv,\quad \beta=p/h,\quad \delta=Q_*/h=3(K_0-\alpha^2/4).
\]
本页的额外字母 \(\delta\) 非 J44V 的乘子。取开条件
\[
  h\alpha uv\,l(l-B)\ne0,\qquad \beta>1/2,\qquad\beta\ne2,\qquad \delta>0.     \tag{1}
\]
写
\[
 W=wL+U n+V m,\quad R=U+w,\ S=V+w,\quad
 Q(W)=2p R S-hw^2=h\delta,\quad \sigma=p(R+S)-hw .
\]
每叶以 \((U,V)\in\mathbb R^2\) 全局参数化，叶号 \(e=\operatorname{sgn}R=\operatorname{sgn}S\)。因为 w 的二次式首项 \(2\beta-1\)，判别式除四为
\((\beta^2-\beta/2)(U-V)^2+\beta(U+V)^2/2+(2\beta-1)\delta>0\)，且 \(\sigma/h\) 是半导数，符号 e。这些结论在无穷远除以半径后仍成立，取 \(\delta=0\)、非零方向。

令 \(P=P_0\) 为 J44V (4) 不加斜率的势，\(P'_a\) 指环境空间中沿 a 微分。由 \(\sigma\ne0\)，每个 W **唯一**确定使其成为驻点的斜率 \(t=xn+ym\)：
\[
 \lambda=P'_L/(2\sigma),\quad
 x=3(P'_m-2\lambda p R)/(\alpha p),\qquad
 y=3(P'_n-2\lambda p S)/(\alpha p).
\]
确因 \(C_3(L,W,n)=pS,\ C_3(L,W,m)=pR,\ B_0(n,m)=p\)。记
\[
 Z=\tfrac{w}{6}((2R-w)n+(2S-w)m),\quad b=t+Z=b_n n+b_m m,\quad
 d=\operatorname{res}\frac{Y}{HJ+b}\big/(\alpha h),\quad T=HJ+b+sJ+d .
\]
于是 \(R_T=Y\bmod T\) 的 11 槽为零，J44V (7) 的完整商成立。记
\[
 G_f=\operatorname{res}(Y f/T),\qquad
 F=(G_J,G_n,G_m): (U,V,s)\longmapsto
 ((R_T)_7-A(R_T)_9-B(R_T)_{10},\,u(R_T)_9,\,v(R_T)_{10}).             \tag{2}
\]

**定理。** 在 (1) 内两叶上 F 分别 proper，紧参数族上一致。按 (2) 的顺序定向，置 \(c_n=-l u^3,\ c_m=v^3\)，则
\[
 \boxed{\deg F_e=-\operatorname{sgn}(\alpha h)
       \big({\bf1}_{\,e p c_n<0}+{\bf1}_{\,e p c_m<0}\big).}              \tag{3}
\]
所以至少一叶的度非零，两叶的绝对值之和恒为 2。调 Y 的 10、9、7 槽不动以上形状函数，只给 F 加相应的常向量。归零后，在 (7) 读出 \((R_T)_8 D+E\)，残差就是
\[
      \eta=\big((R_T)_6-A(R_T)_8,\ (R_T)_5-B(R_T)_8,\ (R_T)_3-\chi(R_T)_8\big).   \tag{4}
\]
对有序正规式这是直接回代；回到实际门的额外一般守卫沿 J44V §5，不把特殊靶的图像闭包等同于逐靶取逆。

**可选旗。** 按 \(Y_j\mapsto z^{j-32}Y_j\)、X 权一，取 \(u=-z^2,v=z^3\)，即 \(A=(Y_{30}-u)/4,\ B=(Y_{29}-v)/4\)。归一化极限是 \(X^{32}\)、\(A=1/4,\ B=-1/4,\ k=-3/8,\ l=3/8\)。按 J44V (2) 计算得到
\[
 \lim(h/z^5,a/z^4,K_0/z^8)=(-5/8,\ 19/128,\ 1297/245760),\quad a=c+\alpha/2 .
\]
取 \(c=a-1\)，即 \(\alpha=2\)。充分大 z 时 (1) 成立，\(\beta\to8/5\)，两项在正叶同时激活，度 +2；条件皆开。

## 2　精确同伦

记 \(R_j(f)=\operatorname{res}(Yf/(HJ)^j)\)，\(x'=x-\alpha U/3-\ell(m)/(2p)\)，\(y'=y-\alpha V/3-\ell(n)/(2p)\)，撇仅表示校正。直接展开：
\[
\begin{aligned}
 \alpha h d&=R_1(1)-\ell(b)-2\alpha B_0(W,b)/3+2p x y-B_0(Z,Z),\\
 G_J&=\sigma s^2+[2p(S b_n+R b_m)-R_2(J^2)]s
            +2p(w+\alpha)b_n b_m-R_2(J b)+R_1(J),\\
 G_n&=2p d y'+c_n x^2+p S s^2+L_n,\\
 L_n&=R_1(n)-R_2(nb)+R_3(nb^2)-c_n x^2
             +s[2p(\alpha+w)b_m-R_2(Jn)] .
\end{aligned}                                                          \tag{5}
\]
交换 \(n,m;\ R,S;\ U,V;\ x,y\) 即 \(G_m,L_m\)。例如 \(R_2(J)=0\)，
\(R_3(Jne)=\alpha B_0(n,e)+C_3(W,n,e)\) 对 \(e\in E_2\)，
\(C_3(W,n,n)=0,\ C_3(W,n,m)=pw\)，且 \(R_3(nef)=\operatorname{res}(nef/J)\) 对 \(e,f\in E_2\)，故 \(R_3(n^3)=c_n\)。其余用 J44V 的展开；特别 \(B_0(b,b)-C_3(W,W,b)/3=2p x y-B_0(Z,Z)\)。

保留 \(G_J\)，将后两项改成
\[
 G_n^\epsilon=2p d y'+c_n x^2+\epsilon(p S s^2+L_n),\qquad
 G_m^\epsilon=2p d x'+c_m y^2+\epsilon(p R s^2+L_m),
 \quad 0\le\epsilon\le1.                                                \tag{6}
\]
在 \(\epsilon=0\)，后两项不含 s，第一项可对其二次顶点反射 s，反射反向，故一旦 proper，度必为零。接下来证明任意有界输出的外逃序列只能有 \(\epsilon\to0^+\)，且在足够大侧面上能精确数出穿越。

## 3　穷尽无穷远尺度

令 \(r=(U^2+V^2)^{1/2}\)。若 r 有界，则 \(\sigma\) 离零，\(G_J\) 有界迫 s 有界。下设 \(r\to\infty\)，取方向收敛子列。估计允许参数在 (1) 的任意紧集内收敛，允许三项输出有界，不需恰好为零。

主部来自 J44V §4：
\[
 P_4=\tfrac2{81}w^2 Q-\tfrac{5p}{162} w^2(2R-w)(2S-w),\qquad
 P_3=\tfrac1{27}\operatorname{res}\frac{W^3(L+c+2\alpha)}{H_0}
                         -\tfrac\alpha3 B_0(W,Z).                     \tag{7}
\]
估计 \(R_j(f)\) 的规则：分子附加因子 f 固定时，权预算为 \(33+\deg f-12j\)。每个 W 的 w、R、S 项分别至少耗 \(4,8-\deg n,8-\deg m\)，若按最低消耗仅剩一单位则该项为零（所用 f 缺次高项，逆级数也无一次降幂）。下文按交换后的实际 n,m 次数分别用此规则。

### 3.1　斜向：\(w/r\) 的极限非零

帽号记 \(W/r\) 的极限及 \((\widehat x,\widehat y)=\lim (x,y)/r^3\)。它们来自 (7) 的四次部在零锥上限制后的 \((V,U)\) 偏导乘 \(3/(\alpha p)\)。两者不同时零：锥上 w 非零时，(7) 的两个线性括号给互异的简单零，因 \(\beta\ne2\)；若梯度零，Euler 公式先迫四次部为零。

有 \(b=O(r^3),\ R_2(J^2),R_2(J n),R_2(J m)=O(r^3)\)，且 \(R_1(J),R_1(n),R_1(m)=O(r^5)\)。故 (5) 迫 \(s=O(r^3)\)。若 \(\widehat x\widehat y\ne0\)，则 \(d\sim 2p x y/(\alpha h)\)，(6) 中九次项不可能由至多七次项抵消。以下取 \(\widehat x\ne0,\widehat y=0\)，另一种交换。

\(G_m^\epsilon\) 有界先给 \(d=O(r^4)\)，再由 (5) 得 \(y=O(r)\)，故 \(b_m=O(r^2)\)。\(G_J\) 的一次系数渐近 \(2p S x\)，常数项 \(O(r^6)\)，所以或者 \(s=O(r^2)\)，或者
\[
 s/r^3\longrightarrow z=-2p\widehat S\widehat x/\widehat\sigma\ne0 .
\]
小支有 \(G_n^\epsilon\sim c_n x^2\)，不可能。大支中 \(d y'=O(r^5)\)，\(R_2(nb)=O(r^5)\)，\(R_3(nb^2)-c_n x^2=O(r^5)\)，s 的线性项 \(O(r^6)\)。故
\[
 G_n^\epsilon=c_n x^2+\epsilon p S s^2+o(r^6+\epsilon r^7).
\]
只能有 \(\epsilon r\to-c_n\widehat x^2/(p\widehat S z^2)>0\)，恰需 \(e p c_n<0\)。

### 3.2　轴向第一层：\(N=|R|\to\infty,\ |w|=O(\sqrt N)\)

若 \(w/r\to0\)，锥关系给一条轴，交换后可设 \(N\asymp r,\ S=(w^2+\delta)/(2\beta R)\)。第一层 \(S=O(1)\)。将 \(P_3\) 用 R,S,w 展开，记 \(R^3,R^2w\) 的系数为 \(\rho_0,\psi\)：
\[
\begin{array}{c|cc}
 n & \rho_0 & \psi\\\hline
 uX^2 &u^3(l-B)/27 &-u^2h/9\\
 vX &v^3/27 &0 .
\end{array}                                                            \tag{8}
\]
例如 \(9\psi=\operatorname{res}(n^2(L-n-m)L/H_0)\)。由 (7)，以 \(\partial_L=\partial_R+\partial_S+\partial_w\) 作环境微分，得
\[
 y=\tfrac{9\rho_0}{\alpha p}R^2+o(N^2),\qquad
 x=-\tfrac3{\alpha p}\left[(3\rho_0+\psi)R^2+\tfrac{5p}{27}Rw^2\right]+o(N^2).
                                                                         \tag{9}
\]
对 \(i,j\in\{n,m\}\)，预算给
\[
 R_1(1)=O(N^3),\ R_1(J)=O(N^4),\ R_1(i)=O(N^{7/2}),\
 R_2(J^2)=O(N^{5/2}),\
 R_2(Ji),R_2(ij)=O(N^2),\quad R_2(m^2)=O(N^{3/2}).
\]
最后一项需配对实际次数：\(\deg m=1\) 时预算 11，两个 \(Rn\) 需 12；\(\deg m=2\) 时预算 13，两个 \(Rn\) 需 14。

于是 \(G_J\) 迫 \(s=O(N^2)\)。\(y'\asymp N^2\)（按绝对值），\(G_n^\epsilon\) 中除 \(d y'\) 皆 \(O(N^{9/2})\)，故 \(d=O(N^{5/2})\)，进而 \(x=O(N)\)（d 中除 xy 外皆 \(O(N^3)\)）。现有 \(b_n=O(N^{3/2}),\ b_m=y+O(N)\)。\(G_J\) 常数项 \(O(N^4)\)，一次项渐近 \(2p R y\)，所以小支 \(s=O(N)\) 或大支 \(s\sim-2y\)。此时 \(d x'=O(N^{7/2})\)，且 \(R_2(m b)=O(N^{7/2})\)，故
\[
 G_m^\epsilon=c_m y^2+\epsilon p R s^2+O(N^{7/2})+O(\epsilon N^4).
\]
小支（其中最后的 s 一次项实际 \(O(N^3)\)）不可能；大支仅在
\(\epsilon N\to-c_m/(4p e)>0\) 时可能。另须 (9) 中 x 的首项为零。

### 3.3　轴向第二层：\(\sqrt N\ll |w|\ll N\)（两个比值均严格趋零）

置 \(a_1=|w|,\ M=\max(N^2,a_1^3),\ X_1=N a_1^2\)，则 \(M=o(X_1)\)。直接对 (7) 求导得
\[
 x\sim -\tfrac5{9\alpha} R w^2,\qquad
 y=\tfrac5{27\alpha}w^3+\tfrac{9\rho_0}{\alpha p}R^2+o(M).
\]
具体 \(\partial_R P_4=p w^2(-6 S+5w)/81\)，\(\partial_S P_4\) 交换；\(\partial_w P_4\sim5p Rw^2/27\)，而 \(S\partial_L P/\sigma=O(|S|w^2)=o(a_1^3)\)。故 \(b_n=O(X_1), b_m=O(M)\)。

预算在此给
\[
 R_1(1)=O(NM),\quad R_1(J)=O(M^2),\quad
 R_1(i)=O(M X_1),\quad R_2(J^2)=O(NM),\
 R_2(Ji)=O(X_1),\quad R_2(ij)=O(M).
\]
第一项预算 21 中 \(a_1^5\)、\(N^2 a_1^2\) 都因单缺口或超限消失；第二项至多是
\(O(a_1^6+N a_1^4+N^2 a_1^3+N^3 a_1+N^4)\)。
\(G_J\) 一次系数 \(O(NM)\)，常数 \(O(NM^2)\)，用 \(X_1^2\le NM^2\)；故 \(s=O(M)\)。由 \(G_m^\epsilon\) 中除 \(d x'\) 皆 \(O(N M X_1)\) 得 \(d=O(NM)\)。在 d 的展开里 \(B_0(W,b)=p(Ub_m+Vb_n)=O(NM)\)，\(B_0(Z,Z)=O(Na_1^3)\)，故 \(y=O(M/a_1^2)=o(M)\)。

只能有 \(w^3/R^2\to -243\rho_0/(5p)\ne0\)。置 \(z=N^{1/3}\)，则
\[
 w=O(z^2),\quad S=O(z),\quad |x|\asymp z^7,\quad y=O(z^2),\quad
 b_m=O(z^4),\quad d=O(z^9).
\]
每单位权预算至多值半个 z 次，故 \(R_2(Ji)=O(z^7),R_2(J^2)=O(z^8)\)。\(G_J\) 一次系数 \(O(z^8)\)，常数 \(O(z^{14})\)，给 \(s=O(z^{11/2})\)。在 \(G_n^\epsilon\) 中，\(d y'=O(z^{11}),\ R_1(n)=O(z^{11}),\ R_2(nb)=O(z^{13})\)，含 s 项 \(O(z^{25/2})\)，其余二次差 \(O(z^{12})\)。从而 \(G_n^\epsilon\sim c_n x^2\ne0\)，排除整个第二层。**若只看普通齐次主部，这一层不会自动排掉。**

三段合起来，固定 \(\epsilon=0\) 或一切 \(\epsilon\) 离零的紧集均得到 proper，且紧参数族上一致。

## 4　只数真正的同伦穿越

取 \(U^2+V^2\le r^2,\ |s|\le M_r\)，\(M_r\) 足够大使两端盖 \(G_J\ne0\)，与 \(\epsilon\) 无关。按 \((U,V,s,\epsilon)\) 定向。边界上的映射到 \(\mathbb R^3\) 总度为零（紧闭三维边界的像避开远点）。故顶面在原 \((U,V,s)\) 取向的度等于底面度加侧面度，侧面取 \((\theta,s,\epsilon)\)，\(\theta=\arg(U+iV)\) 逆时针增加；端盖无贡献。顶底边缘由 proper 对大 r 避零。下面的简单穿越可用侧面 Jacobian 符号计度。

**斜向。** 先数 \(\widehat y=0\)。在锥上取 \(a_2=\widehat R/\widehat w,\ b_2=\widehat S/\widehat w,\ H_2=\beta(a_2+b_2)\)，则 \(2\beta a_2 b_2=1\)，\(H_2\ne1\)。锥上四次部可写
\[
 -5p\,w^3[(2/\beta-3)w-2(U+V)]/162 .
\]
用 \(\partial_U w=-\beta b_2/(H_2-1)\) 及交换式得
\[
 (\widehat x,\widehat y)=\frac{5\widehat w^3}{27\alpha}
 (1-Ka_2,\ 1-Kb_2),\qquad K=3-1/(H_2-1).
\]
置 \(b_2=b_*\)。清分母 \(2b_*(H_2-1)>0\)，第二分量括号的分子为
\[
 f(b_*)=1-5b_*+(2\beta+8)b_*^2-6\beta b_*^3 .
\]
其判别式 \(-8(\beta+8)(4\beta^2-10\beta+7)<0\)，有唯一实根，简单且正。因
\(f(1/\sqrt{2\beta})=2(1-2/\sqrt{2\beta})^2>0\)，根在其右，故 \(1-Ka_2=1-a_2/b_2>0\)。每叶各有一个这样的方向。沿 b 增大，方向角递减，因为 \((a_2-1,b_2-1)\) 与其导数的行列式为 \((1-H_2)/(\beta b_2)<0\)；同时 f 在根处递减。因此
\(\widehat x\,\partial_\theta\widehat y>0\)。

在此方向取 \(s=r^3 z,\ \epsilon=\varepsilon/r\)，按次序用
\[
 G_J/r^7,\quad
 (G_n^\epsilon-y' G_m^\epsilon/x')/r^6,\quad G_m^\epsilon/r^9 .
\]
第二行消掉 d，\(x'/r^3\) 离零。三式对于 \(1/r,\theta,z,\varepsilon\) 在限制点附近实解析：w 由二次式、\(\sigma/r\) 离零，(5) 的各项经所示缩放无负次幂。第三式极限为 \(4p^2\widehat x^2\widehat y/(\alpha h)\)。限制在 \(\widehat y=0\) 后前两式的极限依次为
\[
 \widehat\sigma z^2+2p\widehat S\widehat x z,\qquad
 c_n\widehat x^2+\varepsilon p\widehat S z^2 .
\]
§3.1 已排除 \(z=0\)。于是当且仅当 \(e p c_n<0\) 时，唯一候选有 \(\varepsilon>0\)。相对 \((\theta,z,\varepsilon)\) 的行列式符号为
\[
 \operatorname{sgn}\left[(-2p\widehat S\widehat x)\,(p\widehat S z^2)
             \,\frac{4p^2\widehat x^2\partial_\theta\widehat y}{\alpha h}\right]
       =-\operatorname{sgn}(\alpha h).
\]
故由隐函数定理对一切充分大的 r 各有且仅有一次穿越。交换 n,m 时域的 U,V 和靶的后两项同时交换，符号不变，条件换成 \(e p c_m<0\)。

**轴向。** 暂设 (8) 两行的 \(3\rho_0+\psi\ne0\)。在 R 轴附近令 \(w=\sqrt r\,\xi,\ s=r^2 z,\ \epsilon=\varepsilon/r\)。\(R/r\to e\) 且由
\((R-w)^2+(S-w)^2=r^2,\ S=(w^2+\delta)/(2\beta R)\)
知 \(R/r\) 对 \(r^{-1/2},\xi\) 解析（主元 \(2e\)）。记
\[
 Y_0=9\rho_0/(\alpha p),\quad
 X_0(\xi)=-3[(3\rho_0+\psi)+5p e\xi^2/27]/(\alpha p)
\]
为 \(y/r^2,x/r^2\) 的极限。按次序用
\[
 G_J/r^5,\quad G_n^\epsilon/r^6,\quad
 (G_m^\epsilon-x'G_n^\epsilon/y')/r^4 .
\]
末项消 d，\(y'/r^2\) 离零；§3.2 预算给解析延拓（在未令 \(X_0=0\) 时，\(b_n,b_m=O(r^2)\)，末项内乘 \(\epsilon\) 前的各项至多五次）。第二式极限为 \(4p^2Y_0^2X_0/(\alpha h)\)。在 \(X_0=0\) 时首末极限为
\[
              p e(z^2+2Y_0 z),\qquad c_m Y_0^2+\varepsilon p e z^2.
\]
§3.2 已排除 \(z=0\)。若有允许的实解，则 \(\xi\) 有一对相反的简单实根，另两主元不变，而 \(X_0'\) 变号。角与 \(\xi\) 间的取向在两点一致，因 \(\partial_\xi\theta\sim-e/\sqrt r\)。故两次简单穿越贡献相消。交换轴同理。

这些局部极限没有漏根：若任意大侧面仍有其它零点，抽取 §3 的子列及相应缩放就会落入某个简单零点的唯一邻域。退化的 \(3\rho_0+\psi=0\) 只影响侧面计数，不影响 §3 的顶底一致 proper；可扰动 \(Y_{27}\) 使它非零（\(u(l-B)-h\) 对该槽斜率 \(-1/3\)），再由顶面度的稳定性取回。故 (3) 对全部 (1) 成立。

## 5　剩余义务与复验

对同一 Y，B 的这部分解已经是三旗参数上的 proper 相对族，不需要先挑一个驻点或假定它能单值延拓。例如在正叶度 +2 的连通旗开集，对任意紧子域都可使用上述统一截断，在边界上检验 (4) 与零的分离，另算联立六式的度。**真正困难仍是 (4) 在这批解上的行为。** 本文不给出旗域边缘上的低余式度，不排除其它旗域或 A/C 补偿，也不宣称一个正半径联合空球不存在。沿 [J44G](../J44G/README.md)，如要排除或认证缺口，仍必须在同一目标上保留所有联合分支及逃逸极限。

复跑需相邻 J44V 证书及 python-flint 0.9.0。D 为上游 ebd7f53001554bc0566b20fc881f3adabeaf2797 的 MultiplicationBudget/degree32：
~~~sh
python3 -B verify-middle-degree.py
PYTHONPATH="$D/synthesis:$D/a_exchange/boundary_chart:$PYTHONPATH" python3 -B verify-middle-degree.py --cross
~~~
未特化核验径向主部、轴向系数、角多项式及权预算；有理值用原多项式除法核验 (2)、(5) 和直接 B 读出。度与 proper 为上述经典证明，非 Lean、非数值推断。
