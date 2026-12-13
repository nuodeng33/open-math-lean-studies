# J43/J44：共同商的全域相对度与 B/C 同靶补偿

这里不用某条局部逆扩坐标。原 B 和 C 的**同一目标**可先用一个四次势的受限驻点求共同商，再检验同一余式。在非紧实二次曲面上，商这一步是 proper 的**驻点关联投影**，对每个倾斜右端的总指标均非零：双叶的每片 −1，单叶总计 −4。这不是原 B 映射的拓扑度，也没有把两个次序相加。

具体说，对任意首一中心化 Y 和下文任意允许的 \(A,B,c\)，两个自由斜率可以**同时任意指定**。每个允许的二次曲面分量上必有实驻点。它们给出匹配到第 11 槽（含）的正规式；剩下一条自由直线参数 s 上有同一个余式 \(R_s\) 和商尾 \(V_s\)。在同一选择上，
\[
\begin{array}{ll}
 B: & R_s\in E+\mathbb R D,\\
 C: & (V_s)_{>0}=0,\quad
 R_s\in E+D\langle1,X,X^2\rangle+\mathbb R(T_s-DJ).
\end{array}                                                               \tag{1}
\]
所以 C 是在商尾三个正次系数都消失时，给 B 的一维余式许可增加三列。**不意味着 C 会在每一个 B 失败点补偿。** 给出这一关联全部实支及其非零度，是为了用同一个空间检验开缺口；还未证明 (1) 必有一项可行或给出与 A 同时失效的目标。

## 1　坐标及陈述

沿 [J44F](../J44F/README.md) 和 [J44G](../J44G/README.md)。\(E=\langle1,X,X^2,X^4\rangle,\ E_+=\langle X^4,X^2,X\rangle,\ E_2=\langle X^2,X\rangle\)。所有乘积先在原环做；\(\operatorname{res}\) 为无穷远展开的 \(X^{-1}\) 系数，\([\,]_+\) 为含常数的多项式部。给 Y 首项 \(X^{32}\)，31 槽零，低 E 槽任意。取实数 \(A,B,c\)，置
\[
 k=(Y_{30}-3A)/2,\quad l=(Y_{29}-3B)/2,\quad
 \chi=(5AB-A Y_{29}-B Y_{30})/2+Y_{27}/3-Y_{30}Y_{29}/6,
 \quad L=X^4+kX^2+lX,\quad J=L+c .
\]
令 \(H_b=X^8+AX^6+BX^5+\chi X^3\)，\(h=\operatorname{res}(H_b/L)=\chi-Al-Bk+2kl\ne0\)。
有唯一 \(\alpha\) 及 \(H_0\in H_b+E_+\) 满足
\[
 Y=H_0^3 J(J+\alpha)+\Delta,\qquad \deg\Delta\le24,\quad\Delta_{23}=0.       \tag{2}
\]
实作 \(\alpha=\operatorname{res}\big(Y/(H_bJ)^2\big)/h\)，再比 28、26、25 槽顺次定 \(H_0\) 的 4、2、1 槽（主元 3）。30、29、27 槽由定义匹配。对 \(H\in H_b+E_+\)，\(Y/(H^3J^2)=1+O(X^{-4})\) 缺负五次项，故 \(\operatorname{res}(Y/(H J)^2)\) 对 H 的三方向导数全零。又 \(\operatorname{res}(H/J)=h\)，故剩余 23 槽也为零。换 c 时 \(a=c+\alpha/2\) 和 \(H_0\) 不变（\(J(J+\alpha)=(L+a)^2-(c-a)^2\)）。

定义
\[
 B_0(u,v)=\operatorname{res}\frac{uv}{L},\qquad
 C_3(u,v,w)=\operatorname{res}\frac{uvw}{H_0},\qquad
 B_L(u,v)=C_3(L,u,v),\quad Q(W)=B_L(W,W).
\]
\(B_0\) 在 E 上核为 \(\langle1,L\rangle\)，在 \(E_2\) 上为交换矩阵。\(W=wX^4+xX^2+yX\) 时
\[
 \bar x=x-(A-k)w,\quad\bar y=y-(B-l)w,\qquad Q=2\bar x\bar y-hw^2 .
\]
再置
\[
 \rho(u)=\operatorname{res}\frac{H_0 u}{J},\qquad
 \mu(u)=\operatorname{res}\frac{Y u}{(H_0J)^2}-\alpha\rho(u),\qquad
 Q_*=-3\mu(L),\quad \Sigma=\{W\in E_+: Q(W)=Q_*\}.
\]
\(\mu(1)=0\)。按 (2)，\(\mu(L)=\operatorname{res}\Delta/(H_0^2 L)\)（指整个分式取留数），即
\[
 \mu(L)=h((c-a)^2-K_0),\qquad
 K_0=-\operatorname{res}\left(\frac{Y-H_0^3(L+a)^2}{H_0^2 L}\right)/h.
\]
所以这里保留了 J44G 的同一 Lorentz 曲面，两个有序选择由 c 表示。取
\[
  \alpha h Q_*\,u_0 v_0(2h-u_0v_0)(l-B)\ne0,\qquad u_0=2k-A,\quad v_0=2l-B.    \tag{3}
\]
每个 Y 均可选：h 和 \(2h-u_0v_0=2\chi-AB\) 的 \(AB\) 系数为 10、4，另三项是非零一次式，之后 c 仅需避有限值。特别 \(|c|\) 足够大可取单叶。

给任意 \(t\in E_2\)，置
\[
 \begin{split}
 r&=2wx-Aw^2,\qquad b=2wy-Bw^2,\qquad Z=(r X^2+b X)/6,\\
 F(W)&=\operatorname{res}\frac{Y}{(H_0-W/3)J}+\frac{\alpha}{27} C_3(W,W,W),\\
 P_t(W)&=F(W)-\mu(Z)-\frac{\alpha}{3}B_0(W,Z)-B_0(Z,Z)
                     -\frac{\alpha}{3}B_0(W,t).
 \end{split}                                                              \tag{4}
\]
这里 \(r=C_3(W,W,X), b=C_3(W,W,X^2)\)，故 \(B_0(Z,e)=C_3(W,W,e)/6\) 对 \(e\in E_2\)。**第一步仅求 \(d_\Sigma P_t=0\)**，实解对每个 t 存在，指标及其一致紧性见 §4。

## 2　为何这个势精确给出共同商

令 \(H=H_0-W/3,\ D_*=H_0+2W/3=H+W,\ T=HJ+v,\ v\in E\)。先视 \(W,v\) 为七个独立坐标。记
\[
 \begin{split}
 \tau(u)&=B_0(v,u)-C_3(W,W,u)/6 \quad (u\in E_+),\\
 \mathcal J&=\operatorname{res}(Y/T)+\alpha\rho(v)
           +\tfrac\alpha3 B_0(W,v)+\tfrac\alpha{27}C_3(W,W,W).
 \end{split}
\]
固定 \(\tau|_{E_2}=B_0(t,\cdot)\)，\(\tau(L)=-Q_*/6\) 等价于
\[
        W\in\Sigma,\qquad v=t+Z+sJ+d,\qquad s,d\in\mathbb R .
\]
约束秩为三：v 的两方向给 \(B_0|_{E_2}\)，另一条用 \(dQ\ne0\)。更一般按这个 v 展开、不先令 \(Q=Q_*\)，有
\[
 \mathcal J=P_t(W)+B_0(t,t)-\mu(t)-s(\mu(L)+Q(W)/3).                    \tag{5}
\]
由此约束驻点恰为 (4) 驻点配任意 s,d，且有唯一乘子 \(\delta\in E_+\) 使
\(d(\mathcal J+\tau(\delta))=0\)（取微分时固定 \(\delta\)）。由 (5) 知 \(\delta(s,d)=\delta(0,0)-2s L\)。

**两条展开的核查。** 先展开 \(1/T\) 到 v 的二次，再把 \(1/H\) 按 W 展开，有
\[
 \operatorname{res}\frac YT=
 \operatorname{res}\frac{Y}{HJ}-\mu(v)-\alpha\rho(v)
 -\tfrac{2\alpha}3B_0(W,v)-\tfrac13 C_3(W,W,v)+B_0(v,v).
\]
例如 \(\operatorname{res}(Yv^2/(H J)^3)=B_0(v,v)\)，因为 \(Y/(H J)^3=1/J+O(X^{-8})\) 且差缺负九次项。\(Y v/(H^2 J^2)\) 以 H 展开的一、二次 W 项分别取到 \((2\alpha/3)B_0(W,v), C_3(W,W,v)/3\)，更高首次数至多零且缺负一次项。这给 (5)。

对任意固定 \(\delta\)，令 \(e=\delta-4\alpha W/3\)。核心微分恒等式是
\[
 \boxed{d(\mathcal J+\tau(\delta))
     =-\operatorname{res}\frac{Y\,dT}{T^2}
      +\operatorname{res}\frac{(\alpha D_*^2+D_* e)dT}{T}.}              \tag{6}
\]
具体在 \(dT=dv-J\,dW/3\) 两组逐项使用
\[
 \begin{aligned}
 \operatorname{res}(D_*^2 dv/T)&=\rho(dv)+\tfrac53 B_0(W,dv),&
 \operatorname{res}(D_* e\,dv/T)&=B_0(e,dv),\\
 \operatorname{res}(D_*^2 J\,dW/T)&=C_3(W,W,dW)-B_0(v,dW),&
 \operatorname{res}(D_* e J\,dW/T)&=C_3(W,e,dW).
 \end{aligned}
\]
这些由 \(D_*=H+W,\ T=HJ+v\) 一次除法即得；三个 E 因子的积除 H 与除 \(H_0\) 留数相同，因差的最高次至多零且缺负一次项。代回后 \(dW\) 上的三次型贡献为
\(\alpha C_3(W,W,dW)/9-C_3(W,\delta,dW)/3\)，这解释了修正系数 \(4/3\)，不是对任意原坐标擅称梯度。

**回读。** 取
\[
 \begin{split}
 \gamma&=[Y/T^2-D_*-(\alpha D_*^2+D_* e)/T]_+,\qquad D=D_*+\gamma,\\
 U&=[Y/T]_+-D(T+\alpha D+e).
 \end{split}
\]
\(\gamma\) 只是常数，因为 \(Y/T^2\) 的正次部分是 \(D_*+\alpha[H_0/J]_+\) 的正次部分，\([D_*^2/T]_+\) 与 \([H_0/J]_+\) 只差常数，且 \(D_*e/T\) 次数至多零。改变 \(D_*\) 常数不改 (6)，因 \(\operatorname{res}(D_*dT/T)=0\) 且 \(\operatorname{res}(e\,dT/T)=0\)。从而 \(\deg U\le11\)，(6) 恰为 \(-\operatorname{res}(U\,dT/T)\)。模 T 的留数配对非退化（按幂基反三角且反对角为一）。七个方向
\(E+J E_+\) 线性独立：按 \((6,5,3)\) 扣除八次代表的矩阵行列式为 \(-h\)。它们的正交补正好 \(E+\langle D\rangle\)，包含性由上两条零留数、维数由 \(12-7=5\)。故驻点等价于
\[
          U=e_0D+V,\quad e_0=U_8,\quad V\in E,
 \qquad Y=D T(T+\alpha D+e+e_0)+V T+R,\quad R=Y\bmod T .                 \tag{7}
\]
反向若原商有这种形状，D 的常数必为上式 \(\gamma\)，再由 (6) 得驻点；沿 \(dv=J\) 微分即 \(Q=Q_*\)。所以此处没有删去任何一个满足 (3) 的商解。

## 3　共同余式、C 的补偿位置与真正剩余条件

在 (5) 驻点上
\[
 \partial_d\operatorname{res}(Y/T)=-\alpha h,\qquad
 \partial_s\operatorname{res}(Y/T)=-\mu(L)-Q/3=0 .
\]
因而在 (7) 中取 \(d=\operatorname{res}(Y/(HJ+t+Z))/(\alpha h)\)，便对每个 s 都有 \(R_{11}=0\)。此时 D 也不随 s 变：\(T\mapsto T+sJ\) 使 \([Y/T^2]_+\) 仅改变常数 \(-2s\)，而 \(e\mapsto e-2sL\) 在 \([D_*e/T]_+\) 给相同变化。写 \(T_s,V_s,R_s\) 表示所得各项。

**原图双向。** B 即 (7) 附加 \(R_s\in E+\langle D\rangle\)，对应第一个末十二次因子 \(T_s\)，另一因子 \(T_s+\alpha D+e+e_0\)。C 可写作
\[
              Y=D T T'+D(\kappa D+v')+\beta T\pmod E,
       \quad T'-T=\alpha D+e'\ ,\quad e',v'\in E .
\]
把平均十二次读出换成 T 时，多出的 D 与 E 项分别由 \(Dv'\) 和 E 吸收。因 \(\alpha\ne0\)，平移 \(T\mapsto T+\kappa/\alpha,\ T'\mapsto T'-\kappa/\alpha\) 可吸收 \(\kappa D^2\)，余下仍是 \(D E+\beta T+E\)。这些项最高 12 次且缺 11 次，故在 (7) 的 V 为常数。反过来用 \(T_s-DJ\) 的次数至多 8，消 12 槽正好得到 (1) 的第二行，整行每一项都可按 C 读出。这里没有把 C 拿来补任意 B 壁。

对任一上述原图，D 与 \(H_b\) 相差 E，\(T_{10}=A+k,\ T_9=B+l,\ T_7=\chi+Al+Bk\)。由 \(E+L E+\langle H_b\rangle=V_8\) 且 \(h\ne0\)，唯一写成 \(T=HJ+v\)，\(H\in H_b+E_+\)。先比 Y 的 30、29、27 槽给出 \(k,l,\chi\)，由 \(\operatorname{res}Y/T^2=\alpha h\) 给 \(\alpha\)；正次的八次式 D 必为 \(D_*\)，因 (2) 和
\([Y/T^2]_+\) 的正次为 \(D_*+\alpha[H_0/J]_+\) 的正次，而原图表示为 \(D+\alpha[D^2/T]_+\) 的正次，两处四次商正次相同。随后 (6)–(7) 回到同一驻点条件。反向这一旗正满足两原图的有序正规式。因此对满足 (3) 的完整有序图是等价，不预设柱秩、根简单或 \(\sigma=B_L(W,L)\ne0\)。

**剩余三个最高测试的几何。** 记 \(v=t+Z+sJ+d\)。B 还要求 \(\operatorname{res}(Y\,u/T_s)=0\) 对 \(u\in E_+\)，这依次是 10、9、7 槽的三角测试。实际上对全部 \(u\in E\)，这是关于 s 的至多二次式，其二次项为
\[
 \operatorname{res}(YJ^2 u/T_0^3)=B_L(W,u).
\]
因为 \(Y/(H^3 J)=J+\alpha+WJ/H_0+O(X^{-4})\)，这里差项缺负五次，换到 \(T_0=HJ+t+Z+d\) 也不改留数（修正乘 u 最高至多零且缺负一次）。对 \(u=J\) 有更直接的恒等式
\[
 \operatorname{res}(YJ/T_s)=\operatorname{res}(Y/H)-\operatorname{res}(Yv/(H^2 J))
                      +\alpha B_0(v,v)+C_3(W,v,v).
\]
这些式子由几何级数展开，三次以上项最高至多零且缺负一次。故整个三维二次首向量是曲面法线 \(dQ_W/2\)，由 (3) 不为零，即使某一分量 \(\sigma\) 消失亦然。这仅使所需三项同时有界时 s 在**紧的**形状与斜率族上有界。

## 4　全体右端的 proper 相对度

这里证明一个与余式是否成功无关的全称引理，因而反例不能靠找一个失败的高位实分支得出。

**定理。** 在 (3) 下，\(\{(Y,A,B,c,t,W): W\in\Sigma,\ d_\Sigma P_t(W)=0\}\) 到允许参数 \((Y,A,B,c,t)\) 的投影是 proper（任何紧参数集的全部驻点共同有界）。若 \(Q_*/h>0\)，驻点在双叶每片的总指标为 −1；若 \(Q_*/h<0\)，在单叶总指标为 −4。指标指大截断上梯度的 Brouwer 度；若全是非退化临界点，单叶至少四个，双叶每片至少一个。任意多重临界也不影响非空。**不用**无界原图赋予全局度。

**无穷远主部。** 按 \(W\) 的普通次数，(4) 至多四次；\(F\) 的五次项留数为零，因展开 \(1/H=(1/H_0)\sum_{j\ge0}(W/(3H_0))^j\) 到 j=5 时最高次数为零且缺负一次，更后项不贡献。四次齐次部是
\[
 (P_t)_4=\tfrac1{81}\operatorname{res}(W^4L/H_0^2)-\tfrac1{18}r b
        =\tfrac2{81}w^2 Q-\tfrac5{162}r b .
\]
写 \(W^2=w^2 H_0+R_6\)，其余式最高两项 \(rX^6+bX^5\)，则 \(\operatorname{res}(R_6^2 L/H_0^2)=2rb\)，给出后一等式。\(w=0\) 时 Z 为零，故三次齐次部在两条轴分别为
\[
          (P_t)_3(xX^2)=(l-B)x^3/27,\qquad (P_t)_3(yX)=y^3/27.              \tag{8}
\]
确因 F 的三次部为 \(\operatorname{res}(W^3(L+c+2\alpha)/H_0)/27\)。两个外泄系数都受 (3) 保护。

置 \(\bar x=\xi+\eta,\ \bar y=h(\xi-\eta)/2,\ w=\zeta\)，则
\(\xi^2-\eta^2-\zeta^2=Q_*/h\)。双叶每片在 \((\eta,\zeta)=R(\cos\phi,\sin\phi)\) 的外端用 R 为半径；单叶两端用 \(\xi=\pm R,\ (\eta,\zeta)=\sqrt{R^2-Q_*/h}(\cos\phi,\sin\phi)\)。每个端除以 R 后趋于零锥圆
\((\xi,\eta,\zeta)=(\pm1,\cos\phi,\sin\phi)\)，误差 \(O(R^{-2})\)。因此
\[
 R^{-4}P_t=p(\phi)+q(\phi)/R+O(R^{-2})=:f_R(\phi).
\]
p、q 分别是四次、三次齐次部在该圆的值。此展开及对 \(\phi\) 微分、用 \(R\partial_R\) 微分在紧参数族上一致（平方根的解析展开）。在圆上
\[
             p=-\tfrac5{162} w^2(2\bar x-u_0w)(2\bar y-v_0w).
\]
\(w=0\) 的两点各为三重零：其中一个括号有简单零，另一非零；在这两点 q 由 (8) 非零。其余各括号还有一个简单零。确因零锥射影上 \(w\ne0\) 时 \((\bar x/w)(\bar y/w)=h/2\)，各括号各取一值；\(u_0v_0\ne 2h\) 保证不同。每个端的圆恰遍历每个射影方向一次。

**紧性和绕数。** 在 R 足够大时，驻点测试为
\[
 (R^{-3}\partial_R P_t,\ R^{-4}\partial_\phi P_t)
     =(4p+3q/R+O(R^{-2}),\ f_R').
\]
第一分量可直线同伦到 \(4 f_R\) 而始终不同第二分量一起为零。否则极限角须满足 \(p=p'=0\)，即上述三重零；距它的角偏差为 \(\epsilon\)，第二分量为零迫 \(\epsilon^2=O(R^{-1})\)，故 \(p=O(R^{-3/2})\)，第一分量中 \(q/R\) 的系数在 3、4 之间，矛盾。此论证对紧参数族一致：可取收敛子列，三重零的位置 \(w=0\) 固定，首个非零 Taylor 系数一致远离零。驻点方程在 (3) 内闭，故确为 proper。

\(f_R\) 有四个简单零。原两单零各延续一个；每个三重零处代 \(\epsilon=R^{-1/3}z\) 后，\(R f_R\) 在紧 z 上连一阶导数趋于 \(Cz^3+q(\phi_*)\)，\(Cq(\phi_*)\ne0\)。附近所有零由 \(|p|\le O(R^{-1})\) 得 z 有界，故各只留一个简单实零。于是 \((4 f_R,f_R')\) 逆时针沿角参量的绕数为 −2：在正虚轴的两次穿越都向右。

双叶的每一片在平面极坐标下把径向和角向还原为平面梯度，乘正尺度不变度，旋转标架再加 1，故为 −1。单叶用全局柱坐标 \((\xi,\phi)\) 的余标架 \((d\xi,d\phi)\) 计算；正端给 −2，负端的径向反转且边界取向也反转，仍给 −2。两端总和 −4。若没有零点，边界映射可延到截断内部而避开原点，总绕数必为零。证毕。

## 5　终局量词与复验

对一般 Y 可把 (3) 作为两有序原图的源守卫。它们并不恒零：显式 (7) 与 (3) 的形状检验可直接在下附原图有理样本复算，C 先作 §3 常数平移；\(Q_*\ne0\) 等价于这些源上的 \(Q(W)\ne0\)。用 J43 的公共有限 étale 开集再去掉守卫失效源的像闭包，因源维为 27 且每个坏集维数至多 26，此举不影响一般判定。一般靶以外不从本页推测原图闭包与特化是否交换。

**真正未决项。** 在这一共同一般开集，B/C 同时空等价于对**每一个** (3) 的 \(A,B,c\)，**每一对**斜率 t、**全体**上述驻点和**全部** s，(1) 两项都失败。定理保证每一个允许参数确有非零指标的候选族，且没有商驻点在紧参数族中无界漏走；它没有约束参数趋守卫、t 发散、形状无界时的原逆逃逸，也没给余式那一步任何非零度。要用空球或联合极值，仍依 [J44P](../J44P/README.md) 保留真实闭包。A 的 [J44G](../J44G/README.md) 测试须在**同一** Y 另作；没有得出最终 \(d(6)\)。

复验用 python-flint 0.9.0；D 表示固定上游 ebd7f53001554bc0566b20fc881f3adabeaf2797 的 MultiplicationBudget/degree32：
~~~sh
python3 -B verify-saddle.py
PYTHONPATH="$D/synthesis:$D/a_exchange/boundary_chart:$PYTHONPATH" python3 -B verify-saddle.py --cross
~~~
脚本以有理量审计微分、残量平移与两原图回代；主部恒等式用未特化多项式，三次外泄只需在两条轴读，因而该项不需 \(H_0\) 的低 E 系数。一般恒等式、proper 与指标为以上经典证明，非样本推断、非 Lean。
