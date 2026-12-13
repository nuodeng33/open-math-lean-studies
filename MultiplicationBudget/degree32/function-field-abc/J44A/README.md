# J43/J44：A 的全旗临界度、射影斜率与三图共用的紧性边界

这里的“全旗”指**每个满足下列守卫的旗数**，不是所有旗空间已经紧。沿 [J44M](../J44M/README.md) 的共同对数势，改用 \(q,a,b\) 作为 A 的三个旗数。它们是十六次两因子半差的 12 槽及 A 最后四次式 \(e=X^4+aX^2+bX\) 的两个系数，不是八次旗的 A、B。

**终局用的两个结论。**

1. 固定同一目标的四个低槽以外部分及 \(q,a,b\)。在下面开域 (1) 中，能给出**所有四低槽的整条直线族**，包括原旗 A、B、末读出等同时逃逸形成的极限线。在此开域内其关联投影 proper，且其像恰为完整有序 A 的相对闭包。这里**不用删掉**驻点二次曲面坍为锥的事件。斜率极点用一个 \(\mathbb{RP}^1\times\mathbb{RP}^1\) 关联处理，不补任意复点。
2. 曲面光滑时，决定这些线的势在双叶每一片有总指标 −1，单叶为 −4，**与 B/C 共用商的 [J44V §4](../J44V/README.md) 同一个无穷远机制**。每个高目标都能选到两叶均有真实有限 A 线的开旗域。指标不等于四低槽的覆盖度：一个共同缺口仍须避开这些线以及 B/C 的同靶像。没有从任意一条线或驻点数推出联合稠密。

记 \(y=(Y_8,Y_6,Y_5,Y_3)\)，下文先把这四槽都置零，仍写 Y。\(S=[\sqrt Y]_+\)，
\(x=S_{14},y_0=S_{13},z=S_{11},\ R_0=Y-S^2\)。
令
\[
 \begin{aligned}
 d&=x-a,\quad f=y_0-b,\quad g=z-af-bd,\qquad T_0=X^{12}+dX^{10}+fX^9+gX^7,\\
 H&=[T_0^2/S]_+,\quad A_*=H_6=x-2a,\quad B_*=H_5=y_0-2b,\\
 \chi_*&=H_3=z-2ay_0-2bx+6ab,\quad h=\operatorname{res}(H/e)=z-3xb-3y_0a+12ab,\\
 u&=2a-A_*,\quad v=2b-B_*,\quad p=uv .
 \end{aligned}
\]
这里 \(h=h_*\) 是 J44M §5 的跨图量，**不是** J44V 的 \(h\)。守卫为
\[
                         q h u v (b-B_*)(2h-p)\ne0 .                     \tag{1}
\]

## 1　消去两个槽，中心化剩余因子

在 J44M 中取 \(F=M+N\)，用常数自由度令 \(F(0)=0\)。
令 \(T=(F-[Y/F]_+)/(2q)\)。F 与 S 的 12、10、9、7 槽之差恰为 \(q(1,d,f,g)\)，这已包含 J44M (4) 的 11 槽。所余
\[
        J_A=\operatorname{res}(Y/F)=0
\]
等价于
\[
           (R_0)_{15}+q^2\{\operatorname{res}(T_0^2/S)+
                                2\operatorname{res}((T-T_0)/e)\}=0.      \tag{2}
\]
确因 \(Y+q^2T^2=(F-qT)^2+(Y\bmod F)\)，故两倍平方根的留数是 \(J_A\)。改从 \(S^2+R_0+q^2T^2\) 展开，二次修正最高零次且缺负一次，故为 \((R_0)_{15}+q^2\operatorname{res}(T^2/S)\)。\(T-T_0\in V_8\)，\(T_0/S-1/e\) 从负八次起且缺负九次，得 (2)。同时
\[
              T\equiv (F-S)/q-qH/2\pmod E,                            \tag{3}
\]
因为 \(F-qT=(F+[Y/F]_+)/2\) 与 \(S+q^2H/2\) 只差 E。

现在定义中心。置 \(c=S_{12}-ad,\ V=S-T_0(e+c)\)，
\[
 \begin{aligned}
 C&=V_{10}X^6+V_9X^5+(V_7-aV_9-bV_{10})X^3,\\
 m&=-\{(R_0)_{15}/q^2+\operatorname{res}(T_0^2/S)+2\operatorname{res}(C/e)\}/(2h),\\
 T_c&=T_0+C+mH,\quad F_c=[S+qT_c+q^2H/2]_{>0}.
 \end{aligned}
\]
由 (2)、(3)，全部 F 无重复地写成
\[
        F=F_c+eW+\xi X^2+\eta X+s e,\qquad W=wX^4+iX^2+jX.               \tag{4}
\]
确因 \(V_8\) 内留数 \(\operatorname{res}(\cdot/e)\) 的核恰为 \(E+e E_+\)，且零常数已固定。T 此时等于 \(T_c+eW/q\) 模 E。

记
\[
 R=i-(A_*-a)w,\quad S'=j-(B_*-b)w,\quad
 Q(W)=\operatorname{res}(e W^2/H)=2RS'-hw^2,\quad
 \sigma=vR+uS'-hw.
\]
取 \(G=F-T e-\rho T,\ \rho=F_{12}-(T e)_{12}\)。则 \(G\) 至多十次，且
\[
    \boxed{(G_{10},G_9,G_7-A_*G_9-B_*G_{10})=-(R,S',\sigma)/q.}         \tag{5}
\]
在 \(W=0\)，C 的三个系数正好清掉这三项，因 \(H e-T_0\in V_8\)；改变 W 后只需从 \(e^2W-wT_0\) 读取这三项并乘 \(-1/q\)。公式不读 \(\xi,\eta,s\)。

## 2　固定旗的六个驻点条件，精确降为二次面上的一个势

记 \(b_i(W)=\operatorname{res}(Yi/(F_c+eW))\)，下标 i 是多项式。令
\[
 Q_A=q^4 h/4-\operatorname{res}\frac{e(R_0+q^2T_c^2)}S,\qquad
 \Psi(W)=\Phi_Y(F_c+eW)-b_X(W)b_{X^2}(W)/(2q).
\]
**完整四低槽直线族的参数方程**先解
\[
      Q(W)=Q_A,\quad d\Psi+s\,dQ=0,\quad
              \xi=-b_X/(2q),\quad\eta=-b_{X^2}/(2q).                  \tag{6}
\]
这包含 \(W=0\) 时的真实乘子式，不把 \(dQ=0\) 时的比例条件换成自动成立的叉积。

推导分三步：

1. 在 (4) 中对最后三个标量展开 \(\Phi_Y=\operatorname{res}Y\log(F/X^{16})\)。三次项起无留数；二次项是 \(q\operatorname{res}((\xi X^2+\eta X+s e)^2/e)=2q\xi\eta\)，因为 \(Y/F^2\) 的低阶展开用 \(1-2qT/F\) 即够。故消去 \(\xi,\eta\) 后为 \(\Psi+s b_e\)。
2. \(b_e(W)=Q(W)-Q_A\)。微分给
\[
 db_e(\dot W)=2q\operatorname{res}(T e^2\dot W/F)
                  =-2q\operatorname{res}(e G\dot W/F)=dQ(\dot W).
\]
第一项可取 \(F=F_c+eW\)；第二步用
\(e^2T/F=e-\rho+(\rho^2T-(e-\rho)G)/F\)，第三步以 \(\dot W=X,X^2,e\) 读 (5)。常数用 \(J_A=0\) 及 \(Y+q^2T^2\) 的平方根：因 \(Y\bmod F\) 至多 14 次，
\(b_e=2\operatorname{res}(e\sqrt{Y+q^2T^2})\)。展开第一修正给 \(\operatorname{res}(e(R_0+q^2T^2)/S)\)，第二修正为 \(-q^4 h/4\)，因
\(\operatorname{res}(e T^4/S^3)=h\) 只读五阶。中心 \(T-T_c\in E\)，故第一修正可用 \(T_c\)（\(eT_c/S\) 从 1 后四阶起而缺五阶）。于是 (6)。
3. 固定旗后令下余式 \(R_F=Y\bmod F,\ R_F^\flat=R_F-(R_F)_{12}T\)。六个驻点条件加 (2) 恰指 \(R_F^\flat\in V_8\)。因为允许微分补回常数正好是 \(E+eE_+\)，模 F 留数配对的正交补是 \(V_8+\langle T\rangle\)：由次数与 \(\operatorname{res}(T e E_+/F)=0\) 得包含，维数均为九。四低槽改动对此毫无影响。

## 3　同一条极点规则给出全部低线

定义 \(\nu(F)=(F_8,F_6,F_5,F_3)\)。若 \(RS'\sigma\ne0\)，则 (5) 与 J44M (4) 唯一给出
\[
 A=A_*+\frac{\sigma}{2S'},\qquad B=B_*+\frac{\sigma}{2R},\qquad
 \chi=g-Af-Bd+2AB,\qquad \omega=-\frac{2RS'}{q\sigma}.
\]
确因 \(G_{10}=\omega(A-A_*),G_9=\omega(B-B_*)\)，且 \(G_7=AG_9+BG_{10}\)。故这些是**真有限有序式**，可达的全部 y 正好是
\[
                    y=-\nu(R_F^\flat)+\lambda(1,A,B,\chi).              \tag{7}
\]
这最后三项余量没有在投影中删掉。

为得到全体有限与极限线，统一取
\[
 [a_0:a_1],[b_0:b_1]\in\mathbb{RP}^1,\qquad
       \sigma a_0=2S'a_1,\quad \sigma b_0=2R b_1,
\]
将 (7) 中方向换为
\[
 \begin{split}
 d_{\rm pr}=\big(&a_0b_0,\ (A_*a_0+a_1)b_0,\ a_0(B_*b_0+b_1),\\
  &\chi_*a_0b_0+(2B_*-f)a_1b_0+(2A_*-d)a_0b_1+2a_1b_1\big).
 \end{split}                                                           \tag{8}
\]
这是 Segre 坐标的可逆线性变换，决不全零。用直线而非斜率的伪逆，允许第一坐标为零。

**充分性，包括所有方向的联合极限。** 每个满足 (8) 前两式的组合，都是 \(R S'\sigma\ne0\) 图的极限。若 \(\sigma\ne0\) 直接连续；若 \(\sigma=0\)，使新 \(\sigma\) 非零趋零，对 \(S'\ne0\) 保留它，对 \(S'=0\) 可选趋零非零 \(S'\) 使 \(\sigma/(2S')\) 逼近任意要求的射影值（趋零时可取 \(\sqrt{|\sigma|}\) 作分母），R 同理。现在固定 F，独立改变 T 的 6、5、3 槽。\(G_{10},G_9,G_7\) 改变量的矩阵是可逆三角形，所以可实现这批新三元组；不要求擅自在原固定 Y 上追一条驻点支。直接构造新输出
\[
 F(F-2qT_{\rm new})+(R_F)_{12}T_{\rm new}+\lambda_{\rm new}D_{\rm new}+E_{\rm new}
\]
使 \(\lambda_{\rm new}\nu(D_{\rm new})\) 趋于所选增量，E 槽各自补齐。上面的真有限式逆向给原图，输出与三个旗数趋于所求点。故这是**允许目标一起逼近**的关联闭包。按需可先扰动至额外一般源守卫非零。

## 4　驻点不从无穷消失及其指标

\(\Phi_Y(F_c+eW)\) 至多三次（四次项最高零次缺负一次），\(b_i\) 至多二次。仅用未特化的五阶 Laurent 展开就有
\[
 \Psi_4=-\frac1{2q}w^2(2R-u w)(2S'-v w),\qquad
 \Psi_3(X^2)=(b-B_*)/3,\quad \Psi_3(X)=1/3 .
\]
确因 \(b_X,b_{X^2}\) 的二次部分分别为 \(2wi-A_* w^2,\ 2wj-B_* w^2\)。在两轴上它们均零，三次项只读 \(\operatorname{res}(e^3 W^3/(3S))\)。

于是 [J44V §4](../J44V/README.md) 的外端证明逐项适用。为说明紧性包括 \(Q_A=0\)，写 \(R=\lambda+\mu,\ S'=h(\lambda-\mu)/2\)，则 \(Q/h=\lambda^2-\mu^2-w^2\)。外端取 \(\lambda=\pm r\)，\((\mu,w)=\sqrt{r^2-Q_A/h}(\cos\phi,\sin\phi)\)。无论 \(Q_A/h\) 如何在紧集内改变，都有
\(r^{-4}\Psi=P(\phi)+C(\phi)/r+O(r^{-2})\)，亦可作角向和对数径向微分。P 在 \(w=0\) 两点各有三重零，C 在这里非零；其余为两个互异单零，由 \(2h-p\ne0\) 保证。径角梯度若在无穷同时消失，角偏差平方必为 \(O(1/r)\)，于是 \(P=O(r^{-3/2})\)，径向的 \(3C/r\) 不可能消去。故 W 在 (1) 任意紧集上一致有界。

当 \(Q_A\ne0\) 时，径角梯度与 \((4r^{-4}\Psi,\partial_\phi(r^{-4}\Psi))\) 的直线同伦由同一估计避零。单零各延续一条，三重零各用 \(r^{-1/3}\) 放大得一个简单实零，因此每端绕数 −2。双叶每片的平面梯度再加一圈标架旋转为 −1；单叶两端同号合为 −4，详见 J44V。同一紧集上若 \(Q_A\) 离零，乘子 s 也自动有界。这里计的是受限势的指标，不是完整 A 的度。

**还有 \(Q_A=0\) 的乘子。** 从 W 有界已知 \(\xi,\eta\) 有界。若 s 发散，固定 W 和这些系数，以 s 为变量。有精确的低槽式
\[
 \nu(R_F^\flat)(s)=\nu(R_F^\flat)(0)-2q s\,\nu(G(0))+s^2(1,2a,2b,2ab).   \tag{9}
\]
因为 \(F(s)=F(0)+s e\)（此处括号指参数），\([Y/F(s)]_+=[Y/F(0)]_+-s(e-2q)\)，故 \(T(s)=T(0)+s(e/q-1)\)。展开余式，去 12 槽方向后取 \(\nu\) 即得。若 y 有界，(7)–(8) 迫方向趋于 \((1,2a,2b,2ab)\) 的射影点。然而首坐标非零时这要求 \(A=2a,B=2b\)，代回却给 \(\chi=2ab+h\ne2ab\)。因此 s 也有界，不须另补发散的乘子。

现在任一收敛目标和收敛至 (1) 内的旗数上的真有限逆，均可取到有界 W、s 的子列，斜率取射影子列，极限必在 (6)–(8)。联立式本身也闭，在任一紧参数集上有界（方向取射影，线条件表为向量平行而不保留未标准化 \(\lambda\)）。结合 §3 的反向，得到所述 proper 关联闭包，包含变秩与原参数逃逸，不断言原源 proper。

## 5　旗域与共同障碍

固定高目标与 \(a,b\)。若 \(q\to\infty\) 或 \(-\infty\)，因 m 有界，
\(Q_A/h=q^4/4+O(q^2+1)>0\)；若 \((R_0)_{15}\ne0,\ q\to0\)，由 \(\operatorname{res}(eH^2/S)=h\) 得
\(Q_A/h\sim-(R_0)_{15}^2/(4q^2 h^2)\)。因此单叶与双叶之间确有必须处理的零层。

对任意高目标，取 \(|a|,|b|\) 同时充分大，可使 (1) 成立且 \(p/h\) 近 \(4/3\)，因 \(h=3p/4+z-3xy_0/4\)。再取上述大 q。此时 \(Q_A/h>0\)，而 \(Q(e)/h=2p/h-1>0\)。Lorentz 正长度向量不可能彼此正交，故 \(\sigma\ne0\)，且 \(RS'\ne0\)。每片的驻点都给 (7) 的真有限有序线。三图的联系不仅是形式的：在 J44M 的 B/C 旗取 \(A=2a,B=2b\)，三阶量变为
\[
 h_{BC}=2h/3+2p,\qquad p_{BC}=4p,\qquad
 \beta_{BC}=\frac{6(p/h)}{1+3(p/h)} .
\]
这里 \(\beta_{BC}\) 趋于 \(8/5\)。在 \(h=0\) 处 A 的 (9) 不再排斥 s 逃逸，恰是 J44M 的锥法向与 B/C 平面法向相同、且 \(p\ne0\) 时 \(\beta_{BC}=2\) 的位置。**这是共同边界的精确识别，不是说 B 或 C 已把该处补齐。**

对一个假想共同开缺口，必须在同一高目标上避开 (6)–(8) 的全部宏观线族和 J44C 的 B/C 族；反之尚须处理非紧旗或借共同有限 étale 一般点检验。特别这里的指标不保证在给定 y 处有任何一条线穿过。

## 6　复验

python-flint 0.9.0；D 为上游 ebd7f53001554bc0566b20fc881f3adabeaf2797 的 MultiplicationBudget/degree32。
~~~sh
python3 -B verify-a-moment.py
PYTHONPATH="$D/synthesis:$D/a_exchange/boundary_chart:$PYTHONPATH" python3 -B verify-a-moment.py --cross
~~~
未特化检查首部、跨图参数、斜率和平方方向。另以原 A 有理数据逐 33 槽交叉，同时验证中心、消元梯度、原旗反读和低线。非特化紧性与指标为正文经典证明，非 Lean。
