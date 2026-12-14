# J44AI　从同一完整靶先取 G 的低势：紧曲面、两叶度和零面穿越公式

**终局用途。** 沿 [J44AF](../J44AF/README.md) 的原 C。这里是对 [J44AG](../J44AG/README.md) 中“两次非零度不自动重合”的改法，不把多个投影的度相乘：
* 先解高行 G，再限制低势，所得二维梯度在整个下述旗域 proper，连 \(K=q^2=0\) 都一致有效。按 r 正、负分叶，其度分别是 \(-2,-3\)。这**不是**先保持 c 自由的三维梯度。
* 在同一个驻点上再强制真实第七槽，得到一张紧曲面（容许空）。在它上面，原 C 只剩**同一点**的一个复数残差。沿边界的有向穿越和非零即可迫出真 C。靠近 \(K=0\) 的穿越有三种，直接读物理系数；不能把原两行都带的 K 因子算作真逆。闭盒可跨 \(2h=uv\)。
* 因而假如有 ABC 共同开缺口，可在其中取一般 Y，使每个允许有理旗盒、每个上述曲面分量的边界和分别为零。还没有证明这组要求互相矛盾，也没有找到三图同靶排空。没有计算新的 B 次数或把局部覆盖当成稠密。

## 1　固定原靶，不再动高低坐标

首一 32 次实 Y，31 槽零，模 \(E=\langle1,X,X^2,X^4\rangle\) 只在输出取。res 为负一次系数。沿 J44AF §§1–2，写
\[
\begin{gathered}
 k=(Y_{30}-3A)/2,\quad l=(Y_{29}-3B)/2,\quad
 \chi=(5AB-A Y_{29}-B Y_{30})/2+Y_{27}/3-Y_{30}Y_{29}/6,\\
 L=X^4+kX^2+lX,\quad Z=X^4+(A-k)X^2+(B-l)X,\quad
 u=2k-A,\ v=2l-B,\ h=\chi-Al-Bk+2kl.
\end{gathered}
\]
\(H=X^8+AX^6+BX^5+\chi X^3\bmod E\)，零常数，按该页定 H、a 使 \(\Delta=Y-H^3(L+a)^2\) 次数至多 24，23 槽零。
\[
 K_0=-\operatorname{res}(\Delta/(H^2 L))/h,\quad
 b=h/(uv),\qquad \delta=4(K_0-K)/3.
\]
用旗 \((A,B,K)\) 的范围
\[
 \boxed{\quad huv(l-B)\ne0,\quad 0<b<2,\quad 0\le K<K_0.\quad}       \tag{1}
\]
较 AF 放开下界与零面。用的只是该页在 \(h\ne0\) 上的 Laurent 恒等式，不把 147 的结论扩大。每个 Y 都有这样的旗，见 AF 的大旗。令
\[
 \begin{split}
  2rs=h(d^2+\delta),\qquad W=d Z+rX^2+sX,\quad D=H+W+c,\\
  \lambda=(r/u-s/v)/2,\quad \gamma=\sqrt{\lambda^2+b(d^2+\delta)/2},\quad
  r/u=\lambda+e\gamma,\quad s/v=-\lambda+e\gamma,\qquad e=\pm1 .
 \end{split}
\]
每叶以 \((d,\lambda)\) 全局参数化，\(r,s\ne0,\ \sigma=us+vr-hd=uv(2e\gamma-bd)\ne0\)。置
\[
 T=\sqrt{Y/D+KD^2},\quad G=\operatorname{res}(TL),\quad
 M_0=[T]_+,\quad S=-(\operatorname{res}TX)X^2-(\operatorname{res}TX^2)X.
\]
无穷远正首项，\(\operatorname{res}T=0\)。由 G 对 c 斜率 \(3\sigma/4\)，先令 \(c=c_G\) 解 G=0。取
\[
 \varphi(d,\lambda)=\operatorname{res}Y\log(D/X^8)\big|_{c=c_G},
 \qquad I_7=\operatorname{res}(Y/D).
\]
这是有限形式展开。按 [J44M](../J44M/README.md) 与 AF §5，**三个真实低行正好是** \(\nabla\varphi=0,I_7=0\)：沿 c 导数是 \(I_7\)，故这时先代入 c 的链式附加项消失。具体为 \(Y-\rho M\) 模 D 属 E，\(M=M_0+m,\ \rho=-2(Y\bmod D)_6/(3r)\)。只令二维梯度零不够。

## 2　整个旗域的截断与度

**定理。** 上面每叶的 \(\nabla\varphi:\mathbb R^2\to\mathbb R^2\) proper，对 Y、旗在 (1) 内同取紧参数时一致。度为 \(-2-\mathbf1_{r<0}\)。

取大圆 \(R^2=d^2+\lambda^2\)。以下等价主项指缩放后的函数收敛，也包括沿角方向（按对应缩放坐标）及 \(R\partial_R\) 的一阶收敛，后者固定缩放坐标。理由见下。先算 \(\varphi\) 在无穷圆上的全部过零。

**斜向。** \(|d|\asymp R\)，置 \(z=(r/u+s/v)/d\)，极限 \(|z|\ge\sqrt{2b}\)。按 AF (5)，\(c/d^2\) 的极限为 \(5b/(12(z-b))\)。有
\[
 \varphi/(uv d^7)\ \longrightarrow\
 -\frac{P_b(z)}{12096(z-b)^2},\qquad
 P_b(z)=24192z^3-(102960b+10368)z^2
       +(143424b^2+30816b)z-67981b^3-20448b^2.                 \tag{2}
\]
的确对 \(\operatorname{res}Y\log(1+(W+c)/H)\) 展开；最高权七中 \(c^j\) 用 \(n=7-j\) 次、\(W^{7-2j}\)，把 Y 换成 \(H^3 L^2\)（只需最高五个次数差，\(2a H^3L\) 从差四起、缺差五）。设 d=1 后取所余的差五系数，以 \(rs= h/2\) 和 z 代入即得。

负 z 无根。令 \(w=\sqrt{b/2}\in(0,1)\)，\(P_b(2w+t)\) 常数严格负。对 \(0<w\le1/10\) 或 \(3/5\le w\le7/10\) 一次项负；\(1/10\le w\le3/5\) 二次项正，故这些区间均只有一次符号变化。其余区间判别式严格负。附程序用 Sturm 验这些整段不等式。于是只有一个 \(z>\sqrt{2b}\) 的简单根，每叶对应两个横截方向（d 与 e 同号，\(\lambda/d\) 两号）。

**轴。** \(d=o(R)\)。有一根轴 \(p=r\) 或 s，其绝对值与 R 可比；另一槽为 \(h(d^2+\delta)/(2p)\)。G 的三次首项及余下至多二次项给
\[
 c=O(R+|d|^3/R),\qquad c/s\longrightarrow -v/(2u)
 \quad(p=s,\ |d|=O(R^{1/2})).
\]
最后用 AF (5) 下 \(G^{[2]}(X)=3v/8\)。在 r 轴用 \(|d|=O(R^{2/3})\)，\(t=d^3/r^2\)，有
\[
 \varphi/r^5=-2v t^2+(10l/3)t+2(l-B)/5+o(1).
\]
判别式 \((100/9-4/5)l^2+(16/5)(B-3l/2)^2>0\)，两根非零，各给一条简单过零。

在 s 轴，依次在三个尺度取主项：
\[
\begin{array}{c|l}
 |d|=O(R^{2/3})&-2u s d^6-10s^3d^3/3\\
 |d|=O(R^{1/2})&s^3 d\,(-10d^2/3-2vs/u)\\
 |d|=O(1)&s^4(C-2vd/u)
\end{array}                                                        \tag{3}
\]
C 与 d 无关。第一层非零缩放坐标给一根；第二层非零坐标在且仅在 \(vs/u<0\)，即 \(r<0\) 时给两根；最后一层恒给一根，包括可能的 \(d\to0\)。均简单。

**尺度穷尽和导数。** 展开中 \(d^a r^p s^i c^j\) 的系数为
\[
 \frac{(-1)^{n+1}(n-1)!}{a!\,p!\,i!\,j!}
 \operatorname{res}\frac{Y Z^a X^{2p+i}}{H^n},\quad n=a+p+i+j>0 .
\]
只需 \(33-4a-6p-7i-8j\ge0\) 且不为一。r 轴令 d 权 \(\alpha\in[0,1]\)，r、s、c 权 \(1,2\alpha-1,\max(1,3\alpha-1)\)，s 轴交换两槽。只验 \(0,1/2,2/3,1\) 的有限支撑，区间内线性插值；附程序列出各面。在 (3) 最后一层，除 \(4ds^3c\) 外其余顶项没有 d。两层之间唯一共顶单项依次为 \(4ds^3c,-10s^3d^3/3,-2us d^6\)（由小到大），r 轴最外过渡为 \(-2vr d^6\)。中间尺度上其它项相对它趋零：把 \(|d|\) 同时除相邻幂的比值分别趋无穷、趋零，任何非共顶单项在至少一端严格低。涉及 c 只用上述上界，\(4ds^3c\) 主导时 \(c/s\) 有非零极限。因主槽除 R 趋非零常数、\(\sigma/R\) 远离零，固定面坐标 \(d/R^\alpha\) 时均为有限光滑展开；过渡区同样估计 \(d\partial_d,R\partial_R\)（固定 d 或 R）。这也证明在取收敛子列的紧参数族上无其它过零。

故大圆上共 \(6+2\mathbf1_{r<0}\) 个简单过零。在切向导数为零处，外法向导数与函数同号：否则取外逃子列。有限面坐标上的切向零点只能趋向首式的驻点，简单过零保证首值非零，沿固定面坐标升 R 得正权倍；该向量与径向只差切向及正倍率。首式零坐标若多重就转下一层。中间尺度由共顶单项 d 的正次幂排除切向消失。同一论证还给梯度范数趋无穷：面上主式及切导不同时零，任一所用向量场长度至多 \(O(R)\)，主幅至少 \(R^4\) 的常数倍，中间区用 \(d\partial_d\)。所以在径切正向框架下可将径向分量同伦为函数值而不穿零。框架自身绕一次，\((\varphi,\partial_{\rm angle}\varphi)\) 每两次简单过零绕负一次，得证。

## 3　同一驻点上的两实数，不除活动坐标

先取 K 正，\(q=\sqrt K\)。取正号只为判存在。令
\[
 \pi(F)=(F_6-AF_8,F_5-BF_8,F_3-\chi F_8)=(a_2,a_1,g),\quad
 \mathcal P(F)=a_2X^2+a_1X+(la_2+ka_1-g)Z/h .
\]
由 AF (3)，在第 1 节的形状上把 \(N=qD+(m L+S)/q\) 代入，剩下高三式是
\[
 \xi=\mathcal P([Y/D]_+-M^2+N^2)
  =B^0+3mW+\frac{m^2L+2mS-2S_1S_2 Z/h}{K}=0,\qquad
 B^0=\mathcal P([Y/D]_++KD^2-M_0^2+2DS).
\]
用到 \(\mathcal P(M_0-DL)=-3W/2\)，\(\mathcal P(S^2)=-2S_1S_2 Z/h\)。以下向量用基 \((L,uX^2,vX)\)，下标 \(*,x,y\)。记
\[
 \begin{split}
 p&=r/u-d,\quad n=s/v-d,\quad X_0=S_2/u,\quad Y_0=S_1/v,\\
 x&=X_0+3Kp/2,\quad y=Y_0+3Kn/2,\quad \mu=m+3Kd/2,\quad Z_0=2xy/b,\\
 \Delta_*&=(2X_0Y_0/b-Z_0)/K
          =-3(pY_0+nX_0)/b-9Kpn/(2b),\\
 P_*&=B^0_*-9Kd^2/4-\Delta_*,\quad
 P_x=B^0_x-3dx+\Delta_*,\quad P_y=B^0_y-3dy+\Delta_*.
 \end{split}
\]
\(Y_0\) 此处是辅助数，不是目标常数。则整齐地
\[
 K\xi=(\mu^2-Z_0+KP_*,\ 2\mu x+U,\ 2\mu y+V),
 \qquad U=Z_0+KP_x,\quad V=Z_0+KP_y.
\]
令 \(J=x^2+y^2\)，用一复数
\[
 F=\mathfrak D+i\mathfrak E,\qquad
 \mathfrak D=xV-yU,\qquad
 \mathfrak E=(U^2+V^2)/4+J(KP_*-Z_0).                               \tag{4}
\]
这些式子一直到 \(K=0\) 都无 K 分母。若 \(J>0,K>0\)，F=0 正好可解
\(\mu=-(xU+yV)/(2J)\) 使高三式同零；与第 1 节的低三式合用就是同一个 Y 的真 C。门按 AF §5 读回，第四门只需 \(h\ne0\)。若 \(J=0,K>0\)，须另验 \(P_x=P_y=0,\ P_*\le0\)；前两个等式已经在一般靶上排除，见下。不要把 \(K=0\) 的 (4) 直接当成实逆方程。

## 4　紧曲面和零面精确计数

在 (1) 内取闭三维旗盒 \(\mathcal B\)，允许整个底面为 \(K=0\)。固定一叶，设
\[
 \mathscr S=\{(\phi,d,\lambda)\in\mathcal B\times\mathbb R^2:
    \nabla\varphi=0,\ I_7=0\},\qquad \phi=(A,B,K).
\]
第 2 节给紧性，**无额外人工边**。对一般 Y，这是带角光滑紧曲面，允许不连通或空。按三式及 \((A,B,K,d,\lambda)\) 次序定向，边界用外法向在前。取任一连通分量，将 \(K<\epsilon\) 去掉（若根本不碰零面则不必去），令 \(\epsilon\downarrow0\)。若正 K 旗边已出现 (4) 的零点，先读回该 C。否则以下边界数在充分小 \(\epsilon>0\) 恒定：

1. 正 K 的原侧面沿定向边界计 \(\mathfrak D=0,\mathfrak E>0\) 的通过，每个计 \(-\operatorname{sgn}\mathfrak D'\)，撇表示沿边走。若无零面，这一规则包括全部边。
2. 把新增的底边取到 \(K=0\)，沿同一边界定向，只计下表。写 \(B^\circ=[Y/D]_++KD^2-M_0^2+2DS\)，\(\pi_i\) 用实际槽号。
\[
\begin{array}{c|c|c}
  \text{位置}&\text{才计入的条件}&\text{贡献}\\ \hline
 y=0,\ x\ne0&\pi_5(B^\circ)/v>0&-\operatorname{sgn} y'\\
 x=0,\ y\ne0&\pi_6(B^\circ)/u>0&+\operatorname{sgn} x'\\
 x=y\ne0 & b<1/2&-\operatorname{sgn}(x-y)'
\end{array}                                                          \tag{5}
\]
**任一分量非零总和就保证该同靶有真 C。** 只计内部正 K，不把被剪掉的端点当真逆。零和反向不充分。

证明：算 F 对正虚射线的边界绕数；若内部也无零，该数必为零。在零面
\[
 \mathfrak D=(x-y) Z_0,\qquad \mathfrak E=-(J-Z_0/2)Z_0.
\]
正虚射线附近须在表列三种位置。第三种直接判；前两种两分量同时趋零，须提高一阶。设
\[
 L_0=J-Z_0/2,\quad
 T_0=L_0(xP_y-yP_x)+(x-y)
     \big[Z_0(P_x+P_y)/2+K(P_x^2+P_y^2)/4+J P_*\big].
\]
则 \(L_0\mathfrak D+(x-y)\mathfrak E=K T_0\)。在前两种位置 \(T_0\) 分别是
\(x^3(B_y^0+B_*^0),-y^3(B_x^0+B_*^0)\)。因此沿 \(\mathfrak D=0\) 的唯一近旁穿越，\(\mathfrak E/K\) 分别趋 \(x^2\pi_5(B^\circ)/v,\ y^2\pi_6(B^\circ)/u\)。沿底边的 \(\mathfrak D'\) 符号分别为 \(y',-x',(x-y)'\) 的符号。紧性与横截性使这些穿越既不丢也不多；原侧面与底面交点避开三种位置。

**一般性核对。** 每个固定有理盒，逐个面（含内部、棱、角）做。\(Y_{5},Y_3\) 在 \(\varphi\) 中的系数分别是
\(D_2-A D_4-B^2/2+A^3/3,\ D_4-A^2/2\)，对 \((d,\lambda)\) 行列式为 \(-\partial_\lambda r\ne0\)，\(I_7\) 对这两槽不变、对 \(Y_7\) 斜率一。三槽都不动高形状。改变 \(Y_{18},Y_{17}\) 并调整 \(Y_{15}\) 保持 G（斜率 \(1/2\)），不改 H、\(K_0\)、D，使 \(S_2,S_1\) 分别以 \(-1/2\) 为主元，因而 x,y 可自由动。\(Y_{14},Y_{13},Y_{11}\) 不动这些量，给 \(\pi(B^\circ)\) 三角单位主元，所以 \(P_*,P_x,P_y\) 也可独立动。每次后用低三槽复位。故由一般光滑性或半代数 Sard：
* 曲面及其各面截面正则。\(J=0\) 又 \(K>0,F=0\) 至少多四式；\(J=0\) 在每个真边界面（含棱、角，不含盒内部）上多两式，所以这两种情形都不会发生。盒内部可以有 \(J=0,F\ne0\) 的普通点；必须保留它们，(4) 本身在这些点没有分母。正 K 面上 \(J>0\) 时 \(\mathfrak D\) 可动，\(\mathfrak E\) 另有 \(P_*\) 主元。横截的射线交点不在角上。
* 零面上 x、y、\(x-y\) 各自零点简单，不在角上；表中严格号的等号也能排除。前两种用 \(P_i\) 主元，第三种 \(b=1/2\) 等价 \(2\chi=AB\)，可单动 \(Y_{27}\) 再把 x、y、低三槽复位。

这同时保证充分小底边在 \(\mathscr S\) 上有正则领口。固定盒只剔除真低维目标集；若假设有共同开缺口，可在其中取 27 个槽代数独立的点，同时适用所有有理盒。没有把一般超曲面截面换成任意特殊靶。

## 5　为何零面严格号的等号不能冒充开缺口

这不是再做完整边界分类。只解释上述射线恰遇等号时的**闭包**，不声称表示的高部在逼近中逐槽不动。在 \(\mathscr S\) 的零面、\((x,y)\ne(0,0)\)：
* 若 \(y=0,\ \pi_5(B^\circ)=0\)，令 \(q\to0^+\)，\(N=qD+S_2 X^2/q+q(aX^4+b_1X)\)，\(M=M_0\)。在商 \([Y/D]_+-M^2+N^2\) 中，发散的四次项归 E，极限留下的三投影是 \(\pi(B^\circ)+(2S_2a,0,2S_2 b_1)\)，可全消。另一轴 \(x=0,\ \pi_6(B^\circ)=0\) 用 \(S_1X/q+q(aX^4+b_1X^2)\) 替代相应两项，增量在 5、3。
* 若 \(x=y\ne0,\ b=1/2\)，令 \(m=-2x,\ U_0=mL+S=-2x(X^4+A X^2/2+B X/2)\)。由 \(2\chi=AB\)，\(U_0^2-4x^2D\in E\)。取 \(D_q=D+q^2 t X^3,\ M_q=M_0+m+q^2 t X^7,\ N_q=qD_q+U_0/q+q(aX^2+b_1X)\)。M 的七槽约束保持。模 \(E+\mathbb R D_q\) 去掉 \(q^{-2}U_0^2\) 后只多 \(-4x^2 t X^3\)。其余的商极限为 \([Y/D]_+-(M_0+m)^2+2DU_0+2U_0(aX^2+b_1 X)\)。在 6、5 依次用主元 \(-4x\) 解 \(a,b_1\)，最后用 t 消 3。

两种情形商极限在八次以上及七槽皆消，因 \(G=0,\ \operatorname{res}T=0\) 及 \(S\) 的定义（AF (3) 去掉平方项之前的展开）。余式按低三行用同一 \(\rho M\) 回读，\([M/D]_+\in E\)。沿列选 \(\kappa,V\) 消实际商的八槽和 E，末读出补余式 E；余下误差全趋零。\(h\ne0\) 守卫稳定，所以这是全目标空间的真实 C 闭包。并未将 \(x=y=0\) 的假零计入。

## 6　复验

下附脚本用精确算术验第 2 节的系数、有限支撑与整段 Sturm 符号，第 3–4 节的配方、消元与零面一阶。可选跨核从 [固定上游](https://github.com/nuodeng33/open-math-lean-studies/tree/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32) 的原 C 重构，另在非零残差上核配方，避免只验零等于零。另附独立审计，仅作守卫复验：盒内部 \(J=0,F\ne0\) 确有横截实例，不可把只适用于真边界的维数排除搬进内部。样本不是全称论证，也不代表已找到了非零边界和。经典证明加精确计算，非 Lean。

~~~sh
python3 -B verify-surface-degree.py
PYTHONPATH="$D/synthesis:$D/a_exchange/boundary_chart:$PYTHONPATH" python3 -B verify-surface-degree.py --cross
~~~
