# 整条四次槽上的 G 切口和两端饱和值

沿 [J08 §2](../J08/README.md) 与
[原 G 组公式](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-g-boundary.md)
取 \(Y=S^2+R\)。固定除 \(u=S_4\) 外的一般实标签。
这里 B、M 均为 **Laurent 多项式**，导数指关于 p 求导。
记
\[
\begin{gathered}
 H=S_{13}S_{14}-4S_{11}/3,\qquad \tau=R_{15},\qquad y=R_{14}/\tau,
 \qquad h=\operatorname{sgn}H,\qquad \epsilon=\operatorname{sgn}\tau,\\
 a=(S_{14}-p)/4,\quad b=(S_{13}-H/p)/4,\quad e=X^4+aX^2+bX,\\
 A=\operatorname{res}(eR/S),\quad B=\operatorname{res}(S/e^2),\quad
 M=\operatorname{res}(S/e),\quad N=p^4(AB+\tau M),\\
 P=H S_{14}-S_{13}p^2,\qquad
 E=\{p\in\mathbb R\setminus\{0\}:\tau B(p)<0\}.
\end{gathered}
\]
res 取无穷远展开的负一次系数。上述各量不读 u。
令 \(\nu\) 为 N 的合格实根数，即只数落在 E 的根。
全文的实求和均不含 \(p=0\)。定义
\[
 \begin{aligned}
 U&=\frac{\epsilon+\operatorname{sgn}y
                    +\sum_{B=0}\operatorname{sgn}M}{2},\\
 V&=\frac{\epsilon-\operatorname{sgn}(yS_{14})
                    +\sum_{B=0}\operatorname{sgn}(PB'M)}{2}
                  -\sum_{P=0,\ p\in E}\operatorname{sgn}(P'N).
 \end{aligned}                                                       \tag{1}
\]
两个 B 根和均取**全实轴**。默认 \(H S_{13} S_{14}\tau y\ne0\)。
若单取 \(S_{14}=0\) 且其余简单及非消失条件仍成立，
则 V 的 \(-\operatorname{sgn}(y S_{14})\) 换成 \(h\operatorname{sgn}(y S_{13})\)，
P 根和为空。

**两端定理。** 在任一方向 \(\delta=\pm1\)，对充分大的 \(\delta u\) 有
\[
                  \boxed{ J_*+J_{\rm cut}=h(\delta V-U). }          \tag{2}
\]
因而 G 组 \(G_0=2+J_*+J_{\rm cut}\) 在两端无需再求任何九次根，
只须在至多六个 B 根和至多两个 P 根上判号。特别地，两端平均值
\(2-hU\) 不读 \(|\tau|\) 和诸余式比值的大小。
阈值可依赖其余标签。

**有限段定理。** 一般参数下有一条关于 u 的 27 次首一不可约式，
它的合格实切口正是这一组的跳点，彼此不同，跳量均为 \(2\) 或 \(-2\)。
各合格 p 只须再解一条三次式，其实切口数为一或三。
故总跳点数在 \(\nu\) 与 \(3\nu\) 之间，模二等于 \(\nu\)。
本页仅计算 G 组，未把每个切口当作整个 A 图的分歧或缺口。

## 1. 九个三次式

在 \(N(p)=0\) 处取 \(K=-\tau/B(p)\)。
沿 [外侧根 §3](CYL-OUTER.md) 将 G 组的 \(\ell\) 换成 \(Kl\)，
二次行与三次行各除以 \(K^3\)，得
\[
 \begin{aligned}
 C(l,u)&=c l^2+d l+e_0+\alpha u,
       &c=2p B',\qquad &\alpha=P/(4p),\\
 F(l,u)&=2H l^3+v l^2+g l+f_0+\beta u,
       &&\beta=(H S_{14}-2Hp+S_{13}p^2)/(4p).
 \end{aligned}                                                        \tag{3}
\]
右边所列系数均不读 u。只有 \(f_0\) 读 \(R_7\)，斜率为 \(1/K\)。
这些恒等式由 [原七行](four_cuts.py) 直接抽取。
在 E 上尺度为正，故旧切口的符号约定保持。
这里 \(\alpha c\ne0\) 在一般九根上成立，见 §4。

令
\[
 L=-d/(2c),\qquad u_0=(cL^2-e_0)/\alpha,\qquad
 U_p(t)=u_0-ct^2/\alpha,\qquad T_p(t)=F(L+t,U_p(t)).
\]
有 \(C(L+t,U_p(t))=0\)，且
\[
 T_p(t)=2Ht^3+(6HL+v-c\beta/\alpha)t^2+(6HL^2+2vL+g)t+F(L,u_0).
\]
因此候选切口为 \(u=U_p(t)\)，其中 \(T_p(t)=0\)。
对实际 G 组只取 \(p\in E\) 及实 t。

**逐点公式。** 在任一非切口的一般高度 u，
\[
 \boxed{\displaystyle
 J_*+J_{\rm cut}
  =-hU+\!\!\sum_{\substack{N(p)=0\\p\in E}}\!
        \operatorname{sgn}(P N')
        \sum_{\substack{T_p(t)=0\\t\in\mathbb R}}
        \operatorname{sgn}T_p'(t)\,\operatorname{sgn}(u-U_p(t)).}     \tag{4}
\]
尤其从小到大过一个合格切口时，跳量为
\(2\operatorname{sgn}(P N'T_p')\)。
右边不再显含 \(B'\) 的符号，仍用它计算三次式。

为证明，置 \(x=-\alpha(u-u_0)/c,\ \sigma_p=\operatorname{sgn}(pN'c)\)。
\(x<0\) 时二次行无实根，无贡献。\(x>0\) 时两实根为
\(L\pm\sqrt x\)，三次行的两值是 \(T_p(\pm\sqrt x)\)。
值同号则切口不计，异号时旧公式用割线斜率的符号。
所以不论 x 正负，该根对 \(J_{\rm cut}\) 的贡献恰为
\[
 -2\sigma_p \sum_{\substack{T_p(t)=0\\t^2<x}}\operatorname{sgn}T_p'(t).
                                                                    \tag{5}
\]
这里使用实轴有向过零和，即两端符号之差除二。
严格不等式 \(t^2<x\) 等价于
\(\operatorname{sgn}(u-U_p(t))=-\operatorname{sgn}(c\alpha)\)。
又整条 t 轴的有向和为 h。展开 (5)，常数项为
\(-h\sigma_p\)，其余项正是 (4) 中内和乘
\(\sigma_p\operatorname{sgn}(c\alpha)=\operatorname{sgn}(PN')\)。

## 2. 两个边界符号差

对在 E 各分段端点有单侧符号的函数 F，用 \(\partial_\pm F\) 表示
各段右、左端符号之差除二再求和。
由 \(\sigma_p=\operatorname{sgn}(B'N')\) 及上游
\(J_*=-h\sum_{B'=0,\ p\in E}\operatorname{sgn}(B''N)\) 得
\[
   J_*-h\sum_{N=0,\ p\in E}\sigma_p=-h\,\partial_\pm(B'N).
\]
同理
\[
   \sum_{N=0,\ p\in E}\operatorname{sgn}(PN')
           =\partial_\pm(PN)-\sum_{P=0,\ p\in E}\operatorname{sgn}(P'N).
\]

下面核验端点。写 \(b_*=\operatorname{sgn}S_{13}\)。
在 \(p=0\) 附近 \(B\sim H^3/(16p^3)\)，\(N(0)=-H^4R_{14}/64\)。
在无穷端 \(B\sim-S_{13}p^3/64\)，\(N\sim-\tau S_{13}p^9/2048\)。
右端的边界号取正，左端取负。下表最后两列已乘边界号，还未除二。

| 端点 | 合格侧或边界号 | \(B'N\) | \(PN\) |
|---|---|---|---|
| 0 | \(p\) 取 \(-\epsilon h\) 号，边界号 \(\epsilon h\) | \(\operatorname{sgn}y\) | \(-\operatorname{sgn}(yS_{14})\) |
| 无穷 | \(p\) 取 \(\epsilon b_*\) 号，边界号 \(\epsilon b_*\) | \(\epsilon\) | \(\epsilon\) |
| B 的单实根 | \(\epsilon\operatorname{sgn} B'\) | \(\operatorname{sgn}M\) | \(\operatorname{sgn}(PB'M)\) |

最后一行用 \(N=\tau p^4 M\)。在 \(S_{14}=0\) 处，
P 靠近原点的符号改为 \(-b_*\)，给出 (1) 后的替换规则。
于是 \(\partial_\pm(B'N)=U\)，第二个有向和为 V。
连同 §1 的常数项得到 (4)，在两端以内和等于 \(\delta h\) 得到 (2)。
这也表明 U、V 是整数，且 \(V\equiv\nu\pmod 2\)。

## 3. 有限段下界与八次平移

令 \(n_{\rm mid}\) 数满足以下三个条件的合格 p。

1. \(\sigma_p h=-1\)。
2. \(T_p\) 有三个实根 \(t_1<t_2<t_3\)。
3. \(|t_2|<\min(|t_1|,|t_3|)\)。

则对全部一般 u 有
\[
       J_*+J_{\rm cut}\ \ge\ -hU-\nu-2n_{\rm mid}.                  \tag{6}
\]
确实 \(\sigma_p h=1\) 时，(5) 至少为 \(-2\)。
在另一种符号下只有径向累计和为 \(-h\) 才能扣二。
三根的导数号按实轴顺序为 \(h,-h,h\)，故这要求中根先于两旁进入
\((-\sqrt x,\sqrt x)\)，一根的情形不可能。
再用 \(2\#\{\sigma_p h=1\}=\nu+h\sum\sigma_p\) 即得。
这里也可直接按 (4) 排序，在每一段给出准确值。

对 [全纤维页 (2)](FULL-FIBER.md) 的八次平移，记平移量为 s。
N、B 及 U、V 不变。式 (3) 中的 \(c,d\) 也不变，详见 §5。
从该页的导数变化，对于每个固定的合格 p，当 s 充分大时
\[
     h\,\partial_l F(l,u)>0 \qquad(l,u\in\mathbb R),
\]
因为原导数乘 h 是正首项二次式，变化为 \(|H|s\)。
故两根割线号必为 h，任何 u 都不能在 \(\sigma_p h=-1\) 的根上扣二。
等价地，若中根绝对值最小则可选 x 使径向和为 \(-h\)，与割线号矛盾。
于是充分大 s 时 (6) 可取 \(n_{\rm mid}=0\)。
该阈值对 u 一致，不对仍在变化的其它标签作一致断言。

## 4. 为什么 27 个复高度一般互异

先把除 u 外的其余标签当作独立元。\(N\) 是九次式，
\(R_{11}\) 的系数为 \(p^4 B\)。在非零 p 上它与常数项互素，
因为 B 和 M 一般无公根（\(S_3\) 只给 M 平移）。
在 0 处 \(N(0)\ne0\)。因此在有理函数域上 N 不可约，
例如把它视为关于 \(R_{11}\) 的本原一次式再交换变量。
这也给一般单性，以及在其根上 \(B'P\ne0\)。
同理 \(T_p\) 由 \(R_7/K\) 平移，故在添 p 后不可约。
于是任一这样的 \((p,t)\) 的域次数为 27。

同一 p 的三根无一为零，也不可能有一对相反。
因为后一情形先由奇部固定其平方，再由偶部固定自由的 \(R_7\)。
对不同的 \(p,p'\)，让 \(R_7\) 独立趋于无穷。
从三次首项有 \(t^3\sim-R_7/(2HK)\)，故
\[
        U_p(t)^3/R_7^2\ \longrightarrow\
                       -\frac{(c/\alpha)^3}{4H^2 K^2}.
\]
右侧的有理函数在九根上两两不同。
确实 \((c/\alpha)^3/K^2=(8p^2B'/P)^3 B^2/\tau^2\)
为非常数（例如在原点有极点）。
另固定除 \(R_{11},R_{14}\) 外的标签，选择相异的 p 与 \(p'\)；
两式 \(N(p)=N(p')=0\) 依次解出这两个余式量，因 A 中的两系数为
\(1,-H/(4p)-3S_{13}/4\)。使上述非常数函数在两点相等的配对
至多一维，其像不能覆盖一般的两余式量。
这就分开了所有 27 个高度，所以 \(U_p(t)\) 本身的首一极小式已是
27 次且可分。其实高度也只能来自实 p、实 t，否则共轭给同一高度。
其中 p 不合格者不计入实际跳点。

## 5. 八次平移的整个正远端

固定其余一般标签，用两个连续参数 \(s,u\) 代替 S，具体为
\[
   S-S_4 X^4+s\left(X^8+\tfrac12 S_{14}X^6+\tfrac12 S_{13}X^5+
                                  \tfrac16 S_{11}X^3\right)+uX^4 .
\]
这里 s 是八次槽的增量，u 是新的四次槽。
在 \(K=-\tau/B\) 处有
\[
 d=-4p(M'-A'/K),\qquad
 \partial_s e_0=-\alpha\mu(p),\qquad
 \mu(p)=\frac{S_{14}^2-p^2}{16}
        +\frac{H(H^2-S_{13}^2p^2)}{4p^2 P(p)} .                     \tag{7}
\]
第一式在求导时先保持 K 不变。确实未代入时，右边还须加上
\(-p(3S_{14}+p)(B+\tau/K)/4\)。[脚本](four_cuts.py) 直接核对 (7)，
以及 \(v\) 不变、\(g(s)=g(0)+Hs\)，\(f_0(s)\) 对 s 仿射。
因此 \(L\) 不变，\(u_0(s)=u_0(0)+\mu(p)s\)，且
\[
               T_p(t;s)=T_p(t;0)+s(Ht+\eta_p),\qquad
               \eta_p=HL+\partial_s f_0+\beta\mu(p).
\]
于是 s 充分大时，每个合格 p 有且仅有一个实根，导数号为 h，
因为 \(h\,\partial_t T_p\) 的最小值以 \(|H|\) 的斜率增大。
此根按 \(1/s\) 解析，极限为 \(-\eta_p/H\)。
在整条 u 轴上恰有 \(\nu\) 个 G 组跳点
\[
 u_p(s)=\mu(p)s+u_0(0)-\frac c\alpha(\eta_p/H)^2+O(1/s).
\]
这里 \(\mu\) 在九根上两两不同。因为 \(\mu\) 是非常数有理函数，
§4 用 \(R_{11},R_{14}\) 作主元的论证仍成立。
所以由小到大过这些点，次序最终恰按 \(\mu\) 排列。
对全部 u 同时适用 (4)，其中内和缩为 \(h\operatorname{sgn}(u-u_p(s))\)。

**沿任意斜率的求值。** 取实 \(\kappa\)，暂要求
\[
 P_\kappa(p)=16p^2P(p)(\kappa-\mu(p))
           =(16\kappa-S_{14}^2+p^2)p^2 P(p)-4H(H^2-S_{13}^2p^2)
\]
的实根简单，避开 B 和 N 的零点。
只要 \(s\to+\infty,\ u/s\to\kappa\)，就有
\[
 \boxed{\displaystyle
 J_*+J_{\rm cut}
    =-h\left(
         \sum_{B=0,\ P_\kappa B'<0}\operatorname{sgn}M
       + \sum_{P_\kappa=0,\ p\in E}\operatorname{sgn}(P_\kappa' N)
           \right).}                                                \tag{8}
\]
确实在 (4) 中合并符号后，得到
\(-hU+h\sum_{N=0,\ p\in E}\operatorname{sgn}(P_\kappa N')\)。
对最后一项再用 §2 的边界符号差。
\(P_\kappa\) 在原点和两个无穷端的符号分别为 \(-h,-b_*\)，
与 \(B'\) 相同，故这些端点的贡献全消，恰得 (8)。
这里只需求 B 的实根和一个关于 \(p^2\) 的三次式。
特别当 \(u/s\to0\) 时一般可直接取 \(\kappa=0\)。
落在重根或 B 根的斜率而避开合格 \(\mu(p)\) 时，
用邻近一般斜率算同一整数。若 \(\kappa=\mu(p)\) 恰是合格斜率，
则需比较 u 和实际跳点 \(u_p(s)\)，不能只比较比值极限。

还有一条不含 \(\nu\) 的统一界。令 n 为 B 的不同实根数。
在 s 充分大后，对所有一般 u，
\[
                  |J_*+J_{\rm cut}|\le\min\{\,|U|+\nu,\ n/2+5\,\}.   \tag{9}
\]
第一项直接由 (4) 得到。第二项只须检查 (8)，因为 s 充分大后
每个开段都可用一个固定的一般斜率作代表。
记 \(m=\#\{B=0,\ P_\kappa B'<0\}\)，对 \(P_\kappa\) 本身在 E 上取边界差。
零与无穷端合计给 \(-\epsilon\)，所以
\[
 \sum_{P_\kappa=0,\ p\in E}\operatorname{sgn} P_\kappa'
       =-\epsilon+\epsilon(n-2m)/2 .
\]
于是 (8) 中的项数等于
\(n/2-1+2\#\{P_\kappa=0,\ p\in E,\ \epsilon P_\kappa'<0\}\)。
每一对相反实根的导数异号，最多三对，故得 (9)。

在本目录运行 `python -B four_cuts.py`，依赖 SymPy、python-flint 和
[径向六次页](RADIAL-SIX.md) 的固定 Git 提交。
程序从旧七行提取 (3)，检查割线及端点系数，另在一个有限域特化上
检查 27 次范数无重，并用旧有向公式核对十组有理标签的两个有限远点。
这些特化只作复核，普遍次数与端点由文中的代数和有向计数证明。
未新增 Lean。
