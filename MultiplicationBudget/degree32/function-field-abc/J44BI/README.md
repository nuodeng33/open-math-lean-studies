# J43/J44　A 的第十五余槽零面：单四次筛、整条末槽与八个无界余槽

用普通参数的 [J44AA §2](../J44AA/README.md) 和 [J44AZ V2 §1](../J44AZ/README.md)，最后才约去
\(E=\langle1,X,X^2,X^4\rangle\)。把首一中心化的 32 次实靶写成
\[
 Y=S^2+R,\qquad S=[\sqrt Y]_+=X^{16}+\sum_{i=0}^{14}S_iX^i,\qquad \deg R\le15.
\]
下标是幂次，\([\,]_+\) 含常数，res 取无穷远 Laurent 展开的 \(X^{-1}\) 系数。置
\[
 x=S_{14},\quad y=S_{13},\quad z=S_{11},\quad j=z-3xy/4,\quad \tau=R_{15},
\quad P=R_{14}R_{13},\quad p=3(xR_{13}+yR_{14})/4-R_{11}.
\]
[上游 A 外区](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-exterior.md) 要求 \(\tau\ne0\)；该结果不能直接给过零面的统一宽度。这里直接在零面取 A 末门半差的十二次项为零，在**同一** Y 上匹配余槽；并用 [J15](../J15/README.md) 原有第三轴证书补一致双尾。不是把不受限的整条末槽当成整张目标空间。

## 1　结论和范围

设 \(\tau=0,\ P\ne0\)。计算
\[
 Q(\alpha)=\operatorname{res}\sqrt{S-\alpha R},\qquad
 \kappa=-j+\alpha p-5\alpha^2P/4,\qquad
 \Gamma=\kappa'(\alpha)^2-P\kappa .                                     \tag{1}
\]
\(Q\) 是四次式，首项系数 \(-5R_{14}^3R_{13}/32\)，常数 \(\operatorname{res}\sqrt S\)；不读 \(R_{8}, R_{6},R_{5},R_3\)。以下三个结论用的筛是
\[
                Q(\alpha)=0,\qquad\alpha>0,\quad\Gamma(\alpha)>0.      \tag{2}
\]
* 一旦有这样的根，固定 \(S,R_{14},\ldots,R_9,R_7\)，**任意** \(R_8,R_6,R_5,R_3\) 的同靶都在 A 的完整空间实像闭包内。可用半差十二次项 \(q=0\) 的真门逼近。
* 更强，在零面上除去冻结量 \(F=(S,R_{14},\ldots,R_5)\) 的一个真代数闭集。对每个满足 (2) 的剩余 F，**每个** \(R_3\in\mathbb R\) 都有至少一对有序正则 A 真逆（按半差的两种符号）。有 \((F,0)\) 在 \((F,\tau)\) 空间的开邻域，其乘整条 \(R_3\) 线仍有正则 A 真逆；离面不再要求 \(q=0\)。宽度可以依赖 F。因而一般冻结上 [AZ (1)](../J44AZ/README.md) 的 A 底数在这片至少为 1。
* 反向，如果**每个**正根均满足 \(\Gamma<0\)（含无正根），则固定 \(S,R_{14},\ldots,R_7\) 后，有一条三低槽射线在充分远时把所有 \(q=0\) 模板同时排空。这里不含 \(\Gamma=0\) 的判定。这是筛在该模板内的边界，不是 A 空纤维：同一射线充分远处反而有 **A、B、C 三图**的正则真逆。

两个直接保护域：

1. 若 \(Q(0)P>0,\ jP>0,\ p\,\operatorname{sgn}P<\sqrt{5jP}\)，则 \(Q\) 有正根，且 \(P\kappa<0\) 对每个 \(\alpha>0\) 成立（对 \(\alpha |P|\) 配方）。于是
\[
                    R_{12},R_{10},R_9,R_8,R_7,R_6,R_5,R_3
\]
**八槽无界任取**都在 A 闭包。例：\(S=X^{16}+X^{11}+X^7,\ R_{14}=R_{13}=1,\ R_{11}=0\)。这里 \(R_{11}\) 只受上列单侧条件。
2. 任意固定 S 和 \(R_{14},\ldots,R_8\)，仍要求 \(P\ne0\)。当 \(R_7\) 与 P 异号且绝对值充分大，(2) 必成立，阈值无需读三低槽：\(R_7\) 在 Q 中只贡献 \(-\alpha R_7/2\)，可先取充分大的固定 \(\alpha_*\) 使所有 \(\alpha\ge\alpha_*\) 有 \(P\kappa<0\)，再用 \(Q(\alpha_*)\) 与首项异号。

## 2　真门及二次式对

取 \(V_8\) 为次数至多八且缺七次项的空间。AA 的 A 普通有序图允许
\[
 \begin{aligned}
 D&=X^8+A X^6+B X^5+\chi X^3\bmod E,\qquad L=X^4+kX^2+\ell X,\quad e=X^4+aX^2+bX,\\
 T&=DL-P_0,\qquad P_0\in\langle X^6,X^5,X^3\rangle,\\
 M&=(T+\omega D)e+\gamma T+Z,\quad Z\in V_8,\qquad
 N=qT+\nu D+n,\quad n\in E,\\
 Y&=M^2-N^2+rT+sD\bmod E .                                            \tag{3}
 \end{aligned}
\]
八次的 E 项可任取；T 换代表时只差 \(\mathbb RD+E\)，可调整 \(\omega,Z\)、半差与读出。N 的常数可吸入末读出。此处不假设 \(V_8\) 的每次自由取值都是真门。令
\[
 h=\chi-A\ell-Bk+2k\ell,\qquad h_e=\chi-Ab-Ba+2ab.
\]
若二者非零，确能读成六门。前三门用 \(X^2,X^4\) 和
\((X^4+cX^2+mX)(X^4+(A-c)X^2+(B-m)X)\)，取 \(A-2c\ne0,\ m=(\chi-cB)/(A-2c)\)，补 E。第四门用 \((D+E_0)L\) 再加 D、E；第五门用 \((T+\omega D+E_1)e\) 再加 T、D、E。对 \(E_i\in\langle X^4,X^2,X\rangle\)，修正量 \(E_i L+\delta D\) 在 \(8,6,5,3\) 槽依次解 \(\delta,(E_i)_2,(E_i)_1,(E_i)_4\)，末主元 \(-h\)；换 e 同理。第六门乘 \(M+N,M-N\) 再读出。守卫坏点不能直接算真逆。

现在取 \(q=0\)。若 \(\nu=0\)，则 \(S=M,\ R_{14}=0\)，故不在范围内。于是
\[
 \alpha=\nu^{-2}>0,\quad M=S+\nu^2/2,\qquad
 S-\alpha R=(N/\nu)^2-2tT-\alpha sD\bmod E,\qquad t=\alpha r/2.
\]
右式减去 \((N/\nu-tL)^2\) 次数至多八、缺七次；在这个平方根中调常数即可让余差次数至多六，故必有 \(Q(\alpha)=0\)，
\(D=[\sqrt{S-\alpha R}]_+\equiv N/\nu\bmod E\)。按此重选 D、T，N 的常数也重选，得
\[
 N=\nu(D+tL),\quad \alpha s=t^2,\quad
 \Delta:=S-\alpha R-D^2\equiv 2tP_0+t^2(L^2-D)\pmod E.                 \tag{4}
\]
\(\Delta\) 次数至多六，以 \(\delta_i=\Delta_i\ (i=6,5,3)\) 记其三项。对固定根，这三数可随 \(R_6,R_5,R_3\) 分别任取。\(t=0\) 只能在三数全零时使用。

给定正根，取
\[
 u=x-A,\ v=y-B,\ U=u-A=\alpha R_{14},\ V=v-B=\alpha R_{13},\quad
 \xi=a-k,\quad \eta=b-\ell .
\]
\(M\) 的 \(14,13,11\) 槽给
\[
 a+k=u,\quad b+\ell=v,\quad
 \xi\eta=uv+2(\chi+Av+Bu-z)=\kappa.
\]
最后一式用 \(2\chi+2AB=z-\alpha R_{11}\) 即得 (1)。先假设 \(\kappa v\ne0\)，令 \(\eta=\kappa/\xi\)。定义
\[
 p_0=(S-DLe)_{12},\quad W=S-DLe-p_0DL,\quad
 C=e\Delta+2tW-t^2 e(L^2-D).
\]
剩余的 \(12,10,9,7\) 槽分别给 \(\gamma=p_0-\omega\) 和
\[
              (C_{10},C_9,C_7)=2t\omega(\xi,\eta,A\eta+B\xi).
\]
故要解
\[
 \mathfrak a=C_7-AC_9-BC_{10}=0,\qquad
 \mathfrak b=\xi C_9-\eta C_{10}=0.                                    \tag{5}
\]
反向在 \(t\ne0\) 时取 \(\omega=C_{10}/(2t\xi)\)，由 (4) 唯一补 \(P_0\)，再用任意 \(Z\in V_8\) 补足 M 的剩余项，即为 (3) 的同靶实解。

写 \(\mathfrak a=a_0+a_1t+a_2t^2,\ \mathfrak b=b_0+b_1t+b_2t^2\)。直接展开得
\[
\begin{array}{ll}
 a_0=c_0+(\delta_5\xi+\delta_6\kappa/\xi)/2,& b_0=\delta_5\xi-\delta_6\kappa/\xi,\\
 a_1=c_1,& b_1=-v\xi^3/4+c_3\xi+c_4/\xi-\kappa^3/(2\xi^3),\\
 a_2=c_2+(V\xi+U\kappa/\xi)/2,& b_2=-V\xi+U\kappa/\xi,
\end{array}                                                             \tag{6}
\]
其中 \(c_3,c_4\) 可由 (5) 读出，不依赖 \(\delta_i,S_7\)（在 D 固定时），且
\[
 c_0=\delta_3+(u/2-A)\delta_5+(v/2-B)\delta_6,\quad
 c_1=2\operatorname{res}(S/D)=-4\alpha Q'(\alpha),\quad
 c_2=\alpha\kappa'(\alpha).
\]
第二式用 \(\deg W\le10,\ W/D\equiv S/D\) 模多项式，及 \(\deg\Delta\le6\) 直接微分。还可核
\(h_e,h=c_2+2UV\ \pm(V\xi+U\kappa/\xi)/2\)，加号为 \(h_e\)。特别
\(c_2^2-UV\kappa=\alpha^2\Gamma\)。

## 3　实穿越，不从复次数猜实数

先取一般的 \((\delta_5,\delta_6)\)，要求
\(\delta_5\delta_6(U\delta_5-V\delta_6)\ne0\)。用 \(t\in\mathbb {RP}^1\) 把两式各除以 \(1+t^2\) 连续到无穷。此处无穷不是逆：若 \(b_2=0\)，必有 \(\xi^2=U\kappa/V>0\)，于是
\(a_2=c_2\pm\sqrt{UV\kappa}\ne0\)。取第二式的零曲线，记第一式除后的函数为 H。曲线对一般 \((\delta_5,\delta_6)\) 光滑：有限 t 上第二式对 \(\delta_5\) 的偏导非零，故由 Sard 及半代数性可删坏值；无穷处 \(b_2'=-2V\ne0\)。

在 \(\xi\) 的每个半轴分别操作，记 \(\sigma=\operatorname{sgn}\xi\)。当 \(|\xi|\) 很小、很大时恰有两实根，下表依绝对值由小到大列主项及 H 的符号（符号列再乘 \(\sigma\)）：
\[
\begin{array}{c|cc|cc}
 &t_{\rm small}&t_{\rm large}&H_{\rm small}&H_{\rm large}\\ \hline
 0&-2\delta_6\xi^2/\kappa^2&\kappa^2/(2U\xi^2)&
       \operatorname{sgn}(\delta_6\kappa)&\operatorname{sgn}(U\kappa)\\
 \infty&4\delta_5/(v\xi^2)&-v\xi^2/(4V)&
       \operatorname{sgn}\delta_5&\operatorname{sgn}V .
\end{array}                                                             \tag{7}
\]
这是 (6) 中 \(b_1^2\gg |b_0 b_2|\) 的两根展开。把半轴截在这些端部，取包括 \(t=\infty\) 的整曲线，得紧光滑一维流形，每半轴只有表中四个边界点。没有把判别式为零处另当边界。

**断言：** 若 \(\Gamma>0\)，无论 \(c_0\) 如何，(5) 至少有两个不同实点，暂允许 \(t=0\) 或读出守卫失效。若 \(\delta_5 V,\delta_6 U\) 异号，每半轴的四端中恰奇数个为正，各自至少有一条异号端点弧，成立。若两者同号，每半轴四端中正号为偶数。此时只须逼出某半轴一条弧上的两点 H 严格异号：若该弧两端异号，还有另一条异号弧；若两端同号，该弧已有至少两个零点。

* \(UV\kappa<0\) 时 \(b_2\) 从不消失。若 \(\delta_5 V,\delta_6 U\) 均正，则 \(b_0 b_2<0\) 处处成立，两根分别从零端通到无穷端，表中两端符号相反。若均负，则 \(b_0 b_2>0\)。若途中判别式有零，取从无穷端走来的首次合根，表中该端两根异号，已得所求。否则两根同号且不重，较小的绝对值分支贯通，表中小根两端异号。
* \(UV\kappa>0\) 时，记 \(z_0=U\kappa/V,\ z_1=\delta_6\kappa/\delta_5\)，均正且不同。选 \(\xi^2\) 从 \(z_0\) 到 0 或 \(\infty\) 中**不含** \(z_1\) 的一段。该外端大根的 H 符号为 \(\sigma\operatorname{sgn} V\)。取 \(\sigma\operatorname{sgn} V=-\operatorname{sgn}c_2\)，则 \(z_0,t=\infty\) 的 H 与之外端大根异号，因为 \(|c_2|>\sqrt{UV\kappa}\)。
  若两积均正，开段上 \(b_0 b_2<0\)，两实根都贯穿，至少一根趋向射影无穷（根积的绝对值趋于无穷），任一根在外端都同大根符号。若两积均负，开段上 \(b_0 b_2>0\)，从外端走遇到首次合根即已得证；若未遇到，则较大绝对值根贯通且趋于射影无穷。两种情形都得异号路径。这里即使只取一条通到射影无穷的路径，也要在完整的紧一维流形上用上述端点论证。

## 4　为什么一般冻结后**每个**末槽都能真读回

固定 \(S,D,\alpha\) 但留出 \(S_7\) 可变，\(R_{14},\ldots,R_7\) 按 \(S-D^2=\alpha R\) 在这些槽定义。此时 \(c_1\) 随 \(S_7\) 仿射变化、斜率 2，其余 (6) 的系数不变；再独立取 \(\delta_5,\delta_6\) 和 \(c_0\)。在有限 t 的光滑曲线上写
\[
       L_*=\mathfrak a-c_0-c_1t
       =c_2t^2+\tfrac12\{(\delta_5+Vt^2)\xi+(\delta_6+Ut^2)\kappa/\xi\}.
\]
以下三个事实只需 \((\delta_5,\delta_6)\) 一般。

1. \((t,L_*)\) 是浸入。否则 \(\mathfrak b=\partial_\xi\mathfrak b=\partial_\xi L_*=0\)。前两式对 \(\delta_5,\delta_6\) 的行列式 \(2\kappa/\xi\ne0\)，而第一、三式相容另要
\(t b_1/\xi=2t^2(V-U\kappa/\xi^2)\)。后者是 \((\xi,t)\) 的真代数限制，故坏值至多一维。
2. \((t,L_*)\) 只有有限对异点重合。写另一坐标为 \(\xi'\ne\xi\)，相同 t。若 \(\xi'=-\xi\)，由 \(\mathfrak b=0\) 和
\((\delta_5+Vt^2)\xi^2+(\delta_6+Ut^2)\kappa=0\) 唯一解两标签；关联集维数至多二。若 \(\xi'^2\ne\xi^2\)，两条 \(\mathfrak b=0\) 唯一解出
\(\delta_5=Vt^2+t f,\ \delta_6=Ut^2+t g\)，其中 \(f,g\) 只依赖两角。另须
\((\delta_5+Vt^2)\xi\xi'=(\delta_6+Ut^2)\kappa\)，代入后的 \(t^2\) 系数 \(2(V\xi\xi'-U\kappa)\) 并非恒零。关联集维数仍至多二，故一般两标签的纤维有限。
3. 标记 \(t h h_e=0\) 只有有限个，任意两个标记的 \((t,L_*)\) 不同。固定 \(h h_e=0\) 的有限角后，\(b_0,b_2\) 不共零；若两个这样的角同 t、同 \(L_*\)，上项两种解法都只剩 t 一个参数。至于 \(t=0\)，有 \(\xi^2=\delta_6\kappa/\delta_5,\ L_*=\delta_5\xi\)，不同角不重合。

称标记及 \(L_*+c_1t\) 在曲线上的临界点为坏点。除了有限个 \(c_1\)，没有两坏点同值。否则按半代数选择、分段光滑性，在一个 \(c_1\) 区间上有两条不同的光滑点列同值，且各自恒属标记或恒属临界点。值的导数都是 t（标记固定，临界点沿曲线的导数项为零）。故它们有相同的 \(t,L_*\)，按 2 都得固定。按 1 固定点不可能对一段 \(c_1\) 都临界，按 3 又不能同为标记，矛盾。还删去 \(c_1=0\)，使 Q 根简单。

上述一般性确实可在 **F** 上一次要求，不用删 \(R_3\)。参数 \(S,D,\alpha,\delta_5,\delta_6\) 有 \(15+7+1+2=25\) 个，映到 25 个 F 坐标；对 \(P\ne0\) 至多四个原像。条件 \(\kappa v=0\) 本身只占真代数子集，其余按上述逐层删去的半代数集维数也至多 24，像同样可用真代数闭集覆盖。这里不把 \(c_0\) 列为冻结参数。

于是每个 \(R_3\) 取 §3 至少两点中的一个好点，\(t h h_e\ne0\)，(5) 在 \((\xi,t)\) 的 Jacobian 非零。先解简单 Q 再解 (5) 并按 §2 回读，给整个 \(\tau=0\) 面上的局部光滑右逆。沿 q 在 (3) 中额外有
\[
 \partial_q R_{15}|_{q=0}=-2\nu\operatorname{res}((D+tL)T/M)=-2\nu h_e\ne0.
\]
第一等式用 \(R_{15}=2\operatorname{res}\sqrt Y\)，此处 \(M-\sqrt Y=O(1)\)；第二式用
\(M/T=e+\gamma+\omega De/T+Z/T=e+\mathrm{const}+O(X^{-2})\)，取至 \(X^{-5}\) 的相对逆级数即可。故为完整 27 槽的有序正则逆，\(\nu=\pm1/\sqrt\alpha\) 给两种次序。对固定 F 的紧 \(R_3\) 区间可取有限个这样的逆邻域，得到一致开片；对受紧集约束的 \((F,\tau)\)，[J15 §1](../J15/README.md) 取 \(j=3\) 给一致的两尾，故开片可乘**整线**。

最后，即使冻结特殊，只要 (2) 成立，就在 \(S,D,\alpha,\delta_5,\delta_6\) 参数中逼近：严格号保持，\(\kappa v=0\)、两标签和倾斜的例外均可避，\(R_3\) 任取。故原靶在 \(q=0\) 真门像的闭包中。这里的逼近允许冻结本身变化；不把极限宣称为同冻结的有限真门点。

## 5　反向射线与不可越过的推理界限

若每个正根都有 \(\Gamma<0\)，则每个根都有 \(UV\kappa>0\)。令 \(\lambda\to+\infty\)，同一靶取
\[
 R_6=-\lambda R_{14},\quad R_5=-\lambda R_{13},\quad
 R_3=-\lambda\{(xR_{13}+yR_{14})/4-3p/5\}.
\]
在任一正根，\(\delta_5=\lambda V+O(1),\ \delta_6=\lambda U+O(1),\
 c_0=-3\lambda c_2/5+O(1)\)；最后一式用 \(c_2=\alpha p-5UV/2\)。在 (6) 中，\(\mathfrak a\) 的含角部分绝对值至少
\[
 \sqrt{\kappa(\delta_5+Vt^2)(\delta_6+Ut^2)}
 \ \ge\ \sqrt{UV\kappa}\,(\lambda+t^2-C).
\]
这是两项同号的算术几何均值界。无角项绝对值至多
\(|c_2|(3\lambda/5+t^2)+|c_1||t|+O(1)\)。因 \(\sqrt{UV\kappa}>|c_2|\)，一致压过后式；正根有限，故所有模板都不通。必要性用 §2，未用 \(v\ne0\)。若 Q 无正根，直接不通。

例：
\[
 S=X^{16}+3X^7/2,\quad R=X^{14}+X^{13}-5X^{11}/2+2X^7
             -\lambda(X^6+X^5-3X^3/2).
\]
\(32Q=-5\alpha^4+13\alpha^3-32\alpha+24\) 在 \(\alpha>0\) 严降（导数在 \(13/10\) 达到负的最大值），唯一正根 1。此时
\(\kappa=5/4,\ U=V=1,\ c_2=0,\ c_1=13/8,\ c_0=-33/256\)，
\(\delta_5=\lambda+113/128,\ \delta_6=\lambda-27/128\)。若 \(\lambda\ge1\)，含角绝对值严格大于 \(\lambda-27/128+t^2\)，后者减 \(33/256+13|t|/8\) 不小于 \(\lambda-1\)。

但这些射线最高变化项均是六次，故 [J15 §1](../J15/README.md) 沿同靶射线充分远处三图都有实际正则逆。**不能**据 \(q=0\) 的失败认定 A 失败，更不推出共同开缺口。本文也未解决一般 \(\tau\) 或所有零面冻结的联合稠密性。

## 复验

同目录，Python 3.11+，SymPy，跨核另需 python-flint 0.9.0，保持断言：

    python3 -B verify-a-seam.py
    python3 -B verify-a-seam.py --cross

脚本从 (5) 重建 (6)、守卫、角端系数及 §5 有理例。跨核不用消去结果判原图秩：从 32 组有理参数独立重建六门，验证非自由槽、零面法向导数和原有序映射的完整 27 阶有理 Jacobian。正负号只校验所选坐标，不当作度或总逆数。实穿越、一般性与一致双尾用上面的经典证明，未做端到端 Lean。
