# J43/J44：三图同一个对数势，四低槽同一个线性扰动

[原图](../J44P/README.md) 都可把**最后被读出的首一因子**当作变量。A 取十六次 \(F=M+N\)，B 取十二次 \(F=M+U\)，C 取八次 \(F=D\)。以下给三图全槽的同一判定形式：
\[
                  \Phi_Y(F)=\operatorname{res}Y\log(F/X^n).
\]
不求实根的对数；一律在无穷远截到所需阶。三图上分别取 9、7、3 个变量的受限驻点，加三个旗数及三个高行条件（按一般秩数）。关键在于：

* 固定其它槽，任意 \(y=(Y_8,Y_6,Y_5,Y_3)\) **只作为一个线性项** \(y\cdot\theta\) 进入同一个势。旗、约束和剩余高行都不变。三种低读出不是三个任意的线性族，而是同一对数坐标中的分裂二次面、平面和三维平面内的 Lorentz 二次面所给的驻点测试。
* 这个表示包括 B/C 的 \(h=0\) 和半差为零的有限情况，不把零秩约束错当光滑流形。A 的一个常数方向可严格商去。在固定 \(y\) 上，各测试是有限原图的**充要条件**，不假设驻点连续、取到极值或带一定指标。
* 这不是宣称正空球已排除。只有作有限 étale 一般判定时才可丢掉稠密源之外的特殊支；计算闭包上的接触仍须保留真实逃逸，如 [J44R](../J44R/README.md)、[J44C](../J44C/README.md) 与 [J44P](../J44P/README.md)。

## 1　公共微分

固定首一中心化 Y，\(S=[\sqrt Y]_+\) 是首一十六次多项式，\(x=S_{14},y_0=S_{13},z=S_{11}\)。沿用 \(E=\langle1,X,X^2,X^4\rangle,\ V_8=\{f:\deg f\le8,\ f_7=0\}\)。多项式部 \([\,]_+\) 含常数，\(\operatorname{res}\) 指负一次项。\(F\) 为 n 次首一，固定 \(F_{n-1}=0\) 与 \(F_{n-2},F_{n-3},F_{n-5}\)，变动空间为这四槽为零的 n 次以下式 \(V(F)\)。

记 \(Q=[Y/F]_+,\ R=Y-FQ\)。则
\[
 d\Phi_Y(dF)=\operatorname{res}(R\,dF/F).
\]
模 F 留数配对在幂基上反三角、反对角为一；\(V(F)\) 恰是 E 的正交补（展开至五阶）。因此要 \(R\in E+\langle R_1,\ldots,R_j\rangle\bmod F\)，等价于在 \(V(F)\) 上
\[
                d\Phi_Y\in
       \operatorname{span}\big\{dF\mapsto\operatorname{res}(R_i\,dF/F)\big\}.    \tag{1}
\]
以下所有“驻点”在奇异处均指 (1) 的**微分属于张成**，不是在某个奇异子集上任意取限制。

取
\[
 \theta(F)=\left([X^{-9}],[X^{-7}],[X^{-6}],[X^{-4}]\right)\log(F/X^n).
\]
去掉四低槽的目标为 \(\widehat Y\)，则 \(\Phi_Y=\Phi_{\widehat Y}+y\cdot\theta\)。四个 E 槽可任取，因为固定的四个最高槽使它们只改势的常数。在 \(V(F)\) 上，\(\theta\) 只仿射依赖 \(F_{n-4},F_{n-6},F_{n-7},F_{n-9}\)，负编号视为零。确因四阶起的两次扰动从八阶起、没有九阶。记 \(D_6=A,D_5=B,D_3=\chi\)，
\[
 d_D=(1,A,B,\chi),\qquad
              d_D\cdot d\theta=\operatorname{res}(D\,dF/F)                \tag{2}
\]
对任何首一 \(D\in V_8\) 成立。C 中 \(D=F\)，故 d 是其三维仿射平面的法向。

## 2　A：分裂二次形与真正商去的常数

\(n=16,\ F_{14}=x,F_{13}=y_0,F_{11}=z\)。固定 \(L=X^4+kX^2+lX\)。令
\[
 q=(F-S)_{12},\quad T=(F-Q)/(2q),\quad D=[T/L]_+,\qquad
 J_A=\operatorname{res}(Y/F),\quad I_A=\tfrac12\operatorname{res}\frac{(F-S)^2}{S L}.
\]
先设 \(q\ne0\)。由高槽直接知 T 为首一十二次且缺 11 次，\(D\in V_8,\ T-DL\in V_8\)。要求
\[
             J_A=0,\qquad d\Phi_Y\in\langle dJ_A,dI_A\rangle.             \tag{3}
\]
确有
\[
 dJ_A=2q\operatorname{res}(T\,dF/F),\qquad
 dI_A=q\operatorname{res}(D\,dF/F).
\]
第一式将 \(Y=FQ+R\) 代入，余项次数不足。第二式可把微分中分母的 S 换 F，差最高零次、缺负一次；又
\((F-S)-qT=(F+Q)/2-S\in V_8\)，由
\((F+Y/F)/2-\sqrt Y=(F-\sqrt Y)^2/(2F)\) 即见。将此差除 L，商属 E。所以 (3) 正好是 \(R\in E+\langle T,D\rangle\)。

\(F\mapsto F+c\) 时 \(Q\mapsto Q-c,\ R\mapsto R+c(F-Q)+c^2\)，\(T\mapsto T+c/q\)。\(I_A,J_A\) 不变，势只加 \(cJ_A\)。故可固定 \(F(0)=0\)，只在其余方向查 (3)，另保留 \(J_A=0\) 正是常数方向的要求。给 \(k,l,I_A\) 三旗数，\(I_A,J_A\) 对 7、3 槽的顺次主元为 \(q,2q\)，故还剩 9 个实变量。

**高行。** 写 \(d=T_{10},f=T_9,g=T_7,\ e=X^4+aX^2+bX\)，其中 \(a=x-d,\ b=y_0-f\)。置 \(G=F-T e\)。只要
\[
 G_{11}=0,\qquad (G-G_{12}T)_{10,9,7}\ \in\ \mathbb R(De-T)_{10,9,7}.      \tag{4}
\]
因为这就是 \(F=(T+\omega D)e+\gamma T+V,\ V\in V_8\)。恢复 \(M=F-qT,N=qT\)，则 \(Y=M^2-N^2+R\) 正是 A；D、T 的 E 项和 T 的 D 项可换代表，N 的常数平移由读出吸收。反向从原图取 \(F=M+N\)，\(Q=M-N\)，则 T 是原十二次代表加 D、E，D 也只改 E，(3)–(4) 都成立。若 \(q=0\)，不作除法，可保留独立的首一十二次 T 缺 11 次，\(D=[T/L]_+\)，要求 \(F-Q\in E+\langle D\rangle\)，沿 (1) 取 \(R_i=T,D\)，仍用 (4)。这也完全等价。一般判定可删 \(q=0\) 的源，因其余源稠密。

**分裂性。** 若 \((q,r,s,t)=(F-S)_{12,10,9,7}\)，则
\[
 2 I_A=2qt+2rs-2q[(x+k)s+(y_0+l)r]
       +q^2[2(x+k)(y_0+l)-z-xl-y_0 k].
\]
这是惯性 (2,2) 的非退化形，\(\theta\) 对四个变量是可逆仿射换元。在 (4) 上更有
\[
 I_A=q^2\operatorname{res}(D/e)/2,\qquad
 \boxed{\theta(F)-\theta(S)=q(2ab,-b,-a,1)} .                            \tag{5}
\]
第一式从 \(2I_A=q^2\operatorname{res}(DT/F)\) 得，因 \(T/F-1/e\) 从负八次起且缺负九次。第二式用 \(g=z-af-bd\) 展开至九阶。这把 A 全部允许低扰动坐标压到同一条秩一锥，未假设该锥每点必可补齐。

## 3　B：仿射平面

取 B/C 的两个公共旗数 \(A,B\)，置
\[
 \chi=\tfrac52 AB-Ay_0-Bx+\tfrac23 z,\quad
 k=x-3A/2,\quad l=y_0-3B/2,\quad L=X^4+kX^2+lX,\quad
 h=\chi-Al-Bk+2kl .
\]
B 取 \(n=12,\ F_{10}=d=A+k,\ F_9=f=B+l,\ F_7=\chi+Al+Bk\)，第三旗数
\[
 I_B=-\tfrac12\operatorname{res}(Y/F^2),\qquad d\Phi_Y\in\langle dI_B\rangle.
\]
由于 \([Y/F^2]_+\) 与 \(X^8+AX^6+BX^5+\chi X^3\) 只差 E，
\(dI_B=\operatorname{res}(Y\,dF/F^3)=d_D\cdot d\theta\)。
故 \(I_B\) 是仿射式，3 槽主元为一，剩 7 变量。驻点恰为 \(R\in E+\langle D\rangle\)。

**高行。** 取实 \(\alpha\) 满足 \(\alpha h=-2I_B\)，不假设 h 非零。置
\[
 \begin{aligned}
 D_0&=[Y/F^2]_{>0}-\alpha\big(X^4+(2A-d)X^2+(2B-f)X\big),\\
 G&=Q-D_0 F-\alpha D_0^2,\quad G'=G-G_{12}F,\quad
 G''=G'-D_0(G'_{10}X^2+G'_9 X).
 \end{aligned}
\]
\(D_0\) 有规定前缀，\(G\) 至多 12 次，11 槽零，因 \(\operatorname{res}(D_0^2/F)=h\)。沿 J44R 记
\(\pi_D(G)=(G_6-A G_8,G_5-B G_8,G_3-\chi G_8)\)。只要
\[
                  G''_7=0,\qquad \pi_D(G'')\in\mathbb R\pi_D(D_0 L-F).   \tag{6}
\]
确因若比例为 \(\zeta\)，则 \(D=D_0+G_{12}-\zeta\)，(6) 恰给
\(Q=D(F+\alpha D+e')+V,\ e',V\in E\)，其中 \(e'\) 的非常数部分是 \(G'_{10}X^2+G'_9X+\zeta L\)，D 列与 E 各自消剩余项。反向读原 B 即得 (6)。比例的右向量为零时要左向量也为零，不以叉积冒充此条件。

## 4　C：三维仿射平面中的 Lorentz 面

沿 §3 的公共前缀，取 \(n=8,\ F=D,\ F_6=A,F_5=B,F_3=\chi\)，第三旗数
\[
 I_C=-2\operatorname{res}\sqrt{Y/D},\qquad d\Phi_Y\in\langle dI_C\rangle .
\]
取实 q 满足 \(h q^2=I_C\)，置 \(K=q^2,\ M_+=[\sqrt{Y/D+K D^2}]_{>0}\)。因为
\[
 \operatorname{res}(D^2/\sqrt{Y/D})=h,\qquad
 \operatorname{res}\sqrt{Y/D+K D^2}=(-I_C+hK)/2,
\]
且 \(M_+\) 与 \([\sqrt{Y/D}]_+\) 只差 E，故
\(dI_C=\operatorname{res}(M_+\,dD/D)\)。第一式按 \(\sqrt{Y/D}\) 的 10、9、7 槽展开；第二式更高次校正度至多 \(-4\)。于是驻点恰为 \(R\in E+\langle M_+\rangle\bmod D\)。当 \(h\ne0\)，用 [J44V](../J44V/README.md) 的 \(D=H_0+2W/3+\gamma\)，
\[
                        I_C=h K_0-Q(W)/3
\]
由平方根展开至 W 二次得，γ 项无留数。这是 \(\theta\) 所在三维平面内的 Lorentz 面，γ 另自由，常规剩 3 变量。\(dI_C=0\) 时要求 \(d\Phi_Y=0\)。

**高行。** 写 \(G=Q+K D^2-M_+^2\)，次数至多 12、11 槽零。取 \(e'=c_2X^2+c_1X\) 满足
\[
              2q(c_2,c_1)=(dG_{12}-G_{10}, fG_{12}-G_9).
\]
将 \(N(q,t)=qD+e'+tL,\ M(t)=M_++G_{12}/2+qt\) 代入
\(J(t)=Q-M(t)^2+N(q,t)^2\)。12、10、9 槽已消，且 \(J(t)-J(0)\in V_8\)，因为 \(M_+-DL\in V_8\)，\(e'L,L^2\in V_8\)。只要
\[
                     J(0)_7=0,\qquad
                 \pi_D(J(t))=0\ \text{有公共实 }t.                     \tag{7}
\]
这是三个至多二次式的**同一实根**测试，二次首向量为 \(\pi_D(L^2)\)。此时 \(J(t)\in E+\langle D\rangle\)，恢复 \(\beta_0M(t)\) 读出时其商 \(\beta_0[M(t)/D]_+\) 也在 E，故得到原 C。反向直接。\(q=0\) 则不除 q，保留 \(c_2,c_1\) 两个未知量。

## 5　共同低靶上的精确联系与边界

三节的高行和水平值约束皆与 \(y\) 无关：A、B 改的项低于 F，C 只改商常数，且该常数不影响 (7)；各留数的次数也够低。于是同一四槽 y 在相同的 \(\theta\) 坐标下分别切到 (3)、§3 或 §4 的驻点，且该点满足其高行，正是三图之一可取实逆。**只找到驻点而不查高行不成立。**

A 取 (5) 的参数，若比较相同斜率 \(A,B\)，它的 \(\chi_A=g-Af-Bd+2AB\) 与 B/C 的 \(\chi_{BC}\) 满足
\[
 \boxed{\chi_A-\chi_{BC}=\tfrac13 h_*
               -\tfrac12(A-2a)(B-2b)},\qquad
                  h_*=z-3xb-3y_0a+12ab.
\]
特别 (5) 之锥在 \(q\ne0\) 的法向是 \((1,2a,2b,2ab)\)。B/C 平面法向取 \(A=2a,B=2b\) 时，第四分量恰为 \(2ab+2h_*/3\)。所以两种法向相同**当且仅当** \(h_*=0\)；这不是断言存在同一实逆，也不是某组斜率已实现。这个量还会直接出现在 A 的驻点紧性条件里。

以上按完整有序正规式，真门另有一般守卫时取稠密源闭包或用 [J43](../J43/README.md) 同一有限 étale 开集。变秩图像、无穷源仍需按真实极限处理，不能把 (1) 的乘子只在一个开片消去再宣布联合判定。

## 6　复验

用 python-flint 0.9.0，D 是上游 ebd7f53001554bc0566b20fc881f3adabeaf2797 的 MultiplicationBudget/degree32。
~~~sh
python3 -B verify-log-moment.py
PYTHONPATH="$D/synthesis:$D/a_exchange/boundary_chart:$PYTHONPATH" python3 -B verify-log-moment.py --cross
~~~
未特化检查分裂极性、秩一锥、共同斜率关联；30 份精确有理 A/B/C 原式逐 33 槽交叉，含 B/C 的 \(h=0,q=0\)。等价证明是经典推导，非 Lean。
