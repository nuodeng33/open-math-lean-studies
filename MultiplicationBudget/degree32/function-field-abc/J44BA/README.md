# J43/J44　把 B 的有序实逆拆成两张同靶阶梯

固定 [J44AZ V2](../J44AZ/README.md) 的同一竖线
\[
 Y=X^{32}+\sum_{i=5}^{30} z_iX^i+tX^3 \pmod {E},\qquad
 E=\langle 1,X,X^2,X^4\rangle.
\]
一般性指删去真代数闭集；以下在一般实 z 上工作。数 B 的不同**有序**实逆，不作交换商。普通高度按 AZ §1 选取，避开所有事件和真坏像；其上每个所计的逆都可读回真实六门。

**目的。** AZ 的 B 无符号折阶梯有一个不知道的底数。实逃逸虽不改总数，却可能把一个逆从一种 Jacobian 符号转交另一种。这里用全部真实转交给出底数下界，并将其事件降至两旗参数、一个七次式和两个**同靶**余差。七次式之前的二维实梯度有统一非零度；这不是余差的度，更不是有序 B 的全空间不变度。

**归因。** [固定上游 b-beta-orientation.md §§1–3](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/b-beta-orientation.md) 已有双除法、\(\Omega\) 的横截图、\(-\tau\) 的体积因子、常数 c 图的偶体积阶和加权迹型的模四结论，并非本页所得。三种实延拓的穷尽与一般主元用 [J44AD §§2–6](../J44AD/README.md)，它们对**每个**有序实芽的作用用 AZ §1。高部换元和留数方法沿 [J44V §1](../J44V/README.md)、[J44AM V2 §3](../J44AM/README.md)。本页补足整条一般竖线上的**整数**转交、免初值的底数限制及其真实低槽计算。

## 1　共开缺口须满足的转交条件

置 \(D(t)=W_B(t)/2\)，即只累加严格低于 t 的实有限折，折向用 AZ §1。再令
\[
 U(t)=\sum_{r<t}\epsilon_\Omega(r).
\]
第二和只数下文 \(\beta\) 图在 \(\tau=0\) 的真实边界点，r 为该点的实际三次高度，\(\epsilon_\Omega\) 是延拓后**右侧**的有序 Jacobian 符号。按点求和，不把清分母根、非实共轭对或任意其它图的解算入。若有同高的多项则合计。固定 §2 的次序，用正负 Jacobian 拆开普通高度实逆数，得到
\[
 n_B^\pm(t)=C_\pm+D(t)\pm U(t).                                           \tag{1}
\]
确实有限真折生灭一对异号逆，分别贡献同一折向一次。有限正则逆不跳；逃逸芽双向一一对应。§2 证明只在 \(\beta\) 图每芽转交一次。\(C_\pm\) 是两尾中负尾的常数，不预设已知。

于是，对任意两个普通高度 s、t，
\[
 n_B(t)\ \ge\ D(t)-D(s)+|U(t)-U(s)|.
\]
只要完整控制两点间的相对事件，这一项为正便保住 t 处的真 B 逆。更强地，记 \(m=\min D,\ m_\pm=\min(D\pm U)\)，极小均在所有普通高度取，含两尾。由每一号非负，分别选 s：
\[
 n_B(t)\ge 2D(t)-m_+-m_-,\qquad b_B=\min n_B\ge 2m-m_+-m_-\ge0.              \tag{2}
\]
最后一步取任一 D 最低区即得。若**末项严格为正**，这整条线不能穿过联合开缺口。反之，若该线上有共同空的普通高度，必有一个整数 \(u_*\) 使
\[
               |U(t)-u_*|\le D(t)-m\quad\hbox{对全部普通 t}.               \tag{3}
\]
特别地，**所有** D 最低区的 U 必须相同。确由 (2) 两个最小值须在每个 D 极小点同时取到；在任意此点取 \(u_*=U\) 得 (3)，反向 (3) 也使 (2) 的末项等于零。

故 AZ 的共同最低区还需通过 (3)。只通过此关仍须核三图底数，不能推空。本页没有为任意一般 z 证明 (2) 的末项正，也没有给出同靶三图全空点。这里的有向数不是把非 proper 图赋予全局 Brouwer 度。

## 2　固定有序体积；哪个芽真的转交

恢复四个 E 自由末槽，如 AD §1，此为和四维恒等的三角等价。目标坐标顺序选
\[
 (30,29,27,28,26,25,23,24,22,21,20,18,17,16,15,14,13,12,8,4,2,1,0,
   19,11,10,9,7,6,5,3).
\]
首项为 \(X^{32}\)，31 槽为零。整十二次第一因子记 T，作
\[
 Y=VT^2+PT+R,\quad \deg P,\deg R<12,\quad T=WV+L_0,\quad \deg L_0\le6.
\]
取
\[
\begin{aligned}
 L&=X^4+kX^2+\ell X,\quad H_b=X^8+AX^6+BX^5+\chi X^3,\\
 H&=H_b+H_4X^4+H_2X^2+H_1X,\quad U_4=X^4+(A-k)X^2+(B-\ell)X,\\
 J&=L+a-\alpha/2,\quad W=J-\alpha,\quad V=H+\alpha U_4+C,\\
 h&=\chi-A\ell-Bk+2k\ell,\quad K=V-U_4W-hX^3,\\
 T&=HJ+sJ+xX^2+yX+d+FX^6+GX^5+jX^3 .
\end{aligned}
\]
于是 \(((L_0)_6,(L_0)_5,(L_0)_3)=(F,G,j+\alpha h)\)。对 \(i=11,10,9,7,6,5,3\) 令 \(\pi_i S=S_i-V_i S_8\)。按 AD (2)，有
\[
 \pi R=0,\quad \pi P=\pi\{\alpha(hX^3V-U_4L_0)+\alpha^2U_4K-\alpha^3U_4^2
 +(V-\alpha U_4)(e_2 X^2+e_1X)-\beta(L_0-\alpha hX^3)\}.                   \tag{4}
\]
其余 P、R 各五槽自由。这是有序原仿射图的多项式坐标：从 \(V,W,L_0\) 改为上式的 H、a、C 与 T 低部仅作三角平移。原八次因子为 \(V-\alpha U_4-\beta\)，另一十二次因子、末读出按 AD §2 恢复。有限源次序为
\[
 (k,\ell,\chi,H_4,H_2,H_1,a,C,e_2,e_1,P_8,F,G,P_4,j,P_2,P_1,P_0,
 R_8,R_4,R_2,R_1,R_0,A,B,\alpha,x,y,s,d,\beta).
\]
整体反向只交换两号。

依 AD §6、AZ §1，一般竖线只需在以下三张图核实旧体积。每芽取一张到达的图；三情形按 T 整体有界与否、\(\alpha\) 有界与否互斥。由 AD 的有界子列及局部逆，旧有序芽在两侧为同一实亚纯芽。

* 只有第一因子常数 c 发散时，取 \(w=1/c\) 并把 \((\alpha,\beta,e_2,e_1)\) 写成 w 乘四个变量。去常数除式的读出为三角平移，故体积因子为单位乘 \(w^2\)，两侧保号。
* T 有界而 \(\alpha\) 发散时，取 \(w=1/\alpha,\ \beta=b_0/w^3\)。这两列给 \(-w^{-5}\)。按 AD (3)，
\[
 h=wP_{11},\quad (L_0)_3-kG-\ell F=w\Psi,\quad
 \Psi=(V_4-A^2)P_{11}+BP_{10}+AP_9-P_7.
\]
以 \(P_{11},\Psi\) 替换 \(\chi,(L_0)_3\) 得 \(w^2\)；以 \(P_{10},P_9\) 替换 \(e_2,e_1\) 为三角单位。再用 (4) 中的低三行乘 \(w^3\)，将 \((F,G,P_{11})\) 换成 \((P_6,P_5,P_3)\)。左端对后三者为 \(w^3 I\) 乘可逆行变换；右端在边界消元主式为
\[
 b_0F=-(A-2k),\quad b_0G=-(B-2\ell),\quad b_0P_{11}=2(A-2k)(B-2\ell).
\]
这里 \(b_0\ne0\)，故再得 \(w^9\)。合计单位乘 \(w^6\)，仍保号。
* T 和 \(\alpha\) 有界、\(\beta\) 发散时，令
\[
 \tau=1/\beta,\qquad (F,G,j)=\tau(p_6,p_5,p_3).
\]
(4) 在 \(\tau=0\) 正则。新源依原顺序把 F、G、j、\(\beta\) 换成 \(p_6,p_5,p_3,\tau\)，体积因子正是 \(-\tau\)。记 \(\Delta_{31}\) 为新图对目标的 Jacobian 行列式，\(\Delta_{30}\) 为在 \(\tau=0\) 删去 t 行、\(\tau\) 列的行列式。一般线上两者均非零（§5）；因此固定其余槽时 \(d\tau/dt=\Delta_{30}/\Delta_{31}\)。旧 Jacobian 在右侧的符号为
\[
             \epsilon_\Omega=-\operatorname{sgn}\Delta_{30},              \tag{5}
\]
左侧恰相反。正反换元与局部逆唯一性确保每个此类芽对恰计一次。边界本身没有被算作有限逆。

## 3　\(\Omega\) 的七行反读

以下只在 \(\tau=0\)。\(\operatorname{res}\) 表无穷远 \(X^{-1}\) 的系数，不带负号。可先把 t 和 E 任取；\(\Omega\) 的实际高度最后恢复。固定两旗 A、B，依 §2 目标前七项顺序：
\[
 k=(Y_{30}-3A)/2,\quad \ell=(Y_{29}-3B)/2,\quad
 \chi=(Y_{27}-6AB-6A\ell-6Bk-2k\ell)/3,
\]
\[
 a=\frac{\operatorname{res}(Y/(H_b L)^2)}{2h},\quad
 \Delta=Y-H^3(L+a)^2,\quad \deg\Delta\le24,\quad\Delta_{23}=0,\quad
 K_0=-\operatorname{res}\frac{\Delta}{H^2L}\bigg/h.
\]
H 的三个低位由 28、26、25 槽定。确如 J44V §1，\(H^3J(J+\alpha)\) 与 \(H^3(L+a)^2\) 在这些指定槽相同。由 \(U_4J=H-hX^3\bmod E\)，\(VT^2\) 中 \(\alpha U_4\) 乘积在 23 槽少的 \(\alpha h\) 正由 \(TP_{11}X^{11}\) 补回；T 中新增的低位至多影响 24 槽且不影响 23。把 28、26、25 先消掉再比 23，调 a 的主元为 \(2h\)：取 \(\operatorname{res}(Y/(H L)^2)\) 时 H 的三个低位不影响结果，因 \(Y/(H^3L^2)\) 从 1 开始，缺负一、负二、负三及负五次项。故上式选的 a 恰使 23 相合。

继续按目标顺序消去 \(C,e_2,e_1,P_8,p_6,p_5,P_4,p_3,P_2,P_1,P_0,R_8,R_4,R_2,R_1,R_0\)，(4) 的三个 p 主元为 \(-1\)，其余均为 \(+1\)。首 23 行主元积
\(2^2\cdot3^4\cdot(2h)\cdot(-1)^3=-648h\)。
余下按 \(19,11,10,9,7,6,5\) 槽测试。写 \(R=Y\bmod T,\ T=HJ+sJ+xX^2+yX+d\)，取
\[
 \mathcal G=\left(
 \operatorname{res}\frac{YJ}{T^2},\ R_{11},\
 \operatorname{res}\frac{YX}{T},\ \operatorname{res}\frac{YX^2}{T},\
 \operatorname{res}\frac{YJ}{T},\ R_6-AR_8,\ R_5-BR_8
 \right).                                                               \tag{6}
\]
对这七个未读槽分别为对角 1 的下三角。前 23 项回读时无需先知道 19：正向图的对应槽是可依次求解的。末六式为首一余式的 \(11,10,9,7,6,5\) 约束（在前三个高余式为零后才把含 J 的一项简化成第 7 槽）。第一式确为商条件：
\[
 \operatorname{res}\frac{YJ}{T^2}
 =\operatorname{res}\frac{P J}{T}
 =P_7-A P_9-B P_{10}+(A^2-H_4)P_{11}.
\]
这里 \(J/T=1/H+O(X^{-16})\)，而 (4) 给 \(P_{11}=\alpha h,\ V_4=H_4+\alpha,\ (L_0)_3=\alpha h\)，故上式等于零。反之，前 23 个输出已固定，(6) 在相应七槽上各有唯一解，故 \(\mathcal G=0\) 即完整投影匹配。最后
\[
                      t^\sharp=Y_3-R_3+\chi R_8                          \tag{7}
\]
给所需高度，右侧与测试时任选的 \(Y_3\) 无关。

直接作 Laurent 展开还有
\[
 \operatorname{res}\frac{Y}{T^2}=\alpha h,\quad
 \operatorname{res}\frac{YJ}{T^2}=\operatorname{res}\frac{Y}{H^2J}
      =h(\alpha^2/4-K_0),\quad
 \operatorname{res}\frac{YJ^2}{T^2}=\operatorname{res}\frac{Y}{H^2}=:\mathscr R.
                                                                            \tag{8}
\]
验证：置 \(u=sJ+xX^2+yX+d\)。由
\(Y=H^3J(J+\alpha)+\Delta'\)，\(\Delta'=\Delta+\alpha^2H^3/4\) 次数不超过 24，缺 23 槽。先取 \(u=0\)，用 \(\operatorname{res}(H/J)=h\)，并注意 \(\Delta/(H^2J)-\Delta/(H^2L)\) 至多为零次且缺负一次项。展开 \((HJ+u)^{-2}\) 时一阶修正只须验
\[
 \operatorname{res}u J^i\left(\frac1J+\frac{\alpha}{J^2}
                   +\frac{\Delta'}{(HJ)^3}\right)=0\qquad(0\le i\le2).
\]
其中 \(u\) 缺三次，\(J\) 缺三次；最后一项乘 \(uJ^2\) 至多零次且缺负一次。二阶修正也至多零次且缺负一次，更高项无贡献。故实事件在守卫下只能取
\[
                   K_0>0,\qquad\alpha=\pm2\sqrt{K_0}.
\]

## 4　真正的四次势与七次式

固定 (8) 的一号，置
\[
 v=xX^2+yX,\quad T_0=HJ+v,\quad
 g_0=\operatorname{res}\frac{Y}{T_0},\quad j_0=\operatorname{res}\frac{YJ}{T_0}.
\]
形式对数势 \(\Phi=\operatorname{res}\big(Y\log(T/X^{12})\big)\) 在所需阶只取有限项。由 (8) 对 d、s 的 Hessian 正是 \(\operatorname{diag}(-\alpha h,-\mathscr R)\)，不是一般地只有一项。故 (6) 第 2、5 行唯一解出
\[
                 d=g_0/(\alpha h),\qquad s=j_0/\mathscr R.
\]
代回得到相差常数的势
\[
 \Phi_*=\operatorname{res}Y\left(
        \frac{v}{HJ}-\frac{v^2}{2(HJ)^2}+\frac{v^3}{3(HJ)^3}\right)
             +\frac{g_0^2}{2\alpha h}+\frac{j_0^2}{2\mathscr R}.           \tag{9}
\]
式中留数作用于整个乘积。按链式法则，梯度正是 (6) 的**第 4、3 行**。\(Y/(HJ)^3=1/J+\alpha/J^2+O(X^{-12})\)，故 \(g_0,j_0\) 的二次部分分别为 \(2xy,2\alpha xy\)。于是四次项与纯三次项恰为
\[
       C_*x^2y^2,\qquad -\ell x^3/3+y^3/3,\qquad
            C_*=\frac{2}{\alpha h}+\frac{2\alpha^2}{\mathscr R}.
\]

**前缀定理。** 对每一组 \(h\ell\alpha\mathscr R C_*\ne0\) 的上述实旗，\(\nabla\Phi_*\) 对任意给定右端的复仿射纤维长度为 7，实映射 proper 且度为 \(-1\)。因此总有实零点，但它只完成前五个测试。

证明：把两个梯度分量减去右端后按三次齐次化。在无穷直线上只有两个轴点。在 \(x=1\) 处以 y 和齐次元为局部变量，第一行在齐次元的线性项为 \(-\ell\)，没有 y 线性项；第二行的 y 线性项为 \(2C_*\)。另一端 \(y=1\) 类同，以 1 代 \(-\ell\)。故两点横截。任何共同射影曲线都须交无穷直线，矛盾；Bézout 得仿射长度 \(9-2=7\)。对紧的系数与右端集合（上述守卫不灭），实根一致有界：否则取子列趋于某个无穷点，与逆函数定理在该恒定点的局部唯一性相反。可以把所有混合三次及以下低项线性缩掉，沿途 proper。余下势 \(C_*x^2y^2-\ell x^3/3+y^3/3\) 的梯度在原点局部度零（首齐次对为 \((-\ell x^2,y^2)\)，球面非零但遗漏方向）。非零实根满足 \(x=2C_*y^2/\ell,\ y=-2C_*x^2\)，恰一个，Hessian 行列式为 \(-12 C_*^2x^2y^2\)。故度为 \(-1\)。

对**任意**固定 \(Y_{7..30}\)，有开旗使两号同时满足守卫。取 \(A=r^2/4,\ B=-r^3/4\) 且正 r 足够大；按 \(Y_i/r^{32-i}\) 作缺次缩放，旗归一为 \(1/4,-1/4\)，极限靶 \(X^{32}\)。在该靶与该旗直接有
\[
 h=-5/8,\ a=19/128,\ K_0=1297/245760,\quad
 \mathscr R=5701/56623104,\qquad
 \mathscr R^2-64K_0^3 h^2<0.
\]
末式保证 \(\mathscr R+\alpha^3h\ne0\) 对两号成立；\(\ell=3/8\)。连续性给断言，无需所有靶用统一 r。

**实际剩余项。** 写
\[
 \Phi_{*x}=-\ell x^2+b(y)x+c(y),\qquad
 \Phi_{*y}=D_0(y)x^2+e(y)x+g(y).
\]
b、\(D_0\) 首项分别为 \(2C_*y^2,2C_*y\)，c 至多二次，e 至多一次，g 首项为 \(y^2\)。令
\[
 L_1=D_0 b+\ell e,\quad N_1=D_0 c+\ell g,\qquad
 P_7=-N_1^2+L_1(ec-bg).
\]
此处 \(P_7\) 是新消去式，不再表示商多项式的第七系数。\(L_1\) 三次首系数 \(4C_*^2\)，消去式七次首系数 \(-8C_*^3\)。由 \(\ell\Phi_{*y}+D_0\Phi_{*x}=L_1x+N_1\) 得在 \(L_1\ne0\) 时
\[
 x=-N_1/L_1,\qquad \Phi_{*x}=\ell P_7/L_1^2 .
\]
所以对同一 z 的所有事件，守卫后只需求两个 \(\alpha\) 叶上的
\[
 P_7=0,\qquad R_6-AR_8=0,\qquad R_5-BR_8=0
                \qquad\text{变量 }(A,B,y).                               \tag{10}
\]
**不得丢掉最后两项**，也不得对不同根分别匹配。然后按 (7) 与测试高度 t 比较。

## 5　符号、一般性及不可省略的假设

在事件根上定义：
\[
 \Delta_7=\det\frac{\partial\mathcal G}{\partial(A,B,\alpha,x,y,s,d)},\quad
 \Delta_4=\det\frac{\partial(\Phi_{*x},\Phi_{*y},\pi_6R,\pi_5R)}
                     {\partial(A,B,x,y)},\quad
 \Delta_3=\det\frac{\partial(P_7,\pi_6R,\pi_5R)}{\partial(A,B,y)} .
\]
后两式在所选叶上用 \(d\alpha=2\,dK_0/\alpha\)，每次已消变量都随动。则
\[
 \Delta_{30}=648h\Delta_7,\qquad
 \Delta_7=(\alpha h)^2\mathscr R\Delta_4/2,\qquad
 \Delta_4=-\Delta_3/L_1,\qquad
 \epsilon_\Omega=\operatorname{sgn}(h\mathscr R\,\Delta_3/L_1).              \tag{11}
\]
第一式为前 23 主元积乘隐式回读其余七项的符号 \((-1)^7\)，因 (6) 对余下输出为单位下三角。第二式行顺序改成 \(1,2,5,4,3,6,7\)，列顺序改成 \(\alpha,d,s,A,B,x,y\)，均为奇置换；前三主元是 \(h\alpha/2,-\alpha h,-\mathscr R\)。第三式用 \((L_1 x+N_1,\Phi_{*x})\) 替前两行，行变换行列式 \(-\ell\)，先消 x（第 3 列移至首列为偶），得 \(L_1\cdot(\ell/L_1^2)\Delta_3\)。同理 \(\det \operatorname{Hess}\Phi_*=-P_7'/L_1\) 在梯度根上成立。最后用 (5)。

这里只在**一般** z 声称 (10) 完整。理由是 \(\tau=0\) 的有序边界源就是 30 维仿射空间。守卫
\[
 h\ell\alpha\mathscr R C_*L_1 P_7'\Delta_{30}\Delta_{31}\ne0
\]
可在依次去掉前面分母后检验；§6 的第一个有理点即在同一源上证明它们同时不恒零。故所有坏源的像闭包维数至多 29。投掉 t 留下 30 项时可一并避掉；\(\Delta_{30}\ne0\) 也保证投影支配且一般纤维有限。四个 E 槽可平移（只改 R 的四个自由槽），或为一般 z 先选一般 E。每个 (10) 的好实根都有唯一完整边界源恢复，反向每个一般竖线上的实事件都在内，因而 (11) 可逐根算。特殊 z 的分母零不能按无解处理。

类似地，把边界源投到 \((Y_{7..30},E,A,B)\)，也为 30 维。这里对每个满足上节开条件的旗和高标签，前五式的任何实根都能在**某一组** \(Y_6,Y_5,Y_3\) 上完成：最后两条低余式以 \(+1\) 主元各定一项，最后再用 (7)。因而该投影含实开集。剔除上段的坏像后，一般高标签、一般允许旗的实前缀根，在各自低槽都给 \(\Delta_{31}\ne0\) 的横截图，且有两侧的真实有限 B 逆。此结论不能把低三槽改为预先指定的值。要在实际同靶上应用 (2)，仍须控制 (10) 的真实交点及 (7) 相对有限折的高度，或另证否定 (3) 的一致机制。

## 6　独立重放

仅需 python-flint 0.9.0，不联网。普通模式核首个有理见证，跨核加测另三组、有限有序原式与体积、势的精确导数、七次消去与 Sturm–Tarski 符号和；全部基于有理数、一阶对偶数与有理多项式。

~~~sh
python3 -B verify-beta-flow.py
python3 -B verify-beta-flow.py --cross | cmp - crossJ44BA.log
~~~

脚本中的 R0 或 r 对应 \(\mathscr R\)，不是余式常数。日志给样本的有序 Jacobian 符号、守卫及前缀 Hessian，不是竖线全事件数或 \(d(6)\) 的结论。本页为经典推导加精确算术检查，非 Lean。
