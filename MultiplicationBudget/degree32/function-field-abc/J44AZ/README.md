# J43/J44　同靶实逆的三张阶梯：共同最低区与对偶驻值

沿 [J44AE](../J44AE/README.md)，首一、中心化，最后才抹掉
\(E=\langle1,X,X^2,X^4\rangle\)。写
\(Y=X^{32}+tX^3+\sum_{i=5}^{30}z_i X^i\)，冻结 **同一** \(z\)；以下一般性均指删去真代数闭集，未要求每个实靶都满足。

**结果。** 一般竖线上，三张图的实际无符号逆数，分别只差一个非负整数底数，就由一列定向高度复原。所有 A、B 的真实逃逸都不改邻室逆数；这里用的是有序逃逸**芽的双向延拓**，不是从净有向跳数零推出这一点。计算高度不必先有任何普通高度的整纤维：可在同一力矩空间中求局部势的驻值。固定力矩后，A、B 共用一个五维二次曲面上的八次旗二次反读，A 强制在分歧处，B 强制在非分歧处；有限 C 用其中的八次圆锥曲线和三次谱方程，C 的反射端却正落在谱行列式的一阶奇异处。不同高度的力矩**各自**求，不给三图强加同一法向。

因此，若三份累积跳量没有**共同最低开区间**，整条线不可能穿过共同开缺口；若有，沿该线只须在其中一处做一次三图底数核验。下文没有证明所有一般 z 的三个最低区总不交，也没有在交集内认证一次三图全空。不是 \(d(6)\) 的判定。

**来源边界。** [J44G §4](../J44G/README.md) 已有七槽距离消元及四槽收缩；[J44AY](../J44AY/README.md) 是另一选槽的同靶恢复。这里不是再以槽数或形状维数为结果。[J44AA §§2–4](../J44AA/README.md) 已给含逃逸的共同力矩根基、A 均值正交、候选八次至多二个及 C 三次谱式；[J44AB](../J44AB/README.md)、[J44AC](../J44AC/README.md) 给有限折的不可约、轨道、分离与非固有控制。反射和有序逃逸用 [J44AD §6](../J44AD/README.md)、[J44AE §§1–5](../J44AE/README.md) 以及那里所引的 [上游](https://github.com/nuodeng33/open-math-lean-studies/tree/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis)。以下增加的是无符号跳量的完整接合、共同最低区判据和由力矩**正向**造出临界高度与方向的降维变分式，不把单图非空、单一有向数或局部样本当作联合判决。

## 1　无符号阶梯及开缺口

取 [J44AA §2](../J44AA/README.md) 的有序参数（A 先用 \(Z\in V_8\) 独立的扩图），约去四个自由末读出，得三张 27 元图 \(F_i\)。普通高度取在公共有限 étale 好开集内，并避开下文各坏像。记 \(n_i(t)\) 为不同实逆数，A、C 各只对自己的半差两号取轨道；B **不取商**。在普通高度，这些参数均可按原六门读回。**§1 的折、芽与临界源不可约性全在 AA 图上使用**。与 [J44AX (1)](../J44AX/README.md) 的原门参数在一般开集双向相同；A 必须额外避开 \(h_e=0\)，不是全空间同构，见 §2。把 AA 和 AX 两图的真坏源像都列为普通高度的删点即可：各有序源维数 27，坏源像维数至多 26，普通高度只删有限点。总有序数是 \(2n_A+n_B+2n_C\)。

在一般 z 逐一记下：

* 每张图实际有限实折轨道的高度 \(r\)。令 \(\lambda dF_i=0,\ \lambda(X^3)=1\)，\(v\ne0\) 属于源核，记
\[
 w_i(r)=2\,\operatorname{sgn}\lambda(d^2 F_i[v,v]).
\]
* C 的三个真实反射半图在边界 \(\tau=0\) 的实原像高度 \(r\)，写 \(F_{C,j}\) 如 §6。取规范相同的边界余法向，记
\[
 w_C(r)=\operatorname{sgn}\lambda(\partial_\tau F_{C,j}).
\]

每项只在所属图上记；其它跳量为零。**只记实际实点**：例如一对非实、共轭后交换的有序点不能算一个实轨道。以上有限，彼此异高（同轨道只记一次），横截且符号非零。把
\[
 W_i(t)=\sum_{r<t}w_i(r),\qquad
 m_i=\min_{\rm ordinary} W_i,\qquad b_i=\min_{\rm ordinary} n_i .
\]
则在所有普通高度
\[
                  n_i(t)=b_i+W_i(t)-m_i. \tag{1}
\]
这里 \(\min\) 包括两尾，非在删除的事件点上取。相对底数的偏离本身就是逐图的真逆下界，不需已知普通逆。若以 \(2,1,2\) 加权相加，合并阶梯的最小值等于三份最小值的相应加权和，当且仅当有共同最低开区间。

**证明。** 由 AB–AC，有限临界源几何不可约；其一般像上只有一折轨道，无别图同高折，也无任何图的非固有原像。删去不支配竖线基底的壁投影、二维以上余维的坏像及横截失败投影。这里与下文每个至多 25 维的坏像，忘掉三次槽后仍至多 25 维。普通高度容易再选：有限个真闭集的方程在一般线上不恒零。对有限正则点用逆函数定理；在实折上先解高 26 槽，所得曲线以 v 为切向，余下高度二阶导正是上式，故由左到右得带向的 **两个** 实根增减。A、C 的交换给相同的一侧，折点不固定；若一般实壁靶的两个复临界点无一个实，则没有实跳量。

C 的 D 无界逃逸按 AE §5 对一般竖线**整线**删去（投影维数至多 25），非仅删有限高度。D 有界、半差无界的反射则不能删：AE §5 的局部 proper 半图、唯一反射恢复、边界完整 Jacobian 和与 A、B 真实逃逸及各有限临界壁的分离，给恰一个有 \(\tau>0\) 的交换轨道出入，侧向由 \(\lambda(\partial_\tau F_{C,j})\) 决定。

还须证明 A、B **每次**真实逃逸带来的无符号总改变量是零。否则，即使邻域两侧都有实点，也不能使用 (1)。在删点两侧分别取充分短区间，分出有限条有序、实解析半代数逆芽（有限 étale 上的局部逆，缩区间后半代数分片）。有界芽有极限，无界芽可取趋于无穷的子列。下列延拓对无界芽逐条做：

1. 用 AD §6 的 B 三图 \(\alpha,c,\beta\) 或 AE §§2–4 的 A 五图 F0、F1、F2、Q0、Q1。其估计给出的不只是极限靶有某个补偿逆；是该逃逸列自身的换元量在至少一图有有限子列极限。使用原源图闭包正规化时可直接提升芽取子列：一般竖线所遇无穷分量上的真闭坏中心像已删（AE §1）。若需补四槽，按 AE §1 先选一般固定四槽，约化逆与完整逆逐点三角互定，逃逸等价。
2. 换元在原有序开集上有理可逆。A 的 (AE 2) 保留带号的 q，用 \(V=2uw/D,\ \nu=(j-V)/q\) 反解；Q0、Q1 取 \(a=1/s,\ q=sQ\)，Q1 再作所列的 b 平移缩放，不开平方。B 的图分别按 \(1/\alpha,1/c,1/\beta\) 缩放和反代 AD (2)、(3)，其中 \(\alpha\) 图连同三约束一起使用。换元的真源分母可在普通高度先全避开；边界的坏主元及完整横截失效已由 AD、AE 的维数删除。
3. 在所得实边界点，带横参的完整输出局部可逆（有约束时在光滑约束面上）。沿同一 z 得一条穿过该点的解析逆，且该子列必须在此局部逆上。回到**同一有序源**的各个有理式，分母不恒零，因为子列上可用。故是两侧都定义的实亚纯芽。它在原侧重获原芽：在趋近端点的子列上相等，局部反函数亦半代数，半代数一维相等集遂含一个端区间。另一侧仍满足原式，且至少一坐标有极点。
4. 两种换元若重获同一芽，亚纯延拓唯一，故给同一对侧芽；反向重复给双射。A 最后才除以二。没有要求逃逸高度本身有有限实逆。

特别是 AX 的 A 也许在 AA 有界时因 \(h_e\to0\) 而逃逸。这里两邻室在普通高度已与 AA 一一对应，不再另计这一项。若跟踪 AX 芽，AA 有界正则极限的局部逆同样可用 \(h_e\) 等有理式亚纯反代；AA 一般折上这些主元由 §7 保证非零。

综上只有所列出入，列外删点不改计数。减去各自最小值即 (1)。这不是以定向计数不变替代无符号计数。

**两向使用。** 对固定一般 z，在共同最低区任取一个普通 t，用三张完整有限代数的无权 Hermite 迹型签名检查总有序数是否为零（或任一严格的完整实逆检验）。若为零，所有共同最低区的普通点同样为零，且每一点在完整靶空间有共同空邻域；若非零，这条线不穿过任何开缺口。共同最低区为空时也不穿过。反过来，真共同开缺口必含某个一般 z 和普通 t，此时由 (1) 所有 \(b_i=0\) 且三阶梯同时最低。这是**每个待定 z 至多一处底数核验**，前提是已完整取得事件和次序；没有把某条线当作所有 z。

## 2　对偶包络：从力矩到同一个 z 的高度和折向

写 \(m=(m_5,\ldots,m_{30})\)，\(m_3=1,\lambda(X^i)=m_i\)，未列槽取零；\([P,Q]=\lambda(PQ)\)，投影与 Gram 均用这个对称型，**不假设正定**。以下给 (1) 的事件算法，所有局部支一起用，不声称任一支全局单值。

对任一有限型，设 27 个源坐标为 a。先在固定 m 解
\[
            d_a\lambda(F(a))=0,\qquad H_\lambda=d^2_a\lambda(F(a)).
\]
在一般事件点 \(H_\lambda\) 可逆（§7）。于是局部有支 \(a(m)\)，设
\[
 \psi(m)=\lambda(F(a(m))),\qquad
 U_{ji}=\partial_{a_j}F_i,\quad i=5,\ldots,30
\]
（此处 \(F_i\) 指槽）。对任一 26 维 z，只取
\[
 d_m(\psi-m\cdot z)=0,\qquad r=\psi-m\cdot z.                        \tag{2}
\]
确因 \(d_m\psi=F_{5..30}\)，这是**同一完整高部**，不是各张势独立挑选别的高部。更有
\[
 D_m^2\psi=-U^\top H_\lambda^{-1}U,\qquad
       \det H_\lambda\,\det D_m^2\psi=v^\top H_\lambda v,             \tag{3}
\]
其中 \(v_j=(-1)^j\det U_{\widehat j}\) 删第 j 行。第一式隐式微分，第二式由互补子式展开（26 为偶数）。在普通折上 \(v\ne0\) 生源核，故两行列式给 §1 的折向。沿任意变坐标，驻点 Hessian 作合同变换，符号不受负行列式换元影响。

§§3–5 将固定 m 的问题降成低维势；反读的乘子、实平方符号、所有分母、秩和普通折须逐项核实。可最后对原式验 (2)、(3)。这既不把清分母根算成事件，也不要求每个实 m 有实支。一般 z 不会遇到下面任何真坏支的像，证明见 §7。

### 原坐标与可逆换元

写 \(E_+=\langle X^4,X^2,X\rangle,\ J=\langle X^6,X^5,X^3\rangle,\ V_8=\langle1,X,\ldots,X^6,X^8\rangle\)，
\[
 H=X^8+A X^6+B X^5+\chi X^3,\quad
 T=X^{12}+pX^{10}+qX^9+(\chi+Aq+Bp-2AB)X^7+T_J,\quad T_J\in J,\quad
 I_H=\langle H,E_+\rangle .
\]
原旗恢复用 \(h=\chi-A(q-B)-B(p-A)+2(p-A)(q-B)\ne0\)；前四门见 [J44AW §1](../J44AW/README.md)。以下用 H、T 的八个形状槽。令 \(P=T+bH+f\)，\(D_*=H+d,\ D=D_*+c\)，其中 \(f,d\in E_+\)。各行各用自己的变量，模 E：
\[
\begin{array}{ll}
 A& K=T+jH+f_K,\ e=X^4+g_2 X^2+g_1 X,\ M=Ke+u+\alpha P+\gamma,\\
  & F=M^2-\rho^2P^2+r_0T+s_0H,\quad u\in I_H,\ f_K\in E_+,\ \rho\ne0;\\[2pt]
 B& Q=P+\gamma,\ K=P+N_I+n_0,\ N_I\in I_H,\\
  & F=Q(KD+U_0)+\beta D,\quad U_0\in E;\\[2pt]
 C& M=T+iH+f+\gamma,\quad N\in I_H,\\
  & F=D(M^2-N^2+\eta H+W)+\beta M,\quad W\in E.
\end{array}                                                        \tag{4}
\]
各行 27 维。以下核对同 AX (1) 的双向性；X 的常数项与标量乘子不混用。

* A 的原 G 为 \(M-\rho P-\gamma\)，原差为 \(2(\rho P+\gamma)\)，末读出补 \(2\rho\gamma P+\gamma^2\)。反向由差的首槽定 \(\rho\)，常数定 \(\gamma\)，去常数后除以 \(2\rho\) 得 P；由 \(G-Ke\) 的 T 坐标定 \(\alpha-\rho\)，余下定 u。
* B 设原去常数十二次为 \(K_0=T+jH+f_K\)，原另一个十二次为 Q，原第五门修正为 \(u_T T+u_H H+u_E,\ u_E\in E_+\)，原末读出 \(rT+sH\)。令 \(c=u_T,\ n_0=u_H-cj,\ K=K_0+n_0,\ U_0=u_E-cf_K-n_0(d+c)+r,\ \beta=s-br\)。反向由常数 \(r=U_0(0)+n_0c\) 再三角回代。
* C 令原去常数两十二次为 \(K_0,P_0\)，第五门修正与末读出同上。令 \(M=(K_0+P_0)/2+u_T/2,\ N=(K_0-P_0)/2,\ \eta=u_H-u_T i,\ W=u_E-u_T f-u_T^2/4+s-ri,\ \beta=r\)。反向由 \(u_T=2\gamma\)、\(r=\beta\) 与 W 的常数恢复 s，再三角回代。原两排列只差 N 的符号。

与 **AA §2** 对照：B 的两个整十二次因子依次为 \(Q,K\)，其内层 F 为 \(U_0\)，改半和差是多项式同构；C 取 \(\kappa=\eta,\ F=W-\eta(d+c)\)，亦然。A 则 (4) 与 AX 仅在 \(\rho\ne0\) 作上述同构，(4) 与 AA 还须 \(h_e\ne0\)：AA 取
\[
 \nu=j,\quad \gamma_A=\alpha,\quad Z=f_K e+u+\alpha(bH+f)+\gamma,
 \qquad N=\rho P.
\]
逆向由 \(N_{12}=\rho\) 定 P，再据 §3 的八列主元分解 Z。这里 \(r_0,s_0\) 就是 AA 中的两读出。若从 AX 直接到 AA，则由 \(G(G+2(N+\gamma))=M^2-(N+\gamma)^2\) 知 AA 读出是原末读出**减去** \(2\gamma N\) 的 T、H 两槽。故 AX→AA 的额外换元奇异不能用 AB 的几何不可约性吞掉。

## 3　共同二次曲面；A、B 的旗分歧不同

设 \(\mathcal W=\{P:\deg P\le12,\ P_{11}=P_0=0\}\)。在 §7 的一般有限事件处
\[
 \mathcal Q_\lambda=\{[P]\in\mathbb P\mathcal W:
   \lambda(P)=\lambda(P E_+)=\lambda(P^2)=0\}                         \tag{5}
\]
是光滑五维二次曲面，截去 \(12,10,9,7\) 四槽得光滑圆锥曲线 \(\mathcal Q_{8,\lambda}\)。这里写几何维数，不保证每个仿射片都有实点。确因 \(\ker\lambda\) 在两种次数范围内分别以 \(E_+\) 和 \(X^k-m_k X^3\) 作基，其中 k 分别跑 \(5,6,7,8,9,10,12\) 或 \(5,6,8\)；全 Gram 与 \(E_+\) 块可逆，正交余部秩为 7 或 3。

A、B 的 P 均在 (5)。更精确，先在八个形状变量上切
\(\mathcal B_0:\lambda(H)=\lambda(T)=0\)，由三槽知光滑六维。用 \(I_H\) 非退化解
\[
 P=T-\operatorname{proj}_{I_H}T,\quad g=\lambda(P^2),\qquad
             \mathcal B=\mathcal B_0\cap\{g=0\}.
\]
这是 \(\lambda(P I_H)=0\) 后的唯一 P。设三行
\[
 L=(m_6,m_5,1),\quad R=(\lambda(PX^6),\lambda(PX^5),\lambda(PX^3)),\quad
 S=(q-2B,p-2A,1).
\]
\(L,R\) 独立时，沿 \(T_J\) 的 \(\ker L\) 有 \(dg=2R\)，故 \(\mathcal B\) 光滑五维。反之给 (5) 中 \(P_{12}=1\) 的 P，H 满足
\[
 \lambda(H)=\lambda(PH)=0,\qquad P_7=\chi+Aq+Bp-2AB,\quad
 p=P_{10},\ q=P_9.                                                   \tag{6}
\]
再由 P 唯一定 b、f、T。前两式给仿射线，第三式至多二次；在以下守卫下并不恒零。其微分三行正是 \(L,R,S\)。

### A：分歧为真二重；均值降成六次，再只需四维驻定

置 \(h_e=\chi-g_2 B-g_1 A+2g_2g_1\ne0\)。此时
\(e E_++\langle H,E\rangle=V_8\)，因为 \(6,5,3\) 槽在消去 8 后的三阶主元为 \(\pm h_e\)。故 (4) 的 M 也可独立写为
\[
             M=(T+jH)e+\alpha T+Z,\qquad Z\in V_8 .
\]
自由变 Z 得 \(M\perp V_8\)。变 \(r_0,s_0,b,f,\rho\) 得前述 \(\mathcal B\) 约束。取 \(i=j-b\ne0\)。对任一 \(\delta H\in J\)，配合 \(\delta T_J=-j\delta H\)，保持 p、q 固定，则 \(\delta T_7=S\cdot\delta H\)。对 \(\lambda(F)\) 微分，Z 正交消掉 \(-\alpha j\delta H\) 项，结果为
\[
        2\rho^2 i R+(s_0-jr_0)L+\mathrm{const}\cdot S=0 .
\]
故 \(R=\xi L+\omega S\)。写
\[
 x=p-2A-m_5,\quad y=m_6-(q-2B),\qquad
 u=xX^6+yX^5-(m_6x+m_5y)X^3 .
\]
§7 保证 \(xy\omega\ne0\)；u 张成 \(\ker L\cap\ker S=\ker L\cap\ker R\)，(6) 沿此线一次项为零，二次系数 \(-2xy\ne0\)。A 落在真分歧；§4 的 B 则三行可逆。

现在严格说明如何反向求 A。先用独立 M 的表示解 b、f 驻定，P 取上述投影。在 \(\mathcal B_0\) 上置 \(L_0=X^4+(p-A)X^2+(q-B)X\)；\(HL_0-P\in V_8\)。同一个 M 重写作 \((P+iH)e+\alpha P+Z'\)。固定 i 后其余均值变量等价于在下列仿射空间上自由变化：
\[
 P L_0+\mathcal U_i,\qquad \mathcal U_i=V_8+\langle P,(P+iH)X^2,(P+iH)X\rangle .
\]
这是平移加可逆三角变换（\(e-L_0\) 的两槽自由，\(\alpha\) 吸收 \(iHL_0\) 中的 \(iP\)）。解去均值为 \(M=(1-\operatorname{proj}_{\mathcal U_i})P L_0\)。势
\[
     \mathcal A(i)=\lambda(M^2)
     =\frac{\det\operatorname{Gram}(\mathcal U_i,P L_0)}
                 {\det\operatorname{Gram}(\mathcal U_i)}
\]
用所列有序基。只有两列随 i 线性变，每个行列式至多四次，导数分子至多六次（七次抵消）。取分母非零、导数分子**单**根的实 i，故局部解出 i。此时还得到 \([M,He]=0\)，由未投影式对 i 求偏导即知。

原问题现在是 \(\mathcal A\) 在 \(\mathcal B\) 上驻定，且
\(d\mathcal A=\rho^2 dg\) 在 \(\mathcal B_0\) 上的比例**严格为正**。理由是 \(\rho^2\) 正好作 g 的负乘子，\(r_0,s_0\) 则作 \(\lambda(T),\lambda(H)\) 的乘子；全部约束微分独立，所以唯一反读，\(\pm\rho\) 为一个轨道。各步解出的自由方向本身驻定，故沿已解截面微分与原偏导相同，不曾对势作正定最小化假设。

更进一步在分歧除子 \(\det(L,R,S)=0\) 上，置
\(u^\perp=(1-\operatorname{proj}_{I_H})u\)，取变动
\[
       \dot H=u,\qquad \dot P=-i u^\perp .
\]
这确是 \(\mathcal B\) 切向：p、q 固定，\(\dot P_7=0=S u\)，
\(\lambda(\dot P)=0,\ \lambda(\dot P I_H)=0,\ [P,u]=[P,\dot P]=0\)，故 (6)、正交及 g 全部保持到一阶。沿此方向势导数自动零：只须对 \((P+iH)e+\alpha P+Z'\) 显式变分，得
\(i(\operatorname{proj}_{I_H}u)e+\alpha\dot P\)，与 M 正交，因为 \(e E_+\subset V_8,\ [M,He]=0\)。
而
\[
         (\dot R-\omega\dot S)u=-i\lambda((u^\perp)^2)+4\omega xy\ne0
\]
为 §7 的横截守卫，说明分歧除子光滑、该方向横穿它。故求上述六次的支后，**只须在四维分歧除子上驻定**，即可恢复全部五维驻定。仍要验乘子正号及整套守卫。

## 4　B：非分歧旗与四次谱

在 (4) 写 \(N_I=N_H H+n\)，定义
\[
       \widehat n=n_0+cN_H,\qquad
       \widehat U=U_0+c(N_I-N_H D_*+n_0).
\]
这是可逆三角平移，\(\widehat U\in E\)。展开得到
\[
 \lambda(F)=\lambda(QP D_*)+\lambda(QD_*N_I)
       +c\lambda(QP)+\widehat n\lambda(QD_*)+\lambda(Q\widehat U)
       +\beta\lambda(H).                                             \tag{7}
\]
因此 11 个独立乘子是 \(N_I,c,\widehat n,\widehat U,\beta\) 的坐标。先看后四组的七条约束：
\(\lambda(H)=0,\lambda(Q E)=0,\lambda(Q D_*)=0,\lambda(QP)=0\)。
因 \(\lambda(E)=0\)，它们按可逆行变换正是
\(\lambda(H)=\lambda(T)=0,\ \lambda(P I_H)=0,\ \lambda(P^2)=0\)，即 §3 的 \(\mathcal B\)。其上 \(\lambda(QP D_*)=\lambda(P^2 D_*)\)。与 A 不同，B 在一般折处有
\(\det(L,R,S)\ne0\)，所以 (6) 至多二根且当前根简单。

余四式是
\[
 D_*\in\ker G_Q,\qquad G_Q=(\lambda(Q vv'))_{v,v'\in I_H}.
\]
\(E_+\) 块可逆时前三个相应方程定 d，末式等同 \(\det G_Q=0\)。这是以 \(\gamma\) 为变量、首系数 \(\det\operatorname{Gram}(I_H)\ne0\) 的四次。取规范 \(D_*=H+d\) 后，Schur 余式为 \(\lambda(QD_*^2)\)，其 \(\gamma\) 导数为 \(\lambda(D_*^2)\ne0\)，因为 d 的导数方向已正交。故得五维光滑谱支，约束全独立。

在此谱支只取
\[
                       \mathcal P_B=\lambda(P^2D_*)
\]
的驻点，按 (7) 唯一反读乘子。无须人为交换十二次；这是 B 的第一因子 Q 与另一因子 K 各自指定的源。B 的势及 A 的势在恢复点都等于 \(\psi\)。

## 5　有限 C：一维谱支与实际平方

取 (4) 的 C。固定 D 时 M 的自由空间为
\[
 M_b+J_D,\quad M_b=X^{12}+(\chi-2AB)X^7,\qquad
       J_D=\langle X^{10}+BX^7,\ X^9+AX^7,\ V_8\rangle.
\]
先解 M 和 \(\beta\) 的驻定：
\[
     \lambda(M)=0,\qquad \lambda((DM+\beta/2)J_D)=0 .               \tag{8}
\]
这是 11 阶带边矩阵，左上块为 \((\lambda(D vv'))_{J_D}\)，边为 \(\lambda(J_D)\)，角为零。由守卫可逆，故得唯一 M、\(\beta\)，势剩
\[
            \mathcal P_C=\lambda(DM^2),\quad
 \lambda(F)=\mathcal P_C-\lambda(DN^2)+\lambda(D(\eta H+W)).
\]
\(\eta,W\) 的约束 \(\lambda(D\langle H,E\rangle)=0\) 正是
\([D_*]\in\mathcal Q_{8,\lambda}\)：\(\lambda(D)=\lambda(H)=0\)，其余化为 \(\lambda(D_* E_+)=0,\ \lambda(D_*^2)=0\)。由光滑性，五约束独立且 c 自由。

设 \(G_D=(\lambda(Dvv'))_{I_H}\)，此处承载的是 **八次** D。写 \(N=a n,\ n=H+e_N,\ e_N\in E_+,\ a\ne0\)。用可逆 \(E_+\) 块解
\(\lambda(D n E_+)=0\)，令 \(\sigma=\lambda(D n^2)\)。在圆锥曲线上，用 \(D_*,E_+\) 作基，c 方向的 Gram 在首行首列全零，余块为 \(\operatorname{Gram}(E_+)\)。因此
\[
 \det G_D=0\quad\Longleftrightarrow\quad\sigma=0
\]
为 c 的三次谱式，首系数
\(\lambda(D_*^3)\det\operatorname{Gram}(E_+)\ne0\)，且
\(\partial_c\sigma=\lambda(n^2)\ne0\)。

在这一维谱支上取 \(\mathcal P_C\) 的驻点。反读
\[
                       a^2=\lambda(M^2)/\lambda(n^2)>0.              \tag{9}
\]
确因 \(-a^2\) 是 \(\sigma\) 的乘子，五约束不随 c 变，(8) 给 \(\partial_c\mathcal P_C=\lambda(M^2)\)。六条约束独立，余下乘子 \(\eta,W\) 唯一定出。两号只算一个轨道。特别地，实谱点若 (9) 失败，不能当实折点。

## 6　C 的三种反射：动法向，不能只在固定力矩解

用 AE §5 真实半图，写 \(\tau\ge0\) 为横向变量：
\[
 F_{C,j}=D(M^2-2e w-\tau w^2+K_j+\kappa D+W)+\beta M\bmod E .        \tag{10}
\]
* \(j=1,2\)：\(e=X^j,\ w\in U_j=\langle D,X^4,X^{3-j}\rangle,\ K_j=0\)。
* \(j=4\)：\(e=X^4+(AX^2+BX)/2,\ w\in U_4=\langle D,X^2,X\rangle,\ \chi=AB/2+\tau\delta,\ K_4=\delta X^3\)。

M 仍按 (8) 之前的仿射参数，\(W\in E\)。在 \(\tau>0\)，可取 \(N=e/\sqrt\tau+\sqrt\tau\,w\)（常数平移吸收入读出），因 \(e^2/\tau+K_j\in E+\mathbb RD\)；负侧不是实提升。事件在 \(\tau=0\)，D 的维数依次为 7、7、6。

先用 (8) 解 M 和 \(\beta\)，仍得到 \(\mathcal P_C\)。在 \(\tau=0\) 对 \(W,\kappa,-2w,\delta\)（末项仅 \(j=4\)）的线性系数记
\[
      g_j(D,m)=\lambda\big(D(E,D,e U_j,\ [X^3]_{j=4})\big),           \tag{11}
\]
括号指按各基逐列列出，共 8、8、9 个标量；**对 D 微分时 U 的 D 列也要微分**。在 §7 的守卫上
\[
  \operatorname{rank}\partial_D g_j=7,7,6,\qquad
  \operatorname{rank}\partial_m g_j=8,8,9 .
\]
故 \(g_j=0\) 向 m 空间的投影是浸入，局部各支余维 1、1、3；不是整个力矩空间上的自由函数。

固定 z，在这一约束面上求 \(\mathcal P_C-m\cdot z\) 的驻点，值为高度 r。严格地，用
\[
 d_{D,m}(\mathcal P_C-m\cdot z)+\mu\,d_{D,m}g_j=0,\qquad g_j=0 .
\]
独立性给唯一乘子 \(\mu=(W,\kappa,-2w,[\delta]_{j=4})\) 的坐标。D 微分正是边界源其余驻定，m 微分补齐同一个 z；反向原实事件显然满足。用 \(\lambda(\partial_\tau F_{C,j})\) 的符号读跳向，固定边界坐标求导，**第四型包括 \(\chi\) 引起的 D、M 等变化**。

**和有限谱的精确接缝。** (11) 保证 \(D_*\) 仍在 (5) 的八次截面上，但不预设该截面光滑。由 \(\lambda(DE)=\lambda(D^2)=0,\ \lambda(D e U_j)=0\) 和 \(e^2\in E+\mathbb RD\) 知 \(e\in\ker G_D\)：e 和 \(U_j\) 去常数后张成 \(I_H\)。若秩至多二，行列式一阶导已全零。若秩三，任取固定 m 下保持前五约束到一阶的 \(\dot D\)，则
\(\lambda(\dot D E)=\lambda(\dot D D)=0\)，所以 \(\lambda(\dot D e^2)=0\)。基移动中可保持 e 的 \(E_+\) 坐标不动；即使随公式动 e，交叉项也由核条件为零。故行列式沿**整个**约束切空间一阶为零，特别在 c 方向是重根或恒零，绝不能把有限 C 的简单根公式 (9) 延伸到这里。这一判断不假定反射处三次首项仍然非零，也不把 D 无界事件混入反射。

## 7　可重复证书与一般性

本目录两条命令只依赖 Python 3 及 python-flint 0.9.0，不访问网络：

~~~sh
python3 -B verify-dual-heights.py
python3 -B verify-dual-heights.py --cross
~~~

全部有限域运算在 \(\mathbb F_{101}\)，不作浮点微分。按 (4) 原式逐坐标次数至多四；单坐标与两坐标同时位移时的次数至多六（H 在两坐标下至多一次，T 至多二次，M 至多三次），故脚本的中心差分及二阶极化精确。反射式单坐标次数至多六，第四型用 \(\delta\) 占第三个参数槽，末槽为 \(\tau\)。带边矩阵用 \(\beta/2\) 的归一。

有限三行 base 依次为 \(h,\det\operatorname{Gram}(E_+)\)、八次及十二次的 §3 整个核超平面 Gram 行列式、\(\det H_\lambda\)、任取核基的一维折型、式 (3) 左侧第二个行列式。均非零。guard 顺序：

* A：\(I_H\) 行列式、\(\rho\)、\(V_8\) 行列式、投影掉 \(V_8\) 的三阶分母、六次导数分子在根处的导数、\(x,y,i,\omega\)、横截量、\(h_e\)。另验分歧行列式为零、六次根与均值恢复。
* B：\(I_H\) 行列式、三行行列式、\(G_Q\) 的 \(E_+\) 主元、\(\lambda(D^2)=\lambda(D_*^2)\)。
* C：a、\(\lambda(D_*^3)\)、\(G_D\) 的 \(E_+\) 主元、\(\lambda(N^2)\)、(8) 主元。

反射三行依次为完整 Jacobian、(8) 主元、(11) 对 D 和 m 的两秩、谱矩阵秩、横向配对、\(E_+\) 和两整块行列式。第四型八次整块在样本上为零，不作可逆假定。--cross 增验原 AX 的回读与首两槽、精确余子式版 (3)、B 的谱投影和乘子平移、C 的带边反读与半差方向、反射核和一阶消失等。输出见 [crossJ44AZ.log](crossJ44AZ.log)。

**为什么可用于所有一般高度，而不是从样本猜。** 三个有限见证是模 101 的有序源点；秩 26 且核方向二次型非零，故原 Jacobian 行列式沿源核导数非零（伴随矩阵为非零的核与余核外积）。沿此非零方向一元 Hensel 提升，得特征零临界点，所有列出的非零有理量保持非零。由 (4) 与 AA 的局部同构（A 的见证同时通过 \(\rho h_e\ne0\)）及 AB 的 AA 临界源几何不可约，任一上述失败都是该源的真闭子集或受这种集合控制，其像闭包维数至多 25。反射边界则直接是仿射 26 维，秩的非零子式用整点约化已足。故可和 §1 的删除同步。脚本的作用是保证**通用守卫**，绝非从模 101 点判真有序实解、正负号、底数或高度次序。

最后的实计算仍需对所研究 z 收齐所有通过守卫的实事件（折点取原有序实提升再作所定的商），给高度的实次序并核验或排除共同最低区。势的存在、每个事件可恢复、每个力矩守卫可通过，三者都没有消去这个量词。本页是经典推导和精确有限证书，未作 Lean 形式化。
