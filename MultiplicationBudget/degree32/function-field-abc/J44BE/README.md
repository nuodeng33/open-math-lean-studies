# J43/J44　B 的两条无穷角支，在同一完整目标上互补

设
\[
 Y=X^{32}+\sum_{i=5}^{30}Y_iX^i+Y_3X^3\bmod E,\qquad E=\langle1,X,X^2,X^4\rangle.
\]
用**实际系数**分三块：
\[
 B^+=(Y_{15},\ldots,Y_{30}),\qquad z=(Y_7,Y_9,\ldots,Y_{14}),\qquad
 y=(Y_3,Y_5,Y_6,Y_8).
\]
闭包一律取完整 27 维实目标空间；不是说在冻结若干槽的纤维内也可以逼近。

* **单角。** 在 16 维高部 \(B^+\) 上，§2 的一个实角条件即保护全部 **11 个**其余槽：目标都在 B 类实像闭包。角条件含真实的光滑超曲面片。不是说在面上有有限参数的真根。
* **双角。** 在 §5 的有理高部 \(B^+_0\)，除去 z 中**一张明确的仿射超平面**，任给紧集 \(K_z\) 留在其余部分，都有 \( \{B^+_0\}\times K_z\) 的一个 23 维开邻域 \(\mathcal O\)，使
\[
                    \mathcal O\times \mathbb R^4\ \subset\
                 \overline{\operatorname{im}B}\ \cup\
                 \overline{\operatorname{im}A}.                         \tag{1}
\]
  按相同公式还可变动双角高部。内盒由两条 B 支轮换承担，在普通开集上给**真实正则**有序逆；外区使用已有的 A 定理。不是由分别投影满射推出交集。
* 因而若共同开缺口中的一列点满足 \(B^+\to B^+_0,\ z\to z_*\)，即使不预先限制 y，\(z_*\) 也必须落在该超平面。落在面上**不说明**真有空缺。这里既不假定 A 真逆为空，也未证明整个高部都可如此保护；MF-25 未判定。

**来源与区别。** 有序 B 双除和门恢复沿用 [J44AD §§1–2](../J44AD/README.md)、[J44BA §2](../J44BA/README.md) 所列来源；角首式、独立坐标和留数等式沿用 [J44BD V2 §§1–3,5](../J44BD/README.md)（6be76b83843e762d186d0f1b88d6b3398a895c36）。BD 的一般角点二次式**没有**共同射影根，非零伪指标也不能算真根。这里反过来研究**确有**实共同根的特殊高部及其附近，分开斜率、求真支、证明它们的四低槽 Jacobian 法向平行且可错开。这里只使用 B 的同靶存在性，不需给非 proper 全图定义度。A 外区定理归上游，见 §5。

## 1　守卫和有限实点的回读

记 \(M=Y_{30},N=Y_{29},j=Y_{27}/3-MN/6\)，置
\[
\begin{aligned}
 x&=(A,B,T_8,T_6,T_5,T_4,T_3,T_2,T_1),&
 k&=(M-3A)/2,\quad \ell=(N-3B)/2,\\
 \chi&=j+(5AB-AN-BM)/2,& h&=\chi-A\ell-Bk+2k\ell,\\
 L&=X^4+kX^2+\ell X,\quad Z=L-aX^2-bX,& a&=2k-A,\quad b=2\ell-B.
\end{aligned}
\]
T 是零常数首一十二次，\(T_{11}=0,T_{10}=A+k,T_9=B+\ell,T_7=j-AB/2\)，其余如 x。作
\[
 Y=VT^2+PT+R,\quad \deg P,\deg R<12,\qquad T=VW+L_0,\quad W=L+W_0,\quad\deg L_0\le6 .
\]
\(V=X^8+AX^6+BX^5+\chi X^3\bmod E\)。设
\[
 F=(L_0)_6,\quad G=(L_0)_5,\quad H=(L_0)_3-\ell F-kG,\quad K=V-ZW-hX^3 .
\]
定义 \(\pi_i S=S_i-S_8 V_i\)，
\[
 \mathbf v(S)=(\pi_6 S,\pi_5 S,\pi_3 S-\ell\pi_6 S-k\pi_5 S),\quad
 \mathcal P(S)=(S_{11},S_{10},S_9,(V_4-A^2)S_{11}+BS_{10}+AS_9-S_7,\mathbf v(S)).
\]
记 \(p=\mathcal P(P),r=\mathcal P(R)\)，第四坐标标为 \(\Psi\)，后三坐标标 low。
独立变量取 \(x,-u,\alpha\)，其中 \(F\alpha\ne0\)，不预先除 u 或 h。令
\[
\begin{aligned}
 U&=(F,G,H-p_{11}),& e&=r_{10}X^2+r_9X,\quad g=FX^2+(G-Ah)X,\\
 B_0&=\mathbf v(Ve)-r_{\rm low},&
 B_1&=\mathbf v(hX^3V-ZL_0+Vg-uZe),\\
 B_2&=\mathbf v(Z(K-g)),& B_3&=-\mathbf v(Z^2),\\
 C&=(u/\alpha) B_0+B_1+\alpha B_2+\alpha^2 B_3 .
\end{aligned}
\]
使用如下十一行，**依所列次序**：
\[
 p-u r=0,\qquad h-u r_{11}/\alpha=0,\quad H-u r_\Psi/\alpha=0,\qquad
              FC_2-GC_1=0,\qquad C_3-U_3 C_1/F=0.                       \tag{2}
\]

若 \(u\ne0\)，置
\[
 c=1/u,\quad \beta=\alpha C_1/F,\quad D=V-\alpha Z-\beta,\qquad
 Q_b=T+\alpha D-\alpha K+2\alpha^2 Z+\beta W+u e+\alpha g.
\]
设 \(Q_*=TV+P-cV,\ R'=R-cP+c^2V\)。有 \(Y=(T+c)Q_*+R'\)。
第一组七式给 \(R'-R'_8D\in E\)，又有
\[
 Q_*-D Q_b\equiv P-\alpha(hX^3V-ZL_0)-\alpha^2 ZK+\alpha^3 Z^2
     -(V-\alpha Z)(ue+\alpha g)+\beta(L_0-\alpha hX^3)
                         \pmod{E+\langle V\rangle}.
\]
直接展开时用 \(ZW=V-K-hX^3\)。右边次数至多 11，\(\mathcal P\) 前四行为
\((p_{11}-\alpha h,p_{10}-u r_{10},p_9-u r_9,p_\Psi-\alpha H)\)，后三行为 \(-\alpha C+\beta U\)（已用 \(p=u r,\ p_{11}=\alpha h\)）。均为零。故
\[
 Q=Q_b+(Q_*-D Q_b)_8,\quad E_5=Q_*-DQ\in E,\quad
 Y=(T+c)(DQ+E_5)+R'_8D+E_6,\quad E_6\in E.                            \tag{3}
\]
这里 \(Q-(T+c)-\alpha D\in E\)，因为 \(K,Z,W,e,g\in E\)。

当 \(h\ne0\)，(3) 就是真有序 B。第一二门给 \(X^2,X^4\)；第三门两个首一四次的二、一次系数取 \((d,e_1),(A-d,B-e_1)\)，取 \(2d\ne A\) 后解 \(dB+(A-2d)e_1=\chi\)，即可读出 D。第四门以
\[
 (D+b_4 X^4+b_2 X^2+b_1X)L+mD+E
\]
实现 \(T+c\)：7 槽的 \(T_7=\chi+A\ell+Bk\) 自动成立；8,6,5 槽依次解 \(b_4,b_2,b_1\)，3 槽对 m 的主元为 h（[J44AS V3 §2](../J44AS/README.md)）。最后两门正是 (3)。若 \(h=0\) 但 u 非零，(3) 仍属普通有序**多项式参数图**：D、第一因子、两因子之差 \(\alpha D+E\) 及读出。扰动 \(\chi\) 并同步调第一因子 7 槽、第二因子之差，使 \(h\ne0\)，故至少属完整目标空间的闭包。没有对坏 h 强行除法。

若 (2) 对 \(x,-u,\alpha\) 的 Jacobian 可逆并且 \(u\ne0\)，上述回读给该普通有序图的光滑局部右逆，原图方阵 Jacobian 可逆。这里 D 有 7 参，第一十二次有 10 参（\(T_7\) 被定），差 5 参，第五门 E 和末读出再有 5 参；模 E 总计 27。\(h=0\) 的源像至多 26 维，故可在一般靶上删去，得到真门正则逆。

## 2　单角的十一槽全保护；双角高面

在 \(u=0\) 时先解
\[
                      p=0,\qquad h=H=0,\qquad
             J=\det D_x(p,h,H)\quad\text{暂不要求非零}.                 \tag{4}
\]
这九式及 J 只读 \(B^+\)：变动 14 以下（含 14）各槽，V 不变，P 只改二次以下。称 (4) 的实解为角点，写
\[
 K=k_4L+k_2 X^2+k_1 X+\mathrm{const},\qquad
 L_0=W(FX^2+G X)+e_4 L+e'_2X^2+e'_1X+\mathrm{const}.
\]
此时 \(U=(F,G,0)\)，最后两行是
\[
\begin{aligned}
 \mathcal Q(\alpha)&=\mathcal Q_0+\alpha\mathcal Q_1+\alpha^2\mathcal Q_2=0,\\
 \mathcal Q_0&=(Ge'_2-Fe'_1,\ k_2G+k_1F+be'_2+ae'_1),\\
 \mathcal Q_1&=(Fk_1-Gk_2,\ -bk_2-ak_1+bF+aG),\\
 \mathcal Q_2&=(Fb-Ga,\ -2ab).
\end{aligned}                                                         \tag{5}
\]
正是 BD (7)；例如 \(\mathbf v(ZX^2)=(1,0,-b)\)，\(\mathbf v(ZX)=(0,1,-a)\)。

**单角定理。** 若 (4) 有一实解，\(F(bF+aG)\ne0\)，且 (5) 有一共同非零实根 \(\alpha\)，则此 \(B^+\) 上的全部 \((z,y)\) 均在 B 类实像闭包。无须 J 非零或根简单。

证明时把 x 和目标一起变。由 BD §2，在恢复 E 后，独立坐标可取
\[
 (k,\ell,\chi,A,B,V_4,V_2,V_1,V_0,W_0,F,G,(L_0)_4,H,(L_0)_2,(L_0)_1;\ P,R).
\]
这里 P、R 各自可用八次槽、E 四槽及七行 \(p,r\)；反向令 \(T=VW+L_0\)，常数置零，再恢复 Y。于是可固定 \(\alpha\) 和当前的 r，取 \(u\to0\)，规定 \(p=u r,\ h=u r_{11}/\alpha,\ H=u r_\Psi/\alpha\)，即调 \(\chi,H,p\)，其余独立参数先不动。再以 \((L_0)_2,(L_0)_1\) 解最后两式；其导数在零端正是
\[
                     \begin{pmatrix}G&-F\\ b&a\end{pmatrix}.
\]
这是因为改变这两槽即改变 \(e'_2,e'_1\)，其他角系数保持；行列式 \(aG+bF\ne0\)。隐函数定理给实际弧。若 \(r_{11}=0\) 可同时取 \(r_{11}(u)=u\)，于是 \(u\ne0\) 处 \(h\ne0\)，由 (3) 都是真门，输出趋向**全部原指定槽**。证毕。

**高面独立性。** 以下设
\[
           J\, F G\,ab\,(Fb-Ga)\,(Fb+Ga)\ne0 .                        \tag{6}
\]
由 (4) 角点 x 随高部光滑变动。给定一简单实角根（即 \(\mathcal Q'(\alpha)\ne0\)），先沿其导数方向解出 \(\alpha\)，剩下一条实光滑超曲面条件。若有两个不同非零实根 \(\alpha_1,\alpha_2\)，则
\(\mathcal Q(\alpha)=\mathcal Q_2(\alpha-\alpha_1)(\alpha-\alpha_2)\)；
两片相交横截。理由是仍在通用 (4) 上，可独立变 \(e'_2,e'_1,k_2,k_1\)，保持 \(a,b,F,G\)，只需按上面的独立坐标恢复 V、\(L_0\)，且 \(p=0\) 保持。如此 \((\mathcal Q_0,\mathcal Q_1)\) 的微分满秩：两个对角块行列式都是 \(aG+bF\)。因角根不同，两次取值独立。所有角数据已是 \(B^+\) 的局部函数，故这些秩确实落在**高部**。在 §5 处既得 15 维单片，也有 14 维双角交片。

## 3　两角 Jacobian 的低槽法向必平行

在 (6) 的双角点上取
\[
 \Delta_i=\det D_{x,-u,\alpha}\text{(2)}\big|_{u=0,\,\alpha=\alpha_i},
 \qquad n=(2ab,Fb-Ga),\qquad \Pi v=(Fv_2-Gv_1,v_3).
\]
这里 (2) 仅指左端。固定角点，两 \(\Delta_i\) 都仿射于 \((z,y)\)：只有 \(-u\) 列能含这些量，且该列对 r 是线性的。具体说 \(p,h,H\) 和 (5) 及它们的 x 导数都不看这些槽；在 \(u=0\) 处取 u 导数，r 只出现一次。变 z 时，应先对 T 取余再算 r；不能径直令其为原系数。

对任意四低槽位移，令
\[
 d_1=\delta Y_6-A\delta Y_8,\quad d_2=\delta Y_5-B\delta Y_8,\quad
 d_3=\delta Y_3-\chi\delta Y_8-\ell d_1-k d_2,\qquad
 \Lambda(\delta y)=n\cdot\Pi d .                                       \tag{7}
\]
**共法向引理。** 存在只依赖角点、角根和高部的实数 \(c_i\)，使
\[
                   \delta_y\Delta_i=c_i\Lambda(\delta y).
                                                                         \tag{8}
\]
不要求 \(c_i\) 总非零。

**证明。** 低移位使 \(r_{\rm low}\) 改 d，其余 r 不动。对 (2) 先消前九行；算 u 导数时 x 的随动量因低移位所加的变化 \(\dot x\) 由
\[
            D_x(p,h,H)\dot x=(0,0,0,0,d_1,d_2,d_3,0,0)^{\mathsf T}       \tag{9}
\]
唯一给出。此点号表示**固定 Y 的形状变分**，并非沿原目标位移。此变分 \( \dot U_3=0\)，故末二式 u 导数的变化是
\(\dot{\mathcal Q}(\alpha_i)-\Pi d/\alpha_i\)。这里直接的第二项来自 \(u B_0/\alpha\)；\(e\) 没有变化。另一列为 \(\mathcal Q'(\alpha_i)\)，平行于 \(\mathcal Q_2\)。因 \(n\perp\mathcal Q_2\)，只须证 \(\Lambda=0\) 时 \(n\cdot\dot{\mathcal Q}(\alpha_i)=0\)；取 \(-u\) 只影响共同负号。

**(a) 三个切参数。** 沿用 BD §5，取零常数首一八次 \(H_*=V\bmod E\)，指定其 4,2,1 槽使 \(Y-H_*^3L^2\) 的 28,26,25 槽为零。记
\[
 p_*=(Y-H_*^3L^2)_{23}/3,\qquad n_*=\operatorname{res}(Y/(H_*^2 L)),\qquad
 W=L+3w .
\]
res 取无穷大展开的 \(X^{-1}\) 系数。(15) 及其证明的恒等式取 \(c=0\)，写 \(\xi=F/3,\eta=G/3,\zeta=(H-p_{11})/3\)，则
\[
\begin{aligned}
 3p_*&=p_{11}+2H+6hw,\qquad
 V=H_*-2w Z-2(F X^2+G X)/3+C_*,\\
 -p_\Psi&=\operatorname{res}(YW/T^2)
        =n_*+3hw^2+6w\zeta+6\xi\eta+3wp_{11} .
\end{aligned}                                                          \tag{10}
\]
特别 \(h,p_*\) 只依赖 A,B 和固定高部；在角点两者的微分由 J 非零知独立。因此 (9) 强制 \(\dot A=\dot B=0\)，进而 \(k,\ell,\chi,H_*\) 都固定到一阶。又 \(FG\) 固定到一阶，置 \(\dot F=F\rho,\ \dot G=-G\rho\)。所以
\[
              \dot V=-2\dot w Z-\tfrac23\rho(FX^2-GX)+\dot C_* .
\]
三维变分空间的坐标可取 \((\dot w,\rho,\dot C_*)\)。确若全零，\(\dot V=0\)，又 \(\deg\dot P\le8\)，由
\(0=(2VT+P)\dot T+T^2\dot V+T\dot P+\dot R\)
和 \(\dot T\) 零常数可知 \(\dot T=0\)（若次数至少一则第一项独占最高次），故 \(\dot x=0\)。

**(b) 识别核。** 在 (9) 上有
\[
                d=-\mathbf v\big((L_0\dot V)\bmod V\big).               \tag{11}
\]
为避免漏掉商的贡献，先平移 \(\widetilde T=T+P_8/2\)，使 \(\widetilde P=P-P_8 V\) 在角点属于 E。固定 Y 的变分除以 \(\widetilde T\) 取多项式部给
\[
 0=2V\dot{\widetilde T}+\widetilde T\dot V+\dot{\widetilde P}
             +[\widetilde P\dot{\widetilde T}/\widetilde T]_+ .
\]
最后项至多常数，因为 \(\deg\dot{\widetilde T}\le8\)。\(\dot{\widetilde P}\) 至多六次，低投影就是 d。模 V 后应用 \(\mathbf v\)，额外的 \((P_8/2)\dot V\in E\) 也被杀去。这证 (11)。

在 \(\dot C_*\) 单位方向 (11) 给 \(d=-(F,G,0)\)，在 \(\dot w\) 单位方向给 \(d=-2B_1\)：后者因 \(ZL_0\) 的 10,9 槽正是 F,G，先减 \(Vg\)，8 槽商由 \(\mathbf v\) 消去。两方向都被 \(n\Pi\) 杀去，第二个使用 \(n\cdot\mathcal Q_0=0\)。由 J 非零及 \(n\Pi\ne0\)，核恰为这两个方向，即 \(\Lambda=0\) 强制 \(\rho=0\)。

**(c) 核方向上两角同消。** 写
\[
 H_*=ZL+K^*,\quad E'=L_0-Wg,\quad K=K^*-5wZ-2g/3+C_*.
\]
因 \(h=H=0\) 到一阶，\(K^*,E'\in E\) 到一阶。核方向 \(\dot g=0\)，故 \(\dot k_2=5a\dot w,\ \dot k_1=5b\dot w\)。还须追踪 \(e'_2,e'_1\)。由 \(T=W(V+g)+E'\)、\(\deg P,\deg\dot P\le8\)，有
\[
        Y-H_*^3L^2\equiv
         L H_*^2(6w K^*-15 w^2 Z+3 C_* L+2 E')\pmod{\deg\le20}.         \tag{12}
\]
确实 \(V T^2\) 在所需高槽等于 \(W^2(V+2g/3)^3+2LH_*^2 E'\)，省掉的含 \(g^2\) 的项已至多 20 次；展开 \(V+2g/3=H_*-2wZ+C_*\) 后二次 w 项用 \(H_*=ZL\bmod E\)，系数 \(9-36+12=-15\)。对 (12) 求导，括号内变分至多常数。按 \(L,X^2,X\) 分解，得
\[
 \dot e'_2=-3(k_2+2F/3)\dot w,\quad
 \dot e'_1=-3(k_1+2G/3)\dot w .
\]
代入 (5)，
\[
   \dot{\mathcal Q}_0=3\dot w\,\mathcal Q_1,\quad
   \dot{\mathcal Q}_1=5\dot w\,\mathcal Q_2,\quad
   \dot{\mathcal Q}_2=0.
\]
双角条件使右边都与 n 正交，证毕。

## 4　紧内盒：前提和量词

在一组双角高部和 (6) 下，取两角的 \(\Delta_i\) 在固定 y 参考值处的值 \(d_i(z)\)（下标仅本节使用），令
\[
                         L_*(z)=c_2 d_1(z)-c_1 d_2(z).                  \tag{13}
\]
这是至多仿射式，由 (8) 知与 y 参考值无关。只要 \(L_*(z)\ne0\)，**每个** y 至少一道 \(\Delta_i\ne0\)。这一步没有把分别实现某次位移的两逆合并为一逆。

给定这样的 z 和任意 y，在此中心对非零的那道用 (2) 的隐函数定理。它给所有相近的 \(B^+,z,y\) 一条实光滑解支，仍保 \(F\alpha\Delta_i\ne0\)。若 \(u=0\)，必满足 (4)，且 J 非零保证这就是 §2 选定的角点 x；由 (5)，高部必在本角对应的那张光滑高面上。故离开此面，\(u\ne0\)，(3) 给普通有序图正则逆；删真门坏像后即为真 B。面上由单角定理，或由邻点逼近，保完整目标闭包。这里没有声称 \(u=0\) 的点有真逆。尤其 \(r_{11}=0\) 不必另列为**闭包**结论的例外，因 §1 的回读在 \(u\ne0\) 时不除 \(r_{11}\) 或 h。若另有 \(r_{11}\ne0\)，则缩邻域后本支离开高面即自动有 \(h=u r_{11}/\alpha\ne0\)。

现在让 \(K_z\) 是 (13) 非零域中的任一紧集，\(K_y\) 是任意紧盒。以上邻域覆盖
\(\{B^+\}\times K_z\times K_y\)，取有限子覆盖再用紧性，即得同一个 23 维开邻域 \(\mathcal O_{\rm in}\) 使 \(\mathcal O_{\rm in}\times K_y\) 包含于 B 的闭包。邻域允许取决于盒；不对无界 y 直接作有限子覆盖。高面只需上述两张，因为出发的 x 固定且不随 \((z,y)\) 变。

## 5　有理中心和全部四低槽

取
\[
 L=W=X^4,\quad Z=X^4-X^2-X,\quad g=X^2-2X,\quad V=ZW+g,\quad
 T=W(V+g)-3X^2+9X,\qquad Y^0=VT^2+X^{11}-X^7 .
\]
这里 \(A=B=-1,\ \chi=k=\ell=0,\ F=1,G=-2,\ p=h=H=0,\ r_{11}=1\)。角式
\((\mathcal Q_0,\mathcal Q_1,\mathcal Q_2)=((-3,2),(0,0),(3,-2))\)，
\(\alpha_1=1,\ \alpha_2=-1,\ J=2400\)。以 \(\delta\) 表示相对中心的**有限位移**，保持 \(B^+=B^+_0\) 不动。按 (7)，\(\Lambda=3\delta Y_3+2\delta Y_5+4\delta Y_6+6\delta Y_8\)。行列式精确为
\[
 \begin{aligned}
   \Delta_1&=-2660160+213600\Lambda+v_1\cdot\delta z,\\
   \Delta_2&=\phantom{-}409600-247200\Lambda+v_2\cdot\delta z .
 \end{aligned}
\]
按 \(7,9,10,11,12,13,14\) 顺序：

~~~text
v1 = (9056160,9272160,11616960,6396000,20889120,5240640,55179360)
v2 = (1886560,1636960,-1077440,2296160,559520,-8734400,20042720)
~~~

所以要从开邻域结论中暂时除去的是
\[
        -247200(-2660160+v_1\cdot\delta z)-213600(409600+v_2\cdot\delta z)=0.
                                                                         \tag{14}
\]
它确为超平面，且不含中心；(6)、非零斜率和 (14) 的非常数性与中心余量都在双角高部的小扰动下保持。对 (14) 上的点单角闭包结论仍在，只是 (13) 的邻域证明不再适用。

**拼接 A 的外区。** 用[固定上游 a-exterior.md](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-exterior.md) 的定理：
\(Y=S^2+R^s,\ S=[\sqrt Y]_+\)，在四个高守卫
\[
 S_{13},\quad S_{11}-3 S_{13}S_{14}/4,\quad
 -2[v^9]\sqrt{v^{16}S(1/v)},\quad R^s_{15}
\]
非零的任意高紧集上，\(\max_{i=3,5,6,8}|R^s_i|\) 足够大即在 A 的实像闭包，一般处真可读。这四数在本中心依次是
\((-3/2,-15/16,225/256,33849/2048)\)，只读 \(B^+\)。先在 \(\{B^+_0\}\times K_z\) 周围取一个闭有界邻域保四守卫，所有其余冻结的平方根标签也只在紧集中（E 槽按零代表）。\(R^s_i-Y_i\) 是有界高部平移，故存在一个固定的 y 闭盒，其外全由 A 处理。把此盒用作 §4 的 \(K_y\)，最后才把高邻域缩进原闭邻域的内部。含盒边的内区由 B 处理，得 (1)。

对开缺口内任一趋近指定高部而 z 有极限的列，若 z 极限不在 (14)，直接取单点紧集 \(K_z=\{z_*\}\)，便同 (1) 矛盾。单角高面本身与共同开缺口不相交，不可把这一点擅自加强为开缺口的**闭包**也不交。这里不掌握任意高部，也未比较本片与全部其他保护判据的包含关系。

## 6　最小复核

同目录执行：

~~~text
python3 -B verify-double-angle.py --cross
~~~

仅需 python-flint 0.9.0，无网络、无其他目录输入。普通模式从首一除法与一阶有理对偶数求 J、两个值及各低槽和中槽的独立斜率，核验 (14)、四守卫。跨核模式以两角、\(u=\pm1/64\) 从单角证明的通用变分直接解出新 \(e'_2,e'_1\)，复算 (2) 的非零行列式并逐门核对 (3) 的六次乘法及全部输出，另验十二次变形角根的 (8)。脚本不以有限样本替代 §3 的恒等式、§4 的紧性或外区原定理；日志见 crossJ44BE.log。均是经典证明与有理核验，不是 Lean 形式化。
