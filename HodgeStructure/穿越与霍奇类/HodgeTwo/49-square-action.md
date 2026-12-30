# 49　把拉格朗日支撑沿整扩展格送回全部陈特征

沿[第 891 份](../891-把每次换核都保留的整格写出来.md)。在 $\widetilde L$ 写
$$
   e=(1,0,0),\qquad f=(0,0,1),\qquad (e,f)=-1 .
$$
用对称代数的乘积，不在记号 $z w$ 中另除二。定义
$$
 \operatorname{tr}(zw)=(z,w),\quad \Theta=q_L^\vee,\quad
 \Omega=\Theta-2ef,\quad
             \pi(A)=A-\frac{\operatorname{tr}(A)}{25}\Omega .
$$
这里 $\Theta$ 是 L 的逆交型，$\operatorname{tr}(\Omega)=23+2=25$。在四次上同调中 $C=c_2(X)/3=2\Theta/5$。在本文中 $\pi$ 只用作有理线性记号。实际代数像中的构造会另外验证整性。

## 1　固定坐标

取 B 代表**实际**扭曲 $\alpha$，置 $B_*=B+\delta/2$。令 $M=M(X,\alpha)$，故
$$
          M=\{(a,D,k)\in\widetilde L:D-aB_*\in N_\mathbb Q\}.
$$
对一枚扭曲拓扑 K 类 $\xi$，用选定的拓扑提升记普通陈特征 $\operatorname{ch}\xi$。定义
$$
   \mathcal V_X(\xi)=
        \operatorname{Sym}^2(e^{B_*})\,
           \Psi_X\big(e^{-B}\operatorname{ch}\xi\sqrt{\operatorname{td}X}\big).
\tag{1}
$$
外侧为第 872 份的三项格平移。内侧 $\Psi_X$ 是[Markman 所述式 (3.2) 到 (3.4)](https://arxiv.org/pdf/2204.00516#page=13)。

在 $K3^{[2]}$ 型上，二次类生成全部有理上同调，$\Psi$ 的像是无迹对称平方。具体地，写 $x^\flat$ 为对应交型泛函的六次类，$S\in\operatorname{Sym}^2 L_{\mathbb Q}=H^4(X,\mathbb Q)$。有
$$
 \Psi(1)=e^2/2,\qquad
 \Psi(x)=ex,\qquad
 \Psi(S)=S+\operatorname{tr}(S)ef,\qquad
 \Psi(x^\flat)=x f,\qquad
 \Psi([\mathrm{pt}])=f^2 .
\tag{2}
$$
可在同一恒等式 $\Psi(\exp x)=(e+x+Q(x) f)^2/2$ 中检查，使用 $x^3/6=Q(x)x^\flat,\ x^4/24=Q(x)^2[\mathrm{pt}]/2$。取足够多的 x 张成全部次数，再有
$$
                    \Psi(e^z a)=\operatorname{Sym}^2(e^z)\Psi(a).
$$
故 (1) 也等于 $\operatorname{Sym}^2(e^{\delta/2})\Psi(\operatorname{ch}\xi\sqrt{\operatorname{td}X})$。这样做使一份整格平移恰对应一份整线丛变化。含有理除子的 B 场之差不改变 M。如果同时更改拓扑提升，实际引入的整平移要在 (1) 的外侧同样记入。

## 2　核实际作用的系数

取[第 910](../910-用两条例外纤维核对核的角色与混合项.md)、[911](../911-在初始射影点直接验证核的稳定与移动.md)份的平凡对角角色核，曲面上的未移位等距 g 按[第 872 份](../872-把四维核的混合分量定到符号和倍数.md)延伸，$g(\delta_Y)=-\delta_X$。写
$$
             P=e^{-h/r}g e^{-a_1/r}.
$$
它送 $f_Y\mapsto r e_X,\ e_Y\mapsto f_X/r$，中间作用为 $\Gamma$。前一条由 $g(f_Y)=(r,h,s)$ 及 $Q(h)=rs$，第二条由正交补和首尾配对确定。

以 $\Phi_0$ 表示初始等价核去斜率后乘两侧 Todd 平方根给出的上同调对应。则
$$
                 \Psi_X\Phi_0\Psi_Y^{-1}=\operatorname{Sym}^2(P)
                        \quad\text{在无迹部分上}.
\tag{3}
$$
确实，由 [Markman 命题 3.1 及引理 4.1](https://arxiv.org/pdf/2204.00516#page=13)，初始等价给出的这种对应反转次数，且在无迹对称平方上为某个等距的对称平方乘一个可能的符号。这里维数二十五为奇，去斜率是两次有理指数平移。对一点类，输出为 $2r^2$，所以 $f_Y^2$ 送到 $r^2 e_X^2$。符号只能为正，且可将那个等距整体换号使其送 $f_Y\mapsto r e_X$。同样对 1 的像确定首尾交换。

再对 $t^\flat$ 测试，在二次部分只有核的混合二陈贡献，给出 $r\Gamma t$。比较 $t f_Y\mapsto r e_X\Gamma t$，中间作用恰为 $\Gamma$，从而得到 (3)。这个步骤同时固定半例外方向的符号。

(3) 沿路径平移，因为 $\kappa$ 由端同态代数决定，(2) 与平行移动相容。按[第 888 份](../888-为什么沿路径移动的核仍然传递整满射.md)选定拓扑提升，实际输入和输出场为
$$
                   B_Y=-a_1/r-\delta_Y/2,\qquad B_X=h/r-\delta_X/2.
$$
于是 (1) 外侧的两次平移把 (3) 化为
$$
              \mathcal V_X(\Phi\xi)=
                       \operatorname{Sym}^2(g)\,\mathcal V_Y(\xi).
\tag{4}
$$
这里 $\Phi$ 是张核再推前的实际扭曲 K 对应。它和其伴随逆都保持整代数像。尤其可把实际 K 类沿整格中的核链正反向运输。每次重选 B 场或半例外代表所差的整平移也照第一节处理。本篇不要求任何末点核是导出等价。

## 3　把支撑类补到整张表

先在一点坐标 f 下，设 $D=(0,d,k),\ V=(0,v,j)$，其中 $d,v$ 为整除子、$k,j\in\mathbb Z$。有如下两种实际构造。

* 若 $Q(d)=1$，则 $5\pi(D^2)$ 在 $\mathcal V$ 的整代数像中。
* 若 d、v 满足 [48](./48-negative-root.md) 的假设，则 $3D V$ 在该像中。

证明。用第一节的第二种写法，将两者都先作用 $\operatorname{Sym}^2(e^{-\delta/2})$，即只须把 $k,j$ 换成 $k'=k-(\delta,d)/2,\ j'=j-(\delta,v)/2$，仍为整数。欲指定的普通拓扑 Mukai 向量 $\operatorname{ch}(\xi)\sqrt{\operatorname{td}Y}$ 按 (2) 分别为
$$
\begin{array}{c|ccc}
 &H^4&H^6&H^8\text{ 的积分}\\\hline
 \text{正根}&5d^2-C&10 k'd^\flat&5(k')^2\\
 \text{正交乘积}&3dv&3(k'v^\flat+j'd^\flat)&3k'j'
\end{array}
\tag{5}
$$
零次与二次均为零。第一行使用 $5\pi(D^2)=5D^2-2\Omega/5$，第二行无需投影。

由 [47](./47-positive-root.md)、48，最左列都已有相应扭曲下的实际代数输入。还要证明余下两列可逐项调准，不能仅从首项霍奇性推出。

写 A 为最左列。对每一整二次类 z，半整数 $\int A z^2/2$ 在两行分别为
$$
                       5(d,z)^2,\qquad3(d,z)(v,z),
$$
所以都是整数。对现有代数输入的普通拓扑提升，乘一陈为 z 的拓扑线丛后取指标差，得到 $\int\operatorname{ch}_3(\xi) z$ 也是整数。故其六次读数整。它仍是霍奇类，因为解扭前后差 $B A$，而这两行的 $B A$ 分别是 $10(d,B)d^\flat$ 与 $3((d,B)v^\flat+(v,B)d^\flat)$，均为有理霍奇类。由[第 867 份第二节](../867-用同扭系数逐层补齐六次与八次.md)，可沿整代数曲线用同扭线丛调准第二列，保持第一列。

顶次读数与提升的普通指标之差是 $\int A C/8$ 的相反数。这两行的 $\int A C/8$ 恰为一和零，分别用 $Cd^2=20,\ C^2=92$（正根）与 $(d,v)=0$。因此八次列之差也整，加减同扭点类调准即可。由此得到完整 (5)。特别，不能只取结构层的首项就把它当作 (4) 中指定的无迹张量来运输。

## 4　不要求向量在原簇上已经是除子

设 $\rho\ge5$。对任意 $D\in M$ 满足 $Q_M(D)=1$，有
$$
                       5\pi(D^2)\in\mathcal V_X(A_\alpha).
\tag{6}
$$
事实上 $M_{\mathbb Q}$ 的签名为 $(2,\rho)$，故 $D^\perp$ 不定，维数至少五。Meyer 定理给出一枚本原迷向点 $w\in D^\perp$。由[第 904 份](../904-两枚任意本原迷向向量之间总有一个共同中点.md)，至多两枚核把 w 送为实际点向量。于是 D 变为首坐标零的向量，满足 (5) 第一行的条件。用 (4) 送回即可。这里 $\pi$ 与等距交换。

再设 $M/2M$ 的环境像不含 $(0,\bar\delta,0)$。对任意 $D,V\in M$ 满足 $Q_M(D)=-1,\ Q_M(V)>0,\ (D,V)=0$，有
$$
                        3 D V\in\mathcal V_X(A_\alpha).
\tag{7}
$$
这次共同正交补的签名为 $(1,\rho-1)$，维数仍至少五。取共同正交的一枚点送为实际点。两向量便都成首坐标零的向量。环境特征方向经整等距保持，故辅助簇的整个除子格模二均不含该方向，更不用说两除子张成的饱和二面。可用 (5) 第二行，再由 (4) 送回。
