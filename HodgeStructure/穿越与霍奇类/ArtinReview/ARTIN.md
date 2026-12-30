# 任意 Artin 底的劈出数，两阶之间的突降，以及被全部权重漏掉的实际 K3 丛

**独立手证。** 以下 $A$ 都是有限维交换局部复代数，剩余域为 $\mathbb C$，极大理想 $\mathfrak m\ne0$。$X_A$ 是一份光滑射影 K3 曲面的形变，$F_A$ 是给定向量丛，中心 $F$ 满足 $H^0(F)=H^2(F)=0,\ h^1(F)=d$。取任意中心为 $\mathcal O^a\oplus F$ 的丛 $E$，记 $l(E)$ 为 $a$ 减去能从 $E$ 中同时劈出的平凡直和项的最大数。讨论 $l(E)$ 的最大值和实际实现。所有下文提供的达到例都有同一个完整整类 $a[\mathcal O]+[F_A]$。

## 一　上下两侧的损失与配对

$R\Gamma(E)$ 完美且与任意导出换底相容，见 [Stacks 36.30](https://stacks.math.columbia.edu/tag/0A1G)。在局部环上取有限自由复形，依次去掉微分里的单位块，剩下的极小复形按中心的上同调维数定秩，故形如
$$
                 A^a\xrightarrow{M} A^d\xrightarrow{N} A^a .
$$
对偶丛的复形同样极小，可取逆序转置。即便底环不 Gorenstein 也成立。事实上 $R\Gamma(\mathcal O)$ 的极小复形只有零、二两项各一份 $A$，选向第二项的投影。复合杯积
$$
 R\Gamma(E)\otimes_A^{\mathbf L}R\Gamma(E^\vee)
  \longrightarrow R\Gamma(\mathcal O)\longrightarrow A[-2]
$$
模极大理想就是 K3 的完美 Serre 配对乘一非零标量。诱导到 $A$ 的复形对偶的态射在中心为拟同构，锥是完美复形，故在底上为拟同构。不需要使用绝对的底环对偶性。相同理由给出 $H^1(F_A)$ 与 $H^1(F_A^\vee)$ 两个自由秩 $d$ 模及完美杯积配对，对每个商环均相容。

设 $U=\operatorname{im}M,\ V=\operatorname{im}N^{\mathsf t}$。它们在 $A^d$ 的标准点积下相互正交。记 $S$ 为 $E$ 的截面在中心化简得到的子空间，$T$ 为 $E^\vee$ 的相应子空间。它们分别在 $\mathbb C^a$ 及其对偶中，余维恰为 $\mu U,\mu V$，其中 $\mu$ 是最少生成元数。理由是 $A^a\to U$ 模 $\mathfrak m$ 后，核恰是 $\ker M$ 化简的像，另侧相同。

能同时劈出的平凡份数恰是限制配对 $S\times T\to\mathbb C$ 的秩。选一个非退化小块并把截面与余截面分别提升，所得复合是 $\Gamma(\mathcal O)=A$ 上可逆矩阵，给出劈裂。反向由任一劈裂取截面和余截面立即得到。因此
$$
             l(E)\le\min(a,\mu U+\mu V).
$$
对一份任意给定的丛，这里一般只是不等式。

## 二　任意底的精确极值

写 $\omega=A^*$，$R=A\ltimes\omega$。记 $D(R)=\max_{P\lhd R}\mu_R P$。则
$$
  D(R)=\max_{IK=0}(\mu_A I+\mu_A K),\qquad
  \max_E l(E)=\min(a,dD(R)).
$$

先证第一个等式。若 $IK=0$，则 $W=K^\perp\subseteq\omega$ 包含 $I\omega$，且 $W'=(W:\mathfrak m)=(\mathfrak m K)^\perp$。理想 $I\oplus W'$ 模 $\mathfrak m_R$ 的维数是
$$
  \mu I+\dim W'/(\mathfrak m W'+I\omega)
     \ge\mu I+\dim W'/W=\mu I+\mu K .
$$
反过来给任一理想 $P\lhd R$，令 $I$ 为投影，$J=P\cap\omega$。投影 $\mathfrak m_RP\to\mathfrak m I$ 满射，核包含 $\mathfrak m J+I\omega$，故
$$
              \mu_RP\le\mu I+\dim J/(\mathfrak m J+I\omega).
$$
令 $K=(\mathfrak m J+I\omega)^\perp$，则 $IK=0,\ \mathfrak m K\subset J^\perp\subset K$，右端不超过 $\mu I+\mu K$。又 $\mu_R\mathfrak m_R=\dim\mathfrak m/\mathfrak m^2+\dim\operatorname{Soc}A\ge2$，取到最大值的两个理想都必须包含在 $\mathfrak m$ 内。

多坐标有一个不用再作平凡扩张的证明。对 $U$ 取首 $i-1$ 坐标为零的子模在第 $i$ 坐标的像 $I_i$。对 $V$ 取末 $d-i$ 坐标为零的子模在第 $i$ 坐标的像 $K_i$。两个向量最多只在第 $i$ 坐标重合，故 $I_iK_i=0$。按这两条反向的旗逐项提升生成元可得
$$
        \mu U\le\sum_i\mu I_i,\quad \mu V\le\sum_i\mu K_i .
$$
反过来用逐坐标直和能同时取到两个和。这个证明还保留两种损失的全部分别上界。标量极大对还可以取嵌套，因为用 $I\cap K,I+K$ 替换，乘积仍为零，由短正合列知生成元数之和不减。特别 $D(R)=2D(A)$ 恰当有平方零理想的生成元数达到 $D(A)$。

## 三　如何真实现

从每对 $I_i,K_i$ 的极小生成元中选取总数至多 $a$ 的任意子集，左、右分别共 $s,t$ 个。把左边每一项乘 $H^1(F_A)$ 的第 $i$ 个基向量，组成 $\alpha\in\operatorname{Ext}^1(\mathcal O^s,F_A)$。右边用杯积对偶基组成 $\beta\in\operatorname{Ext}^1(F_A,\mathcal O^t)$。同坐标系数相乘为零，异坐标杯积为零，故 $\beta[1]\alpha=0$。

以 $\beta$ 作扩张 $0\to\mathcal O^t\to B\to F_A\to0$。长正合列保证 $\alpha$ 有提升，作 $0\to B\to E'\to\mathcal O^s\to0$。最后直加 $\mathcal O^{a-s-t}$。两次扩张均为向量丛，中心都分裂，后者用 $H^1(\mathcal O)=0$ 保证提升类在中心仍为零。这还直接证明所述完整整类等式。仅在所有跨方向的系数乘积也都为零时，才可径写没有二次修正的 Čech 三角矩阵。上述两次扩张法不要求这一加强。

截面投到 $\mathcal O^s$ 必落在 $\ker\alpha$，所以其中心投影为零，原因是所选生成元模 $\mathfrak m$ 倍的各理想仍线性独立。对偶后利用 $B^\vee$ 同样排除 $\mathcal O^t$ 上的余截面。中心限制配对的秩因此恰为 $a-s-t$。选择各坐标都是同一个极大对，填上至多 $a$ 个位置，就得到第二个极值等式。

## 四　限定要继续延多少阶

改令 $A_q=\mathbb C[z_1,\ldots,z_r]/(z)^{q+1}$，$r\ge1$。取定 $X_{A_q},F_{A_q}$。给 $1\le n\le q$ 记 $E_n=E|_{A_n}$，$c_n=\binom{n+r-1}{r-1}$。则
$$
 \boxed{\displaystyle
       \max_{E\text{ 在 }A_q} l(E_n)=
       \begin{cases}
       \min(a,2d c_n),&q<2n,\\
       \min(a,d c_n),&q\ge2n.
       \end{cases}}
$$
例如十九个独立参数时，$c_n=\binom{n+18}{18}$。第一式取 $I=K=\mathfrak m^n\subset A_q$，第二式取 $I=\mathfrak m^n,K=0$。次数 $n$ 的全部单项式为生成元，限制到 $A_n$ 时不掉。截面与余截面的论证仍适用。第一种双侧极大丛甚至在 $q=2n-1$ 可造，若 $a>dc_n$，它限制到 $A_n$ 后不能从任何 $A_{2n}$ 上的丛限制得到。

上界先看
$$
    \mu U_n\le\dim U_n/z_1U_n
       =\dim\ker(z_1|_{U_n})=\dim(U_n\cap\mathfrak m^n A_n^d).
$$
这里 $U_n$ 是极小复形的第一矩阵在 $A_n$ 上的像，$V_n$ 类同。上式各自至多 $dc_n$。当 $q\ge2n$，最后两个交空间视为 $d$ 维向量值的 $n$ 次齐次多项式。任取两元素提升到 $U_q,V_q$，其点积在 $A_q$ 为零，故次数 $2n$ 的齐次项为零。于是这两个空间在 $\mathbb C(z_1,\ldots,z_r)$ 上的线性张成维数 $p,t$ 满足 $p+t\le d$。对第一空间可挑 $p$ 个坐标使投影在分式域张成上单射，故其复维数至多 $pc_n$，第二空间同理。合计至多 $dc_n$。

还可分开两种损失的观测阶。若第一侧在 $n$ 阶、第二侧在 $m$ 阶观察，同理在 $q\ge n+m$ 时有
$$
           \left\lceil \mu U_n/c_n\right\rceil+
           \left\lceil \mu V_m/c_m\right\rceil\le d.
$$
$1\le n,m\le q<n+m$ 时分别至多 $dc_n,dc_m$。要实现规定的两种损失且总数至多 $a$，这些条件均充分。第一种情况按两个取整值分配互异方向，第二种情况两边共用全部方向，次数分别取 $n,m$，用第三节两步扩张法。

## 五　一个全部加权最优都漏掉的真实几何实现

取 Fermat 四次 K3 面 $x_0^4+x_1^4+x_2^4+x_3^4=0$ 上两条线
$$
          x_0=\lambda x_1,\quad x_2=\lambda x_3
          \qquad\hbox{与}\qquad
          x_0=\lambda x_1,\quad x_2=\nu x_3 ,
$$
其中 $\lambda^4=\nu^4=-1$ 且 $\lambda\ne\nu$。两线在 $[\lambda:1:0:0]$ 横截相交。令 $F=\mathcal O(L_1-L_2)$，则 $(L_1-L_2)^2=-6$，与超平面类交数为零。正负两个方向都没有截面。K3 的黎曼罗赫公式给出 $d=h^1(F)=1$。

取三参数底 $A_2=\mathbb C[x,y,z]/(x,y,z)^3$，常值曲面和常值 $F$，取 $a=12$。对同一份二阶丛同时记录 $(l(E_1),l(E_2))$。全部可达点在两个分量都越大越好的偏序下，极大点恰为
$$
                     (0,12),\quad (1,10),\quad (3,9).
$$
用第三节取以下理想，可依次得到它们，第二侧均为 $K=\mathfrak m^2$。
$$
           I=\mathfrak m^2,\qquad
           I=(x,y^2,yz,z^2),\qquad
           I=\mathfrak m .
$$
三者在二阶的完整整类均为 $12[\mathcal O]+[F_{A_2}]$。限制到低阶时，消失的单项式让该槽在截面和余截面上重新出现。选用没有二次修正的严格三角 Čech 形式亦可。

为何没有其他极大点。因为 $d=1$，两个像是互相湮灭的理想。两者不能同时有非零一次项，因非零线性式的乘积在二阶不消失。设一侧有 $j$ 个独立的一次项，另一侧没有。第一阶损失至多 $j$。在二阶，这一侧的最小生成数至多 $j+\binom{4-j}{2}$，因为把这 $j$ 个线性式乘遍三个变量，二次式只剩 $3-j$ 个变量的二次项尚未覆盖。另一侧至多六个。$j=0,1,2,3$ 依次给出上界 $12,10,9,9$，证毕。

中间点 $(1,10)$ 对任何非负且不全为零的线性权重都不可能最优。要胜过两端分别须 $w_1\ge2w_2$ 与 $2w_1\le w_2$。若要求一阶至少损失一份，再最大化二阶损失，该点却是唯一的最优值对。等价地，以留下的平凡份数越少越好，三个极小点为 $(12,0),(11,2),(9,3)$，中间点同样不能靠权重选出。
