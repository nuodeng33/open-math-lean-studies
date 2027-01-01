# 一张带 Kummer 半支类的实际核，扭后只有余维二项

以下从代数侧做。首要目标是先得到中心模型，所有承载二次对应的支撑都直接相交，随后分析它们能否一起移动。中心采用复乘椭圆曲线，便于把十六条例外方向逐一接到普通图上。

## 一　中心曲面与曲线

令 $\zeta$ 为三次本原单位根，$K=\mathbf Q(\zeta)$，$O=\mathbf Z[\zeta]$，$E=\mathbf C/O$，$A_0=E^2$。记
$$
 A_0\xleftarrow{\ f\ }\widetilde A_0
                    \xrightarrow{\ q\ } S=\operatorname{Km}(A_0)
$$
为吹起全部二挠点后取反演商。例外线记 $e_\alpha$，其商为 $R_\alpha$，$\alpha\in A_0[2]$。写
$$
       \delta=\tfrac12\sum_\alpha R_\alpha,\qquad \beta=\delta/2.
$$
双盖反不变线给出整类 $\delta$，有
$q^*\delta=\sum e_\alpha=K_{\widetilde A_0}$。这里的 $\beta$ 暂仅用于读中心上同调表，不假设它随曲面移动仍然代数。

取 $w=(c,d)$ 为一枚本原 $O$ 行向量，$t\in E[2]$。椭圆曲线 $w(a)=t$ 的严格变换记 $F_{w,t}$。取商后为光滑有理曲线 $D_{w,t}$。在每个二挠点的吹起图上，可取反演为 $(u,v)\mapsto(-u,v)$，严格变换为 $v=0$，故商光滑且与 $R_\alpha$ 横截。令 $m=q_* f^*$，$H_w$ 为 $A_0$ 上该核纤维的类，则

$$
 q^*D_{w,t}=F_{w,t},\qquad
 2D_{w,t}=m(H_w)-\sum_{w\alpha=t} R_\alpha,\qquad
               \delta D_{w,t}=2.                                    \tag{1}
$$

## 二　图与相交分量

另取 $A=E^g$，$g\ge2$。在两枚不同位置 $i,j$ 上取 $M\in{\rm GL}_2(O)$，令
$$
 Z=Z_{ij,M}\subset S\times A,\qquad
 (y,x_{\rm rest})\longmapsto
       \left(q(y),\ (x_i,x_j)^t=M f(y),\ x_{\rm rest}\right).
$$
这是 $\widetilde A_0\times E^{g-2}$ 的闭嵌入。事实上 $f$ 在例外线外为同构，$q$ 在每条例外线上嵌入，微分的两个核在例外线上无交，故 proper、点单射且浸入。

在同两位置上取本原行 $v$，将它也视为 $A$ 上的行，设 $vM=w$。写
$$
        H_{v,t}=\{v(x)=t\},\qquad
        W=D_{w,t}\times H_{v,t}.
$$
这两个余维二子簇的交恰是 $C=F_{w,t}\times E^{g-2}$，在两边都是光滑 Cartier 除子。因为第一式 $D_{w,t}$ 在 $Z$ 上已切出该约化除子，第二式也在那里为零，这个交是概形论的。由切空间取交公式，也是清洁相交。

## 三　同一个扭转精确消去所有高阶项

记 $P_Z=\mathcal O_Z$、$Q_W=\mathcal O_{D_{w,t}}(-2)\boxtimes\mathcal O_{H_{v,t}}$，都作为环境上的层，$-2$ 按 $\mathbf P^1$ 上的次数计。用
$$
          v_\beta(P)=e^\beta\sqrt{{\rm td}(S\times A)}
                                            \operatorname{ch}(P).
$$
则在有理上同调上有两个**无其它项**的等式
$$
               v_\beta(P_Z)=[Z],\qquad v_\beta(Q_W)=[W].             \tag{2}
$$

对 $Z$，Grothendieck–Riemann–Roch 在推前前给出的被积式，是
$$
            e^{K_{\widetilde A_0}/2}
                  {\rm td}(\widetilde A_0)\cdot q^*(1-o_S) .
$$
$K_{\widetilde A_0}^2=-16$，$\int c_2(\widetilde A_0)=16$，故前两因子乘积无一次项，二次项为
$c_2/12-K^2/24=2o_{\widetilde A_0}$。而 $q^*o_S=2o_{\widetilde A_0}$，恰完全抵消。对 $W$，只须在有理曲线上相加一次项，三项分别是 $\beta D=1$、切束 Todd 的 $1$ 和所选线丛的 $-2$。余下的阿贝尔因子切束平凡。得 (2)。

## 四　双向一次扩张

这两份层之间有
$$
             \dim\operatorname{Ext}^1(P_Z,Q_W)
             =\dim\operatorname{Ext}^1(Q_W,P_Z)=1 .                  \tag{3}
$$
一般地，若两余维二光滑支撑如上相交，源上取线 $L$，靶上取线 $M'$，则局部 Hom 为零，一次 Ext 层为
$$
     L^\vee|_C\otimes M'|_C\otimes N_{C/\mathrm{靶}} .
$$
确实，源的两局部方程限制到靶后形如 $(a t',b t')$，其中 $t'=0$ 为交的局部方程，$(a,b)$ 为单位列。对偶 Koszul 复形的中间核由该列生成，模去首箭头的像即取到 $C$。内禀地，这个列是源理想到 $\mathcal O_{\mathrm{靶}}(-C)$ 的满射的对偶，因而粘合成所写法线。局部到整体谱序列直接给一次 Ext 为这张线的全截面。

在 $C$ 上用 $\pi:F_{w,t}\to D_{w,t}$ 表二盖。$N_{C/Z}=\pi^*\mathcal O_D(-2)$ 来自 (1) 的第一式。另一侧的 $C$ 在
$D\times H_{v,t}$ 内是 $\pi$ 及其余自由变量给出的图，因为 $M$ 使 $F_{w,t}$ 与 $\{v=t\}\subset E^2$ 同构。因此 $N_{C/W}=\pi^*\mathcal O_D(2)$。两份一次 Ext 层都确为 $\mathcal O_C$，得 (3)。

这里交叉的丛箭头已实际存在。两箭头的乘积是否能在整张表上同时消去指定变形，是后面的独立问题。
