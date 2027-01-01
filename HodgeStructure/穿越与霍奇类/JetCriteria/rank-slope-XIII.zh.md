# 余维二的必达位置可以精确实现

本页与下一页检验 [XII](./rank-slope-XII.zh.md) 的余维界。此处所有例子都由实际丛给出，不用未证的非代数有理类。

## 一　在射影平面只让两点出问题

取 $X=\mathbf P^2$，$Z$ 为两个不同点，$h=c_1(\mathcal O(1))$。有实际秩二丛 $P_+$ 和正合列
$$
                0\to\mathcal O(1)\to P_+\to I_Z(1)\to0 .
$$
事实上 $\operatorname{Ext}^1(I_Z,\mathcal O)\simeq\operatorname{Ext}^2(\mathcal O_Z,\mathcal O)$，由两点各一维组成。取每点分量均非零的类，局部即极大理想的 Koszul 扩张，故中项局部自由。张 $\mathcal O(1)$ 即可。写 $N_+$ 为从 $P_+$ 商到 $I_Z(1)$，经包含到 $\mathcal O(1)$ 再嵌回 $P_+$ 的箭头。它平方为零且在 $Z$ 外恰一条长二链。$Z$ 上它为零，由局部 Koszul 列的两个系数都在极大理想内即得。

另取 $P_-=\mathcal O(-1)^{\oplus2}$ 及常值长二块 $N_-$。则
$$
       [P_+]+[P_-]=4,\qquad
       \operatorname{ch}_2(P_+)=-h^2,\qquad
       \operatorname{ch}_2(P_-)=h^2 .
$$
前式是整 $K_0$ 等式，因 $[P_+]=2[\mathcal O(1)]-2[\mathcal O_{\rm pt}]$ 且
$[\mathcal O(1)]+[\mathcal O(-1)]-2=[\mathcal O_{\rm pt}]$
由两条直线的 Koszul 列给出。

给每一对 $(P_\pm,N_\pm)$ 配两个互逆零度标签，四个标签两两不同。将每份丛常值延到第 $m\ge2$ 层，按 W1334 作指数过渡并张上其标签，唯独在第一份 $P_+$ 上将 $N_+$ 换成 $N_++t\mathrm{id}$。这仍是幂零算子。所得四份直和 $F$ 秩八，$[F_1]=8$，因为每份在闭层按幂零过滤给 $[P_\pm]\boxtimes[L]$，互逆标签相加在 $K_0(E)$ 给二。由 W1334，
$$
       D_1(F)=-h^2,\qquad
       T_X=Z .
$$
后式由每个标签处的截面数正是相应闭层矩阵的 Jordan 块数，标签之间无贡献。由 XI，$A^2_{\rm lin}(\mathbf P^2)=0$，所以 XII 的式 (1) 在余维二处确实取等。

## 二　延到每个 $b\ge p\ge2$

取 $X=\mathbf P^2\times(\mathbf P^1)^{b-2}$。将上述 $P_+,P_-$ 各自与后方前 $p-2$ 槽上的所有符号线丛
$$
                    M_\varepsilon=\boxtimes_{i=1}^{p-2}
                                             \mathcal O(\varepsilon_i),
                                    \qquad \varepsilon_i=\pm1
$$
逐项外积。整类的总和仍为秩，因为 $\mathbf P^1$ 上 $\mathcal O(1)$ 与 $\mathcal O(-1)$ 的类之和为二。每份仍配两个互逆且全部互异的谱标签，仍只在一份全取正号的 $P_+$ 上加入 $t\mathrm{id}$。所得 $T_X=Z\times(\mathbf P^1)^{b-2}$，余维二，读数为
$$
                              -h^2 h_1\cdots h_{p-2}.
$$

任何满足 XI 式 (1) 的线丛表限在射影平面纤维上，各自的次数必须为零，由二次陈特征的平方和判定。故 $A^p_{\rm lin}(X)$ 的任何元素都没有第一槽的 $h^2$ 项。上述例子始终在该子空间外。

## 三　只留一个标签时出现恰一张除子

回到第一节的射影平面。取 $P=P_+\oplus P_-$，令
$$
                   N=\begin{pmatrix}N_+&C\\0&N_-\end{pmatrix},
$$
其中 $C$ 的选择使 $N_+ C N_-$ 只在一张经过 $Z$ 的指定光滑二次曲线 $D$ 上消失。确实，$N_-$ 像为一份 $\mathcal O(-1)$，从它到 $I_Z(1)$ 的映射可用该二次曲线方程。它可以提到 $P_+$，因为 $H^1(\mathcal O(2))=0$，再从这一直和项延到 $P_-$ 即可。$Z$ 在 $D$ 内，且 $Z$ 外的子丛包含逐点单射，故消失集正是 $D$。

$N^4=0$，$N^3$ 的唯一非零候选块即 $N_+ C N_-$。故闭层在 $D$ 外恰为一条长四链，$D$ 上至少两条链。对 $P$ 的常值厚化取 $U=N+t\operatorname{pr}_{P_+}$，其中投影视为自同态。它约化幂零，故整层仍幂零。作 W1334 的指数过渡，无须加标签，便有 $[F_1]=4$、$D_1(F)=-h^2$、$T_X=D$。因此单标签的加强也确实可以取等。
