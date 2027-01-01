# 一般有限单值的整行 Chow 消失。由 Brauer 诱导消去多出来的行

取 [297](./sum-finite-induced.md) 的 $C\to E,G,M$，允许 $G$ 任意有限群。给每个 $x\in E$ 选一枚惯性群 $I_x\le G$，一般点取平凡群。对每个有限维复表示 $V$ 写
$$
 \begin{gathered}
 M_V=(V^*\otimes M)^G,\qquad
 m_{V,x}=\dim V-\dim V^{I_x},\\
 r_V=\sum_x m_{V,x},\qquad
 \kappa_V=\sum_x m_{V,x}\,x\in E .
 \end{gathered}
$$
第一式中有限维向量空间按多份直和理解，取不变量用有限群平均。$V$ 不可约时 $M_V$ 同构于 $M$ 上 $V$ 块的一枚原始矩阵幂等的像。可以取代数数系数的分裂表示。

**工作定理。** $M_V$ 是奇对象，绝对 Betti 只在一次且维数 $r_V$。对于实际的相对 Chow 对应，
$$
 \operatorname{Sym}_\star^{k}M_V=0\quad(k>r_V),\qquad
 \operatorname{Sym}_\star^{r_V} M_V
                   \quad\text{支撑于 }\kappa_V .
\tag{1}
$$
当 $r_V=0$ 时 $M_V=0$，零次幂就是零点的卷积单位。对任一有有效分歧的不可约 $V$，它在整张曲线的相应块中本来就由 $R_C$ 恒等作用，因最大平展中间层只见无分歧表示。因此 (1) 直接给这一块上任一原始矩阵幂等的对称幂，不需要额外的迹修正。

## 一　诱导的费用恰好是相应亏秩之和

对 $\operatorname{Ind}_H^G\chi$，有
$$
 M_{\operatorname{Ind}_H^G\chi}
              \simeq M_\chi,\qquad
 m_{\operatorname{Ind}_H^G\chi,x}
      =\sum_{a\in\phi^{-1}(x)}
           \left(e_a(\phi)-1+\mathbf1_\Sigma(a)\right).
\tag{2}
$$
第一式是实际对象上的 Frobenius 互反，以一组陪集元放回各槽、取单位陪集系数为逆。其矩阵等式为有限群表示恒等式，故同样在 [296](./sum-finite-convolution.md) 的幂等分裂加性范畴中成立。第二式可直接在陪集 $G/H$ 上算。每个 $I_x$ 轨道对应 $B$ 上一处 $a$，长度为 $e_a(\phi)$。在此轨道的不变向量由一点值决定，且有一维的选择当且仅当该点稳定子在相应一维纤维上平凡，恰是 $a\notin\Sigma$。

于是 (2) 的 $r$ 与 $\kappa$ 正是 297 式 (1)，包含中间曲线的亏格项。

## 二　负号怎样真正消去

由 [Brauer 整诱导定理，Kedlaya 讲义定理 15.1](https://kskedlaya.org/math201a-win10/math201a.pdf#page=37)，存在一份表示同构
$$
                    V\oplus\bigoplus_{j\in J}V_j
                       \simeq\bigoplus_{i\in I} V_i ,
$$
其中各 $V_i,V_j$ 均为诱导一维字符，允许重复。确实先得虚表示环中的**整数**系数关系，再用复表示的半单性。传到 $M$ 上得真实直和同构。由 297、(2) 及 $r_V$ 的加性立即有一次的维数公式。每份 $M_V$ 都是有限多份 $M$ 的直和项，故满足 296 的高阶消失和可逆性。取最高卷积对称幂并消去可逆对象，得
$$
          D(M_V)\simeq
                \mathop{\star}_{i\in I}D(M_{V_i})\ \star\
                \mathop{\star}_{j\in J}D(M_{V_j})^\vee.
$$
由 297 右侧支撑于 $\sum_i\kappa_{V_i}-\sum_j\kappa_{V_j}=\kappa_V$。这就证明 (1)。若只用正整数倍的 Artin 诱导，消去以后可能只知行列式的某个正幂支撑在点上，此处特意使用整数型的 Brauer 诱导避开开根。

## 三　换底后按行使用

令 $V$ 不可约，$r_V>0$，选定原始矩阵幂等 $p_V$。记 $P_k=p_V^{\boxtimes k}$ 乘通常行对称化。则对 $U=E$ 若 $k>r_V$，$U=E-\{\kappa_V\}$ 若 $k=r_V$，有
$$
            P_k\ \text{在 }\mathrm{CH}_*(C^k\times_E W)
                      \text{ 上作用为零}\quad(W\to U).
\tag{3}
$$
(1) 已将它的图和在相对积上取零。用任一 $C^k\times_E W$ 上的测试循环，外乘图和，在重复的 $C^k$ 上取对角精细交并推到输出。该对角取于绝对光滑簇，所得支撑保相同底值。对每张群图，因入端同构，所得正是相应置换及换层在测试循环上的作用。故 (3) 成立，不限制 $W$ 的光滑性。

这里 $r_V\ne1$。否则唯一一处惯性生成元在 $V$ 上恰有一个非平凡特征值，行列式在唯一一枚经线上非平凡，违反曲面基本群关系在一维字符中的乘积式。
