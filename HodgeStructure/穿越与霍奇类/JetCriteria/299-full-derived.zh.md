# 299　对任意有限态射，用四点迫出交换子所容许的整个半单群

**工作手证。** 沿 [298](./298-grid-rank.zh.md)，取 $R\ge3$。在复向量空间 $V_\mathbb C$ 上记交型为 $Q$，复代数单值群为 $H$。以 $E_\mathbb C$ 为该有限态射的轨道矩阵代数，定义
$$
      K=\{g\in\operatorname{Isom}(V_\mathbb C,Q):
                                  ge=eg\quad(e\in E_\mathbb C)\}.
$$
则
$$
                         (K^\circ)^{\rm der}\ \subseteq\
                     H^\circ\ \subseteq\ H\ \subseteq\ K .          \tag{1}
$$
这里下界包含所有简单因子而非仅向各因子满投影。没有假设单值群一开始就是经典群。此论证也适用于比 (1) 更弱的输入，即 292 的 $k=1,2,4$ 结论，以及各重数空间有至少两种型、维数至少五。

## 一　从四点得到李代数理想

按 [294](./294-orthogonal-sheets.zh.md) §一第一段，$E$ 作用在 $V$ 上并与单值交换，且转置给交型的相伴。由 [292](./292-many-incidence.zh.md) 的二点结论
$$
                    \operatorname{End}_H(V_\mathbb C)=E_\mathbb C .
$$
同一份的四点结论进一步给
$$
           \operatorname{End}_H(V_\mathbb C^{\otimes 2})
                =\operatorname{End}_K(V_\mathbb C^{\otimes 2}).
$$
事实上 $H\subseteq K$ 给一个方向。另一个方向把左侧经 $Q$ 写成四张量。每个生成项是两个二槽不变量的积加槽置换。两槽不变量就是 $E_\mathbb C$ 的元素经 $Q$ 所对应的张量，逐个均被 $K$ 固定。

令 $\mathfrak h=\operatorname{Lie}(H)$，$\mathfrak k=\operatorname{Lie}(K)$。把 $\mathfrak h$ 看成 $\operatorname{End}(V_\mathbb C)\simeq V_\mathbb C^{\otimes2}$ 中的共轭不变子表示。由张量变分的单值半单性，存在 $H$ 等变投影到它。上述交换子相等迫使此投影同时 $K$ 等变，故 $\mathfrak h$ 被 $K$ 共轭保持，特别是 $\mathfrak k$ 的理想。

## 二　各重数空间的经典群

沿 298 的分解。用 $*$ 表示不可约表示的对偶指标。$Q$ 的相伴在 $E_\mathbb C$ 上就是置换空间标准对称型的相伴，因此 $E_\nu\otimes M_\nu$ 只与 $E_{\nu^*}\otimes M_{\nu^*}$ 配对。若 $\nu=\nu^*$，在 $\rho_\nu$ 上的不变双线性型或对称或交替。置换空间上 $E_\nu$ 的型有相同的对称性，故 $M_\nu$ 上有一份非退化双线性型，其对称性是 $(-1)^n$ 乘 $\rho_\nu$ 型的符号。若 $\nu\ne\nu^*$，则 $M_{\nu^*}$ 与 $M_\nu$ 互为对偶。这些分解直接以矩阵单位的相伴关系核验。

因而 $K$ 恰为以下各项的直积。

* 每一枚自对偶指标给一份 $\operatorname{Sp}(M_\nu)$ 或 $\operatorname O(M_\nu)$。
* 每一对互异对偶指标给一份 $\operatorname{GL}(M_\nu)$，在另一枚上取对偶作用。

各 $M_\nu$ 在 $H$ 下不可约，由第一节的二点交换子与半单性可知。下面排除它们的射影单值有限。

## 三　射影有限时，分次算子自身也会被固定

假设某个 $M_\nu$ 的射影单值有限。取一枚 $E_\mathbb C$ 中只在该块非零的秩一幂等元 $e$，则 $M_\nu=eV_\mathbb C$。有限平展换底后
$$
              e\operatorname{End}(V_\mathbb C)e
                    =\operatorname{End}(M_\nu)
$$
逐点固定。由 [固定部分定理](https://www.jmilne.org/math/xnotes/Seattle2.pdf#page=28)，整份变分的固定部分具有常值霍奇分解。$T\mapsto eTe$ 是平坦且保型的复投影，所以该子空间的型分解也常值，无须 $e$ 本身有理。于是原单值保持 $\operatorname{End}(M_\nu)$ 上的型分解。

令 $D$ 在 $M_\nu^{a,n-a}$ 上乘 $a$。上述自同态空间的型分次算子正为 $\operatorname{ad}D$。若 $g$ 为一枚原单值，则
$$
                      \operatorname{ad}(gDg^{-1}-D)=0.
$$
括号内为标量矩阵，迹为零迫该标量为零。故每份 $g$ 都保持 $M_\nu$ 上各复型。由 298 式 (3) 至少两型非零，与不可约矛盾。

每个 $M_\nu$ 维数至少六，相应 $\mathfrak{sp}$、$\mathfrak{so}$ 或 $\mathfrak{sl}$ 皆为简单李代数。射影像无限说明 $\mathfrak h$ 在相应的简单李代数上投影非零。第一节的理想性质迫使每个简单直和项整个包含在 $\mathfrak h$ 内。复连通代数群由李代数包含及连通性给出 (1)。没有判定 $\operatorname{GL}$ 中心的实际单值维数。
