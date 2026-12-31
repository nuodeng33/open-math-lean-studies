# 典范线性系的跳跃纤维提供奇标记所需的体积循环

几何手证。与[前一份的单值](./odd-handle.md)合用，补齐奇、偶二次精化的指定有限覆盖及中间曲线的全部混合幂。体积的几何来源是循环覆盖方法，参见 [Schoen 1988](https://www.numdam.org/item/CM_1988__65_1_3_0/) 及 [rStation 33 v2 第 2 至 4 节](https://rstation.ai/problems/hodge_conjecture/papers/33/v2) 对其他有限群的应用。下文直接给出所需循环及非零交数，不依赖后者的冗余满射假设。本族模中心后的秩为 $2g$，不能经秩 $g$ 自由群满射。

## 一　对任一无分歧循环覆盖，实际写出非零体积

设 $A\to B$ 是连通无分歧循环覆盖，群为 $G$，底曲线属 $b\ge2$。令 $n=2b-2$。对每一个非平凡复角色 $\chi$，有
$$
             \dim H^1(A,\mathbb C)_\chi=n,
 \qquad \bigwedge^n H^1(A,\mathbb C)_\chi\subset H^n(A^n,\mathbb C)
                  \ \text{由代数循环的复线性组合张成}.             \tag{1}
$$
第一句用覆盖胞腔的欧拉数，因零、二次只含平凡角色。

取基点将 $J=\operatorname{Pic}^0B$ 与 $\operatorname{Pic}^nB$ 平移识别。$A\to B$ 由 $H_1(B,\mathbb Z)$ 的有限循环商给出，所以来自一张等源 $J'\to J$，因 Abel 映射在整一次同调上为同构。平移选择成 $D\mapsto[D-nb_0]$。作光滑射影簇
$$
                    Z=\operatorname{Sym}^n B\times_J J' .
$$
从 $A^n$ 将底点列送到其和除子，将各单点的 $J'$ 提升相加，得有限满射 $f:A^n\to Z$。它在任意给定底除子上取得全部层，因可只改一个提升。$G^n$ 的作用通过总和降到 $G$，对称群作用降到恒等。两个空间同维且光滑，故 $f^*$ 在有理上单射，并与代数循环类拉回相容。

令 $F=|K_B|\simeq\mathbf P^{b-1}\subset\operatorname{Sym}^n B$，这是 Abel 映射在典范类处的整张纤维。记超平面类为 $h$。有
$$
 0\longrightarrow N_{F/\operatorname{Sym}^n B}
   \longrightarrow H^1(\mathcal O_B)\otimes\mathcal O_F
   \longrightarrow H^1(K_B)\otimes\mathcal O_F(1)\longrightarrow0.    \tag{2}
$$
确实，在 $B\times F$ 上用普遍除子 $\Delta$ 的短正合列
$0\to\mathcal O\to K_B\boxtimes\mathcal O(1)\to\mathcal O_\Delta(\Delta)\to0$，向 $F$ 推下。中间挠层的直像是对称积切丛在 $F$ 上的限制，因为有效点除子的无穷小形变为 $H^0(\mathcal O_D(D))$，含重数时也适用。前两项在零次的余核按 Euler 序列为 $T_F$，最后挠层没有一次直像，得 (2)。故
$$
          [F]^2=\int_F c_{b-1}(N)=(-1)^{b-1}\ne0 .
$$
$F$ 在 $Z$ 上分裂为 $|G|$ 张不交的 $F_s$，因它在 $J$ 上为一点。每张法丛、交数不变。角色组合 $\sum_s\chi(s)[F_s]$ 与反角色组合的交为 $|G|(-1)^{b-1}$。按甲板作用约定调整角色或逆角色，即得所需的非零角色向量。

拉回到 $A^n$ 后，每个位置都必须取同一个非平凡角色，故只剩一次张量。对置换不变，在普通向量空间的张量约定下，由一次类的 Koszul 负号正是全交替部分。它维数一，而交数和单射保证所得类非零。这证明了 (1)。用的是 $n$ 次对称积的整张典范纤维，未预设要构造的体积类有代数代表。

## 二　将体积移到奇标记的全部重数

取任一光滑复射影曲线 $R$，属 $g\ge4$ 为偶数，奇精化给前一份的 $X\to R$。在 $H_q$ 内取
$$
 L=\langle a_1,a_2,\ldots,a_g\rangle\simeq C_4\times C_2^{g-1},
 \qquad \chi(a_1)=\mathrm i,\quad \chi(a_i)=1\ \ (i>1).
$$
因 $a_1^2=z$，该角色在中心为负。$D$ 内 $\chi$ 重数为一，按前一份的对角矩阵可见。令
$$
       B=X/L,\qquad A=X/\ker\chi,\qquad A\longrightarrow B
                  \ \text{为无分歧循环四盖}.
$$
于是 $b=1+2^g(g-1)$，$n=2b-2=N$。将 $H^1(A)_\chi$ 拉到 $X$，其像正是 $\ell_\chi\otimes M$，$\ell_\chi\subset D$ 是上述一条特征线。由 (1) 得到 $X^N$ 上一份带标签 $\ell_\chi^{\otimes N}$ 的非零 $\bigwedge^N M$。在各槽分别施以群代数，因 $\mathbb C[H_q]$ 在 $D$ 上给全矩阵环，遂得到
$$
             D^{\otimes N}\otimes\bigwedge^N M
                      \subset H^N(X^N,\mathbb C)
$$
的全部体积方向。这些操作只有有限覆盖推拉及甲板变换图的复线性组合。到此为止**任一**底曲线成立，不用极一般。体积只占行列式部分，未把单个特殊成员的其它所有 Hodge 类也包括进去。

中心负号有理群代数是 $M_{2^{g-1}}(\mathbb H_{\mathbb Q})$，因为第一柄给 Hamilton 四元数，其余柄各给 $M_2(\mathbb Q)$，张量积张满且维数正好。取一个有理本原矩阵单位，复化后在 $D$ 上有秩二，故其阿贝尔因子维数为 $N$。属十时 $N=18432$。也可取上述循环四盖上中心负号的 Prym，即 $A\to A/\langle z\rangle$ 的负号因子。它的一次群复化是 $D$ 上两条共轭标签各乘 $M$。偶标记的 $9216$ 维数不可照搬。

## 三　同时处理所有奇偶标记与全部混合幂

须有曲面族的拓扑单值在整个映射类群内有限指数，例如一般曲线模空间加有限标记，或平面六次曲线族，后者见 [Banerjee–Salter 定理 A](https://nsalter.science.nd.edu/research/CImonodromy.pdf#page=1)。在极一般成员上，将第 68 份的偶标记分解和本次的奇标记合并。通常一次群及各非平凡符号重数各列一份。则**复化**连通 Hodge 群为
$$
 \mathrm{Sp}_{2g}\ \times\
 \prod_{\lambda\ne0}\mathrm{Sp}_{2g-2}\ \times\
 \prod_{q\text{ 偶}}\mathrm{Sp}_{N}\ \times\
 \prod_{q\text{ 奇}}\mathrm{SO}_{N}.                                 \tag{3}
$$
只选部分标记时删去相应因子。这里 $q$ 枚举全部 $W$ 上给定交型的二次精化，属十的奇标记数为 $2^9(2^{10}-1)=523776$。

补充联合单值的核对。第 68 份处理了前三类。第四类由前一份逐个得到，$\mathfrak{so}_N$ 绝对单且不同于已有各辛因子，因为 $N\ge96$。若 $q,q'$ 为不同奇标记，差是非零线性型。$q$ 的奇异向量张满 $W$，因双曲柄的标准向量均奇异，第一柄上任一生成元加第二柄两生成元之和亦奇异。取 $q(u)=0,\ q'(u)=1$。把 $u$ 补成 $q$ 的双曲对，余部留一只各向异性柄，然后一次选好整个模二标架和实现它的拓扑柄系统。因此不必预先指定 $u$ 由哪一条圈承载。该双曲柄圈的充分可除扭转在 $q$ 重数上由单柄计算非平凡，在 $q'$ 上因矩阵平方 $-I$ 而投影为零。故无两个简单因子对角识别，连通代数单值为 (3)。

在有限标记的共同基底上，各甲板作用随族定义。连通 Hodge 群复化在每个重数位置保相应型，至多为 (3)，极一般时由 [André 单值包含定理](https://benjamin-bakker.github.io/andre.pdf#page=6) 至少为 (3)。特别奇标记的上述阿贝尔因子在极一般时为简单，端代数正是 $\mathbb H_{\mathbb Q}$，因为复化后的交换子环是 $M_2(\mathbb C)$，已由有理四元数作用占满。不同奇标记的对应简单因子彼此不同源。

对 (3) 用辛群及特殊正交群的第一基本定理。所有张量不变量由两槽配对和奇标记的 $N$ 槽体积生成，参见 [Lehrer–Zhang](https://arxiv.org/abs/1207.5889) 和[特殊正交情形](https://arxiv.org/abs/1612.03998)。配对用 Lefschetz $(1,1)$，体积用第二节。曲线上另有零次类和点类，Jacobian 上用一次群的外代数、杯积及置换。中间曲线用有限映射的推拉除次数，阿贝尔直因子用等源分裂。虽然上述特殊正交分块在复数上写，最终复张成由有理代数循环类给出，故由有理子空间扩标量的忠实性回到有理数。

结论是**极一般底上这一批奇偶有限覆盖、所有中间曲线、Jacobians 和阿贝尔等源因子的任意混合幂满足普通有理霍奇猜想**。还可用第 71 份加入同一极一般平面六次曲线的双平面 K3 少于二十一个因子。加入二十一个或更多 K3 因子，双平面原始行列式仍待构造。本结论没有给出一般有理霍奇猜想。
