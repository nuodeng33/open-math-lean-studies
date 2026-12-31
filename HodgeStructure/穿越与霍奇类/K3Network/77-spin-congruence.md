# 二级主同余群的单元正规生成与双平面联合像

整群手证。沿用[第七十六份](./76-integral-neck.md)记号。令 $J$ 是 $E(e,2v)$ 在 $\Gamma_0=SO^+(V)$ 中的正规闭包，$e,v$ 为所得本原迷向二平面的任一基。则
$$
             \boxed{J=\Gamma_0[2],\qquad
                    s(\ker r)=\Gamma[2],\qquad
                    r(\ker s)=\mathcal M[2].}                         \tag{1}
$$
$\mathcal M[2]$ 指在曲线一次模二群上平凡的三旋稳定子。第一式仅用一条闭路像的共轭。第二式另用一条标量闭路。这里的同余条件确切为原始整格二级。

## 一　提升到 Spin

第七十六份所有生成共轭均可放在 $\Gamma_0$ 中，故 $J$ 包含全部 $E(a,2w)$。它含无限阶元，且 $J\subseteq\Gamma_0[2]$。反包含不能只检验模每个奇素数。

记 $\mathcal C$ 为 $Q$ 的整 Clifford 代数，取 $x^2=Q(x)$，$xy+yx=(x,y)$，$\dagger$ 为反序。取
$$
 \widetilde\Gamma=\operatorname{Spin}(V_\mathbb Q,Q)(\mathbb Q)
                         \cap(\mathcal C^+)^\times .
$$
用在 $\mathcal C$ 上左乘的忠实表示，这正是相应算术群。整基向量按顺序无重复相乘给 $\mathcal C$ 的一组整基，因交换关系给生成，在有理数上由 Clifford 的外代数伴次给无关。故 $V_\mathbb Q\cap\mathcal C=V$。自旋元以共轭作用于 $V$，像在 $\Gamma_0$，因为实自旋群映入特殊正交群的恒等分支。逆像核为 $\{\pm1\}$。又
$$                       1+wa\longmapsto E(a,w) \qquad
                          (Q(a)=(a,w)=0).                            \tag{2}
$$
确实 $(wa)^2=0$，反序给逆元，直接展开共轭即得。由第七十六份末段，此映射满射。

记 $\widetilde J$ 为 $J$ 的全逆像。它包含某个正整数 $m$ 的主同余群，指在 $\mathcal C$ 的整基上同余于一。此处外部输入是 Kneser 对整 Spin 的正规子群定理，见 [Peters 关于该定理的叙述，第 315 页 Step 2](https://www-fourier.univ-grenoble-alpes.fr/~peters/Books/QuadraticForms/QuadForms.pdf#page=322)。也可拆为两步。$\Gamma_0$ 是 $\mathrm{SO}^0(2,19)$ 中不可约算术格，$J$ 为无限正规子群，故由 [Margulis 正规子群定理](https://deductivepress.ca/IntroArithGrps-FINAL.pdf#page=363)有有限指数。相同结论传到 $\widetilde J$。签名 $(2,19)$ 对应的有理 Spin 群的同余核**平凡**，见 [Hill 第 9.6 节对 Kneser 结果的具体表述](https://ems.press/content/serial-article-files/26011#page=32)，所以此有限指数子群包含某个主同余群。没有假定特殊正交群本身有相同的同余核。以下取 $m=2^b n$，$b\ge1$ 且 $n$ 为奇数，必要时把原来的模数加倍。

## 二　先消去二进部分

设 $A\in\Gamma_0[2]$，取一枚提升 $U\in\widetilde\Gamma$。则 $U\equiv1\bmod 2\mathcal C$。理由是 $U$ 模二与每个一次向量交换。对偶次数的齐次最高项，和一次向量取交换子的伴次正是按极型收缩的外幂，次数下降一。这一公式由把该向量逐次移过各因子直接得到。所有这样的收缩同时为零，只可能落在极型根基的外幂内。可以对根基和补空间取适配基，收缩掉补空间的每个指标即见。根基仅一维，偶次数至少二时该外幂为零。故只剩非零标量，模二即一。

设现已做到 $U=1+2^j X$，$j\ge1$。因 $U$ 保留 $V$，模 $2^{j+1}$ 展开共轭得
$$                     [X,x]\bmod2\in V/2V\qquad(x\in V).
$$
同样的收缩论证排除 $\bar X$ 中次数至少四的项。$U^\dagger U=1$ 又给 $\bar X^\dagger+\bar X=0$。故其二次伴次属于
$$                  \ker\!\left(\bigwedge^2(V/2V)\to\mathbb F_2,\quad
                                     z\wedge w\mapsto(z,w)\right).       \tag{3}
$$
这是因为 $zw+wz=(z,w)$。

式 (3) 由整迷向向量 $a$ 与整垂直向量 $w$ 给出的 $w\wedge a$ 模二生成。取一份双曲基 $e,f$，余格记 $V_1$。$e\wedge V_1,f\wedge V_1$ 均直接得到。对 $z,w\in V_1$，取
$$                  a=e+z-Q(z)f,\qquad w'=w-(z,w)f .
$$
$a$ 本原迷向且 $(a,w')=0$。模去刚才两类，$a\wedge w'$ 给出 $z\wedge w-(z,w)e\wedge f$，这些恰好生成余下的核。因此用 $\widetilde J$ 中的 $1+2^j wa$ 连乘就能消去二次伴次。这里只用到 (2) 和 $E(a,2w)\in J$。在模 $2^{j+1}$ 下各个一阶误差直接相加。

还必须消去标量。$j=1$ 时用 $\widetilde J$ 中的中央 $-1$。$j\ge2$ 时可另选标准分解中的双曲基 $e,f$，让 $g$ 属于余格且 $Q(g)=-1$。取群交换子 $[A,B]_{\rm gp}=ABA^{-1}B^{-1}$，则
$$
   [1+2ge,1+2^{j-1}gf]_{\rm gp}
       \equiv 1+2^j(gegf-gfge)
       \equiv 1+2^j \pmod {2^{j+1}\mathcal C}.
$$
首个同余可用 $(AB-BA)A^{-1}B^{-1}$ 算出，第二个用 $gegf=ef,\ gfge=fe,\ ef+fe=1$。两个元都在 $\widetilde J$ 内。由此逐级相乘，可把原 $U$ 调整到模 $2^b$ 为一。

## 三　奇数部分不带来额外符号

调整后的 $U'$ 可以写成纯粹由 (2) 中的元组成的字。满射只保证写到整体正负号，故再验证负号本身。取 $P=ge,\ D=gf$，则 $P^2=D^2=0,\ PD+DP=1$，给出
$$                   \big((1+P)(1-D)(1+P)\big)^2=(P-D)^2=-1 .
$$
因此可消除整体符号歧义。

取 $c\equiv0\bmod2^b,\ c\equiv1\bmod n$，把 $U'$ 的字中每个 $1+wa$ 替为 $1+cwa$。所得字 $W$ 在 $\widetilde J$ 内，因为 $c$ 为偶数。它在模 $2^b$ 为一，在模 $n$ 等于 $U'$。于是 $U'W^{-1}$ 属于模 $m$ 主同余群，因而也在 $\widetilde J$。沿全部调整反推，得 $U\in\widetilde J$。这证得第一式。

## 四　返回几何

由[第七十五份](./75-common-quotient.md)和第七十六份，
$$                 \Gamma_0[2]=J\subseteq s(\ker r)\subseteq\Gamma[2].
$$
标量闭路给 $-I\in s(\ker r)$，秩二十一为奇数，故它补齐行列式为负的一半。给定一对 $(b,A)\in\mathcal M\times\Gamma$ 模二作用相同，先以曲线侧的满射取像为 $(b,A')$ 的闭路，再用 $\ker r$ 中一条闭路修正 $A'^{-1}A$，即得所求。这证明第七十五份的联合像公式，同时给 (1) 的第三式。

本结论精确测量了一个几何约束。保持无标点分歧曲线整个拓扑同位类不动时，在原始整格上仍可做任意模二平凡的正分支等距。它不产生体积类的代数代表。
