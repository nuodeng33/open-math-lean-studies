# 总极化开补上，对角线、点和除子的全表

**手证。** 在 K3 的各次幂上，放开上一组支撑和输入选择。次数二、至多二十槽时，以下整高阶 Chow 挠群里，贝蒂读数能否化为常数与实际整留数能否化为常数完全相同。到二十一槽，控制全部剩余疑问只要一张二十维表和一位原始行列式。

## 一　允许的全部输入

沿用[第 13 份](./13-all-probes.md)的皮卡数一 K3，超越自同态域为 $\mathbb Q$，$h^2=2d p$，$p$ 取 Beauville–Voisin 点。$X=S^m$，$Y\in|\sum h_i|$ 光滑，$U=X\setminus Y$。固定素数 $\ell\nmid d$，写 $\mathcal D=\mathbb Q_\ell/\mathbb Z_\ell$。特别在 $d=1$ 时可取**所有素数，包括二**。记 $\mathcal R$ 为整 Chow 环中由 $h_i,p_i,\Delta_{ij}$ 生成的子环。以下先在 $X$ 上作乘积，再限制到 $U$。按[第 11 份](./11-deletion.md)记 $\rho$ 为 $\mathrm{CH}^{m+1}(U,1)\{\ell\}$ 的可除系数贝蒂读数，$D_\mu$ 为所有普通代数循环乘 $\ell$ 幂阶单位根的子群。定义
$$
\begin{aligned}
 \mathcal T_m &=\langle \epsilon_N Z:\ Z\in\mathcal R^m\rangle,\\
 \mathcal C_m &=\mathcal T_m+
       \langle t_N(a)_i Z:\ 1\le i\le m,\ a\in H^2(S,\mathbb Z),
                                      \ Z\in\mathcal R^{m-1}\rangle,
\end{aligned}
$$
$N$ 走遍所有 $\ell$ 幂。每个单项可独立选择曲面和位置输入，曲面始终是同一张 $S$，选的只是其二次类。允许任意整线性组合。没有允许同一个单项里出现两份高阶输入。

令 $R_k$ 为[上一页](./18-integral-periods.md)的 Riordan 数，定义
$$
             t_m=\sum_{r=0}^{\lfloor m/2\rfloor}
                  \frac{m!}{2^r r!(m-2r)!}R_{m-2r}.
$$
则 $t_0=1,t_1=0,t_2=2,t_3=1,t_4=12$。

## 二　结论

对 $1\le m\le21$，
$$
         \rho|_{\mathcal T_m}\text{ 单射},\qquad
                         \mathcal T_m\simeq \mathcal D^{\,t_m}.     \tag{1}
$$
若 $m\le20$，或 $m=21,\ell\ne2$，则
$$
 \boxed{\quad
   \rho|_{\mathcal C_m}\text{ 单射},\qquad
   \mathcal C_m\cap(D_\mu+\ker\rho)=\mathcal T_m,\qquad
   \mathcal C_m\simeq\mathcal D^{\,t_m+21m t_{m-1}}.
 \quad}                                                         \tag{2}
$$
因此在整个指定输入族内，任一普通常数表对贝蒂像的成功匹配，都能换成 $\mathcal R$ 生成的常数表，并给出实际整关系。$m=3$ 得 $127$，与[独立的九列证明](./17-nine-columns.md)一致。该页还允许 $\ell\mid d$，本页没有在那些素数上断言全部槽数的结构。

只剩 $m=21,\ell=2$。记 $\xi(a)$ 为[第 13 份](./13-all-probes.md)全部完美匹配开放一处后，统一在单点使用 $t_2(a)$、其余位置用 $G$ 的和。令 $\mathcal W$ 为 $v\in W$ 所给 $\xi(v)$ 的像。则
$$
 \boxed{\quad
       \mathcal C_{21}\cap\ker\rho=\mathcal W,\quad
       \dim_{\mathbb F_2}\mathcal W\le20,
       \qquad
       \frac{\mathcal C_{21}\cap(D_\mu+\ker\rho)}
            {\mathcal T_{21}+\mathcal W}
      \simeq
         \begin{cases}
           0,&D\text{ 非有理代数},\\
           \mathbb Z/2,&D\text{ 有理代数}.
         \end{cases}
       \quad}                                                   \tag{3}
$$
第二行若非零，生成元正是 $\xi(f)$。这里没有证明 $\mathcal W=0$，也没有决定 (3) 发生哪一行。即使换成所有低阶乘子和所有独立曲面输入，那一位仍未被替代。

## 三　先把乘子化成不交的配对与空余位置

记原始边 $B_{ij}=\Delta_{ij}-2(p_i+p_j)$。它满足 $(h_i+h_j)B_{ij}=0$，见[第 15 份](./15-exact-swap.md)。记 $B_M$ 为若干互不相交的边之积。没有占用的位置称为空余位置。

在与单位根或一份 $t_N(a)$ 相乘时，普通 Chow 群内的任何挠差项都消失。原因是前两种输入各自可除任意正整数。因而可用[Beauville–Voisin 命题 1.6、2.2](https://arxiv.org/pdf/math/0111146#page=3)以及 $c_2(S)=24p$。具体取无分母的整关系，若只知道它在有理 Chow 中为零，整差项也是挠。两条边共用一个位置时，以小对角线关系把乘积化为一条边和点的外积及纯点项。重复边平方给 $24p_i p_j$。点和除子遇到边时，$p_i\Delta_{ij}=p_i p_j$，$h_i\Delta_{ij}=h_i p_j+p_i h_j$。重复应用便得到一组没有共端点的边，其它位置只有 $1,h,p$。再将每条 $\Delta$ 写成 $B$ 和两份点项。

有一份曲面输入时，若它撞到点，乘积为零。若撞到 $h$，已成常数乘点。若撞到边，由[第 17 份第五节](./17-nine-columns.md)的曲面平方有限比较，
$$
           t_i\Delta_{ij}=t_i p_j+p_i t_j ,
$$
其中 $t=t_N(a)$。所以给定配对 $M$ 后，余下只有以下两种形式。
$$
      \epsilon_N B_M Z,\qquad t_N(a)_i B_M Z.
$$
第一种空余 $k=m-2|M|$ 个位置。第二种单点 $i$ 与 $M$ 分开，空余 $k=m-2|M|-1$ 个位置。两者 $Z$ 均属于上一页的 $T=(K^{\otimes k})_k$。其中 $\mathbb Z[1/d]$ 系数在 $\ell$ 主挠上按单位作用。

## 四　空余位置上的全部上界关系在整群内成立

对第一种，改变 $Z$ 一份 $H_{\rm free} Z'$ 不改变答案，因为其余各对被相应的 $h_i+h_j$ 消去，且 $H$ 在开补上为零。第二种则有
$$
                B_M\, t_N(a)_i\, H_{\rm free} Z'
                    =-(a,h)\epsilon_N p_i B_M Z' .              \tag{4}
$$
右边属于 $\mathcal T_m$。将曲面输入改动一份 $h$ 的倍数，其效果也只在 $\mathcal T_m$ 内。

因此有实际满射
$$
\begin{aligned}
 &\bigoplus_M C_{m-2|M|}\otimes\mathcal D\longrightarrow\mathcal T_m,\\
 &\bigoplus_{i,M} L\otimes C_{m-2|M|-1}\otimes\mathcal D
                       \longrightarrow\mathcal C_m/\mathcal T_m,
                       \qquad L=A/\mathbb Z h .
\end{aligned}                                                   \tag{5}
$$
这里张量可在 $\mathbb Z$ 上作。先取 $T$ 模 $H_{\rm free}$ 的余核，再模掉余核挠，张量 $\mathcal D$ 后不影响答案。因为有限挠群张量可除群为零，且张量右正合。此处允许升阶。特别是代价上界所需的一切替换都是整高阶 Chow 等式，不用从贝蒂读数反推循环相等。

## 五　常数表的逐层恢复

在 (5) 第一行中若有读数为零的向量，从配对数最大的非零坐标开始，指定该匹配 $M$。在每条边的两个位置上填一组 $W$ 中向量，组内交数一，组间正交，按[第 13 份第二节](./13-all-probes.md)可取十组。此处 $|M|\le10$。在空余位置放[第 18 份](./18-integral-periods.md)为 $C_k^\vee$ 的任意泛函给出的本原周期。整个测试被 $H$ 消去，故可提升至 $U$。对 $d>1$ 读数在 $\mathbb Z_{(\ell)}$ 内，分母在该素数处可逆。

若一张表给出非零读数，每个指定的 $W$ 输入都必须与所选同组的另一个输入配成一边。因其不可能与空余测试位置的 $1,e,f,p$ 配对，也不可能留在普通 $1,h,p$ 位置。于是只剩指定的 $M$，其读数恰为所选泛函。这与其系数非零矛盾。因此在 (5) 的常数行，即使只要求读数为零，源也必须为零。这就证明了 (1)。

## 六　带曲面输入的逐层恢复

对于 $|M|\le9$ 的指定单点和匹配，在单点放 $u$，其余配对如前，但都选在 $\langle u,w\rangle^\perp\cap W$，空余位置仍放整本原周期。同样的论证更强。单点处的 $u$ 与其它测试位置均正交，且不能留在普通位置。于是只有该单点和至少包含所有指定边的表能有贡献。在最大配对数层仅剩所选一项。

这次所有读数都消去射影积上的霍奇类。$m\le20$ 时，在本原方向上不变量只可能由两两配对组成，$u$ 没有搭档。$m=21$ 时还需检查行列式。此时空余至少两处，若全部二十一个位置都为本原输入，则空余位置的本原分量全在 $\mathbb Q z$ 内，行列式也给零。故所有开集代数循环的闭包都给零。以上所用的是特殊正交群的不变量，亦可将 $u,w$ 分别乘 $t,t^{-1}$，其余所填方向保持不动。每项只出现一次 $u$，这已足以排除全部霍奇类。

用以上读数恢复 $(v,u)$，再把单点换为 $w$ 并对 $\sigma_u-1$ 作用后的表读数，恢复 $d(v,u)-\beta$，按[第 13 份](./13-all-probes.md)得到整 $L$ 坐标。$\sigma_u$ 固定 $B$ 和全部普通的 $1,h,p$，故作用后仍有相同的槽表。这样对最大层每个非零坐标都有检测。读数若可用代数循环给出，源在这些层必须为零。

当 $m\le20$，没有其它层。于是 (5) 第二行实际上为同构，且 $\mathcal C_m\cap(D_\mu+\ker\rho)=\mathcal T_m$。由 (1) 可知 $\rho$ 在整个 $\mathcal C_m$ 上单射。因为 $\mathcal T_m$ 为可除群，作为阿贝尔群的扩张分裂。逐层数坐标正好得到 (2)。

## 七　第二十一槽

只有 $m=21$ 时能有十对加一单点。此时先用[第 14 份第三节](./14-independent.md)的边和读数。它们在所有其它层都是零。确实每个测试位置都在 $W$ 内，或用到一处 $z$，普通空余位置只能有 $1,h,p$，均读不到。对包含 $\sigma_u-1$ 的测试也一样。因而顶层若可由代数常数表匹配，只能是同一枚二挠输入铺满所有方案。在奇素数处这一层随即消失，按第六节继续，证明 (2) 的剩余情形。

在二处，常数输入可写成 $(\beta f+v)/2$。顶层使用 $B$ 而第 14 份用 $G$。两者在 $\rho$ 下只差普通常数表。因为 $B\equiv\Delta\bmod2$，而[第 15 份 (1)](./15-exact-swap.md)已经在整群里给出统一输入时的换表常数。用[第 04 份的有序周期](./04-two-quotients.md)，所有低层都消失，$\xi(v)$ 在 $\rho$ 下为零，$\xi(f)$ 读半单位。普通 $\mathcal T_{21}$ 项始终读零；若 $D$ 非代数，任意普通代数循环也读零。因此只有 $D$ 代数时 $\beta=1$ 才可能通过，且[第 03 份](./03-odd-surfaces.md)给出充分性。

从表中减去已通过的顶层 $\xi(v)$ 及允许时的 $\beta\,\xi(f)$，其余顶层改变只在 $\mathcal T_{21}$。第六节消去全部低层后，剩余精确属于 $\mathcal T_{21}$。若最初读数为零，$\beta=1$ 已被有序周期排除，$\mathcal T_{21}$ 中的剩项也因 (1) 为零。这证明 (3)。

这里没有把行列式有理代数等同于某份给定整代表已经常数化。第一项仍是原来未决的有理代数性，第二项还可能受真正的 $\mathcal W$ 影响。本页将后一种不确定性限制到显式的二十个二挠元。
