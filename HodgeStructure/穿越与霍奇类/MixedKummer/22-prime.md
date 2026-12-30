# 同一条简单模在两份对偶格中的次数给出素数门槛

本篇把[第二十一份](./21-arbitrary.md)的做法用在任意素数和一般的阿贝尔簇上。多出的关键在于把分母所占的维数先从行列式里分离，再比较两份对偶简单模上余下的行列式。这样可以同时处理幂次达到 p 的陈类，且在格与对偶不同时得到更长的整除区间。

## 一　命题

取复阿贝尔簇 B，$\dim B=g>0$，素数 p，$R=\mathbb Z_{(p)}$。记 $L=H^1(B,R)$，对一次霍奇格写 $V^\ast=V^\vee(-1)$。由 Poincaré 线丛，$H^1(\widehat B,R)=L^\ast$。假设
$$
            \operatorname{End}_{\rm Hdg}(L)/p
$$
是局部环，剩余除环为 $\mathbb F_p$。记到这个剩余域的投影为 $\chi$。定义
$$
       k=\begin{cases}
                   g,&L\simeq L^\ast\quad\text{作为 R 上的霍奇格},\\
                  2g,&\text{其余情形}.
         \end{cases}
$$

允许在任意复阿贝尔簇 D 上，把普通整除子及满足
$$
                   \operatorname{ch}(F)=r\exp(\alpha),\qquad
                    \alpha=c_1(F)/r,\quad r=\operatorname{rk}F>0
$$
的丛的陈类相乘成一维循环（若 D 是曲线，允许空积）。再沿任意态射 $D\to B\times\widehat B$ 推前，取所有这种结果的 R 线性组合。对所得循环 z，把在两枚一次类上的积分
$$
                (x,y)\longmapsto\int_z x\,y,\qquad
                       x\in L,\ y\in L^\ast
$$
视为 L 的霍奇端同态 $\beta_z$。则
$$
            \boxed{\quad p<k\quad\Longrightarrow\quad
                         \chi(\beta_z)=0.\quad}                     \tag{1}
$$

例如 $B=B_0$ 取[第十九份](./19-dual.md)的八维阿贝尔簇，$p=2$，则 $k=16$。若 $\operatorname{End}(B)=\mathbb Z$，则端同态读数本身是一个整数，结论就是所有适用的 p 都整除这个整数。本篇只对指定构造作限制，不断言所有曲线都满足式 (1)。

## 二　移去斜率分母

按线性只需考察一次乘积。记 $E=H^1(D,R)$，每个整除子或斜率是一份有理交替映射 $E^\ast\to E$。写各个普通除子为 $D_i$，其余因子为 $c_{m_j}(F_j)$，每次出现一个因子给一个独立变量。令 $a_j=\nu_p(r_j)$，$a=\sum a_j$，$r_j$ 是 $F_j$ 的秩。

阿贝尔簇上拓扑陈特征整。因此按[第二十份第二节](./20-chern.md)，对 $\alpha_j$ 的交替标准形各块取负赋值的绝对值之和 $b_j$，有
$$
                  b_j\le a_j,\qquad
            \ell((E+\alpha_j E^\ast)/E)=2b_j .
$$
其中 $\ell$ 是 R 长度。又
$$
        c_m(F_j)=(r_j)_m\alpha_j^m/m!,\qquad
            \nu_p((r_j)_m)\ge a_j+\nu_p((m-1)!) .
$$
这里 $(r)_m$ 表示连续 m 项下降积，超过秩的陈类为零。故 $m_j>p$ 时陈类为 p 的倍数。$m_j=p$ 且 $a_j=0$ 时也如此，因连续 p 个正整数中必有 p 的倍数。可设
$$
             2\le m_j\le p,\qquad
                  m_j=p\ \Longrightarrow\ a_j>0 .                  \tag{2}
$$
一陈已放在普通除子中。

加一枚丰沛除子 $D_0$，目标次数零。令
$$
   H=E+\sum_j \alpha_j E^\ast,\quad
   A(t)=\sum_i t_i D_i+\sum_j u_j\alpha_j,\quad
   P(t)=p^a \operatorname{Pf}(A(t)),\quad Q(t)=P(t) A(t)^{-1}
$$
其中 t 统指所有参数，Pfaffian 在 E 的原基上计算。两轴一次拉回记为 $U:L\to E$ 及 $V:L^\ast\to E$。按 Pfaffian 余子式公式，需要对
$$
                 \Xi(t)=\chi\big(V^\ast Q(t)U\big)
$$
取单项式 $\prod_{i\ne0} t_i\prod_j u_j^{m_j}$ 的系数，再乘 R 中的 $p^{-a}\prod_j(r_j)_{m_j}$，允许差一个整体号。

按[第二十一份第二节](./21-arbitrary.md)，在 $R[t]_{(p)}$ 用 $A(t)$ 的交替块赋值 $\lambda_i$ 得
$$
              b=\sum_i\max(0,-\lambda_i)\le\ell(H/E)/2
                                    \le\sum b_j\le a .
$$
P 的赋值为 $a+\sum_i\lambda_i$，Q 的各块赋值为
$$
                 a-b+\sum_h\max(0,\lambda_h)-\lambda_i.
$$
所以 P、Q 在 R 上整。若 Q 的模 p 秩超过二，则必须 $b=a$ 且各 $\lambda_i\le0$。

反设 $\Xi(t)$ 非零。模 p 端同态环的根基幂零，扩到 $\mathbb F_p(t)$ 后依旧如此。因而剩余标量非零的端同态是单位，所以 Q 的模 p 秩至少 $2g$。在 $p<k$ 下 $g\ge2$，可用上段的等号结论。于是
$$
 \begin{gathered}
         H/E=\bigoplus_j(E+\alpha_j E^\ast)/E,\qquad b_j=a_j,\\
         A(t)E^\ast=H \quad\text{在 }R[t]_{(p)}\text{ 上}.
 \end{gathered}                                                      \tag{3}
$$
确实，直和性由长度相加给出，后式由像包含 E 且模 E 长度达到 $2a$ 给出。将 A 取新终格 H，记为 $M(t):E^\ast\to H$。于是
$$
                  \det M(t)=cP(t)^2,\qquad c\in R^\times .          \tag{4}
$$

## 三　商格和余下的交替型

另取一组独立参数 l，以下先在 $R[l]_{(p)}$ 上写公式，再模 p，最后一切作为变量 t 的多项式。设 $\iota:E\to H$ 为包含映射，
$$
                  \Psi(t)=M(t)M(l)^{-1}:H\to H.
$$
它逐系数保持 E。事实上若 $M(l)x\in E$，由 (3) 每份 $\alpha_j x$ 都在 E，因为各参数在该环中是单位。记限制为 $\psi(t)$，则 $\Psi(t)\iota=\iota\psi(t)$。在 $H/E$ 的第 j 份直和上，$\Psi(t)$ 恰为 $u_j/l_j$，这里 $l_j$ 是与 $u_j$ 对应的参数。另一方面
$$
        J=M(l)^{-1}\iota:E\to E^\ast,\qquad
                  J^\ast=-J,\qquad J\psi(t)=\psi(t)^\ast J .         \tag{5}
$$
最后两式先在有理空间上代回两份交替矩阵即得，因各映射整，故也在这些格上成立。

现在对
$$
             W=L\oplus L^\ast\oplus E\oplus E^\ast\oplus H\oplus H^\ast
$$
取整霍奇端同态环模 p，记为 $\mathcal R$。一切上述整映射在约化后都可当作此环的矩形块，系数扩到 $\mathbb F_p(l)$。例如 $M(l)^{-1}$ 的伴随矩阵各系数在有理数上都是霍奇映射，由有理特化稠密可证。整霍奇映射在整映射中饱和，故清掉分母后再约化无碍。以 $\ast$ 为环的反自同构，交换每一份格与其对偶。

对简单左模 S，记 $S_E,S_H$ 等为相应投影幂等元的像。这里简单模先在 $\mathbb F_p$ 上取，再将矩阵运算扩到参数域。各映射的下标 S 表示作用在这些块上。由上节的关系，$\Psi(t)_S$ 保持 $\operatorname{im}\iota_S$。令
$$
              \Delta_S(t)=\det\big(\Psi(t)_S|
                                      _{\operatorname{im}\iota_S}\big).
$$
零维时行列式取一。该多项式的次数为 $\operatorname{rk}\iota_S$，且在 $t=l$ 时取一。

由反自同构取简单模的对偶 $S^\ast$。式 (5) 在 S 上给
$$
                          \Delta_S(t)=\Delta_{S^\ast}(t).            \tag{6}
$$
确实，$J_S$ 把 $S_E/\ker\iota_S$ 映到 $(S^\ast_E)^\vee$，核为零，像恰是 $\ker\iota_{S^\ast}$ 的零化子，因为 $J^\ast=-J$。它在两个商空间之间给出完美配对，且两边的 $\psi$ 互为伴随。

## 四　保留分母强制使用的变量

在 $S_H/\operatorname{im}\iota_S$ 上，$\Psi(t)_S$ 仍按各个 $u_j/l_j$ 作标量分解。理由是 $\Psi(t)$ 的各系数乘对应的 l 后，在 H 模 E 上是互相正交的投影，总和为恒等，普通除子系数为零。所有这些等式的误差作为 $H\to H$ 的映射均经 $\iota$ 分解，因为像在 E 中，且把终格缩到 E 仍是整霍奇映射。因此它们在简单模的这个商上仍是等式。记第 j 个投影的秩为 $d_{Sj}$。

将 $W/pW$ 的合成因子 S 按重数计。取各个块的行列式，得
$$
                \det\Psi(t)=
                \prod_S \Delta_S(t)
                \prod_j (u_j/l_j)^{\sum_S d_{Sj}} .                 \tag{7}
$$
记 $r_j'$ 为 $\alpha_j$ 在 E 上严格负赋值的交替块数。断言
$$
                            \sum_S d_{Sj}\ge2r_j'.                  \tag{8}
$$
为此在原格上取映射
$$
              E\oplus\bigoplus_{h\ne j} E^\ast\to H,\qquad
                     (v,(x_h))\mapsto\iota v+\sum_{h\ne j}\alpha_h x_h .
$$
模 p 的余核维数为 $2r_j'$，因为由 (3) 整余核就是第 j 个分母群。取合成列的伴随分次时秩只可能下降。另一方面在每个简单模上，这一映射的余核维数正为 $d_{Sj}$，因为 $\alpha_h M(l)^{-1}$ 乘 $l_h$ 就是上面的投影在 H 上的一份提升。这证明 (8)。此处不需要简单模上的块保持原格短正合列的正合性。

## 五　对偶分离时次数加倍

由[第二十一份第三节](./21-arbitrary.md)的角环证明，存在唯一一种简单模 $S_0$ 使 $(S_0)_L\ne0$。它的该块维数为一，由 $\chi$ 给出，因此恰在 $W/pW$ 中出现 $2g$ 次。其对偶 $S_0^\ast$ 同理出现 $2g$ 次，由 $L^\ast$ 选出。若 $L\not\simeq L^\ast$，则 $S_0\not\simeq S_0^\ast$。否则同一简单模上 L 和 $L^\ast$ 块都为一维，用简单性可分别取一个方向的矩形块使其在这两份一维空间间非零。提升到整霍奇格，其复合的 $\chi$ 非零，故为单位。这将给出 $L\simeq L^\ast$，矛盾。

写 $\Delta=\Delta_{S_0}$。由 (4)、(6)、(7)、(8)，唯一分解给出
$$
                   \Delta^k\prod_j u_j^{r_j'}\ \mid\ P(t)
                                       \quad\text{模 p}.           \tag{9}
$$
这里先把所有因子相乘再作整除，故允许 $\Delta$ 本身含有 $u_j$ 因子。

在 $S_0$ 的一维 L 块上有
$$
       \Xi(t)=P(t)V^\ast M(l)^{-1}\Psi(t)^{-1}\iota U .
$$
$\Xi(t)$ 非零迫使 $\operatorname{im}\iota_{S_0}$ 维数为正。因为输入在这个像中，逆矩阵只需在它上面取，分母至多为 $\Delta$。故
$$
                      \Delta^{k-1}\prod_j u_j^{r_j'}\ \mid\ \Xi(t).
$$

但 $k-1\ge p$，而 $\Delta$ 为正次齐次多项式，故 $\Delta^p$ 的每个单项式均有某个变量至少 p 次。另一方面目标单项式扣去 $\prod u_j^{r_j'}$ 后，每个变量至多 $p-1$ 次。对 $m_j=p$ 这用到 (2)、(3) 给出的 $b_j=a_j>0$，故 $r_j'\ge1$。若某个指数本就不够扣，则更不可能出现。结论 (1) 得证。

## 六　整标量理想的全部素因子

若 $\operatorname{End}(B)=\mathbb Z$，固定本原丰沛类的极化型 $(1,d_2,\ldots,d_g)$。到对偶的有理霍奇同态只有一维。因此 $L\simeq L^\ast$ 当且仅当 p 不整除 $d_g$。确实，极化在第一对辛坐标上为单位，所以其有理倍数要成为整同构，须本身是 p 进单位倍，再看最后一对坐标。

令 I 为所有上述构造给出的混合整数标量的理想。式 (1) 的素数范围完全准确：
$$
         \boxed{\quad p\mid I\quad\Longleftrightarrow\quad
         p<g\quad\text{或}\quad (p<2g\text{ 且 }p\mid d_g).\quad}
$$
这里 $p\mid I$ 表示 $I\subseteq p\mathbb Z$。一边已证。反向只用两组除子积。

* 取普通极化幂 $\theta^{g-1}$ 沿 B 到 $B\times\widehat B$ 的极化图推前。按辛基展开，混合读数为 $\pm(g-1)!\prod_i d_i$，它不被 $p\ge g$ 且 $p\nmid d_g$ 的素数整除。
* 取 Poincaré 一陈的 $(2g-1)$ 次幂，混合读数为 $\pm(2g-1)!$，排除所有 $p\ge2g$。

还可在曲面上确定理想本身。若 $g=2$，极化型 $(1,d)$。令 P 为 Poincaré 一陈，$D,\widehat D$ 为两个本原极化拉回。$P^3,D\widehat D P$ 的标量读数分别为 $\pm6,\pm d$，按辛基直接展开即可。由式 (1)，允许任意阿贝尔源时的理想恰为 $\gcd(6,d)\mathbb Z$。

在固定曲面乘其对偶上的除子积读数，以及型 $(1,2)$ 时同一乘积上的半齐次丛陈类限制，可参看 [Voisin’s splitting question for abelian varieties and Grothendieck’s integral inverses，第九节](https://hexagonmath.org/pdf/2611.01067v2#page=17)。对固定曲面乘其对偶的任意极化型，$\gcd(6,d)$ 的精确理想也已见 [Alderliefste，Direct summands of products of Jacobians in every characteristic，定理 4](https://hexagonmath.org/2612.02945v1)。这两篇预印本声明了 AI 生成。本篇证明独立，允许任意辅助阿贝尔簇、极化型和维数。
