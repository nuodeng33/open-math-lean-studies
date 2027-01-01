# 所有秩一扭都集中时，霍奇分次的两端一项也不会丢

下一页用它代替 283 的有限张量候选检验。先给一个不依赖双平面和曲线的事实。

设 $A$ 为复阿贝尔簇，$M$ 为其上一份有严格支撑 $Z$ 的非零纯可极化复霍奇模，$d=\dim Z$。在 $Z$ 的光滑稠密开部设其局部变分的霍奇型第一坐标最小、最大分别为 $s,t$。假设对 $A$ 上**每一份酉秩一局部系统** $L$，
$$
                       H^i(A,M\otimes L)=0\quad(i\ne0).                \tag{1}
$$
这里赋 $L$ 型 $(0,0)$，次数为反常平移后的次数。则
$$
            \boxed{\quad\min p\big(H^0(A,M)\big)=s,\qquad
                          \max p\big(H^0(A,M)\big)=t+d.\quad}        \tag{2}
$$
因此任何只占一档的 $H^0$ 都必须来自点。此处不能把假设换成仅对**一般**秩一扭集中，后者会允许常值层等不可见项。

## 一　零次上的任一档是否消失，恰由完整相伴分次复形决定

写 $\mathcal M$ 为右 $\mathscr D$ 模，$F_\bullet$ 用递增标号。$C_j=\operatorname{gr}^F_j\operatorname{DR}(\mathcal M)$ 是有界凝聚复形。对秩一酉扭 $L$，记相应全纯线丛为 $P\in\operatorname{Pic}^0 A$。则
$$
            \operatorname{gr}^F_j\operatorname{DR}(\mathcal M\otimes L)
                                   = C_j\otimes P .
$$
这是因为秩一部分的联络项在相伴分次降低一档，故消失。由[纯可极化复霍奇模的严格直像，Pareschi–Popa–Schnell 定理 3.7](https://www.math.stonybrook.edu/~cschnell/pdf/papers/kaehlergv.pdf#page=14) 对到点映射的应用，
$$
              \mathbb H^i(A,C_j\otimes P)
                     =\operatorname{gr}^F_j H^i(A,M\otimes L).
$$
每个 $P$ 都来自酉扭。由 (1) 前者只可能在 $i=0$ 非零，且维数必等于 $\chi(C_j\otimes P)=\chi(C_j)$，不随 $P$ 改变。

因此 $H^0(A,M)$ 的此档为零当且仅当 $C_j$ 是零对象。确实，若在原点的这一档为零，便在全部 $P$ 上都没有上同调。取 [Mukai 变换与反演定理 2.2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/BDBEBAC584BE15236C2D62C383A34245/S002776300001922Xa.pdf/duality-between-d-x-and-with-its-application-to-picard-sheaves.pdf)，变换的每个导出纤维皆为零，由导出 Nakayama 和反演即得 $C_j=0$。反向直接。

## 二　在任一不可约支撑上读出两端

设变分权重为 $w$，$M$ 权重为 $w+d$。按 [Krämer–Lehn–Maculan 引理 3.6 的证明](https://arxiv.org/pdf/2406.07401#page=15) 的右模约定，递增过滤首档为 $j=-t-d$。对复变分无需以实结构改变 $t$。在光滑开部，右模为 $\omega\otimes V$ 并且首档确实在此。经光滑闭浸入的右模直像，法向导数的次数非负，最低档不变。若全局还有更低的非零过滤项，它必为仅支撑在边界上的凝聚子层，生成一份同样仅支撑于边界的 $\mathscr D$ 子模，违反严格支撑。这说明最低档准确。此时 $C_{-t-d}$ 恰是非零的 $F_{-t-d}\mathcal M$ 放在零次，因右模 de Rham 复形的负次项只用更低过滤。故由第一节，零次的最大第一坐标恰为 $t+d$。

对复共轭变分即得最低一端。其最大第一坐标为 $w-s$，相应共轭霍奇模满足 (1)，零次的最大第一坐标是 $w-s+d$。这正是原零次的最大第二坐标，因为全局共轭互换两个标号，零次的权重恰为 $w+d$。故原最小第一坐标为 $s$，得 (2)。

## 三　用于椭圆底时甚至不需要反演

只为检测首档，可以去掉上节之外的各档。若 $A$ 是椭圆曲线，首档非零凝聚层 $\mathcal F$ 不能在所有零次扭下都没有任何上同调。若有挠即有截面；否则它是丛。假定扭后总没有上同调，则对任意点 $p,q$，有
$$
              H^0(\mathcal F(p))\longrightarrow\mathcal F(p)|_q
$$
恒为同构，因为 $\mathcal F(p-q)$ 的两次群都为零。故 $\mathcal F(p)$ 平凡。这样 $\mathcal F$ 次数为负，与原 $\chi=0$ 矛盾。
