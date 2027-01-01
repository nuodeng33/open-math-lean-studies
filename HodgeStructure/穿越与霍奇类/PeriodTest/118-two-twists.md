# 普通二层读数只需两次特定扭转无上同调

沿第 117 页，$B$ 光滑复射影，$F$ 为 $B\times2D$ 上实际向量丛，$D=Q^3$。仅要求
$$
                      R\pi_*F_0(-1)=R\pi_*F_0(-2)=0.                \tag{1}
$$
**工作手证。** 这时主线第 1311 页的二层普通读数在 $A^p_\mathbb C(B)$ 内。若它本身为贝蒂有理，则为有理代数。主线第 1320 页的像公式在加入一族只满足 (1) 的候选后仍成立。若 $F$ 可延到三层，则本页第 117 页的直接幂等元计算给出有理式。

## 1　把底复形的任意自同态放到一条仿射直线上

用第 117 页第 1 节，把 $F_0$ 写入三角 (3)，得到 $M$ 和任意自同态 $A\in\operatorname{End}(M)$，满足式 (5)。这里不对 $A^2$ 作假设。取 $\lambda$ 为 $\mathbb A^1$ 坐标，$p:B\times\mathbb A^1\to B$ 为投影。在 $B\times\mathbb A^1$ 上取完美复形
$$
                   \mathcal M=\operatorname{Cone}
                     (\lambda-A:p^*M\to p^*M).
$$
则 $R p_*\mathcal M\simeq M$，坐标作用在推前后就是 $A$。确实，推前的三角前两项是 $M[\lambda]$，在各上同调层乘 $\lambda-A$ 为单射，余核恰为沿 $A$ 代入。更具体，推前后将 $M$ 以常数项嵌入再映入锥给出拟同构，原来的箭头合成为零即坐标作用等于 $A$。此计算不需先为 $A$ 构造严格在链级的 Jordan 分解。

$B$ 射影，$\operatorname{End}(M)$ 有限维，故 $A$ 满足一枚常系数首一多项式。$\mathcal M$ 的各上同调层都支撑在有限多个 $\lambda$ 的有限厚度上。沿各层的广义特征子层再按 $(\lambda-\lambda_0)$ 的幂过滤，各商都是从 $B\times\{\lambda_0\}$ 推来的相干层。

## 2　与通用二层旋量丛相乘

在 $\mathbb A^1\times2D$ 上取普遍丛 $\mathcal S$，为 $S_+$ 经 $[z:t]\mapsto[z:\lambda t]$ 的拉回。其约化为恒定 $S$，一次变形为 $\lambda\beta$。把 $\mathcal M$ 拉到 $B\times\mathbb A^1\times2D$，张上 $\mathcal S$ 再遗忘 $\lambda$ 作推前，记作 $G$。它是 $B\times2D$ 上完美复形。按上一节的有限层过滤，各商推前都是光滑 $B$ 上相干层与 $\mathcal S_{\lambda_0}$ 的外积，均完美，故全体完美。这同时说明在奇异厚层的 $K_0$ 等式中可以使用这些有符号的各商。

$G|_D=M\boxtimes S$，到二层的变形为 $A\boxtimes\beta$。在 $\lambda$ 方向的仿射推前与导出限制交换。也可由 $\mathcal S$ 的约化列张上 $\mathcal M$ 再作仿射推前，连接箭头中的 $\lambda$ 就是 $A$。故按第 117 页第 3 节，$F_0\to M\boxtimes S$ 的箭头可提升至 $F\to G$，纤维是 $P\boxtimes\mathcal O_{2D}$。该节的限制列计算对这种 $G$ 也成立，直接在推前之前以 $\mathcal S$ 和 $\mathcal M$ 作同样的张量计算。

设各广义特征值 $\lambda_0$ 对应的底层交错和为 $M_{\lambda_0}\in K_0(B)$。按主线第 1320 页的标量拉回公式立即得到
$$
                       j(F)=\frac12\sum_{\lambda_0}
                                   \lambda_0\mathrm{ch}_p(M_{\lambda_0}),
$$
按 $\eta$ 的选择允许统一反号。这是具体的复代数张成表达式。若输出为有理霍奇类，可在该有限表中改解有理线性方程。

## 3　确实允许此前未包含的例子

在 $D$ 上取一般满秩子丛嵌入
$$
                         S^{\oplus2}\hookrightarrow\mathcal O^7 .
$$
$S^\vee$ 全局生成，失秩余维四大于三，故存在。商记作 $E$。由 (2) 中的例外序列，$E(-1),E(-2)$ 都无上同调。可它不是 ACM，因为
$$
     H^2(D,E(-3))=\ker[H^3(D,S(-3))^2\to H^3(D,\mathcal O(-3))^7]
$$
的维数至少为一。这里 $h^3(S(-3))=h^0(S^\vee)=4$。原映射可直接先在 $Q$ 上用 $S_+^{\oplus2}$ 作，一般时仍保证在整个 $D$ 上满秩，所以这些非 ACM 丛也确有全部层的表示。此例只证明 (1) 严格放宽逐纤维 ACM 的条件，不主张它已产生新的有理方向。
