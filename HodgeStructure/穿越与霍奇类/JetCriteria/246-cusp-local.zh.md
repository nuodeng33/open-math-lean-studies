# 由曲线局部缩放算完整的相对边界。只在 pro 群上用 HKR

接[245](./245-cusp-many.zh.md)，尚需证明 $\ker J$ 都来自 $HN_1(XT/k)$。记 $A_r=A/I^r,\ B_r=B/I^r$。在各点上 $B_r$ 是 $\mathbb C[t_i]/(t_i^{e_i r})$，$A_r$ 恰是相应的半群截断。以下单点计算记 $t=t_i$，$N=e_i r$。

## 一　为什么在每个有限层检验相对边界已经足够

记 $R_r=\pi_0 HN(XA_r,XB_r/k)$，其中 $XA_r$ 指 $X$ 与 $\operatorname{Spec}A_r$ 的复数积。由 [Morrow 推论 0.4](https://arxiv.org/pdf/1404.4179#page=3) 的 $K$ 理论 pro 切除，
$$
                    R_{\rm const}\ \xrightarrow{\sim}\ \{R_r\}_r       \tag{1}
$$
为 pro 阿贝尔群同构。确实在每个仿射交集上，张量 $D$ 后的两环都诺特，理想仍共用且幂相同。沿这两环分别取 $I^r$ 的相对 $K$ 群，比较在每一次数是 pro 同构。有限仿射覆盖的有限交集下降及长正合列把同构转到沿归一化箭头的两份相对群。所用下降可取有限开覆盖的交集立方，因而只需有限次同伦纤维和长正合列。最后用 245 第一节的相对比较，截断两边亦由各自约化到同一环的比较得到。

并未断言任何一个 $R\to R_r$ 已经同构。这里仅需一个检测结论。若固定 $c\in R$ 在每个 $R_r$ 中为零，那么它给出的常值 $\mathbb Z\to R$ 在 (1) 后为零，从而 $c=0$。取 $c=\partial\eta$ 即可。尤其不用从零边界的无穷多个原像中选一族相容原像。

## 二　一次参数缩放的边界公式

任一拟紧分离的 $k$ 概形 $Z$，令 $s$ 为相对于 $k$ 的一枚独立变量。以下只用可作有限仿射交集计算的情形。对 $z\in HN_1(Z[s]/k)$ 有
$$
       \operatorname{ev}_1 z-\operatorname{ev}_0 z=
                         \mathcal B\big(h\bar z\big),\qquad
       h:HH_1(Z[s]/k)\longrightarrow HH_0(Z/k).                     \tag{2}
$$
$h$ 在普通分次形式上是沿 $s$ 的收缩积分。这个等式允许奇异的 $Z$。

验证时对各仿射环作函子性单纯多项式解消 $P_\bullet$，对加变量一侧用 $P_\bullet[s]$。两端取值映射仍为普通代入。各次用多项式代数的归一 HKR，得到分次形式的混合复形，$B$ 为外微分，$b$ 为其余总微分。这里的混合模型可由 Hochschild 链逐次直接验证。其 $q$ 链是域上 $q+1$ 份张量积，故单纯解消的增广按这一行给同调等价；再按总次数取同调即可。各次多项式环若有无限多变量，先在 Hochschild 行上取有限变量滤过并。转到负循环时先逐个有限 $v$ 截断，再用逐链满射的塔恢复完备复形，避免交换无限直和与乘积。

令 $h(ds\wedge s^a\omega)=\omega/(a+1)$，无 $ds$ 的部分送零，$\omega$ 不含 $s$。将形式次数放在单纯和 Čech 次数以前。按总次数符号，$bh+hb=0$，$Bh+hB=\operatorname{ev}_1-\operatorname{ev}_0$。因此在负循环复形上
$$
                  \delta h+h\delta=v(\operatorname{ev}_1-\operatorname{ev}_0),
                \qquad\delta=b+vB .
$$
对闭链 $z$ 写 $hz=a+vc$，则 $ba=0$ 且 $\operatorname{ev}_1 z-\operatorname{ev}_0 z=Ba+\delta c$，即 (2)。由多项式解消到普通形式的增广，$h$ 与投到普通分次形式的箭头相容。这里并不要求普通形式对每一层是同调等价。

## 三　高层看见的原函数在低层可以真正取回

对固定点令 $Z=X\times\operatorname{Spec}\mathbb C[t]/(t^N)$。将 $\eta$ 沿该点的 $N$ 次截断拉回后，再按 $t\mapsto st$ 拉到 $Z[s]$，得 $z_N$。式 (2) 的 $\operatorname{ev}_0$ 项来自 $X$，故来自相应的 $XA_r$。令
$$
                         H_N=h\bar z_N\in HH_0(Z/k).
$$
投到普通形式后，按 245 式 (3) 有
$$
                     H_N\ \mapsto\
          \sum_{j=1}^{N-1} t^j b_j,\qquad
       b_j=\frac1j[t^{j-1}]\iota_{\partial_t}\bar\eta\ \in V.         \tag{3}
$$
因为 $\eta$ 只先忘到 Hochschild，按普通形式取值后，唯一能贡献的原项是 $dt\wedge t^{j-1}\omega$。代入给 $(s\,dt+t\,ds)\wedge (st)^{j-1}\omega$，积分留下 $t^j\omega/j$。任何 $d_{\mathbb C/k}$ 分量都不受收缩，若与 $dt$ 同时出现则完整留在 $\omega$ 中。即使局部参数相对某个旧坐标由超越平移得到，使用的也是 $dt$ 的这份绝对分解。

在真正的 $HH_0(Z/k)$ 中令 $H_N^0$ 为 (3) 右端用 $X$ 的 Hochschild 拉回再乘标量 $t^j$ 得到的类。$H_N$ 和 $H_N^0$ 均随 $r$ 相容。对 $X$ 仿射图环 $D$，$D[t]$ 在 $k$ 上几何正则且诺特，故 [Morrow 定理 0.9、3.23](https://arxiv.org/pdf/1404.4179#page=28) 给出
$$
   \{HH_q(D[t]/t^N\,/k)\}_r
                       \ \simeq\
             \{\Omega^q_{D[t]/t^N\,/k}\}_r .
$$
原文用反对称化，反向正是归一 HKR，因为复合由 $1/q!$ 归一为恒等。$N=e_i r$ 是余终子塔。由有限交集下降，投到普通分次形式的箭头在 $HH_0(Z/k)$ 的 pro 群上也为同构。因而其逐级核组成 pro 零群。固定任一低阶 $r$，总可从某个更高阶 $r'$ 让**核的过渡映射**为零。既然 $H_N-H_N^0$ 相容且在每层都落在核中，便在每层都等于零。不能对未给相容高层提升的单份截断这样推理。

若 $J\eta=0$，则每点 (3) 中留下的次数全部属于该点的 $S_i$。$t^j$ 因此在对应 $A_r$ 分量中真实存在，$H_N^0$ 来自该环的 Hochschild 群。由 (2) 及 $\mathcal B$ 自然性，$\eta$ 在每一层的每个点上均来自 $HN_1(XA_r/k)$。按积环拼合，得 $\partial\eta$ 在全部 $R_r$ 中为零。第一节遂给 $\partial\eta=0$，完成 245 的两式。
