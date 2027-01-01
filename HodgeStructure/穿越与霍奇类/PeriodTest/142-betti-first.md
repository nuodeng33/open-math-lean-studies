# 第一次直接使用贝蒂有理性，参数概形上的一次类只剩半正规化缺口

工作手证，待独审。$B$ 为任意光滑连通复射影簇，$b=\dim B$。记 $A^p(B)$ 为有理代数子空间。现在只用满足下列条件的测试泛函
$$
   \xi\in H^{2b-2p}(B,\mathbb Q(b-p))\ \text{为霍奇类},\qquad
                 \int_B\xi A^p(B)=0,\qquad \lambda(u)=\int_B\xi u .
$$
此类 $\lambda$ 足以在**贝蒂有理霍奇输入**中检测是否代数。确实纯可极化有理霍奇结构半单，$H^{2p}(B,\mathbb Q(p))$ 中的有理霍奇子空间是平凡子结构，任何定在其上的有理泛函都能用补子结构延为霍奇态射。再用 Poincaré 对偶即可。这里没有要求由代数对应实现补投影，也没有假设任意霍奇类都是绝对霍奇类。

给任意复射影概形 $R$，允许奇异、非约化；给任意 $\mathcal U\in\operatorname{Perf}(B\times R)$。用 136 的普通微分读数
$$
          \theta_\lambda(\mathcal U)=
             (\lambda\otimes1)
                 \operatorname{ch}^{(p,1)}_{p+1}(\mathcal U)
                                      \in H^1(R,\Omega_R^1).         \tag{1}
$$
这里上标要求沿两因子的形式次数和上同调次数分别均为 $p,1$。则
$$
 \boxed{\quad
 \theta_\lambda(\mathcal U)\ \in\
       d H^1(R,\mathcal O_R),\qquad
 \theta_\lambda(\mathcal U)|_{R^{\rm sn}}=0 .
       \quad}                                                       \tag{2}
$$
$R^{\rm sn}$ 记约化概形的半正规化。可用于 (2) 第一项的参数至多来自
$$
 \operatorname{coker}\big(H^1(R^{an},\mathbb C)
                       \longrightarrow H^1(R,\mathcal O_R)\big).    \tag{3}
$$
相干层上同调用 GAGA。这条结论没有要求 $R$ 自己光滑，也不要求 $\mathcal U$ 属于半稳定模空间。

## 一　周期一次权真的消失

在 136 的周期循环收缩中，只取参数上 de Rham 次数二的分量。按特征零的 Hodge 分解及完备 de Rham 比较，该分量为 $H^2(R^{an},\mathbb C)$ 中的类
$$
                 \mu=(\mathrm{pr}_R)_*
                    \big(\xi\smile\operatorname{ch}_{p+1}
                                           (\mathcal U)\big).       \tag{4}
$$
等式用通常陈特征的比较归一化，省略相应 Tate 因子。可在 $R$ 上先对丛分类映射到 Grassmannian 作自然性比较，再用完美复形的有限丛消解。具体地，射影概形 $B\times R$ 上任一丛高扭后全局生成，原丛即该拉回再乘线丛。于是周期陈特征比较只需光滑情形。投到 $B$ 的 $(p,p)$ 及参数次数二后，只有总第 $p+1$ 项参与。周期微分的乘积和收缩分别由 Künneth 与 136 的调和积分给出。
先在任意光滑射影 $Y\to R$ 上看。拉回的 $\mu_Y$ 是有理 $(1,1)$ 类，故为有理除子类。其与 $Y$ 中每条曲线的交数为零。取曲线正规化 $T\to Y$，该交数为
$$
          \int_B \xi \,(\mathrm{pr}_B)_*
                    \operatorname{ch}_{p+1}(\mathcal U|_{B\times T}),
$$
而被积式的后一因子为有理代数类。故 $\mu_Y=0$，可用 Hodge 指标定理对数值平凡的有理除子类验证。

取 $R_{\rm red}$ 的光滑射影真超解消。由 [Deligne 第三篇的真超覆盖权谱序列](https://www.numdam.org/item/PMIHES_1974__44__5_0/)，$H^2(R)$ 到零阶光滑项 $H^2$ 的核包含在 $W_1$。故 $\mu\in W_1$。另一方面 (4) 是 $\mathbb Q(-1)$ 在混合霍奇结构中的像，因陈特征、Künneth 和沿光滑固定因子取迹都是霍奇态射。纯性和严格性给 $\mu=0$。

这一步真正用了 $\xi$ 的有理性。对任意复 $(b-p,b-p)$ 泛函，即使消去全部代数方向，$\mu_Y$ 仍可能是不可由除子张成的复 $(1,1)$ 类。单靠与曲线交数为零不足以推出它为零。

## 二　从周期为零到一次普通微分

在 136 逐层使用的标准混合复形中取一次权，得到
$$
 HN^{(1)}_0(R)\longrightarrow HP^{(1)}_0(R)
                         \longrightarrow HC^{(0)}_{-2}(R).
$$
这里中间项为 $H^2(R^{an},\mathbb C)$。由前后完整长正合列，第一箭头的核来自 $HC^{(0)}_{-1}(R)=H^1(R,\mathcal O_R)$。在普通微分中该连接就是 $d$。参见 [Pridham 第 1.1 节](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/semiregularity-as-a-consequence-of-goodwillies-theorem/55DF5CE99F505568873324358305F82D) 及 [Bhatt 的特征零完备比较](https://arxiv.org/pdf/1207.6193)。亦可直接用 $\widehat{\rm dR}^{\ge1}\to\widehat{\rm dR}\to\mathcal O$ 的三角。由 (4) 消失即得 (2) 第一式。常数层映入 $\mathcal O$ 的像被 $d$ 杀掉，所以只余 (3)。

最后，任一半正规射影簇 $Y$ 均有 $H^1(Y^{an},\mathbb C)\to H^1(Y,\mathcal O_Y)$ 满射。理由是 [Du Bois 复形零次层的描述](https://sites.math.washington.edu/~kovacs/current/papers/Kovacs_Schwede__Hodge_theory_meets_the_minimal_model_program_a_survey_of_log_canonical_and_Du_Bois_singularities.pdf#page=20) 给 $\mathcal H^0(\underline\Omega^0_Y)=\mathcal O_Y$。没有负次上同调层，故 $H^1(Y,\mathcal O_Y)\to\mathbb H^1(Y,\underline\Omega_Y^0)$ 单射。真超覆盖的霍奇退化给 $H^1(Y^{an},\mathbb C)\to\mathbb H^1(Y,\underline\Omega^0_Y)$ 满射，且后者经上述单射分解。故第一箭头也满射。这里不需要 $Y$ 具有全部 Du Bois 奇点性质。对 $R^{\rm sn}$ 用此结论即得 (2) 第二式。

## 三　对一条辅助曲线族已足够

若 $B\times 2C$ 上的一份完美复形由某个半正规复射影参数概形 $Y$ 上的完美族沿 $2C\to Y$ 拉回，则其 $j_p$ 若贝蒂有理，必为有理代数。由 (2) 逐 $\xi$ 消去即可，读数本身只需在拉回后为有理。也只需 (3) 为零，或只需该拉回消去 (3) 对微分的贡献。由于 $2C$ 自身不半正规，不能把恒等参数族代入后直接声称任意读数皆代数。
