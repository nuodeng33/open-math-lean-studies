# 从有序曲线积送回 Jacobian，无需留下 $(2g)!$

用[169](./169-all-characters.md)的 $X,C,m,n=2g$。置 $J=J(X)$、$P=\ker[J(X)\to J(C)]$，其中核为连通 Prym。对每个非平凡角色 $\chi$，记 $U_\chi=H_1(X,\mathbb C)_\chi$，$V_\chi=H^1(X,\mathbb C)_\chi$。沿 Abel 同构把一次群认作 $J$ 的一次群。本文给出以下两份整群的真实代数生成元。

* $H_n(P,\mathbb Z)\cap\bigoplus_{\chi\ne1}\bigwedge^n U_\chi$ 中所有整同调类，由 $P$ 上维数 $g$ 的循环整生成。
* $H^n(J,\mathbb Z)\cap\bigoplus_{\chi\ne1}\bigwedge^n V_\chi$ 中所有整上同调类，由 $J$ 上余维 $g$ 的循环整生成。

第一条是 Prym 上的**同调**，第二条是完整 Jacobian 的**上同调**。当 $m>2$ 时它们在各自簇上的余维不同。未把第二条的整生成结论直接限制到单个 Prym 或其单因子的第 $n$ 次上同调。

## 一　有限商先作，恰好消掉阶乘

$P$ 连通的理由与[第 166 份](./166-two-components.md)相同，任意一根分歧点的小圈生成全部换层，因此 $\pi_*$ 在一次整同调上满射。$H_1(P,\mathbb Z)$ 是 $H_1(J,\mathbb Z)$ 中的原始子格，复化正是全部非平凡角色的和。其任意外幂在相应外幂整格内仍原始。

将 $D_s$ 先送到 $X^{(n)}$ 上取约化像，再沿 Abel 映射推到 $\operatorname{Pic}^n X$。其结果记为 $Z_s$。维数下降的分量按通常的代数循环推前取零。所有像都在范数为 $L$ 的同一挠子内，故共同平移后是 $P$ 上的循环。记 $u:X^n\to J$ 为全体相加并作同一平移，得
$$
                   u_*[D_s]=n!\,[Z_s]\qquad\text{于 }J .
$$
这里的整除是因为每张 $D_s$ 在一般点有完整的排序轨道。

将 Poincaré 对偶在一张曲线上记为 $D_X:H^1(X,\mathbb Z)\to H_1(X,\mathbb Z)$。对第 169 份任何交替张量 $\operatorname{Alt}(\alpha_1\boxtimes\cdots\boxtimes\alpha_n)$，先在乘积中取对偶，再沿 $u$ 推前，得
$$
              \pm n!\,D_X(\alpha_1)\wedge\cdots\wedge D_X(\alpha_n).
$$
因为各槽的 Abel 映射在一次上为通常识别，而加法在同调上是外乘。每一项的置换符号与外乘的符号抵消。故由第 169 份整公式，$Z_s-Z_0$ 在 $J$ 中给出的整同调类就是那份格逐槽取 $D_X$ 后的整基，未损失任何倍率。这里能在 $J$ 的整同调中消去 $n!$，因为它无扭；循环本身已由上面的有限商给出。由第一段的原始性，再用 $\bigwedge^n H_1(P)=H_n(P)$，得第一条。

## 二　从同调方向变到上同调方向

$J$ 上曲线的 Abel 像实现最小曲线类。故 Poincaré 线丛的一次陈类的每个除幂都有整代数实现，见 [135 第二节](./135-symplectic-square.md) 或 [Beckmann 与 de Gaay Fortman](https://arxiv.org/abs/2202.05230)。具体地，先在 $J$ 上由 Abel 曲线的对称积取 Pontryagin 除幂，得主极化每个除幂。对两槽加法拉回的极化和各坐标极化作带号的多项式除幂展开，得上述 Poincaré 除幂。

用第 $n$ 个除幂作对应，$H_n(J,\mathbb Z)$ 到 $H^n(J^\vee,\mathbb Z)$ 是标准的整格外幂同构，至多差统一符号。这可将 Poincaré 类写成两份对偶整基的配对逐项展开。再沿主极化 $J\to J^\vee$ 拉回，得到 $J$ 上的整上同调类。主极化受换层保持，此同构将全部非平凡角色的行列式之和送到相应的上同调格，故有第二条。
