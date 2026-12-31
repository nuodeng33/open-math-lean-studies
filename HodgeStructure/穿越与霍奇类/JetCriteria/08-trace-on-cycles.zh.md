# 将一般截面的代数类送回原簇，保留在普通限制中消失的方向

沿用[第 6 份](./06-absolute-connectivity.zh.md)，用完整线性系，$a\le n-2$。定义
$$
 R:CH^a(B)_\mathbb Q\longrightarrow F^aH^{2a}_{\mathrm{dR}}(X)
$$
如下。先用光滑射影 $B$ 上有理 Chern 特征的逆把输入视为 $K_0(B)$ 的权 $a$ 类，再取 $\operatorname{ch}^-_{a,\mathbb Q}$，由第 6 份式 (3) 唯一提升到 $X$ 的绝对滤过，最后才变到复数底。

## 1　像恰是原簇代数部分

**命题。** $R$ 的像恰是 $A^a(X)$，并有
$$
 R(i^*x)=\operatorname{cl}(x),\qquad i^*R(z)=\operatorname{cl}(z),
 \qquad i:B\hookrightarrow X. \tag{1}
$$
两个公式均由自然性和提升唯一性成立。关键是对任意 $z$ 证上界，尤其是 $z$ 本身可随 $B$ 选择。

$R(z)$ 有绝对滤过提升，故算术 Gauss–Manin 联络杀它。只取固定 $k_0$ 的导子时 $X$ 是常原簇，在 $k_0$ 基底上的各坐标都被这些导子杀掉，因而均在 $k_0$。确实特征零下超越元可以扩为超越基，不可能被所有这些导子杀掉。这里 $k_0$ 取为代数闭。

对 $z$ 用[第 4 份](./04-descent.zh.md)的独立超越基和有限平均。每个共轭类的绝对提升是原提升的共轭，这是因为提升唯一。它的复数底投影 $R(z)$ 不变。泛关联为射影丛，所以平均后的约化类来自 $X$，由 (1) 得 $R(z)$ 代数。整个论证未假定任意 $\mathbb C$ 自同构保持 Betti 有理性。

## 2　整个有限增厚的读数

取 $n=2p\ge4,a=p$。对任意 $z_m\in K_0(T_m)_\mathbb Q$，投影到权 $p$ 不改变所读的片。由[第 7 份](./07-all-tower.zh.md)第 4 节的规范提升，减去 $z_m|_B$ 的规范提升后，剩下的虚类在 $B$ 上为零。因此
$$
 \operatorname{ch}^-_{p,\mathbb C}(z_m)
       = R((z_m|_B)^{(p)})|_{T_m}
            + \text{某个相对虚类的读数} .
 \tag{2}
$$
第一项内沿用 $K_0(B)^{(p)}=CH^p(B)_\mathbb Q$。由第 3 份可将第 4 份式 (1) 加强为
$$
 \boxed{
 \{\alpha\in F^pH^n(X):\alpha|_{T_m}\in
       \operatorname{ch}^-_{p,\mathbb C}K_0(T_m)_\mathbb Q\}
   =A^p(X)+F^{m(p-1)+1}P .
 } \tag{3}
$$
这次不要求 $\alpha$ 的定义域与 $B$ 独立。尤其，若已知 $\alpha$ 是 $(p,p)$，则必有 $\alpha=R((z_m|_B)^{(p)})$ 且为有理代数循环类。

## 3　辅助参数与代数等价

任取光滑射影复簇 $Z$，可允许它随 $B$ 改变。在 $X\times Z$ 与 $B\times Z$ 的绝对形式上按第一槽的绝对形式数过滤，传递短正合列给分次
$$
 \Omega^u_{X/\mathbb Q}\boxtimes\Omega^v_{Z/\mathbb C}
 \longrightarrow
 \Omega^u_{B/\mathbb Q}\boxtimes\Omega^v_{Z/\mathbb C}.
$$
逐片满射，核为第 6 份式 (2) 的核外张量 $\Omega^v_{Z/\mathbb C}$。因此由 Künneth，核仍在层上同调次数 $s<n$ 消失。第 6 份式 (3) 仍成立，即
$$
 H^{2a}(F^aD_\mathbb Q(X\times Z))
    \xrightarrow{\sim} H^{2a}(F^aD_\mathbb Q(B\times Z)).
$$
所得提升对 $Z$ 上拉回自然。若 $Z$ 连通，一族循环的各纤维经 $R$ 后来自 $X\times Z$ 上同一复系数类的各纤维，因而相同。故 $R$ 杀掉代数等价于零的循环。若 $Z$ 还在 $k_0$ 上有定义，$X\times Z$ 也可用第 1 节的常向量与平均证明，改用泛关联与 $Z$ 的积，整个读回像均代数。对随 $B$ 变化的 $Z$ 没有由此主张代数性。

特别在 $n=2p$ 时有自然满射
$$
 \boxed{\operatorname{Griff}^p(B)_\mathbb Q
       \twoheadrightarrow A^p(X)\cap P.}
$$
满射由限制原簇的本原代数类得到。这与 Nori 关于本原代数循环在一般超平面截面上保持可检出的定理同向。这里保留整个 Griffiths 群上的线性读回。

## 4　固定幂的联合结论

固定 $r\ge1$，必要时再增大 $d$，使 $L^d$ 对任意 $r$ 个互异点可独立求值。例如足够大的很丰沛线丛幂可用分离两点的 $r-1$ 份截面乘积做到。第 3 节逐槽应用给
$$
 H^{2a}(F^aD_\mathbb Q(X^r))\xrightarrow{\sim} H^{2a}(F^aD_\mathbb Q(B^r)).
$$
复数底读回仍在 $k_0$ 上有定义。有限平均后，用 $X^r$ 中的互异点开集。泛关联在这个开集上是同时求值核的射影丛，泛纤维上相对超平面类为零。故由 Chow 定位与射影丛公式，平均后的循环在互异点集来自 $X^r$ 的循环。余下的重复点集在 $B^r$ 中余维至少 $n-1>a$，故余维 $a$ 上无误差。所得读回的像恰为 $A^a(X^r)$。

以上提供从已有代数循环恢复方向的机制，未给任意有理霍奇类构造所需的输入循环。
