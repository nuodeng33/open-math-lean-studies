# 节点本原交五　只在一个节点上测试一枚给定的实际循环

接[第一份](./node-primitive-I.zh.md)与[第四份](./node-primitive-IV.zh.md)。给光滑连通复射影 $d$ 维簇 $X$ 及任一实际有理循环 $\alpha\in\mathrm{CH}^p(X)_\mathbf Q$，$1\le p\le d$。置
$$
                        h=6d-p,\qquad n=2h.
$$
可取 $n-1$ 元齐次多项式 $G$，次数可以任意充分大。令
$$
            W:\quad\sum_{j=1}^n w_j^2+
                          G(w_1^2,\ldots,w_{n-1}^2) w_n^2=0 .
                                                                         \tag{1}
$$
在节点原点附近仅作一次点吹起，取保留整个例外 $Q$ 邻域的光滑射影紧化 $D_0$，记 $i:Q\to D_0$，$\delta$ 为两族极大平面之差。取 $\beta=i_*\delta$，它是余维 $h$ 的实际代数循环。

**工作定理。** 可在同一份 (1)、同一枚 $\beta$ 上实现两项精确等价
$$
 \begin{aligned}
          [\beta]_{\rm Betti}\ne0&\ \Longleftrightarrow\
                            [\alpha]_{\rm Betti}\ne0,\\
          [\beta]_{\rm num}\ne0&\ \Longleftrightarrow\
                            [\alpha]_{\rm num}\ne0 .
 \end{aligned}                                                          \tag{2}
$$
第二项也等价于存在一份 (1) 的节点 Zariski 局部环内的 $h$ 维循环，其射影切锥和 $\delta$ 有非零交数。远处可另有奇点，只检验指定的一枚。

## 一　把任意支撑装进平方坐标的一条方程

将第四份的 $Q$ 写成 $q_0=\sum p_i^2=0$。平方坐标给有限满射
$$
       \tau:Q\to\mathbf P^{n-2},\qquad
                          [p]\longmapsto[p_1^2:\cdots:p_{n-1}^2].
$$
因 $p_n^2=-\sum_{i<n}p_i^2$，纤维按集合恰是全部坐标翻号的轨道。取第四份的 $Z$ 及 $Z'=\tau^{-1}\tau(Z)$，只取约化支撑。它是 $Z$ 的有限批翻号像之并。对每份，$\Pi$ 上的作用至多换号。故 $\mathrm{CH}_{h-1}(Z')_\mathbf Q$ 推到 $\Pi$ 的像与 $Z$ 给的相同。同调的像也相同，因在纯目标中可用各分量解消后的直和给尽。又
$$
                    \dim Z'\le h-1+d-p,\qquad
                    \operatorname{codim}_Q Z'\ge h-1-d+p>1.
$$

在 $\mathbf P^{n-2}$ 上取通过 $\tau(Z)$ 的充分高次 $e$ 的完整线性系，参数记为 $\Lambda$，令 $B_G\subset Q$ 为一份方程的逆像。可令 $e$ 充分大使拉回系的基集按支撑恰为 $Z'$，且参数维数至少二。在 $Q^\circ=Q-Z'$ 上，通用关联
$$
       \mathscr B^\circ\subset Q^\circ\times\Lambda
$$
是 $Q^\circ$ 上的射影丛，因每点给一条独立线性方程。全关联 $\mathscr B$ 是相对有效 Cartier 除子，纯维，基集上方维数较小，故既约；在 $Q^\circ$ 上光滑且稠密，故也约化。

## 二　通用关联外的系数

记 $z$ 为参数空间的超平面类。先考察一枚来自 $\mathscr B^\circ$ 上余维 $h-2$ 的循环。按射影丛公式写成
$$
                          \sum_{j\ge0} v_j z^j ,
$$
其中 $v_j$ 从 $Q^\circ$ 拉回，可先延到 $Q$。故推到 $Q^\circ\times\Lambda$ 后再向好参数点精细拉回，只给
$$
                                2e H v_0,                            \tag{3}
$$
因为关联类是 $2e H+z$。由于 $\mathrm{CH}^{h-2}(Q)_\mathbf Q$ 由 $H^{h-2}$ 张成，(3) 在 $Q^\circ$ 上来自环境超平面幂。

对 $H^{2h-4}(\mathscr B^\circ)$ 中来自光滑射影紧化的类也成立。这里必须取**最小权**。上述射影丛分解在加相应 Tate 位移后为混合霍奇结构直和，故 $v_0$ 位于 $W_{2h-4}H^{2h-4}(Q^\circ)$，由光滑射影紧化 $Q$ 的限制给满。由相同计算推到 $Q^\circ$ 上仍只有 (3)。

## 三　极一般的一张方程增加不了实际循环的本原像

在 $\mathscr B/\Lambda$ 上考虑 $h-1$ 维子簇的相对 Hilbert 概形。选同一很一般参数，令其每一份闭子簇均属于一份支配分量，且多截面可在该点取迹，如 [defect-I 第三节](./defect-I.zh.md)。不需要 $B_G$ 光滑。每一份平坦族在固定光滑 $Q$ 上的推前同调类不变，因而平均后仍给原推前；在 $Q$ 上这也确定有理 Chow 类。

把多截面的通用循环推回、除以次数、取闭包，再限制到 $\mathscr B^\circ$，即为第二节的循环。故在 $Q$ 上原来推前的类模掉超平面幂只来自 $Z'$。反包含由 $Z'\subset B_G$。因此
$$
      \operatorname{im}(\mathrm{CH}_{h-1}(B_G)_\mathbf Q\to\Pi)
       =\operatorname{im}(\mathrm{CH}_{h-1}(Z')_\mathbf Q\to\Pi).        \tag{4}
$$

## 四　单靠 Hilbert 铺开还不够，同调也须给出反向

取 $\mathscr B$ 的光滑射影解消 $\widetilde{\mathscr B}$，在 $\mathscr B^\circ$ 不变。缩到非空底开部让解消后的族光滑射影。对该开部内的 $G$，推到 $Q$ 的 $H_{2h-2}(B_G)$ 像由光滑纤维 $\widetilde B_G$ 同调给满，仍用适当满射在纯目标上的像性质。用 Poincaré 对偶，可改看
$$
  H^{2h-4}(\widetilde B_G)\xrightarrow{(\rho_G)_*} H^{2h-2}(Q),
          \qquad \rho_G:\widetilde B_G\to B_G\hookrightarrow Q.
$$
这些推前沿所选开部给局部系统态射，因为 $\rho_G$ 是同一映射的纤维限制，推前为拉回的对偶。目标是常值。由光滑射影族的单值半单性，每一份像都有单值不变原像；也可在直接图像中用相对极化对偶选取不变子空间。再由全局不变圈定理，此原像来自整张 $\widetilde{\mathscr B}$ 的上同调。

限制到 $Q^\circ$ 后即为第二节的最小权情形。推前与一般纤维限制相容，可先在 $\mathscr B^\circ\to\Lambda$ 的光滑段取横截纤维。故在 $Q$ 上按支撑正合列有
$$
        \operatorname{im}(H_{2h-2}(B_G)\to\Pi)
              =\operatorname{im}(H_{2h-2}(Z')\to\Pi).                 \tag{5}
$$
这一步可以同时保证第三节的很一般性。若只为把一种同调非零而数值零的输入送入节点，(5) 从右到左的直接包含本已足够；为得到 (2) 的两个充要方向，才需本节的反向。

## 五　进入单个节点

在第一份取
$$
 q_t=\sum_{j<n}w_j^2+(1+t)w_n^2,\qquad
              g=G(w_1^2,\ldots,w_{n-1}^2).
$$
$\det q_t=1+t$ 在 $\mathbf C(t)$ 非平方。故第一份的两份像分别就是 (4)、(5) 的像。对 $\delta$ 取交数，正好检验 $\beta$ 的互补次交数，由 Poincaré 对偶和数值等价的定义给出 (2)。

因此，**全体光滑射影簇上数值与同调等价一致，等价于只对 (1) 的节点要求以下条件**。若有一张例外两族差推到所述光滑射影模型后上同调非零，则在该节点的局部环内必须有一份切锥本原交数非零的代数循环。反向只用上面构造的那批节点。没有证明一切节点满足此条件，也没有找到一枚违反条件的节点。
