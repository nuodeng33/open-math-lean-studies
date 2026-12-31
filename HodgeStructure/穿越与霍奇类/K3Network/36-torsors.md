# 从 K3 的每个 Brauer 类到一张实际的中间 Jacobian 扭子

手证。以下结果针对[第三十四份](./34-mordell-weil.md)构造的十四维阿贝尔簇 $J_K$，$K=\mathbb C(\mathbb P^2)$。对于每个 $n\ge2$，在 Weil–Châtelet 群中有一份自然的单射
$$
                     \operatorname{Br}(T)[n]\hookrightarrow H^1(K,J_K)[n] ,
                                                                         \tag{1}
$$
按加法群写，保留每个元素的精确周期。这里 $\operatorname{Br}(T)$ 为上同调 Brauer 群的挠部。每个像元素在光滑部由实际有限 étale 平移数据给出，且在参数平面每条除子的一般点严格 Hensel 局部可解。下面给出像的精确描述，只使用此平面模型的余维一条件。

这一类联系可对照 [Dutta、Mattei、Shinder 关于三次四维体与 OG10 的工作](https://arxiv.org/abs/2411.01953)。这里使用的是三二次三维体上的中间 Jacobian，底维二，未假定有超凯勒紧化。

## 一　有限扭子

在 $U$ 上用中间 Jacobian 的周期格认同 $J[n]\simeq\mathbb V_{\mathbb Z/n}$，采用统一的 Tate 约定。写
$$
   P_n=H^1(B,j_*J[n])\ \subset H^1(U,J[n]) .
$$
左侧取有限局部系统的解析上同调，右侧与 étale 上同调相认。开嵌入的低次正合列说明，$P_n$ 正好由在每个退化除子的横截穿孔小盘上限制为零的类组成。这里已删掉退化曲线交点等有限坏集。沿每支的限制局部常值，故检验一般点即可。由[第三十五份](./35-saturation.md)，$P_n=L/nL$。

截面 $s$ 的 Kummer 类为其拓扑特征模 $n$。在局部先提升到向量空间，再除以 $n$ 即可从交叠处的周期差直接看出。第三十四份已证明全部 $K$ 点延到 $U$，故 Kummer 像正为 $\mathcal L/n\mathcal L\subset L/nL$。有限 étale 扭子在函数域若有截面，则由正规性在 $U$ 上也有截面，所以 $H^1(U,J[n])\to H^1(K,J_K[n])$ 单射。与函数域 Kummer 正合列比较得到
$$
          P_n/(\mathcal L/n\mathcal L)\hookrightarrow H^1(K,J_K)[n].
$$
由第三十五份第二个整商，左边恰为
$$
        \Lambda/(n\Lambda+\mathbb Z h_T)
                \simeq H^2(T,\mu_n)/(\operatorname{Pic}(T)/n)
                \simeq\operatorname{Br}(T)[n] .
$$
这里用了 $\operatorname{Pic}(T)=\mathbb Z h_T$，以及 $H^3(T,\mathbb Z)=0$。特别在二处不能将 $V/nV$ 直接代替上述商。若 $n\mid m$，过渡在格代表元上乘 $m/n$，与两边 Kummer 系数嵌入相容，故也给出全部挠部的单射。

给定 $\alpha\in\Lambda$，在第三十五份取 $n_0=-(\alpha,h_T)$，其余八项为零，取 $m=0$。以所得类的有限约化在 $U$ 上取 $J[n]$ 扭子 $P$。实际阿贝尔扭子是
$$                    (P\times_U J)/J[n] $$
按一侧正平移、另一侧负平移。有限 étale 平凡化上即 $J$，故在函数域上确是代数扭子。其周期若为 $n$，有一个总次数 $n^{28}$ 的有限 étale 劈开代数。这里未断言指数等于周期。

## 二　在该平面上逐个除子刻画像

记 $I_D$ 为平面素除子 $D$ 的几何惯性群，取 $K$ 的严格 Hensel 离散赋值环的分式域作为局部域。下列等式使用对这些局部域的限制
$$
 \operatorname{im}(1)=
 \ker\left[H^1(K,J_K)[n]\longrightarrow
                            \prod_{D\subset\mathbb P^2} H^1(I_D,J_K)[n]\right].
                                                                    \tag{2}
$$
右端 $D$ 只跑素除子，系数按通常 Galois 上同调理解。

先证明局部 Kummer 核为零。好约化处阿贝尔概形在严格 Hensel 环上的点群能被 $n$ 除尽，因为乘 $n$ 有限 étale 且剩余域可分闭。单节点处，整周期格上的单值为一枚本原向量给出的辛换位
$$                    x\longmapsto x\pm(x,\delta)\delta .
$$
其差的整像恰是 $\mathbb Z\delta$。因此对每个素数 $\ell$，$\ell$ 进 Tate 模上惯性余不变量没有 $\ell$ 扭转。可直接在 $\ell^r$ 有限层用横截小圈比较，再取逆极限。因地处特征零，严格 Hensel 局部的惯性群为 $\widehat{\mathbb Z}(1)$，横截正小圈给一枚拓扑生成元。若 $P$ 是局部域上的点，取一串相容的 $\ell^r$ 分点，得到 $H^1(I_D,T_\ell J)$ 中的 Kummer 类。该群无 $\ell$ 扭转，因为在生成元上求值将其嵌入 Tate 模余不变量。另一方面该 Kummer 类必为扭转，理由如下。

在严格 Hensel 环上取 Néron 模型。它的纤维分量群有限，故存在正整数 $a$ 使 $aP$ 延到单位连通分量。这一分量上的乘 $\ell$ 是 étale 且在剩余域点上满射，因为特殊纤维的单位分量为连通交换代数群，特征零。逐次用 Hensel 提升得一串相容分点，所以 $aP$ 的 $\ell$ 进 Kummer 类为零。由无扭性，$P$ 本身的 Kummer 类也为零。这证明在每个 $I_D$ 上由 $J_K[n]$ 到 $J_K$ 的一次上同调映射单射。这里的 Néron 模型只需阿贝尔簇在离散赋值环上的[存在和有限型性质，定理 3.3](https://www.math.univ-paris13.fr/~cpepin/neron-picard-final.pdf#page=4)。

现取右端一类，任取它在 $H^1(K,J_K[n])$ 的 Kummer 提升。局部单射说明该提升在每个 $I_D$ 上都为零。先在好约化开集 $U$，对应的有限 étale 扭子在每个余维一点无分歧，按[分歧纯性，Stacks 58.21.4](https://stacks.math.columbia.edu/tag/0BJE) 在整个 $U$ 上延为有限 étale 扭子。退化除子处的惯性零恰说明该扭子在横截穿孔小盘上有截面，故属于 $P_n$。这证明右端在左端中。反向对 $P_n$ 的定义直接成立。

因此这个明确的几何局部可解群的 $n$ 扭转恰为 $(\mathbb Z/n)^{21}$。这是实际扭子的构造和穷尽。它还没有将这些扭子的选择变成二十一次乘积上的有理代数行列式。
