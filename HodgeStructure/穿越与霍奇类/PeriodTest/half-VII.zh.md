# 从逐时刻连续选择到专著的任意连续满射表示

本页把 half-I、II、V 的有限选择问题纳入《计算中的结构竞争》P0、P1 的实际定理。固定提交为 [fe18309 的 StructureCompetition](https://github.com/nuodeng33/open-math-lean-studies/tree/fe18309ba63388af480aa1ebd3190139ce9bdd05/StructureCompetition)。以下使用的是其中的稳健区域、稳定核、连接分量及 [theorem1_simultaneous_minimum](https://github.com/nuodeng33/open-math-lean-studies/blob/fe18309ba63388af480aa1ebd3190139ce9bdd05/StructureCompetition/Lean/StructureCompetition/StableCore/CoreEquivalence.lean#L485)。

## 一　把同步误差准确地写成集合距离

令 $I=[0,1]$，$J$ 为有限非空离散集，$T=\mathbb R^v/\mathbb Z^v$ 用最大坐标距离。取互不相撞的连续闭路 $a_j:I\to T$，即每个 $t$ 上 $j\mapsto a_j(t)$ 单射。给定连续闭合目标 $z:I\to T$。设
$$
     \mathcal X=I\times T^J,\qquad
     R(t,y)=\left(t,\bigl(y-a_j(t)\bigr)_{j\in J}\right),\qquad
     P=J\times I .
$$
全部有限积使用最大距离。令
$$
    f(j,t)=R(t,a_j(t)),\quad S_j=f(\{j\}\times I),\quad
    K=\{R(t,z(t)):t\in I\}.
$$
有严格等式
$$
                 d_{\mathcal X}\bigl(R(t,y),S_j\bigr)=d_T(y,a_j(t)).
$$
对任意候选时刻 $s$，$R(s,a_j(s))$ 的第 $j$ 项为零，因此距离至少为右端。同取 $s=t$ 时，时间误差是零，所有坐标差的距离都恰等于右端。此证明也适用于任意赋范交换群。若仅把 $(t,a_j(t))$ 放进普通时间和位置乘积，允许取其它时刻可能降低距离，不能直接得到这一等式。

## 二　原表示达到每一个同步价格

$f$ 连续且单射，定义域紧，值域 Hausdorff，故为闭嵌入。它对闭像逐点开放，于是稳健区域是全体 $P$，稳定核也为全体。每个 $\{j\}\times I$ 连通，而任意连通集投到离散 $J$ 后只能是一点。因此这两套分量都恰为各条标签。$K$ 非空紧。依专著记号，对每个 $k\ge1$ 都有
$$
 \begin{aligned}
 W_R(f,K,k)&=W_M(f,K,k)\\
   &= \inf_{\substack{\varnothing\ne L\subseteq J\\ |L|\le k}}
         \sup_{t\in I}\min_{j\in L}d_T(z(t),a_j(t)) =: p_k ,\\
 W_{\infty,R}(f,K)&=W_{\infty,M}(f,K)
      =W_{\infty,\mathrm{target}}(f,K)
      =\sup_{t\in I}\min_{j\in J}d_T(z(t),a_j(t)).
 \end{aligned}
$$
正式脚本分别对每个方向使用专著的分量包含和 $W$ 的支配不等式，未将逐时刻最优与全区间最优交换次序。

## 三　由拓扑误差进入全部满射表示

假定给每个误差闭路 $z-a_j$ 一份连续实提升，且首尾实向量不同。PathLean 的 PeriodPath.continuous_gap 给每个单标签在某时刻恰好达到 $1/2$，故 $p_1=1/2$。若每点都有某标签误差至多 $\epsilon$，则 $W_{\infty,\mathrm{target}}(f,K)\le\epsilon$。

令 $q:D\to P$ 为任意连续满射。专著的同时最小值定理现在给
$$
         p_k\le W_R(f\circ q,K,k),\qquad
         p_k\le W_M(f\circ q,K,k)
$$
各式分别要求相应的稳健、稳定分量类型非空。这个前提来自专著对实数下确界和可选策略的定义。又因全目标像不变，$W_{\infty,\mathrm{target}}(f\circ q,K)$ 保持原值。因此每份允许的重表示在 $k=1$ 时都至少比**全体可达输出**的自适应基准多付 $1/2-\epsilon$。当 $\epsilon<1/2$ 时是严格正差。

此处不声称换表示后的稳健输出本身仍稠密于全部输出，也不声称用换表示后可能已经变小的稳健或稳定输出集重新定义基准仍有相同差。单调下界使用的正是专著跨表示的比较，且原表示已同时达到全部 $p_k$。

## 四　真实循环的有限选取

令 $b_t$、$A$ 及有理扭移标签如 half-I。每个候选是一份 $[b_t(u)]+\theta$，可用可数份互异的有理方向与可数份互异的有理扭移。分离条件是每个时刻 $b_t(u)$ 有理只可能在 $u=0$ 时发生，且 $b_1-b_0$ 单射。若目标为 $[b_t(x)]+c$，$x$ 不等于任何允许方向，且目标与所选各候选闭合，PathLean 的 PeriodPath.additive_gap 同时给出全部标签的 $1/2$ 误差。

在 half-V 的例子，候选可以严格限定为一枚真实本原整循环的整倍切片，目标为一份固定倍数的真实本原整输入。只要给定 $\epsilon>0$，half-II 提供一份共同倍数，使每个时刻都有一份这样的实际标签误差严格小于 $\epsilon$。由紧性提取有限子覆盖，去重并编号得到 $J$。MenuFinite 中的最终定理还把这一步连同任意连续满射下界一起实现。$J$ 与 $R$ 允许依赖所给精度及从中取出的实际有限表。固定一份表后，达到与不可再降低的结论适用于它的全部连续满射重表示，没有把不同精度的表误认为同一参数空间。

专著不能保证给定未知霍奇类本身具有所需的几何实现。这里进入专著的关键是将既有 Hodge 轨迹上的同步误差严格等距地交给其集合距离定理。
