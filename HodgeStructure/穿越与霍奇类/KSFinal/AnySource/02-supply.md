# 不把原目标放入权一空间

## 1　实际辅助簇

沿用[第一份](./01-arbitrary.md)。取范数一环面
$$
 U=\ker\left(\operatorname{Res}_{L/\mathbb Q}\mathbb G_m
       \longrightarrow\operatorname{Res}_{L^+/\mathbb Q}\mathbb G_m\right),
 \qquad e_{c\tau}=-e_\tau ,
$$
其中 $L^+$ 为全实子域，$c$ 为复共轭，$e_\tau$ 在 $\Gamma^+$ 上为余特征格基。取正整数 $N$，同时清除原实际圆周在 $H\times Z$ 上提升的分母、$z_\tau$ 的分母及所有 $s=F_\lambda+d\in Y$ 中 $d_\tau$ 的分母。令 $U\to Z$ 由 $e_\tau\mapsto N z_\tau$ 定义。它满射，因为共轭的中心投影张满中心。得到

$$
     \pi:H\times U\to G,
    \qquad \widehat h=(Nu,e_1),\qquad
    \pi\widehat h(t)=h(t^N).
$$

实际实圆周的构造、对面代表的相容性及清分母步骤详见[中心环面](../UniversalSource/02-realization.md)。$\widehat h$ 生成整个有理代数群 $H\times U$。它投到 $G$ 上生成全群，故导 Lie 代数投满原导群并张满 $H$ 侧，而 $e_1$ 的共轭张满 $U$ 侧。

对每份 $s\in Y$，取 $\lambda$ 的主导代表对应的绝对不可约 $H$ 模，与 $U$ 字符 $\chi_s(e_\tau)=N d_\tau$ 作外积。该模的所有权由 Weyl 作用得到，所以 $\widehat h$ 的指数全为 $\pm N$。每份系数共轭亦如此。对这些表示在某个有限定义域上的模型作限制标量，再取所有 $s$ 的直和，得到一份有理表示 $R$。它的圆周通过 $N$ 次幂下降为指数 $\pm1$ 的实际圆周。

$R$ 可以在整个简单因子上平凡。仍能取极化。选 $t^N=i$，$\widehat h(t)$ 在 $H\times U$ 上的内共轭为 Cartan 对合，因为其在导群上与原有内 Cartan 对合一致，中心 $U(\mathbb R)$ 紧。故它在 $R$ 的群像上也是 Cartan 对合。其在 $R$ 上平方为负单位，由 [Milne 极化定理 2.1](https://www.jmilne.org/math/articles/CMT.pdf#page=3) 和有理逼近得有理交替极化。取整格与整倍数即得某个复阿贝尔簇 $C$，满足 $H^1(C,\mathbb Q)\simeq R$。

只在核对联合群时才用 $V\oplus R$，其中 $V$ 通过 $\pi$ 拉回，仍保留原来各自的权。对联合表示，$\widehat h$ 通过 $N$ 次幂下降，原因是 $V$ 上本来就给出 $h(t^N)$。核有限，因为 $V$ 对半单方向忠实到有限核，所有纯分块常数字母都在 $Y$ 中并张满 $U$ 字符的有理空间。故联合 Hodge 群等于 $H\times U$ 的这个有限中心商。归一化联合测试为

$$
                  (w u_\tau,e_\tau/N).
$$

它们张满有理余特征空间，所以权由全部读数唯一确定。$R$ 的一次权总表恰为 $Y$。选定每份符号对应的模时已经得到其自身，其他共轭及其他权均为符号，且为整权，故满足[第一份](./01-arbitrary.md)的全部条件。

## 2　与任一额外阿贝尔簇比较

取任一复阿贝尔簇 $B$，考虑 $V\oplus R\oplus H^1(B)$ 的联合 Hodge 群 $J$。它向 $V\oplus R$ 的群满射。按[联合测试提升](../UniversalSource/03-optimal.md)，在同一份极大环面中对每个 $\tau$ 选择一个带指定投影的共轭圆周，只在投向 $H$ 的导群因子上依次施加 $w$。这可以做到，因为导群的单连通覆盖在投影的核与其余因子上分成直积。于是 $H^1(B)$ 的每枚权在这一整套联合测试上都给出

$$
                     F_\lambda(\tau,w)+d_\tau\in\{\pm1\}.
$$

此处 $\lambda$ 对 $H$ 是整权，因为可将联合表示拉回到 $J$ 导群的单连通覆盖，再取那份映向 $H$ 的同构因子。所有额外导群和中心坐标只给块常数。按第一份第三节，读数一定在 $Y$ 中。这一步同时禁止了大根读数上的非整候选。

## 3　最低次数的精确公式

对目标 $M$ 的任一绝对成分取最高权，记测试向量为 $x$。则

$$
  M((n-m)/2)\subset H^m(B,\mathbb Q)\text{ 对某个 }B\text{ 成立}
   \quad\Longleftrightarrow\quad
                x\in \underbrace{Y+\dots+Y}_{m}.
$$

向右由前一节及 $H^m(B)\subset H^1(B)^{\otimes m}$ 得到。向左，[主导路径](../HodgeWidth/02-path.md)给出一份极小权张量路径，最高权 $x$ 因此在 $R^{\otimes m}$ 发生。这里可直接在 $H\times U$ 上用该论证。每个简单根的读数在出现的整格上可加，反射与根串均保留字母。对 $R$ 平凡的简单因子，所有字母及目标在该因子上的读数都为零。若 $m=0$ 则目标最高权为零。由于联合测试单射，得到了正确的绝对不可约成分；同权后，非零同态扩域与有理下降、半单性给出相应的有理直和项。Künneth 分解将 $R^{\otimes m}$ 放入 $H^m(C^m)$，证明完毕。

公式给出每个次数的有限判定。若未先给上界，可以检验 $x$ 是否属于有限字母 $Y$ 的整数格。当且仅当属于时存在某个实现次数，因为 $Y=-Y$。在此情形，从任一整系数表示得到次数上界，逐次取最小即可。无需假设目标本来属于阿贝尔型。有限字母表和整权格都指已给定原始群及其作用之后的计算。
