# 第十章　从幂零图到 45 个普通系数

对照提交 [3ffef6ae 的 NIL-PHYSICAL-44](https://github.com/nuodeng33/open-math-lean-studies/blob/3ffef6aeef231580e742e9387df715ab2098bb6a/MultiplicationBudget/general-degree/NIL-PHYSICAL-44.md) §§1、3、4。原文 SHA-256 为 `478d079164ecf36a5f0a2e90e52dbbd35d81350e84da436936948c23bb83e001`。下文使用命名空间 `StructureCompetition.Physical45`。

目前可以从**给定的完备正则中心表**推出普通方向上的精确计数，并将所计的根还原为七门实程序。中心表的实际构造、全部中间权重的一致界，以及四个转变同时出现的中心证书仍须另证。这里的根数始终限定在指定归一化盒中。

## 普通坐标和双侧尺度

首批 19 个源、85 个公开证明，按文件名升序取 `sha256sum` 清单摘要 `42fec11688534184dfc9ed45c587f4df20f0297989cbb5962ebe91327c909204`。见[数学审查](PHYSICAL45_REFEREE.zh.md)与[独立重建](PHYSICAL45_BLIND.zh.md)。

任取 $a,b,c,e_0,e_1,e_2,e_4\in\mathbb R$，令 $t=X^4+aX^2+bX+c$，$e=e_0+e_1X+e_2X^2+e_4X^4$，$Y_0=t^{11}+e$。允许 $t=X^4$。以 $t^{\lfloor j/4\rfloor}X^{j\bmod4}$ 为基，[Frame](../StructureCompetition/Physical45/Frame.lean) 在 45 个普通系数上建立可逆变换。在中心首一条件下去掉四个自由读出后，活动槽为 3 至 42 中除 4 以外的 39 项。

对 $Y_0+rP$，令 $L=1+rP_{44}$。当 $L\ne0$ 时先以 $X-rP_{43}/(44L)$ 代入再除以 $L$。[Variation](../StructureCompetition/Physical45/Variation.lean) 的 `change_exact` 和 `change_zero` 以有限多项式差商处理归一化及其零点
$$
 D=P-P_{44}Y_0-P_{43}Y_0'/44.
$$
[CubicLayer](../StructureCompetition/Physical45/CubicLayer.lean) 取 $X^3t^i$ 的十个坐标 $D_i^{(3)}$。在 $i=0$ 保留 $-P_{43}e_4/11$。十个方向 $X^3t^i$ 可独立指定这些行。

[SignedScale](../StructureCompetition/Physical45/SignedScale.lean) 取有符号实立方根 $\tau^3=rD_9^{(3)}/4$，令 $U=\tau X$。只要 $D_9^{(3)}\ne0$，[JointLimit](../StructureCompetition/Physical45/JointLimit.lean) 就能把活动行和尺度同时连续延拓到 $r=0$。其极限为幂零表中的 $t^{11}+U^3W$，$W_i=4D_i^{(3)}/D_9^{(3)}$。因此对规定的 $w_9=4$ 和任意非零实数 $u$，可在 $uX^3w(t)$ 周围选一个普通方向开球，使整个球内的正负扰动共用同一穿孔半径。体积比较使用 45 个普通实系数的欧氏球。

## 真实末门与两盒计数

后续 20 个源、76 个公开证明，累计 39 源、161 个公开证明，清单摘要 `b2078651926e0573895f0da4b71b27ee39e8ca74f7eefc6195c68e800b50b38a`。见[末门数学审查](PHYSICAL45_LIFT_REFEREE.zh.md)。

[Lists](../StructureCompetition/Physical45/Lists.lean) 的 `OriginalList a w z` 逐一要求

1. 形状在规定闭立方体中且判别式为正的幂零解全部出现在表中。
2. 表内各点确实解方程，形状严格落在内部，满足真实分裂的严格条件。
3. 形状两两不同，活动图在每个表点的微分可逆。

由 `OriginalList.seed` 转到正序位置坐标，接入 [Transition45](TRANSITION45.zh.md) 的紧盒延拓。[PhysicalRoot](../StructureCompetition/Physical45/PhysicalRoot.lean) 逐根核对 39 行方程及自由读出，再用 [Marks45](MARKS45.zh.md) 的实际乘积。[LastProduct](../StructureCompetition/Physical45/LastProduct.lean) 恢复两个恰为 24、20 次的因子和一个真实六门旧空间，目标减去末乘积的非零倍数属于该旧空间。[UniformShift](../StructureCompetition/Physical45/UniformShift.lean) 在有界平移上统一控制回读形状的线性算子，因而用 21 个普通系数测量时，恢复后的 20 次因子仍有统一的正间距。

[OrdinaryLift](../StructureCompetition/Physical45/OrdinaryLift.lean) 给出以下两个入口。

- `original_balls` 假设对每个 $i=0,\ldots,10$ 给定 $w_i$、共享的两种立方体半径 $a<b$、内表 $i$ 项、外表 $n_i\ge3$ 项，且两表均满足 `OriginalList`。结论先选共同的两个紧盒，再对每个 $i$ 及每个非零倍数的方向给开球和正负共用半径。内外形状数分别为 $i,n_i$。即使 $i=0$，外盒仍保证目标有真实七门程序。
- `original_volume` 只给一张 $m$ 项的完备表时，得到 $\kappa,\rho,\epsilon>0$，每个半径 $0<r<\rho$ 的中心球中都有非空开集，体积恰为球体积的 $\kappa$ 倍，且各点都有 $m$ 个两两距离大于 $\epsilon$ 的真实 20 次末门输入。$m=0$ 时这项输入条件为空，不能从它单独推出内盒无解。

`Good` 约束的是归一化行、首项及其倒数、平移量和尺度。它尚未逐个约束七次乘法的原始实权重。
