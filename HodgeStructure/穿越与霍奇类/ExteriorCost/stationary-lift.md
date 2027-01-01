# 小扩张上的行列式修正，另一份局部证法及 Lean 入口

接 [奇点子概形](./stationary-jacobian.md) 第一节。给出不用平均的第二证法。其环内计算在 [NodeLift.lift_det](./NodeLift/NodeFlat.lean) 中形式化。此处允许任意阶 $c$ 方阵和任意交换环，几何假设落实到具体环和同态是手证。

取小扩张下的环境局部环 $R$，误差理想由 $e$ 给出，$e^2=0$。原文的 $x$ 方阵先提升到 $X$，方程为 $F=\det X+eg$。设
$$
          q:R\to A,\qquad \pi:R\to B,\qquad \rho:R\to C
$$
分别为新奇点子概形、中心奇点子概形和中心环境的商环映射。局部坐标取各 $X_{ij}$ 和余下的光滑参数。因相对奇点理想包含方程及全部一次导数，有
$$
              qF=0,\qquad q(\operatorname{adj}X+eY)=0,
                          \qquad Y_{ij}=\partial_{ji}g .
$$
奇点子概形对参数平坦，故 $q(ea)=0$ 蕴含 $\pi a=0$。$\rho$ 满且 $\rho a=0$ 蕴含 $ea=0$，因为小扩张之核被基底极大理想所杀。若 $\pi a=0$，则 $\rho a$ 在中心余子式张成的理想中。

当 $c\ge2$ 时 $B$ 约化。因这是一般矩阵的小一阶子式理想，外加光滑坐标并作 étale 换底，约化性由 [Bruns–Vetter，Corollary 6.5](https://www.home.uni-osnabrueck.de/wbruns/brunsw/detrings.pdf#page=74) 在一般矩阵的小子式偏序上取所有大小至少 $c-1$ 的子式即得。$c=1$ 时局部奇点子概形为空，亦可直接修正线性方程。

直接计算
$$
      X(\operatorname{adj}X+eY)-F\cdot1=e(XY-g\cdot1).
$$
左边经 $q$ 为零，故在 $B$ 内有 $(\pi X)(\pi Y)=(\pi g)1$。但 $\det(\pi X)=0$，这是 $q(eF)=0$ 再约去 $e$。所以 $(\pi g)^c=0$，约化性给 $\pi g=0$。于是 $\rho g$ 属于中心余子式理想，在中心写成
$\operatorname{tr}(\operatorname{adj}(\rho X)\,\overline H)$。任取 $\overline H$ 的提升 $H$，从而
$$
        \det(X+eH)=\det X+e\operatorname{tr}(\operatorname{adj}X\,H)
                    =\det X+eg .
$$
这证明了修正存在。在固定 $e$ 有限次小扩张的一步中，没有要求 $R$ 约化，恰好中心奇点环 $B$ 约化就够。

Lean 中 NodeDet、NodeMove、NodeShift 从逐列更改证明最后一个行列式展开。NodeSing 与 NodeReduce 约去 $e$ 并取行列式。NodeCofactor、NodeRepair、NodeKernel 在中心表示误差，再提升为实际矩阵。NodeFlat 的 lift_det 串联以上步骤。形式化不包含导数生成几何奇点理想、平坦性和中心约化性的来源，也不包含全局障碍理论或半正规化。
