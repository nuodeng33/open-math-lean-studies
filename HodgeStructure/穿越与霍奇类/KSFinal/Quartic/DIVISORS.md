# 一个固定有理泛函把两张四式与所有二式乘积分开

## 输入和约定

固定 [四次实子域中的标架](FIELD.md) 和 $d>0$。令 $J$ 为对应的实复结构，$C=\chi$ 是固定的非退化有理交替张量。矩阵按 [原表](../../KSSpectral/KSFullPeriodV.lean) 的协变约定写成 $D$。二阶条件为
$$
 D^t=-D,\qquad JD+DJ^t=0.
$$
取满足上述条件的全部有理二式的乘积的有理线性张成，记为 $S_2$。在阿贝尔簇上它对应两个有理除子类乘积生成的四次部分。定义
$$
 h(D)_{ijkl}=D_{ij}D_{kl}-D_{ik}D_{jl}+D_{il}D_{jk}.
$$
这是按通常外积约定的半平方。二式乘积可以直接用
$h(D+E)-h(D)-h(E)$ 表示。反过来 $2h(D)$ 也是乘积，因此 [products_eq](KSFinalDivisors.lean) 把 $S_2$ 与全部半平方的张成严格对齐。

## 全部二式

因为 $JC+CJ^t=0$，任一 $D=BC$ 满足
$$
 JD+DJ^t=(JB-BJ)C.
$$
因此 $B$ 是这个周期的有理 Hodge 自同态。按 [完整性](KSFinalQuarticRecovery.lean)，此处所有这样的矩阵都与全家族的每个周期交换。写 $w=\mathrm{pos}(d)$，转到 [Once 的约定](../Once/RECOVERY.md) 后，有
$$
 E=B^t\in Z+w^t Z,\qquad D=CE,\qquad E^t C=CE .
$$
两部分在未标记轴共轭下异号，且伴随分别保持它们。$Z$ 的自伴部分只有标量，所以 $E=aI+bw^t$。因此 [type_iff 与 marked_independent](KSFinalTypes.lean) 在这一个实周期上给出
$$
 \{D\text{ 满足二阶条件}\}=\mathbb Q\chi\oplus \mathbb Q(w\chi).
$$
上述两个生成元都是实际有理矩阵。$\chi$ 本身无须为正极化。存在某个有理正定极化的结论来自 [KSFull.allPolar](../../KSEnergy/KSFullMarked.lean)。

## 明确的分离泛函

对四阶有理输入 $\omega$，以 $R(\omega)$ 表示 [交替收缩](../Power/KSFinalOmega.lean)。在转置约定下，$H$ 为 $C$ 伴随的自伴化。对任意 $E$ 如上，逐坐标收缩给出
$$
 R(h(CE))X=\operatorname{tr}(E H(X))E-2E H(X)E.
$$
因此 $R(h(CE))$ 只使用这个周期的有理自同态、伴随、左右乘和迹。由线性性，[read_products](KSFinalDivisorRead.lean) 对任意 $\omega\in S_2$ 都给出同一结论。这里没有预设待求的八维投影可用。

按 [Half 的约定](../Half/KSFinalMarkedLower.lean)，取不随 $d$ 改变的五字 $X$ 和四字 $T$，分别是下标集合 $\{2,3,4,5,6\}$ 与 $\{2,3,4,5\}$ 的按序乘积。固定一次次序即可。$T,X$ 都可逆。定义
$$
 \Delta(\omega)=\frac1{1536}
   \operatorname{tr}\left((TX)^{-1}
      \bigl(R(\omega)(TX)-T R(\omega)(X)\bigr)\right).
$$
这个有理线性泛函只由固定的表和两个固定测试输入构成，**不依赖 $d$ 或周期**。对每个 $\omega\in S_2$，前述表达式代数满足 $R(\omega)(TX)=T R(\omega)(X)$，故 $\Delta(\omega)=0$。

另一方面，原始观测 $\Omega$ 在这两个输入上满足
$$
 R(\Omega)(X)=-2X,\qquad R(\Omega)(TX)=46TX.
$$
两处的差经归一化给出 $\Delta(\Omega)=1$，因为 $48\cdot32=1536$。对 [积分变换所得四式](../../KSFull/KSFullTransform.lean) $z$，[原表恒等式](../../KSSpectral/KSFullExtension.lean) 是
$$
 z=-5632\Omega-1536h(\chi).
$$
因此 $\Delta(z)=-5632$。见 [KSFinalDefectValue](KSFinalDefectValue.lean) 和 [KSFinalQuarticRaw](KSFinalQuarticRaw.lean)。两张四式在商空间中是同一个方向的非零倍，不能计作两个独立的新方向。

## 实结构与复化

仅用实向量作 $J^t$ 特征向量测试会漏掉条件，因为 $J^2=-I$。[复化模块](KSFinalComplexFrame.lean) 将同一个实标架逐坐标复化，证明得到的矩阵确为原 $J$ 的复化。最终 [typed_separation](KSFinalComplexTypes.lean) 在复数域检验原有理张量的四个特征权，并把实二式条件与复化后的条件对齐。对 $J^2=-I$，复化后两个可能特征值是 $\pm i$，总特征权为零对应两正两负。

[末端声明](KSFinalQuarticPeriod.lean) 同时保留同一实周期的极化、全张量检验、二式分类、四式证书和固定投影的一次恢复。它们是有限维线性代数、矩阵和周期层的结果。特别地，在这个周期上，使用其全部有理 Hodge 自同态作左右乘和原来规定的伴随、迹，零次四式的相对误差阈值仍为 $1/2$。加入原始四式一次就能精确恢复。

## 几何解释和边界

有理正定极化使相应复环面满足黎曼双线性关系，乘整数即可使极化在所选格上整。与实际阿贝尔簇、二阶 Lefschetz 定理和高次上同调外代数之间的解释属于数学说明。这里核验的是有理交替矩阵、它们的极化乘积张成和原观测的复化权重。是否有代数循环给出 $\Omega$ 或 $z$ 是另外一个问题。该证书只排除了由除子类乘积直接生成，不能排除其他代数循环。

文献中的相关几何已有独立来源。可对照 [Poon 的 Picard 数十四 K3 与四元数乘法八维阿贝尔簇研究](https://arxiv.org/abs/2504.08270v2) 以及 [van Geemen 关于旋量映射和四维 Weil 型的工作](https://doi.org/10.1016/j.exmath.2023.04.006)。本记录的特定问题是这张实际表内的最低坐标域、同一周期对所有有理张量的检验及固定分离泛函。此处不对相关几何或一般方法主张首创。
