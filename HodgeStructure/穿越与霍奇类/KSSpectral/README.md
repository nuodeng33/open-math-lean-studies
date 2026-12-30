# 由一张四式恢复 Clifford 向量投影

输入是一个特征零域上的非退化交错二式 $\chi$ 及一张四式 $\Omega$。在下列 Clifford 条件下，若承载空间的维数 $r>4$，只需知道轴数 $m$，就能由这两张表精确算出所有轴张成空间的投影。计算过程无须选择特殊轴、分解旋量或使用 $D_4$ 三重性。

本目录还把公式接到 [九向整行计算](../KSFull/README.md)，随后接到 [中心化子与迹公式](../KSFinal/)。[主例](./KSFullEndpoint.lean) 的起点是两份整行表，终点是每一对正交单位向量的权消失条件及一套统一的有理线性运算。几何稳定丛、代数循环和任意幂上的代数性仍有手证依赖。

## 一般定理

设 $W$ 维数为 $r$。用列向量约定将 $\chi$ 视为从 $W^*$ 到 $W$ 的可逆反对称矩阵，记 $D=\chi^{-1}$。设 $E_1,\ldots,E_m$ 为 $W$ 上的矩阵，

$$
E_i^2=\nu_i I,\qquad \nu_i\ne0,\qquad
E_iE_j=-E_jE_i\quad(i\ne j),\qquad P_i=E_i\chi,\quad P_i^t=-P_i .
$$

给定的四式为

$$
\Omega=\frac12\sum_i \nu_i^{-1}P_i\wedge P_i .
$$

先作未除以二的自伴化 $S(A)=A-\chi(DA)^t$。再用四式收缩，定义

$$
T(A)=-\left(\sum_{c,d}\Omega_{abcd}(DA)_{cd}\right)_{ab}D,\qquad
p_m(t)=\prod_{j=0}^m(t-2m+4j).
$$

若 $r>4$，则对所有矩阵 $A$ 有

$$
\boxed{\displaystyle
 \frac{p_m(T)S(A)}{2p_m(r+2m-4)}
    =\frac1r\sum_i\nu_i^{-1}\operatorname{tr}(E_iA)E_i.}
$$

左边只用输入张量、两个维数及域运算。右边为迹配对下正交投影，且在每根轴上为恒等。形式化定理为 [`KSClifford.System.projection`、`fixed`、`decoder_range`](./KSFullObservable.lean)。

证明分三步。

1. [`conSquare`](./KSFullObservable.lean) 将外平方收缩展开。限制到 $(DA)^t=-DA$，得到 $T(A)=P(A)-2\sum_i R_i(A)$，其中 $P(A)=\sum_i\nu_i^{-1}\operatorname{tr}(E_iA)E_i$，$R_i(A)=\nu_i^{-1}E_i A E_i$。
2. [`KSFullSystems`](./KSFullSystems.lean) 证明各 $R_i$ 是交换对合。[迹与特征值计算](./KSFullBand.lean) 从原始 Clifford 关系导出 $P^2=rP$、$-2\sum_iR_i$ 在轴上按 $2m-4$ 作用且与 $P$ 交换。因而 $T$ 在目标上按 $r+2m-4$ 作用。
3. [`KSSpectrum.splitAll`](./KSFullFilter.lean) 用 $x\pm R_ix$ 逐次分解，故背景上的特征值只能为 $2m-4j$。[`KSSpectrum.isolate`](./KSFullSeparation.lean) 直接对 $rx-Px$ 和 $Px$ 应用多项式。特征零和 $r>4$ 保证分母非零。这两份文件中的线性结论也可独立用于别的交换对合系统。

## 本次实际输入

- [`KSFullAxes`](./KSFullAxes.lean) 由第 614 份的具体 $32\times32$ 带号列建立 $E_i=P_i\chi^{-1}$ 的全部关系。[`KSFullAxisSpin`](./KSFullAxisSpin.lean) 核对 $E_{i+1}E_0=\Gamma_i$ 和 $E_1E_2=J$，这里以零起始。[`KSFullRational`](./KSFullRational.lean) 将整数矩阵变成有理体系。
- [`KSFullDecode`](./KSFullDecode.lean) 真实调用 [`rawPacket`](../KSFull/KSFullTransform.lean)。根据 $z=-5632\Omega-768\chi\wedge\chi$，先精确还原 $\Omega$，然后用一般定理解出九维投影。本例的目标特征值是 $46$，十个消去根为 $18,14,10,6,2,-2,-6,-10,-14,-18$。
- [`KSFullFrame`](./KSFullFrame.lean) 与 [`KSFullSplit`](./KSFullSplit.lean) 对任意 $d\in\mathbb Q^\times$ 取 $w=((d+1)h+(d-1)e_2)/2$。从九维投影中减去 $\operatorname{tr}(E(w)A)E(w)/(32d)$ 得到八维投影。`eightSplit`、`eightProjection`、`eightRange`、`independentE` 逐一核对公式、幂等性、像及坐标唯一性。该步另用一枚给定的正交方向 $w$。当 $d>0$ 时，$w^\perp$ 的签名为 $(2,6)$。
- [`KSFullCoreSpin`](./KSFullCoreSpin.lean)、[`KSFullTyped`](./KSFullTyped.lean)、[`KSFullHodge`](./KSFullHodge.lean) 从 Clifford 关系证明任一正交单位二标架 $(x,y)$ 导出 $J=E(x)E(y)$，$J^2=-I$。用对偶向量检验，若 $J^t u_i=\lambda_i u_i$ 且 $\sum\lambda_i\ne0$，所测二式或四式在这些向量上的值必为零。[`KSFullExtension`](./KSFullExtension.lean) 和 [`KSFullPeriodV`](./KSFullPeriodV.lean) 把检验落实到上述有理矩阵的任意特征零域扩张。取复系数时，$\lambda_i$ 为 $\pm\mathrm i$，故这正是 $(1,1)$ 及 $(2,2)$ 的权条件。标架无需一般性假设。
- [`KSFullBridge`](./KSFullBridge.lean) 实际调用 `KSFinal.Family.thirty_two`。[`spectralCoordinates`](./KSFullEndpoint.lean) 对所有输入同时给出 $256\times4$ 份迹坐标，且同一套有理中心化子基和对偶测试矩阵与每个标架的复结构交换。[`periodPacket`](./KSFullEndpoint.lean) 联合核对八维投影、中心化子维数及各张量的权条件。

## 从矩阵回几何的界限

已知 $z$ 在一个给定的阿贝尔簇上由代数循环实现时，$\chi$ 和 $P(w)$ 的有理 $(1,1)$ 性允许使用 Lefschetz 定理。$\chi^{-1}$ 可通过极化和可逆 Hodge 自同态实现。将四式沿相加映射拉回，按位置用倍乘插值取每槽一次，矩阵收缩便可用代数对应实施。这说明投影公式在几何手证中有用。上述段落是手证说明。

按一套有理正交基写出迹公式，并不使每个 $E_i$ 都成为这个周期的 Hodge 自同态。用于一般张量时要按阶交替、以整个投影和迹配对取逆，并单独证明特殊周期霍奇群的生成条件。原第 611 至 615 份中稳定因子的存在、从行积分到实际陈类、超全纯变形和开部到全部周期的转移也未在此形式化。这里没有给出从外部 K3 曲面到 Kuga–Satake 簇的代数对应，更未形式化一般霍奇猜想。

## 复核方式

在本目录运行

```text
python -B verify.py --packages /path/to/.lake/packages
```

默认使用同级目录 `../Nine`、`../KSFull`、`../KSFinal`，路径可分别由 `--nine`、`--packet`、`--final` 指定。脚本使用固定依赖提交和 Lean 4.37.1，从空临时目录以 `--trust=0 -j1 -DwarningAsError=true` 重编 75 个本地模块。它检查 466 条公理输出均为标准三公理的子集，再用独立的只读观察器检查 130 条证明路径，检查所有 75 个模块都在审计入口的导入闭包中，最后调用 `leanchecker --fresh KSFullSpectralAudit` 从空内核环境回放。观察器不参与任何证明。
