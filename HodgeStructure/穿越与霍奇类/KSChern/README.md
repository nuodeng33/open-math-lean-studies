# 标记环面上任意秩的曲率变换与投影协变导数

本包从第 615 份需要的联络计算入手。它直接依赖 `KSTorus`，不依赖两轴、三轴子空间上的线丛分解。`KSChern.ChartFamily.full` 仍是**条件性传递定理**。以下区分已消去的条件和剩余的几何、解析输入。

## 1. 从矩阵一形式得到实际周期原函数

设 $V=\mathbb R^{32}$，底为 $V/\mathbb Z^{32}$，$N$ 是任意有限指标类型。`KSChern.Deck` 给出覆盖上的光滑矩阵转移函数 $g_m(x)\in\mathrm{GL}_N(\mathbb C)$，满足格平移的乘法律。`Descends G A` 的输入是一个光滑矩阵一形式 $A$，其值反 Hermite，并满足
$$
 A_u(x+m)g_m(x)+\partial_u g_m(x)=g_m(x)A_u(x).
$$
微分沿实切向量，用 Mathlib 的 `fderiv ℝ`。局部指标中的一形式线性写成 $u\mapsto A_u$。转移函数须可逆且满足上式。若选用酉标架，酉转移自动给出可逆性。

定义 $F^A_{uv}=\partial_u A_v-\partial_v A_u+[A_u,A_v]$。`Descends.covariance` 从上式求导，证明曲率的共轭变换律。`fieldSkew` 给出反 Hermite 性。对两个这样的值，令
$$
 b(X,Y)=-\operatorname{Re}\operatorname{tr}(XY)
        =\sum_{ij}(\operatorname{Re}X_{ij}\operatorname{Re}Y_{ij}
                   +\operatorname{Im}X_{ij}\operatorname{Im}Y_{ij}).
$$
`pairComponents` 逐项验证等式。对四根常切向量写
$$
 Q_A(a,b',c,d)=b(F^A_{ab'},F^A_{cd})-b(F^A_{ac},F^A_{b'd})
                         +b(F^A_{ad},F^A_{b'c}).
$$
`fullRead` 把该式同原能量包的 `uSquare` 相连。虽然逐点选出的颜色坐标可以不连续，$Q_A$ 的每个坐标都在底上连续。

令 $K=A-B$，$M=(A+B)/2$，并写
$$
 T(K,F)(u,v,w)=b(K_u,F_{vw})-b(K_v,F_{uw})+b(K_w,F_{uv}).
$$
这一公式实际构造成连续交替三形式，并证明随基点光滑。`bianchi` 由真实的二阶导数对称性和矩阵乘法得出。`derivation` 用它消去对曲率的微分，保留 $K$ 的协变外微分与曲率收缩。沿 $B+tK$，曲率对 $t$ 至多二次，四次多项式的导数在 $0,1/2,1$ 三点能被权 $1,4,1$ 的求积完全恢复。本包不用近似和极限，`simpsonEdges` 直接证明所需的有限代数恒等式。得到
$$
 \gamma=\frac{T(K,F^A)+4T(K,F^M)+T(K,F^B)}6,
 \qquad d\gamma=Q_A-Q_B .
$$
`exactChange` 在 `extDeriv` 中证明等式，`periodicPrimitive` 用矩阵变换律证明 $\gamma$ 周期。`transgression` 由此给出上游 `KSTorus.homologous`。归一化到曲率除以 $2\pi$ 的坐标后，所用三形式再除以 $4\pi^2$，见 `normHomologous`。这是第一处删掉的输入假设。

## 2. 投影协变导数及其平方

考虑覆盖上的全体光滑矩阵值函数 $f$，令
$$
 \nabla_u f=\partial_u f+A_u f,\qquad
 D_i f=\nabla_{e_i} f+\mathrm i\nabla_{J^t e_i} f.
$$
$e_i$ 是坐标基，$J$ 为作用在余切端的实矩阵。当 $J^2=-1$ 时，这一写法使用两倍的反全纯方向。`realCommutator` 和 `antiCommutator` 证明
$$
 [D_i,D_j]f=\left(F^A_{e_i e_j}-F^A_{J^t e_i,J^t e_j}
          +\mathrm i(F^A_{J^t e_i,e_j}+F^A_{e_i,J^t e_j})\right)f.
$$
在光滑函数、带一个指标的函数、带两个指标的函数组成的直和上，`bar` 是具体算子 $(f,s,t)\mapsto(0,D_i f,D_i s_j-D_j s_i)$。使用覆盖上的截断算子足以判定局部可积性条件；本包没有构造任意阶全局 Dolbeault 复形。

对 $T=X+\mathrm iY$ 且 $X,Y$ 反 Hermite，两个投影 $(T-T^*)/2$ 与 $-\mathrm i(T+T^*)/2$ 各自给回 $X,Y$。`actualSymbol` 把算子平方作用在常矩阵单位截面上，取得与原能量包 `antiPart` 完全一致的读数。`barZero` 证明这些读数都为零便使整个算子平方为零。这里实际使用格平移共轭从每个陪集的一点扩展到整个覆盖，再由左乘公式恢复整个算子。以上删去独立指定符号、乘法以及忠实性证明的需要。

若两个联络之间有光滑可逆矩阵函数 $g$ 满足逐方向 $D'_i g=gD_i1$，`barConjugate` 从 Leibniz 公式推得在上述直和上按 $g$ 左乘所给的实际算子共轭。此处仅使用覆盖上的一阶公式，不预设算子环中的共轭元。

## 3. 如何接回任意周期的传递

`ChartFamily.actual` 组装上面已证的性质，对原 `KSTorus.ConnectionFamily` 接口补全曲率、交叠、符号、平方和算子共轭的证明。`ChartFamily.connectionTerms` 可单独检查这些性质。`ChartFamily.full` 通过 `transferAll` 调用原周期移动与精确曲率回传。

仍需给出的数据包括：

* 同一套格变换及其上光滑的反 Hermite 联络族，参数作用及相应光滑可逆 $g$ 的一阶等式，收缩残差的 Banach 空间实现。
* 起始联络确实存在、在指定倾角满足初值方程，其归一化曲率四式代表目标的非零有理倍。此后同族的相同代表性质由本包推得。
* 严格导数及两份线性化数据，包括积分分部、平行方向的排除、可逆主部和紧性。原 `KSEnergy` 中的隐函数与 Fredholm 论证才使用这些数据。

这里的光滑性假设适用于本包的具体计算。把某个 Sobolev 或 Hölder 模型中的每个参数解释为光滑联络需要另证，不能将其默认计入。没有证明高秩稳定丛存在、一般阿贝尔簇的代数循环、GAGA 或完整霍奇猜想。

## 核验

在本目录用 Lean 4.37.1 及固定的 Mathlib 运行

```text
python verify.py --packages <mathlib 的 .lake/packages 目录>
```

依赖沿用同级目录 `Nine`、`KSFull`、`KSSpectral`、`KSMotion`、`KSEnergy`、`KSTorus`。验证器在独立临时目录以 `-j1 --trust=0 -DwarningAsError=true` 重编 150 个本地模块，核对本包 133 个定理和五个组成定义的公理，检查 123 条证明项依赖和入口的导入闭包，再做 `leanchecker --fresh KSFullChernAudit`。独立观察器除定理外，特意读取 `ChartFamily.actual` 的定义体，确认接口中的实现包含真实微分证明。
