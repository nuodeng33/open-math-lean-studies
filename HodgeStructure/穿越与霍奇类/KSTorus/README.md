# 复环面、解析等源与四次形式的回传

本包把第 615 份第一节的有理矩阵换元落实到复环面，并在周期微分形式上计算四次张量与曲率的回传。入口为 `KSFullReturned.lean`。

**已完成的范围**　`KSTorus.independent` 无条件适用于每个正有理数 $d$ 及 $V_d$ 的每个标记正定向二平面。它给出复维十六的可极化紧复环面及其具体的闭、非正合、有整格取值的 $(2,2)$ 型平移不变四形式。`KSTorus.ConnectionFamily.transferAll` 则有初始联络与解析假设。后者把同一四形式的非零有理倍代表送回任一原始周期。

**尚缺的范围**　没有得到任意阿贝尔簇上的代数循环。本包的“非正合”指在整格周期微分形式复形中不存在 $C^1$ 原函数。“整格取值”由四形式对整格上的所有四元组求值得到。没有在此接入奇异整上同调的比较同构、极化环面代数化、代数图对应或 GAGA。联络侧的结论是对明确数据的传递，尚未从第 611 至 613 份的丛和几何操作构造这些数据。

## 一　几何上的实输入

对实矩阵 $J^2=-I$，余切标记上的复结构是 $J$，切向量上的复结构是 $J^t$。`KSFullComplex` 取

$$
 x \longmapsto x-\mathrm i J^t x\quad\text{于 }\mathbb C^N .
$$

像为复线性子空间，与实坐标空间实线性同胚。`KSFullLattice` 使用逐坐标 $\mathbb R\to\mathbb R/\mathbb Z$ 的开部分同胚。任意交叠处的坐标变换局部为平移。`KSFullCharts` 与 `KSFullLie` 对实际的 $(\mathbb R/\mathbb Z)^N$ 建立 Mathlib 的 `IsManifold`、`LieAddGroup`，底域为复数，可微阶为解析阶 $\omega$。`Mark.complexTorus` 给出紧致、连通、Hausdorff、第二可数性、维数和指数映射的整格核。`Mark.rationalRiemann` 清分母后核对整格取值、反对称、复结构不变与正定性。

对有理可逆矩阵 $A$，若 $AJ_U=J_PA$，则选正整数 $r,t$，使 $Z=rA$、$W=tA^{-1}$ 整。实际映射为

$$
 f_Z:T_P\to T_U,\qquad (f_Zx)_i=\sum_j Z_{ji}x_j.
$$

此处写成逆向是因为原矩阵作用在余切对象上。`KSTorus.polarPair` 证明 $f_Z$ 和 $f_W$ 都是满射、有限核的解析加群覆盖，同向复合与反向复合均为乘 $rt$。`Isogeny.actualDerivative` 确认流形导数。`Isogeny.pullbackOne` 与 `pullForm` 在每个切空间上通过 `mfderiv` 求得一次、四次形式的拉回。若 $A$ 由前包四枚有理反射给出，记其乘数为 $m\ne0$，则 $f_Z^*z_U=r^4m^2 z_P$，故 $f_W^*z_P=(t^4/m^2) z_U$。

## 二　四次类的实质性检验

`formFour` 从原积分表构造真实连续交替四线性映射。`Mark.translation` 对所有平移验证拉回不变性，`Mark.expPull` 验证经复指数映射拉回后就是平坦实坐标中的常系数形式。`Mark.complexRead` 与 `typeII` 核对其切空间复化及特征权消失条件。首四个标准整格向量上取值为 $-33792$。这里计算的是四形式本身的坐标，区别于第 614 份对一个生成元求导所得的 $33792$。

为避免把“非零张量”直接当作“非零上同调类”，证明中实际使用外微分 `extDeriv`。`constantVanish` 适用于任意有限维、任意正次数的常系数连续交替形式。若它在实覆盖空间上有整格周期的 $C^1$ 原函数，则它必为零。证明把沿 $v$ 的平均记作

$$
 A_v f(x)=\int_0^1 f(x+t v)\,dt .
$$

Fubini 给出 $A_u A_v=A_v A_u$。沿整格方向的周期导数被相应平均消去。对任意整格元组，外微分表达式中的每一项都含一个这样的导数。依次取各方向平均，右边全为零，常系数左边保持原值。最后用标准基确定交替形式。`Mark.noPeriodicPrimitive` 将它应用到通过流形导数得到的实际四形式。

## 三　从周期原函数到曲率平均，再回到原始周期

`haar` 是上述紧环面的归一化 Haar 测度。`torLineIntegral` 证明每个线段平均保持总积分。`coefficients` 证明只要连续四次表 $q$ 满足

$$
 \pi^* q - s z=d\beta,\qquad \beta\ \text{为整格周期的 } C^1 \text{ 三形式},
$$

其所有坐标均值就精确等于 $sz$ 的相应坐标。`uniqueScalar` 利用前面的非零坐标证明系数唯一。

`ConnectionFamily` 需要实际联络的曲率、反对称性、四次表各坐标的连续性、不同联络之间的周期传递式、Dolbeault 平方读出和规范作用共轭等。`ConnectionFamily.gauge` 只在一份联络上给定上式，即为 `KSEnergy` 的整族分析接口构造曲率平均条件。两次改度量的联立方程仍需严格导数、参考同构、紧性、分部积分等式与去迹部分无平行方向。`transferAll` 的量词只需一个合法的小倾角上有满足条件的初始联络和这些分析数据，没有假设别处可解。

最后 `moveBack` 使用反向等源 $f_W$。`natural` 通过 Mathlib 的外微分拉回定理运送见证三形式，`primitiveTransfer` 在拉回度量中保持型与零收缩。`ConnectionFamily.Output` 和 `Returned` 明列了原周期的代表、非零有理系数、正定度量、型与积分表。

## 回放

```text
python -B verify.py --packages /path/to/.lake/packages
```

脚本默认依赖同级目录 `../Nine`、`../KSFull`、`../KSSpectral`、`../KSMotion`、`../KSEnergy`，可用 `--nine`、`--packet`、`--spectral`、`--motion`、`--energy` 指定路径。这里的 `KSFullPolarized.lean` 来自 `KSEnergy`，脚本在编译前核对其换行归一化后的摘要。`KSBoundary` 中的同名模块属于另一个独立包。

将 123 个本地 Lean 模块在空临时目录中用 Lean 4.37.1 的 `--trust=0 -j1 -DwarningAsError=true` 重编，核验本包 165 项声明及 135 条依赖路径，确认所有本地模块均在审计入口的导入闭包中，再以 `leanchecker --fresh KSFullTorusAudit` 核验整个闭包。
