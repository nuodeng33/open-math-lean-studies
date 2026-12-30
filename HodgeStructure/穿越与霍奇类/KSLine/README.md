# 整格方向给出的全纯线丛与四形式

本包自 `KSGram` 接入同一个九轴张量 $z$，在指定的有理子空间上，从坐标表开始构造带度量和联络的解析线丛。证明比较三个东西：全纯转移函数的交替对数增量、归一化曲率的整格周期，以及第 614 份原张量在每个切空间的取值。入口为 `KSFullRatProper.lean`。

## 1. 哪些周期有了无条件构造

固定任意 $d\in\mathbb Q_{>0}$，取 $V_d$ 内正交正单位对 $x,y$。按 `KSFull.includeV` 嵌入 $\mathbb R^{3,6}$，坐标记作 $h,p,q$ 和后六个负坐标。取负坐标指的是投影到最后六个分量。下表要求同一组负轴覆盖两条向量。每条轴为有理方向，彼此正交，再按实范数归一到单位长度。因而允许 $\sqrt 3$ 之类的归一化因子。

| Lean 端点 | 适用的支撑条件 | 恢复四形式所用系数 |
|---|---|---|
| `KSGram.positiveSlices` | 负坐标落在两条这样的轴的张成空间内 | 正有理数 |
| `KSGram.signedSlices` | 负坐标落在三条这样的轴的张成空间内，且两向量的 $h$ 坐标都为零 | 有理数，允许负号 |

当 $d=1$ 时第二行的 $h$ 条件自动满足。这两个定理同时得到 `KSTorus.MarkedClass`，其中包括极化紧复环面、四形式的整格值、型、闭性与周期复形中的非正合性。`KSGram.fullAnchor` 另在中心周期给出同一组整数矩阵及正有理权，在第 613 份的整个倾角区间内同时满足原始性和精确能量 $4096000$。

具体地，写 $P$ 为真实的极化紧复环面，$Z_i$ 为所得整数交错阵，$\mathcal R_i$ 为所构造线丛联络的曲率除以 $2\pi\mathrm i$ 所得实二式。对于每个点 $x\in P$、任意四根切向量 $v_0,\dots,v_3\in T_xP$，定理计算
$$
 z_x(v_0,v_1,v_2,v_3)=\sum_i c_i\left(
 \mathcal R_i(v_0,v_1)\mathcal R_i(v_2,v_3)-
 \mathcal R_i(v_0,v_2)\mathcal R_i(v_1,v_3)+
 \mathcal R_i(v_0,v_3)\mathcal R_i(v_1,v_2)\right).
$$
本式的右侧是归一化曲率外平方的一半的有理线性组合。这里的正系数仅修饰该分解，不能据此推出有效代数循环或各因子的正曲率。局部记号 `effective` 只表示此正系数要求。第一陈类若采用 $\mathrm iF/(2\pi)$ 归一化，二式整体翻号不会改变外平方。

## 2. 先处理有理性

设 $\sqrt{q}\,X$ 有理，$q>0$ 有理。$X$ 在外平方中出现时可改用整数阵 $Z=m\sqrt q\, X$，只需把权乘 $1/(m^2q)$。代码用 `Radial`、`QLine`、`QRay` 表示这一规则，允许任意非零实比例因子的平方为有理数。共轭 $Y\mapsto XYX^t$ 以及投影 $S_i\mapsto S_i-u_i K$ 都保留有理系数。两轴公式中的 $LK$ 整体按上述规则清分母即可。第三轴的有符号公式
$$
 X\longmapsto (X-gXg)/2,\qquad X\longmapsto(gX+Xg)/2
$$
按同样规则分别清分母。`Ortho.overIntegral`、`Triple.fixedIntegral` 由前包真实矩阵公式得出同一族上的整格二式表示。这里无需先假定存在任何线丛、联络、曲率或解。

## 3. 从一个整格二式到解析线丛

余切标记为 $J$，切空间复结构是 $J^t$。设 $Z$ 为整数交错阵且 $J Z J^t=Z$。在解析覆盖 $P.\mathrm{Space}$ 上，用 $B$ 记它的实双线性型，定义
$$
 h(z,w)=B(z,w)-\mathrm i\,B(J^t z,w).
$$
这是第一变量复线性的形式。$B$ 交错，$B(J^t z,w)$ 对称，所以 $h(z,w)-h(w,z)=2B(z,w)$。取 $T$ 为 $Z$ 的严格上三角部分，$T-T^t=Z$。对任意格向量 $a$ 写
$$
 L_a(z)=\frac{h(z,a)}2+\frac{h(a,a)}4+\frac{T(a,a)}2,\qquad
 \rho_a(z)=\exp(2\pi\mathrm i L_a(z)).
$$
把整数格通过 `deck` 嵌入复覆盖后，逐项计算
$$
 L_a(z+b)+L_b(z)-L_{a+b}(z)=-T(a,b),\qquad
 \rho_a(z+b)\rho_b(z)=\rho_{b+a}(z).
$$
转移函数是处处非零的全纯函数。用每对实际环面坐标图之差对应的格向量 $a$ 取上述乘子，得到 `KSGram.holLine`。这是 Mathlib 的 `VectorBundleCore ℂ`，`vector` 给出解析阶的 `ContMDiffVectorBundle ω ℂ`，`rankOneFiber` 证明每根纤维复维一。

`tripleOverlap` 计算三重交叠上的对数余边界。交替相减后，`periodEntry` 给出格基上恰好 $Z_{ij}$。若 $Z\ne0$，`lineNontrivial` 证明每个连续全局截面都存在零点。证明把截面沿环面覆盖提升为连续函数，假设处处非零，再沿复指数的覆盖取连续对数。取对数后出现的加法常数与位置无关，交换两次平移迫使所有交替增量为零，与 $Z\ne0$ 矛盾。

## 4. 度量、联络及周期

局部度量和联络形式为
$$
 H(z,\xi)=\exp(-\pi B(J^t z,z))\lvert \xi\rvert^2,\qquad
 \alpha_z(v)=-\pi\mathrm i\,h(v,z).
$$
`normRespects`、`normTransition`、`chernMetric` 分别给出格变换和图变换相容性以及对数度量沿所有实直线的导数 $2\operatorname{Re}\alpha$。`typeConnection` 证明 $\alpha_z$ 是复线性的一形式。`connectionDeck` 用真实的 `fderiv` 计算
$$
 d\rho_a(z)[v]+\alpha_{z+a}(v)\rho_a(z)=\rho_a(z)\alpha_z(v).
$$
`curvature` 用 Mathlib 的 `extDeriv` 计算
$$
 (d\alpha)_z(v,w)=2\pi\mathrm i\, B(v,w).
$$
`normalize`、`matchPeriod` 把归一化曲率与交替对数增量逐格基对齐。`fromAnyChart`、`pullOnCover` 证明曲率值与所用的提升点无关，并核对真实流形导数的拉回。`tensorToTangent`、`tangentToTensor` 给出矩阵恒等式与切空间恒等式的双向转换。

`realizedIff` 的几何侧只量化本包明确构造的线丛与联络。其逆向证明用实际的指数映射微分和整格取值，不能把它解读成对任意未知向量丛的分类。

## 5. 证明边界

本包验证了指定有理子空间上的全纯线丛、显式转移函数、联络相容方程和归一化四形式的等式。联络采用覆盖上的一形式与转移规律描述。没有以全局协变导数对象替代这一局部描述。也没有在 Lean 中接入解析与代数线丛的 GAGA 比较、标准上同调的第一陈类比较或 Chow 循环到奇异上同调的循环类映射。

所有结论都遵守第一节的支撑条件。本包未构造任意周期上的高秩稳定丛，亦未完成全部 Kuga–Satake 幂或一般霍奇猜想。

## 6. 核验

使用 Lean 4.37.1 在本目录运行

```text
python verify.py --packages <mathlib 的 .lake/packages 目录>
```

同级依赖为 `Nine`、`KSFull`、`KSSpectral`、`KSMotion`、`KSEnergy`、`KSTorus`、`KSGram`。按传递依赖次序重编 187 个本地模块，使用 `-j1 --trust=0 -DwarningAsError=true`。审计本包 160 个定理以及四个定义或实例的公理、135 条真实证明依赖路径和入口的导入闭包，最后用 `leanchecker --fresh KSFullArithmeticAudit` 从空环境回放。
