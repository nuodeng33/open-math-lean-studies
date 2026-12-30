# 一个固定投影与全部有理张量所需的不同次数

在 [Budget](../Budget/README.md) 的八维二次空间和三十二维旋表示上，补完总次数至多二的必要性，并给出适用于每一组实际标架的免费判据和一层读出判据。本层采用和前层相同的 $d>0$ 有理参数、带标记的有理矩阵、两个正交实单位方向及共同有理 Hodge 端同态。

## 存在性和必要性

给定非空有限指标集及规定的实子域 $K_i$，各域在 $\mathbb Q$ 上有限次。每个标架的两个方向均要求坐标属于各自的 $K_i$，允许同一域重复。令 $b=\sum_i[K_i:\mathbb Q]$。下表每行分别问能否选出满足该项的标架族。

| 目标 | 充要条件 |
|---|---|
| 某个样本的 $\Omega$ 无法由该点的有理 $(1,1)$ 二式楔乘张成 | 至少一个 $[K_i:\mathbb Q]\ge3$ |
| $\Omega$ 无法由所有样本共同的有理 $(1,1)$ 二式楔乘张成 | $b\ge3$ |
| 八轴投影的免费最优误差恰为 $1/2$，读一次 $\Omega$ 精确，并有同时分离 $\Omega$ 和原始四式 $z_L$ 的共同证书 | $b\ge3$ |
| 同时检验每个次数的每个有理张量是否在全体周期上不变 | $b\ge4$ |

对应端点为 [law 与 point_threshold](KSFinalLPoint.lean)、[low_free 与 common_threshold](KSFinalLLow.lean)。后三行的预算以总次数计，第一行以单个域最大次数计。$b\le2$ 时对任意标架族给出 $\Omega,z_L$ 的共同二式生成和投影的免费精确实现。[四维支集上的直接分解](FOUR-SLOTS.md)说明如何从四轴体积元构造该分解，二次型判别式可以不是有理平方。

[rational_contrast](KSFinalLContrast.lean)在纯有理坐标中给出直接比较。两组标架始终有共同免费解。三组可以逐点免费、共同误差恰为 $1/2$，仍漏掉某个有理端同态。四组可以逐点免费、共同误差恰为 $1/2$ 且同步检验所有次数。误差采用矩阵 Frobenius 范数诱导的算子范数，通过非负有理阈值逐一检验。

## 固定标架族上的实现性

令 $H$ 是全部共同有理端同态，$\mathcal F$ 由其左右乘、伴随和迹乘单位生成。令 $B$ 是共同有理 $(1,1)$ 二式乘积张成，$L_\eta$ 是 $\eta$ 的收缩算子。

* [split_law](KSFinalCrForward.lean)、[splitting 与 preserves_independence](KSFinalCrQuotient.lean) 给出一般维数的[显式左逆](RETRACTION.md)。对任意含单位且在交替伴随下封闭的有理矩阵代数 $H$，从交替四式模 $B$ 到算子模 $\mathcal F$ 的读出保持全部有理线性关系和独立性。
* [arbitrary](KSFinalCrJoint.lean) 和 [every_family](KSFinalCrTarget.lean) 在每一组非空实际标架上给出 $L_\eta\in\mathcal F\iff\eta\in B$ 以及 $P_8\in\mathcal F\iff\Omega\in B$。投影判据仅需 $d\ne0$，允许特殊周期拥有额外端同态。
* [actual_layer](KSFinalYPeriod.lean)、[projector](KSFinalYTarget.lean) 与 [source_observation](KSFinalYFixed.lean) 给出[一层检验](ONE-LAYER.md)。对任意指定的共同不变交替有理四式集合，允许免费前后处理和有限有理线性组合，能否在同一层算出 $L_\eta$ 或 $P_8$ 完全由四个指标上的独立端同态作用加 $B$ 判定。这里允许并联多个读出。原始四式 $z_L=-5632\Omega-1536\chi^{\wedge2}/2$ 可用于恢复 $P_8$。

标架的坐标域条件不涉及阿贝尔簇的定义域。共同二式不能生成某类，并不排除其他代数循环。上述误差、免费和读出均指给定的有理算子模型，没有对几何代数实现作次数下界或存在性断言。

## 核验

从本目录运行 `python -X utf8 verify.py`，可选 `--packages /path/to/.lake/packages` 和 `--table-root /path/to/穿越与霍奇类`。在新建临时目录中用 Lean 4.37.1 及 `--trust=0 -j1 -DwarningAsError=true` 重编 357 份源码，本层 40 份。九组公理清单共 1,714 项，本层 329 项。只允许 `propext`、`Classical.choice`、`Quot.sound`。[只读观察器](PATHS.txt)验证 265 条证明项依赖。最后运行 `leanchecker --fresh KSFinalLowCheck`，核对编译产物的前后散列。[核验记录](verified.txt)保留全部源码散列和检查输出。
