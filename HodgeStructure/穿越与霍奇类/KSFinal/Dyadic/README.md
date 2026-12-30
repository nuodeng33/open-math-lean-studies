# 二幂循环覆盖的整数关系与跨层合并

先看[八次覆盖的三张分支表](EIGHT.md)，再看[全部层的构造](ALL-LEVELS.md)与[阶二角色](ORDER-TWO.md)。[互素次数](COPRIME.md)给出标签允许分解时的合成推论。几何比较保留为手证。以下形式化从整多项式、实际剩余类和分支重数出发，未在 Lean 中建立曲线、单值群、代数对应或一般 Hodge 猜想。

## 机器核验的三个问题

**所有层同时存在时，少一个标签的输入能否合成给定整表？** 取 $k=d+2$ 个标签，$d>0$，$m=2^b,\ M=4\cdot 2^a,\ bd\le a$。每层用整多项式 $t_{i,e}$ 记录次数。实际移位读数采用
$$
   w_e(j)=2^{e+1}-(5^j\bmod 2^{e+2}).
$$
对每张表检查各层残余按 $2^{a-e}$ 加权的每个循环移位。若均为零，该表与另一张通过检查的表之差能由真支撑输入生成，当且仅当
$$
    \sum_{e=0}^a 2^{a-e}\bigl(t_{*,e}(1)-t'_{*,e}(1)\bigr)\equiv0\pmod {2^b}.
$$
阶二符号片无净次数，在这里系数为零。读数为零时至多三份真支撑输入就够。每个余数都出现。全标签在同一层各取一个正标记的表可生成，当且仅当 $b\le a-e$。

**完整角色表怎样处理自对偶字？** 对所有 $M-1$ 个非零剩余类建立有符号分层的双射。一列字使用相反对、二标准四项、连接及删除相反对来实现。一般多重集的判定需要一个整多项式与一个模二余数。只放一枚阶二字会骗过整多项式检验。长度为偶数、指标和为零模 $M$ 时，第二项自动消失，此时每个奇数乘子下的最小非负剩余和均为 $M|S|/2$，恰好等价于可实现。素数幂次数的 Fermat 代数性和标准角色分拆已有 [Aoki 1987 的证明](https://projecteuclid.org/journals/journal-of-the-mathematical-society-of-japan/volume-39/issue-3/Some-new-algebraic-cycles-on-Fermat-varieties/10.2969/jmsj/03930385.pdf#page=4)，这里明确给出二幂情形的机器证明与自对偶读数。

**三张八重覆盖给出什么？** 用实际分支重数计算全部共轭的读数。合法整表由真支撑生成当且仅当标签二的两个原始净次数和为偶数，此时两份就够。限制各净数绝对值至多一时，首次遗漏的总绝对次数为三，精确列出四张表。将次数三换算成余维二十一及有理几何维数的步骤见[八重例](EIGHT.md)。

## 证明入口

下列入口均在命名空间 `KSFinal.Dyadic` 内。

| 文件 | 入口及内容 |
|---|---|
| [Taylor](KSFinalDyTaylor.lean)、[Universal](KSFinalDyUniversal.lean) | `jet`、`classes` 对任意整数中心 $s$ 统一处理 $X^h-s^h$。`plus`、`minus` 给出两种符号，实际调用 [Chord](../../Chord) 的 `CycleRead` 引理 |
| [Three](KSFinalDyThree.lean)、[Endpoint](KSFinalDyEndpoint.lean) | `three_layers`、`representatives`、`block_visible`、`lift_independent` |
| [Inject](KSFinalDyInject.lean)、[Scan](KSFinalDyScan.lean)、[Spectrum](KSFinalDySpectrum.lean) | `Weight.faithful`、`Weight.scan_exact`、`Weight.observed_iff`、`Weight.complete` 从分层读数得到整商判据 |
| [Enumeration](KSFinalDyEnumeration.lean)、[Self](KSFinalDySelf.lean) | `Fermat.exact_index`、`Fermat.lone_half`、`Fermat.bit_total`、`Fermat.even_tuple` |
| [Assembly](KSFinalDyAssembly.lean)、[Hodge](KSFinalDyHodge.lean) | `Fermat.Makes` 明列正向操作。`Fermat.criterion` 给出全部奇数乘子检验与实现的等价 |
| [Branches](KSFinalDyBranches.lean)、[Eight](KSFinalDyEight.lean)、[First](KSFinalDyFirst.lean)、[Four](KSFinalDyFour.lean) | `Eight.input`、`Eight.exact_eight`、`Eight.first_bound`、`Eight.four` |

## 复算

在本目录运行

```sh
python -B verify.py
python -B check_eight.py
```

[验证脚本](verify.py) 默认取 `../../Lean/.lake/packages` 的固定依赖及 `../../Chord` 的源码，可用 `--packages` 与 `--chord` 指明这两个目录。Lean 4.37.1，单线程，`--trust=0`，警告视为错误。空临时目录重编七个 Chord 模块、本目录二十九个证明模块及一个[公理审计](KSFinalDyadicCheck.lean)。逐条核对 228 个声明，允许的公理仅为 `propext`、`Classical.choice`、`Quot.sound`。另以只读[观察器](PATHS.txt)核对 123 条证明依赖路径，再运行 `leanchecker --fresh KSFinalDyadicCheck`。见[回放记录](verified.txt)。[整数脚本](check_eight.py)的有限枚举独立于 Lean。
