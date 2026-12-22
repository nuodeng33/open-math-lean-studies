# 第一章 · 32 次实主开集、五重根切片与局部解支

[原稿总入口第 25–83 行](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/MultiplicationBudget/README.md#L25-L83) 所用的 [MatrixCertificates](https://github.com/nuodeng33/open-math-lean-studies/tree/084c682fdabdd61b3dacb44b6bfecb195a22f322/MatrixFormal/MatrixCertificates) 模块中，本批迁入 23 个。原件保留在 MatrixFormal。全部命名空间以前缀 `MultiplicationBudget` 开始。

## 两个环境和一个切片

- [GenericExact.common_open_decides](MultiplicationGenericExact.lean) 给同一个非零多项式 P。取首项和 P 都不为零的实目标，得到非空开集。该开集上的每个目标都有三图之一的精确实程序，等价于 $d(6)=32$。只要其中存在一个三图共同漏点，就有一个正半径的同次开缺口，等价于 $d(6)=30$。例外式 P 未在这里具体求值。35 权重归一化保持像，未证明纤维点数保持。
- [Fivefold.normalize](MultiplicationFivefold.lean) 用 29 次实多项式的根选平移，再利用中心四次项与免费二次读出令第 0–4 行同时消失。[WireTranslation](MultiplicationWireTranslation.lean) 处理原始三图上的平移。环境闭包中的测试允许逼近时离开切片。
- [FivefoldSlice](MultiplicationFivefoldSlice.lean) 在切片参数中另外证明 `dSix_eq_32_iff_intrinsic_fivefold`、`dSix_eq_32_iff_principal_slice` 及 `dSix_eq_30_iff_relative_fivefold_hole`。逼近项可要求自身具有五重零点，含更高重数。主开集条件在 28 个参数中表述，漏球是切片内的相对开集。证明先选全空间主开集中的点，再固定其平移和低次补偿数据，将例外多项式经该恢复映射拉回，保证它在切片上非零。
- [八次守卫](MultiplicationFivefoldOcticGuard.lean) 的 `dSix_eq_32_iff_regular_fivefold` 把上述稠密性化到正则切片。由 [SOS 充分条件](MultiplicationFivefoldSOS.lean) 证明缺口需要三图同一中心同一半径的证书。[有理证人](FivefoldBallWitness.lean) 给出的指定目标和实际 square16 程序逐行误差小于 $2^{-97}$。[FivefoldWitness.no_square16_certificate](FivefoldBallNoSOS.lean) 排除原指定中心、半径 $2^{-80}$ 的该张图证书，保留更换中心和半径的可能性。

## B 图的局部结果与交换边界

[中心化 B 图](Degree32BGeneric.lean) 的对象是首一、31 次系数为零的多项式。`Degree32BLinear` 的 [Guard](Guard.lean)、[Recovery](Recovery.lean)、[Regular](Regular.lean) 明确保留非零分母和 10、9、7、6、5、3 六行检验。闭包中可以删去退化源，精确成员判据在指定正则范围使用。

[TwoRationalBranches.two_actual_wires](Degree32TwoBranches.lean) 在一个整数目标的整片邻域中给每个目标两套 35 个实权重。它们的十二次寄存器中，八次项系数严格分居 $1/2$ 两侧。两个中心的雅可比模 101 余数由独立差分分别复得 79 和 92。`d8_relation_degree` 说明关于该系数的全体非零关系在此变量的次数至少为二。局部双支数目没有决定复泛型次数。

[OddFiber](MultiplicationOddFiber.lean) 的判据要求有限复纤维不同点数为奇数，并同时验证共轭稳定、真实提升及稠密性。[SwapParity.generic_even](MultiplicationSwapParity.lean) 只对 A、C 的归一化图、例外集外的有限纤维适用。[RealFactorDescent.normalized_real_fiber_iff](MultiplicationRealFactorDescent.lean) 给这两图从交换商回到实因子的判据。秩一条件下还需迹非负。此处不能判定有序 B 的奇偶，相关讨论见[反射复核](../ABC/ReviewB/README.zh.md)。

## 复验

先按[核心包](../Legacy4371/README.zh.md)建立 Lean 4.37.1 构建目录，将绝对路径存入 CORE。从仓库根运行

```sh
python3 -IB Monograph/Generic32/check.py --core-build "$CORE"
```

[检查器](check.py) 对原件逐个核对 Git blob。旧目录 Degree32BLinear 的七个子文件改在本包同一层，用模块制和显式可见性代替旧语法。高次消元分为可独立核验的小引理。五重根切片用 `aeval` 实施变量替换。

本地 23 个证明模块及审计入口在空目录编译并按各自导入重放，`--trust=0`。共 1,929 个常量逐项核对公理，含 [524 条具名证明](DECLARATIONS.tsv)，仅有三标准公理的子集。见[冻结记录](AUDIT.json)及[独立数学复审](../Audit/GENERIC32_REFEREE.zh.md)。本批不包含未决的同次实稠密性。
