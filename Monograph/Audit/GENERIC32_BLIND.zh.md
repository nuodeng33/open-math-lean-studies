# 第一章 · 32 次共同主开集、两实分支和五重根切片的独立复验

**第四关通过。** 受审版本为 `f1dbad269b44d0e8b3e07e2f109c966657e9311f` 的 `Monograph/Generic32`，树对象 `75a2b5b992af40558c04c6454dd0c10664d2b012`。24 个 Lean 源及 `check.py` 在读入私有副本时的联合指纹与冻结值相同，归档后的 28 份文件也逐一与该提交比对通过。

本次先读研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的[问题说明第 25–83 行](../../MultiplicationBudget/README.md#L25-L83)，再从该提交另行提取 `MatrixFormal/MatrixCertificates`，按原始证明确定待核目标。以下符号 \(d(6)=30,32\) 均出现在等价式或条件命题中。复验没有判定两个备选值哪一个成立。

## 一、独立确定的结论

1. 对三种实际六门电路，35 个自由权重的每个输出应能用 33 个实参数精确重现，包括退化输入。三图和六门总像的闭包与精确像在某个共同非空实主开集上一致。这里的目标首项只须非零。若在这个主开集中出现三图都遗漏的点，它到全部同次六门输出有正距离。主开集以外的单个漏点不足以推出实稠密性失败。
2. 对中心化首一 B 图，应区分强卫式、正则反演、一般原始权重像的闭包。两个给定整数中心产生同一目标且雅可比非奇异，并能在一个实邻域持续提供两条满足严格分离的实际程序。这个结论只给出所选坐标的代数关系次数下界 2。
3. 全部 32 次目标可先平移并扣去一个形心四次式、一个二次及以下项，化为 \(X^5\mid p\) 的目标。环境闭包检验和切片内部稠密检验需要分别证明。内部检验的每个逼近多项式都须在切片内。限制到非零八次主元的版本还要排除三图奇异像共同占有一个开集的可能性。
4. A、C 的交换对称只在有序输入上给出泛型有限纤维的偶性。实下降需检验对应不变量是否可实提升。五重根切片的平方和证书是充分条件，原始有理方形图证人将排除其中一个特定球的该种证书。

[七门上界及开集等价式](../Legacy4371/MatrixCertificates/Degree32SevenCost.lean) 已在核心中。其直接计算为 \(p=X^2q+\ell\)，六门求 30 次 \(q\) 且保留 \(X^2\)，再用一门及自由线性读出。该项在本次借用的已验核心内，未重复算入 24 个模块。

## 二、原始声明与当前证明

对 [23 份原件清单](../Generic32/AUDIT.json) 重新计算 Git blob 摘要，逐一吻合。辅助文本比较按文件、种类、局部名提取定义、结构和证明签名，去除空白与块注释后识别出 733 项，未发现旧名丢失。16 处文本差异中，14 处涉及 `private` 的可见性，1 处将未用参数 `hc` 改名 `_hc`，另 1 处把代换 `bind₁` 改为 `aeval`。[切片](../Generic32/MultiplicationFivefoldSlice.lean) 的 `eval_pullback` 仍验证代换后的实际求值等式。[Recovery](../Generic32/Recovery.lean) 多出五条中间等式，分别拆开二分和消去 26、25、23 等行所需的计算。该项文本比较用于定位变动，计数与内核生成的声明数含义不同。

### 共同主开集

[GenericExact](../Generic32/MultiplicationGenericExact.lean) 先以 \(g=z_0+z_1,\ \beta=z_0z_1\) 改写旧四次列 \(X^4+gX^3+\beta X^2\)。把 \(\beta\) 并入八次门两行的二次系数后，记行参数为 \(a,b,e,d\)。可令
\[
 B=(b+d+1)/2,\quad D=B-1,\quad
 E=ad+be-(a+e)D-g(bd-BD),\quad A=a+e-E.
\]
这样 \(B-D=1\)，八次列的差为旧四次列和二次列的线性组合。同步变换后续所有输入与读出，保住 12 次列及最后两门。这里不存在要求两原始因子不同的除法。`chartImage_iff_actual` 分别给三图的精确像等式。

[Degree32BGeneric](../Generic32/Degree32BGeneric.lean) 对同维参数图给每个输入坐标添加一元关系并控制根界。卫式关系抽去最低幂后，常数项作为目标多项式非零。各关系首项和卫式关系常数项都非零时，逼近参数可取有界子列，极限仍满足卫式。`full_generic_exact` 还乘入非主族的分类例外多项式，利用有限并闭包和代数零集的闭性。`common_open_decides` 中两个方向使用同一个主开集。主开集的非空性来自最高坐标变量乘上非零多项式仍非零，没有假设显式的例外式或漏点。

### 中心化 B 图与两个邻域分支

[Circuit](../Generic32/Circuit.lean)、[Pivots](../Generic32/Pivots.lean)、[Guard](../Generic32/Guard.lean) 用原始程序和 14 项读出进行双向转换。恢复前缀时要求 \(\Delta=w-ut-vs+2st\ne0\)。[RowChanges](../Generic32/RowChanges.lean)、[Recovery](../Generic32/Recovery.lean) 和 [Regular](../Generic32/Regular.lean) 的逆向消元保留六个自由坐标 \(u,v,b_4,b_2,d_8,d_4\)。`SixAccepts` 按求解次序核对六次项、\(\lambda\)、读出系数和 \(\Delta\) 的非零条件，读出系数在中段更新后再次核对。等价式要求强卫式可解。[Density](../Generic32/Density.lean) 使用实多项式非消失集的稠密性，把卫式受限输出与一般中心化 B 输出联系在闭包层面。

[TwoBranches](../Generic32/Degree32TwoBranches.lean) 比较首一且 31 项为零的多项式，故差的次数至多 30，31 个不同实取值足以辨识。两处局部开映射取公共邻域，严格保持 \(d_8<1/2\) 和 \(d_8>1/2\) 以及各自的 \(\Delta\ne0\)。`two_actual_wires` 输出两组 35 项实权重。[BranchCoordinate](../Generic32/Degree32BranchCoordinate.lean) 对在整个参数图上成立的任一非零一元关系，先在开集内避免系数全消失，再用两个不同根得出次数至少为二。这一步没有给出纤维的基数上界。

### 五重根、奇异像与平方和

[Fivefold](../Generic32/MultiplicationFivefold.lean) 取 \(g=p_{31}/(32p_{32})\)。三阶 Hasse 导数减 \(4(X+g)\) 乘四阶 Hasse 导数，其 29 项为
\[
 \left(\binom{32}{3}-4\binom{32}{4}\right)p_{32}=-138880p_{32}.
\]
故有实根 \(t\)。平移后取四次项为系数，扣除相应的 \((X+t+g)^4\)，再扣去低三项。恢复逼近时使用每个电路自身的最高两项确定形心。[WireTranslation](../Generic32/MultiplicationWireTranslation.lean) 通过下三角换基把平移吸收到同形程序，允许权重退化。切片的 `pack` 用 5 至 30 行、负形心和最高项构成 28 个坐标。把环境主开式直接限制到五重根切片可能恒为零，证明改在一个已有环境主开点上选定校正和平移，使拉回在相应切片点确实非零。`dSix_eq_32_iff_intrinsic_fivefold` 中的 `Dense exactSlice` 因而使用切片子空间拓扑。

[OcticGuard](../Generic32/MultiplicationFivefoldOcticGuard.lean) 的 \(K\) 是归一八次列的第三项减 \(z_0\) 倍第四项。`singular_image_hypersurface` 覆盖所有满足规范条件而 \(K=0\) 的三图见证。由此在实际高 28 行的稠密主开集上可将 `exactSlice` 换成 `regularSlice`。这里“正则”特指上述非零条件。[FivefoldSOS](../Generic32/MultiplicationFivefoldSOS.lean) 的分子在 \(K\ne0\) 的切片点上精确等于目标高行乘 \(K\)。非零平方乘子可在个别点消失，先在非消失集推出非负性，再按连续性传到全部实点。要从这种证书推出 30，目标最高项须非零、半径须正、三种形状都要有证书。单个证人仅排除指定球和形状的该类证书。

### 奇偶与实下降

[OddFiber](../Generic32/MultiplicationOddFiber.lean) 使用复共轭稳定、有限奇数个点、实点可提升和目标稠密这几项前提。多项式权重自动满足实提升。这里没有无条件断言 B 的有序纤维为奇数。[SwapParity](../Generic32/MultiplicationSwapParity.lean) 仅对 A、C 两图，通过固定点像上的非零方程排除稠密奇纤维假设。[RealFactorDescent](../Generic32/MultiplicationRealFactorDescent.lean) 以两行中点及半差外积记录轨道，实提升等价于对称、所有二阶子式为零且迹非负。零矩阵在内。负迹给出同一不变量的纯虚半差，不能排除同一目标上另有实轨道。

## 三、独立算术复算

[recompute_generic32.py](recompute_generic32.py) 只读取研究提交的三份原始数据。脚本先核验其 SHA-256，使用 Python 标准库的整数和有理数。复算不导入当前转换包，也不调用作者生成的求值程序。

- 从 [原中心与矩阵的对应版本](../Generic32/Degree32BBranchArithmetic.lean) 读取两组 31 个有序整数。独立构造 \(c,d\) 和十四列读出，在 0 到 32 插值，两个结果的全部 33 项都等于原始 `integerTarget`。两点的 \(\Delta=6\)，第 9 号坐标分别为 0、1。
- 各单坐标中模型次数至多三，故以 \((f(-2)-8f(-1)+8f(1)-f(2))/12\) 对坐标增量作精确求导。每个 31 阶采样矩阵以无分数消元求整数行列式，除以 \(\prod_{j=0}^{30}j!\) 恢复系数雅可比行列式。额外逐项比对模 101 的两张矩阵和右逆乘积。
- 对 [FivefoldBallWitness](../Generic32/FivefoldBallWitness.lean) 的 35 个有理权重，按两个因子的最高寄存器编号重新生成乘法行。独立作三角换基，验证 12 次以及后两门不变，插值得到与原输出完全相同的全部系数。目标中心为 \((X+131/256)^{32}+(X+131/256)^{31}\) 去掉低五项。证人低五项严格为零，所有行误差均小于 \(2^{-97}\)，最大绝对误差出现在第 20 行。平方距离严格小于 \(2^{-160}\)，两种球的条件都满足。换基后的 \(K<-9\)，独立核对全部 28 个清分母分子与 \(K\) 倍高行相等，并算得差值严格为负。这与 [FivefoldBallNoSOS](../Generic32/FivefoldBallNoSOS.lean) 一致。
- 另取三图共 36 组有理数据，含重合输入、零首项、正负首项，逐项检查规范化和最高两行公式。这些有限代入用于检查下标与读出顺序，普遍结论由 Lean 证明承担。

| 分支 | 系数雅可比整数行列式 | 采样行列式模 101 |
|---|---:|---:|
| \(d_8=0\) | 317720471758174368 | 79 |
| \(d_8=1\) | 51274489364149779 | 92 |

## 四、清洁重建与指纹

在 Ubuntu 私有目录，从只读的独立核验核心重建。核心 128 个 Lean 源和四份配置摘要为 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`，384 个对象分件的联合指纹为 `c2b195898b044ea8186e93cf9440c62109699d918a165c7dbd6856e7a0f3ca8a`，重建前后不变。Lean 4.37.1 提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 提交 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。命令在私有工作树执行，`CORE` 指向核验过的核心。`--record` 只用于私有副本重新生成清单。复核归档文件时省略该参数。

```bash
d=$(mktemp -d)
mkdir -p "$d/original/MatrixFormal"
git archive 084c682fdabdd61b3dacb44b6bfecb195a22f322:MatrixFormal MatrixCertificates \
  | tar -x -C "$d/original/MatrixFormal"
python3 -IB Monograph/Audit/recompute_generic32.py "$d/original/MatrixFormal"
export LEAN_NUM_THREADS=1
mkdir -p "$HOME/mf25-4371"
python3 -IB Monograph/Generic32/check.py --core-build "$CORE" \
  --originals "$d/original/MatrixFormal" --build-dir "$d/checked" \
  --report "$d/records.json" --replay-lock "$HOME/mf25-4371/heavy-replay.lock"
```

24 个模块从空产物目录以 `--trust=0` 编译，警告视为错误，关闭两种自动隐式参数。全部经 `leanchecker -v` 单模块导入重放。声明表含 1,929 条声明、1,359 条 theorem 项、524 条具名证明。`Degree32BLinear` 是纯导入入口，`Audit` 执行审计，其余 22 个模块产生声明。逐行提取具名证明、匹配位置、公理与直接依赖后重新生成的 [DECLARATIONS.tsv](../Generic32/DECLARATIONS.tsv) 和重建所得 [AUDIT.json](../Generic32/AUDIT.json) 都与归档字节一致。公理分布为 1,557 条使用三项标准公理，238 条仅用 `propext`，各 2 条分别使用 `propext` 加 `Classical.choice` 或 `Quot.sound`，130 条不依赖公理。

| 输入或产物 | SHA-256 |
|---|---|
| 原问题说明 | `45026114ddab4828187bb4646d89a28c6956101a5de06c5f2361eab2114906cd` |
| 23 个原始相对路径到 SHA-256 映射的排序紧凑 JSON | `04a05218c3db0df314d743c543e5cc4214510f7d85751b54a53f1023da28c13b` |
| 原版 `Degree32BBranchArithmetic.lean` | `fdeafb076ace3a48d0e02fa0bb42cd8a4746934911db579ad8abbf15cc8531e4` |
| 原版 `Degree32TwoBranches.lean` | `ee0d3f9b1b901cdfdbf67098fdfdca27a790e5d02afe8371db445dc102c7bf4d` |
| 原版 `FivefoldBallWitness.lean` | `5746544bbceaa77daaaff3423e9d3581cad300edd88e9b63e066560cdcfeaa3b` |
| 24 个 Lean 与 `check.py` 的 `sha256sum` 行按文件名排序再取摘要 | `0c55332f46151db56e85ed94b923480c30242b1241940f8ed5810e3b217550ee` |
| [check.py](../Generic32/check.py) | `3a9e4633320d9d285e290ead09f194c80ad07a645634a26c50a905df36d57ff4` |
| [verify_package.py](../verify_package.py) | `cfa69953ae9ff097e8a5b1a554ccb7d600c2108a5a9291d78938f9bd61ee15d3` |
| `AUDIT.json` | `253dd84ecfdc8640fa4ef7285baf3a3beb0e4d0327c81e5d0ba864df9d8c92ea` |
| `DECLARATIONS.tsv` | `ae93a8cf259f0aaf352d928e4add2334b999407b9869b269a8e6ed6505adad40` |
| 逐声明 `records.json` | `53d6ccdf89bb20c026ee990f9fdcc0a525d8afd183c7d2fa1d18b4cf7c83e8c9` |
| 独立复算脚本 | `e40919e0ca4c52205060a6cb80b669172463db3dd0e71e67d0add5b50f0505d9` |
