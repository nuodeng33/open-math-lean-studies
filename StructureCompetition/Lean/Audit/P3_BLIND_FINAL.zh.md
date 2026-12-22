# P3 独立盲审 · 矩阵多项式

**冻结包的机械验证通过，原文全章对应性未通过。** §1–2 的严格可行性和极大闭输出、§3 的指定构造与系数开邻域、§5 的实际分块球及球面计数均有直接的 Lean 依据。全实线任意容差、三次族的若干结果、适当性和临界容差仍缺。以下结论只针对本页确定的输入，不自动适用于之后的增补。

审查以原文为先，未读取其他审计、报告或台账。先从 `E:\mf25-monograph-4371` 的 `git show 084c682f:StructureCompetition/<文件>` 提取条件，再解包、阅读定义和证明、检查运行结果。原文提交为 `084c682fdabdd61b3dacb44b6bfecb195a22f322`。三个原文对象的 Git 标识如下。

| 文件 | Git blob |
|---|---|
| MATRIX-POLYNOMIAL.md | `cc306717216c5051133db8f64f57b5c326466eb5` |
| INTRINSIC.md | `57c3bad8c474253b1fd44d203bd9680b10120c75` |
| STABLE-CORE.md | `89fcbe5d9afef8eb48f036743405b1e89a53e655` |

## 一、先读原文所列的验收项

以下条件在查看冻结包源码前按固定版本原文列出。以原文各项数学结论和必要前提为准，允许等价且无额外假设的证明。原文中的历史归属和书目评论不计为 Lean 结论。

| 原文 | 必须核对的量词、对象与边界 |
|---|---|
| 导言 | 两种底域、任意正阶、任意正奇次实多项式，首项符号归一化，矩阵本身为单一实线性数据空间。映射连续、适当、满射。分支为仅在严格极值截断的极大开单调区间，允许无穷端点。 |
| §1 开性 | 相对于真实可达闭包，以所有邻域定义点态开性。其内部、最大开限制及点态开性均等于无严格极值特征值且不同特征值不碰像。包括平稳拐点及重谱。 |
| §1 分支 | 对任意原始字母表上的词，严格递增开区间可行性当且仅当有真实分量。逐词与连通分量一一对应，重输出同字母；闭输出精确等于按序特征值的逐坐标闭区间条件。 |
| §2 极大性 | 去重与真包含、双端点排序后，所有弱增词可行。每个原始可行词的闭输出被某个此类词支配。恰好这些给出互异极大闭输出，核查每坐标闭区间皆可达或其等价证明。 |
| §2 计数 | 最小覆盖按原始闭值域定义，存在同数有序且两两不能同覆的见证；对角多重集给出下界，最小覆盖的弱增词给出上界。全空间与同一充分大紧球均为式 (1)，任意范数、小菜单正误差、自适应零误差、所有允许的连续满射表示中的同时最小值。 |
| §3 次数 | 严格极值为偶数且不超过次数减一，递增分支闭值域覆盖整线，得到次数上界。逐奇次核查指定积分族、零参数严格递增、正小参数简单有序临界点及临界值分离、相邻升支包含降支、独占见证和取等，含空积。 |
| §3 稳定 | 在全部固定次数实系数的欧氏开邻域保留简单有序实根、临界值不等式、相同的有余量见证、同一足够大测试球与严格正的统一误差下界。核对邻域、半径、下界与多项式、菜单、表示的量词顺序。 |
| §4 三次 | 三支精确闭值域、所有词及分量数、极大切分与式 (3)；任意适用 Schatten 指数的单位球面私人目标和精确数目；参数为零的全局连续立方根、沿族的有限目标紧性。 |
| §5 整条曲线 | 算子范数闭球及全空间、每个非负容差、正菜单数下的式 (4)，含无穷误差和表示最小化。核对特征值扰动、距离达到、截断的可实现性、三次阈值，以及有限候选临界容差穷尽性。 |
| §5 球面和分块 | 单块式 (5)，包括一个或两个字母。任意非空有限有序独立分块、各自阶数与多项式、最大算子范数、实际乘积映射的开性、稳健与稳定分量和闭输出，球上的乘积计数、球面上的差积计数及同多项式标量通道特例。 |
| §6 与引用定义 | 核查平稳拐点可逆而微分奇异等数学对照。按 INTRINSIC 的闭输出、有限菜单先选后用、最坏距离下确界和自适应距离，以及 STABLE-CORE 的连续满射、固定输出基底与稳定核理解上列各项。 |

## 二、核对结论

下文文件名相对于 `StructureCompetition/MatrixPolynomial/`，公共基础模块另列目录。判断依据为具体命题、假设与定义的展开。编译完成、公理列表干净、注释声称覆盖某节都不能替代此项。

### §1–2 可行词、分量和极大闭输出

**通过这组三项。** `SpectralLocus.lean:36,62,554` 以实或复的 `IsHermitian` 矩阵子类型为唯一数据，使用实系数向底域映射后的 `Polynomial.aeval`。有序特征值是升序重数列，连续性、满射性分别见 621、647 行。`ScalarBranches.lean:35,111,153,420,617` 限定正首项奇次，用局部极值而非所有导数零点分支，证明交替严格单调，允许无穷端点。`MatrixOpenLocus.lean:31,161` 与 `MatrixComponents.lean:1078` 把开值域的实际像同闭端点区间连接起来。

* `OpenLocus.lean` 的开性核实为每个邻域的像属于输出闭包中的相对邻域。`MatrixOpenLocus.lean:266,1076–1093` 与 `Main.lean:615` 给出两个谱条件同三种集合相等。`StableCore/Glaeser.lean` 的稳定核是最大开限制。对这里的矩阵映射，第一次迭代已是点态开集，亦等于稳定核，任意正步均相同。原文写严格极值，Lean 采用弱局部极值 `IsLocalExtr`。非恒定实多项式的同值集合有限，在去心邻域中可排除等值。额外以标准输入在 Lean 验证了严格版双向等价和上述正步等式，未向包中加入声明。
* `MatrixComponents.lean:603–649,819,892,1043,1275` 的词来自真实输入所对应的有序输出谱。证明局部常值、同词路径连通、分量到可行词的双射和真实像闭包的式 (2)。正交情形用 Givens 旋转连到对角酉矩阵，再用其共轭不改变对角阵。原可行谓词容许等值且要求等值同字母，`MaximalWords.lean:61` 对任意原始词给出与严格递增开值域见证的双向等价。
* `MaximalRanges.lean` 从所有原始闭值域按集合的包含极大性取代表，左右端点同时严格递增。重复值域只算一次。`MaximalWords.lean:112,158,181–217` 通过截断常向量证明坐标投影满覆，依赖字母的同一个排列支配整个原闭像，逐个目标临时换词不够的风险已排除。`MaximalOutputs.lean:21–122` 从真实分量像的闭包定义极大族，给出存在、支配、每个极大集合的唯一弱增词、原分量判据及数目。
* `MaximalCover.lean` 在极大族内抽取最小字母表并给出实际全空间闭覆盖的最小值。`MaximalGap.lean:201–231` 的五次例子给出最小数 \(n+1\) 和极大数 \(\binom{n+2}{2}\)，比值无界。`MultisetCounting.lean:312–345,428,662,838` 定义真实有限标量覆盖，给出等数分离见证与弱增词计数。`Main.lean:253,303,456,509` 证明全空间零容差式 (1)、充分大算子范数闭球的相变、在同一测试集上用任意实范数度量误差。任意范数结论的测试集是原算子范数球的同一组点。

### §3 指定构造和系数空间稳定性

**次数、指定族取等、开邻域和统一正下界通过。** `ScalarBranches.lean:119,599,685,753,777` 给出极值数、偶性、升支覆盖与次数界。`SharpDegreeBound.lean:61–78,118,158–175,262,429–663` 按系数积分且无常数项，导数恰为指定乘积。零参数严格递增，正小参数极值集为整数左右各偏移 ε，取等量词是右邻域内所有充分小 ε，含 \(r=1\)。证明中以零参数半整数值作见证，按序夹住每对临界值，再证任一闭区间不能同时覆盖两见证。结合相邻极值下降，得到各下降段互相分离及两旁升支包含的端点关系。原文的这一几何描述在局部不等式内体现，未另导出所有逐段包含、独占见证的独立接口。

`CoefficientSpace.lean:17–67` 的空间是全部 \(D+1\) 个实系数的有限乘积，末项也变动。重建多项式的系数逐项恢复，正首项和次数在邻域内保持。`CoefficientExtrema.lean` 由取等推出全部导数根为实单根，利用分隔区间、顺序和次数饱和控制极值位置及其值。`CoefficientBands.lean` 的闭带判定含两个无界端，有限个排除关系在同一正扩张量下仍成立。

`CoefficientStability.lean` 的 `stable_witnesses`、`coefficient_stability`、`sharp_family_stable`、`sharp_open_transition` 给出的顺序是先固定中心或充分小的 ε，再选开邻域、共同半径和正容差，之后覆盖邻域内全部系数、所有更大半径、所有阶数和正菜单数。标量见证在系数前选定。误差结论直接使用真实稳健分量的算子范数误差，低于计数严格大于同一正数，达到计数则为零。有效余量以禁止一个扩大值域容纳两个固定见证表达。邻域可依赖中心。没有把结论扩大到对所有实范数共用一个正数或对任意表示扰动的分量稳定。

### §5 有界球、球面与有序矩阵分块

**这些公式通过。** `SpectralLocus.lean:186,318` 的特征值扰动界和算子范数判据，与 `OperatorNorm.lean:155,222,379,632,729,881` 配合，给出所有正半径、非负容差、正菜单数下的球式 (4) 与球面式 (5)，包括单字母。必要性通过任意正附加误差及闭端点取极限，充分性在原区间上单调截断并用目标特征向量还原。距离达到可由已证 `ProperSpace`、闭性与非空性推出，证明没有依赖未经证实的最优点假设。

* `BlockTopology.lean` 对实际 `Pi.map` 以满射因子证明点态开集与稳健开集的乘积公式，再由各矩阵因子的三集合相等得到稳定核等式。分量等价及其像和闭包的积公式均已给出。索引是任意有限类型，每块可有各自正阶及多项式，整组使用同一底域 𝕜，取实或复。未声明同一乘积混用实块和复块。
* `BlockPacking.lean` 对非空各坐标闭输出核实最大距离判据、分离和覆盖的双向阈值及边界差积。虽有抽象 `BlockWitness` 结构，`BlockWords.lean` 以实际对角谱、贪心区间见证和闭球最小覆盖构造所需实例。球面目标至少一坐标块触及端点，单字母见证取左端点，一个或两个字母时内部词数为零。
* `BlockComposition.lean:24,63,78,94` 的 `block_native_curves` 对非空有限乘积给出真实映射 \(W^R,W^M\) 的球乘积和球面差积四项等价，`labelled_scalar_channels` 给出各一阶块同多项式的幂次特例。

### 连续表示和全章缺口

1. **全空间任意容差尚缺。** `Main.lean:303` 只给全空间精确闭覆盖，`OperatorNorm.lean:632` 的正容差结论限于紧球。`Basic.lean:38–49` 的最坏误差和菜单最优值取实数。额外用 Lean 标准输入验证，若菜单点误差在全域无上界，现有 `menuErr` 恰等于 0。例取一阶三次族的单个左半线，向右误差无界。需扩展非负实值或等价的全域阈值定义，并核对全线扩大值域最小覆盖与表示最小化。有限候选临界容差的穷尽性、三次球的 \(\max(0,R-b)\) 阈值亦未见。
2. **三次特例尚缺。** `ScalarBranches.lean:812,845` 给出零参数与正参数的标量覆盖数。极值和临界值在局部证明中计算过。`OperatorNorm.lean:907–1115` 构造单位 Schatten 目标并证明每个有覆盖、单分量不能同时覆盖两个。后一命题的量词方向不能单独推出每个目标只属于指定切分。结合全域零误差覆盖可得球面数目的上下界依据。仍缺所有 \(3^n\) 词、极大切分同式 (3) 的显式对应、按切分的私人性和球面最小数的完整特化，以及矩阵立方映射全局连续逆。
3. **适当性与微分对照尚缺。** `OperatorNorm.lean:72` 的 `ProperSpace` 说明空间的闭球紧。尚需证明矩阵多项式映射的紧集逆像紧，以及三次族参数趋零时有限目标的统一紧性。首项正是原文允许的归一化，包中未单列负首项的符号传递。§1、§6 中平稳拐点可逆与奇异微分的对照、简单折叠时与微分判据一致，未见矩阵微分层面的证明。
4. **表示比较有明确条件。** `Main.lean:627` 对任意连续满射比较两类上层误差，不要求满射为开映射，测试为达到标量阈值的紧球。`StableCore/CoreEquivalence.lean:150,170,713` 对任意非空紧测试集提供下界与恒等表示取等，可用于有界球、球面和系数下界。它们要求对应上层分量类型非空。任何实际非空菜单本身就提供该条件，故不会遗漏更优菜单。若要在 Lean 内量化所有半代数表示并无条件断言其分量非空、像稠密及自适应误差相等，仍须补上几何前提。现有 `W_inf_target` 以整个输出像定义，`W_inf_R_eq_target` 与 `W_inf_M_eq_target` 各另需稠密性。这里没有把整个像的满射等同于稳健分量像的稠密。

## 三、冻结输入与独立机械检查

* WSL Ubuntu 工作目录为 `/home/nuodeng/mf25-4371/p3blind.FU1jxQql`。包 `E:\mf25-lean-backups\p3coeff-lean.tar` 共 1,802,240 字节，SHA-256 为 `8c88e3408884ac7485d597bbfcb95e32d302aa86643cf7393a8011e0e5442384`。未夹带 `.lake` 或 olean。检查结束时将 36 个源码文件及三个构建配置逐字节与 tar 比对，一致。
* Lean 4.37.1，提交 `6be762c4573d467cf3159beda61a8e74cc269a36`。mathlib 提交 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，已核对跟踪文件无差异。仅复用依赖包，未借用原项目的构建输出。目标闭包中有 22 个 P3 模块（含汇总模块）、12 个公共依赖模块、两个公理检查模块。`xargs sha256sum < modules.list | sha256sum` 为 `c4c3d4402d17d245e53618bf018373191fe9a73c27040f0a7584cb17b02feb9d`。
* 两个目标重建成功。日志的 5791 个 Lake 作业包含依赖，不等同于重建了整个 mathlib。逐源 `--trust=0` 成功 36/36。两份公理入口各有 52、105 个不同查询，分别解析重建和逐源输出，多行列表合并后均为 157/157 个预期名称，每条只列标准三项。另以标准输入用 `Lean.collectAxioms` 遍历本次本地模块，1458 条声明中有 1189 个 theorem 条目，其中 P3 为 905 条声明和 775 个 theorem 条目，计数含生成项。公理并集为 `propext`、`Classical.choice`、`Quot.sound`。源文件筛查未见自定义公理、`sorry`、`admit` 或 `native_decide`。
* `leanchecker` 的 36 个模块逐名匹配构建清单，退出码为 0。按所用版本的 `LeanChecker.lean`，这是把各模块新常量逐个放回各自导入环境中重放。没有从空环境重放全部底层依赖，没有调用外部独立内核。本次仅核对 P3 及所需依赖，不构成对全书的重审。

### 复现步骤

在 WSL 的 Bash 中执行以下命令。逐源检查与重放在完成重建后各自进行，下面按顺序列出。

```bash
set -eo pipefail
cd ~/mf25-4371
d=$(mktemp -d "$HOME/mf25-4371/p3blind.XXXXXXXX")
cd "$d"
tar -xf /mnt/e/mf25-lean-backups/p3coeff-lean.tar
mkdir .lake
ln -s ~/mf25-4371/Lean/.lake/packages .lake/packages
export LEAN_NUM_THREADS=2
lake build Audit.AxiomsMatrixPolynomial Audit.AxiomsExtensions > build.out 2>&1
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
find .lake/build/lib/lean -name '*.olean' -printf '%P\n' | sed 's/\.olean$/.lean/' | LC_ALL=C sort > modules.list
date -u
while read -r f; do
  echo "START $f" >> trust.log
  lean --trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true "$f" >>trust.log 2>&1
  echo "DONE $f" >> trust.log
done < modules.list
grep -c '^DONE ' trust.log
date -u
date -u
lake env leanchecker --verbose StructureCompetition Audit.AxiomsMatrixPolynomial Audit.AxiomsExtensions > replay.log 2>&1
date -u
sed -e 's|^replaying ||' -e 's|\.|/|g' -e 's|$|.lean|' replay.log | LC_ALL=C sort | diff -u modules.list -
wc -l replay.log
```

另行扫描导入环境所用的标准输入如下。

```bash
export LEAN_NUM_THREADS=2
lake env lean --trust=0 --stdin <<'EOF' | tee env-check.log
import Lean
import Audit.AxiomsMatrixPolynomial
import Audit.AxiomsExtensions
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let mut mods : Nat := 0
  let mut used : NameSet := {}
  for modN in env.header.moduleNames, md in env.header.moduleData do
    if (`StructureCompetition).isPrefixOf modN || (`Audit).isPrefixOf modN then
      mods := mods + 1
      let mut mc : Nat := 0
      let mut mt : Nat := 0
      for n in md.constNames do
        let some ci := env.find? n | throwError "Missing {n}"
        mc := mc + 1
        if ci.isTheorem then mt := mt + 1
        let axs ← collectAxioms n
        for ax in axs do
          used := used.insert ax
          unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
            throwError "Extra axiom {ax} in {n}"
      total := total + mc
      thms := thms + mt
      logInfo m!"{modN} declarations={mc} theorems={mt}"
  logInfo m!"Totals modules={mods} declarations={total} theorems={thms} axioms={used.toArray}"
EOF
```
