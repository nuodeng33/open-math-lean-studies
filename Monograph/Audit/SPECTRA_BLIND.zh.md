# 第一章次数谱与实开像的独立复现

**验收结果**　六个证明模块及审计入口全部通过。六门能出现的次数、每个指定次数的全覆盖、开像与同次稠密是四个不同的问题。代码正确保留了 32 次的两个未决分支。

## 预读原稿

先阅读 `53f90cfff7cc298c0101556d4853dc8b110cabbc` 的 `MultiplicationBudget/README.md` 第 168–176 行和 `MultiplicationBudget/general-degree/REAL-SPECTRA-67.md` 表格及 §§1–2。文件 SHA-256 分别为 `45026114ddab4828187bb4646d89a28c6956101a5de06c5f2361eab2114906cd` 与 `37268ef432661c805ad16c656107666dba601dd41c1cd434eda1be8b63b05cc5`。

原始六门次数表为 $0,\ldots,28,30,32,33,34,36,40,48,64$。重复相同次数对的上界允许消去首项，判定具体存在性还须实现见证。例如五次平方后有 $X^{32}$，乘上前面的 $X,X^2,X^4,X^8,X^{16}$ 或自身即可得到全部更高的孤立次数。表内值仅需一个多项式可达。原稿另断言 1 至 28 以及 30 的任意实系数目标均可达，32 有非空开像，29 和 31 完全不可达。应分别检验这些量词。

## 逐项语义

- `Possible` 中的 `possible_iff` 对任意域和 $m\le6$ 给出充分必要条件 `allowedSix` 作用于 $r2^{6-m}$。必要性用补门和反复平方回到六门上界。充分性逐条核验单项式加法链，再补冗余门。检查表为 $7\times65$，域的特征不影响幂的次数。
- `Extension` 用 `divX` 给出一次扩展。两次次数增量只加一个乘法门时，旧预算须至少一门。借旧核 `after_square` 将第一门改为平方，末门乘以 $X^2$ 再免费补一次余式。没有假定次数方向的单调性。
- `Small`、`Spectrum` 对 $0\ldots28$ 逐次区分。特别地，形式化从五门 17 次扩展到六门 18、19 次，用 `GeneralChain.four_times` 给出六门 20 次。这足以证明六门所需的范围，没有在此导出原稿较强的五门 18 次全覆盖。零多项式的 `natDegree` 为零，`Universal` 在 $r=0$ 时也包括它。`exactOutputs` 始终要求最高行非零。
- `Locus` 和 `Sparse` 连接旧核的开像、代数边界与同次闭包。`high_open` 给出一个实际的非空开集，和全体五门同次输出之闭包不交。其前提为 $r>20$ 及六门全覆盖。`six_pointwise` 的逐目标下界仅用于 19 至 28 中排除 20、24 的次数。对 24 次，五门已有个别见证，不能把开集上的下界扩充到全部目标。
- `exact_nonempty_iff` 和 `exact_iff_power` 给出六门次数表的双向判定。`open_iff` 与 `identity_free_iff` 给出 $r\le28$ 或 $r=30,32$。`dense_iff` 和 `universal_iff` 分别将 32 次同次稠密和 32 次全覆盖原样作为右边的单独条件。没有用开像代替稠密。
- `minimum_29`、`minimum_30`、`minimum_31` 对每个对应的实多项式给出最少乘法门数 7、6、7。`dense_minima` 对同一组三个次数给出最小同次稠密预算同为 7、6、7。误差空间包括全部该次数的系数，不接纳别的次数进入闭包。

## 独立机器核验

冻结七份 `Monograph/Spectra/*.lean`。按路径升序连接小写 SHA-256、两个空格、从 `Monograph/Spectra/` 起的相对路径及 LF，清单 SHA-256 为 `053154ba79496ccf0a47623e6f0e1bbcbf51b38df954bf6235ab68d04c101a61`。复验结束后再次比对七份源码与工作树同字节。

使用私有 WSL 目录和空白下游构建树。上游沿用本人此前独立复验的 128 个核心模块、连接层 17 个模块及 `LocalConvexity`，再加本轮独立全重建和重放的 `RealDegrees` 16 模块。对照旧记录核对连接层 48 份对象及分片指纹，对照本轮记录核对 `RealDegrees` 16 份源码、构建副本及重放模块清单。`RealDegrees` 源码清单 SHA-256 为 `775b81bc42887e419fbd124242de7154f1a940322be73e57e5bf221941a79d4c`。

调用 `Monograph/verify_package.py` 的 `verify(here,work,core)`，仅在私有下游树复制上述连接层和 `RealDegrees` 的已核对象。验证器指纹 `cfa69953ae9ff097e8a5b1a554ccb7d600c2108a5a9291d78938f9bd61ee15d3`，旧核指纹 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`。Lean 4.37.1 提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。单线程 `lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 严格重建，无警告。逐项 `leanchecker -v` 核对七个模块全部导入重放。`collectAxioms` 与逐项 `#print axioms` 一致，90 个互异常量中 78 个定理常量、47 个源码具名证明，仅用 `propext`、`Classical.choice`、`Quot.sound` 的子集。

另写只导入 `Spectra.Spectrum` 的外部测试，重述逐次全覆盖、全部六门次数的显式列表、开像、稠密、全覆盖、三个稠密预算及三个逐目标最小值，共九个目标，无警告通过。未修改任何待验源码。本报告未审核整个七门次数表，未求取 32 次的未决实系数结论。
