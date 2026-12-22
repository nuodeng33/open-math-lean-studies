# 第一章独立复核 · 两组 33 维系数立方的定量证书

**独立复核通过。** 检查范围为提交 `ec2b79305a88ce294d54c2a4b65ef7644dc6ebdd` 的 `Monograph/Refinements`，对应原始研究快照 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [degree30/manuscript.tex 第 233–240 行](../../MultiplicationBudget/degree30/manuscript.tex#L233-L240) 以及 [第 311–323 行](../../MultiplicationBudget/degree30/manuscript.tex#L311-L323)。研究稿 Git blob 为 `8aca62aba18b2c6c24008ea14ceebf4898040062`，被审目录的树对象为 `daa4e91a59faed250e4135f836d4d9f4c7d351e5`。我从两个原始证书目录和原始电路提取了参数，再独立重算整数表、核对 Lean 命题和正文。不以作者的评审意见或已有构建输出作为核验结论。

## 一、原稿与两个输入

令 \(S=2^{80}\)，令 \(F\) 为 `product20` 导线从 33 个实偏移量到全部 33 个单项式系数的映射。输出次数顺序是 \(0,\ldots,32\)。两个实例的 35 个原始权重均以零开始编号，按递增下标给未固定的 33 个位置分配偏移量。目标条件逐坐标取闭不等式，常数项、31 次项和最高次项都参与。

| 原始证书 | 目标中心 | 目标半径 | 源半径 | 固定权重 | 整数预条件矩阵行列式模 101 |
|---|---|---|---|---|---:|
| [边界](../../MultiplicationBudget/degree32/degree31_boundary/certificate.json) | \(X^{32}+X^{31}\) | \(2^{-38}\) | \(2^{-23}\) | 1、20 | 45 |
| [稀疏三次项](../../MultiplicationBudget/degree32/cubic/certificate.json) | \(X^{32}+\kappa X^3\) | \(2^{-26}\) | \(3/524288\) | 1、13 | 70 |

其中 \(\kappa=-788978928213/70368744177664\)。两个 JSON 的 SHA-256 分别为 `432e1419aa2f55c6073af22cc7e0312a64894570cb6b32b5eaf3ab07cbdf7654` 和 `5903361171e0b8beca4cd9925d7736dcd1d4bad32ee6a36630ca6055a00ce6f8`。核对了原始快照和被审提交中的这两份文件逐字节相同。

### 独立整数复算

使用[独立复算脚本](recompute_refinements.py) 对照 [原始导线定义](../../MatrixFormal/MatrixCertificates/MultiplicationRank32Model.lean) 展开六次多项式乘积。按 \(1,X,X^2,B,C,D,E,F_{\rm last}\) 保存系数列，后六个寄存器次数依次为 \(2,4,8,12,20,32\)。每个系数同时携带 33 个方向的区间增量。乘法逐系数卷积，按四个角点乘积的最小、最大值，分别向下、向上整除 \(S\)。在没有偏移的中心再单独计算一次。对照原稿附带的两个 `verify.py`，两者也在 Python 3.12.14 隔离环境中分别验证成功。

每份证书都逐项比对了 35 个中心坐标及其槽位、33 个目标坐标、1,089 个预条件矩阵条目、66 个中心区间端点和 2,178 个源立方区间斜率端点。矩阵行对应活动权重，列对应输出系数。对整数矩阵 \(S R\) 用 Bareiss 无分数消元取精确行列式再模 101，两者均非零。该检验独立于下面 Lean 所用的单射证明。

| 除数均为 \(S\) | 边界分子 | 稀疏三次项分子 |
|---|---:|---:|
| 预条件后中心残差上界 \(E\) | 117354 | 2136 |
| 收缩系数上界 \(L\) | 564658619451106653598995 | 580226194220600339741156 |
| 预条件器上确界范数 \(N\) | 13073965564867713784225784289 | 228908110928064975364982995 |
| 全立方位移上界 \(D\) | 114875362513244308 | 6731077574324244995 |
| 源半径分子 \(r\) | 144115188075855872 | 6917529027641081856 |
| 剩余空间 \(r-D\) | 29239825562611564 | 186451453316836861 |

设 \(\eta\) 是目标半径分子。逐行核验 \(I-RJ\) 的绝对行和上界、预条件后中心残差的绝对上界及 \(R\) 的绝对行和。各取最大值后，整数式
\[
D=E+\lceil N\eta/S\rceil+\lceil Lr/S\rceil
\]
复现两组位移界，并满足 \(ES+N\eta+Lr\le DS<rS\)。两组最大行的下标分别为 9 和 23。只有预条件器范数主张实算子范数的精确值。把原稿中简化过的 \(1/2,10815\) 和 \(0.48,190\) 代回相应不等式，剩余空间仍分别为 \(24492721020220822/S\) 和 \(4359484439294586728/(25S)\)。

## 二、命题是否覆盖原稿

1. [Estimates.lean](../Refinements/Estimates.lean) 的 `Valid` 同时要求原电路中心表、所有列的全立方区间表、全部预条件矩阵行的三个界，以及一条达到范数上界的行。`center_eq` 与 `jac_eq` 从向量等式提取逐项等式。[Degree32CubicChart.lean](../Legacy4371/MatrixCertificates/Degree32CubicChart.lean) 的 `chart_actual` 对应原始 `product20` 多项式导线。`par` 以偏移量零表示存储中心，未把全部参数值设成零。
2. [Interval.lean](../Legacy4371/MatrixCertificates/Interval.lean#L123-L176) 的 `Covers.secant` 给出任意两点的同时割线系数。乘积恒等式 \(ab-a'b'=(a-a')b+a'(b-b')\) 允许在同一对输入上逐行取割线，故 [IntervalBounds.lean](../Legacy4371/MatrixCertificates/IntervalBounds.lean#L74-L96) 的 `change_bound` 适用于完整闭立方。`contraction` 对每个实目标 \(y\) 成立，`displacement` 另要求 \(y\) 属于给定目标立方。前者的目标项在差分中消去。
3. `exact_norm` 的下界由最大行的符号向量达到。`preconditioner_injective` 用 \(\|I-RJ\|_\infty<1\) 推出 \(RJ\) 单射，再由同维有限维线性代数推出 \(R\) 单射。这里从两点取同一中心时选一个区间内的割线矩阵即够用，所需行界对所有合格矩阵都成立。Lean 不依赖外部行列式计算。
4. [Boundary.lean](../Refinements/Boundary.lean) 和 [Sparse.lean](../Refinements/Sparse.lean) 的 `certificate` 均逐项接入 33 列和 33 行。八个分行文件按下标模四拆分，使用 `decide +kernel`。`residual`、`norm_exact`、`strict_contraction`、`movement`、`paper_bounds` 对应上表及原稿阈值。
5. `sharp_cover` 对每个实多项式 \(p\) 在 \(\deg p\le32\) 且全部 33 个系数满足上述闭界时给出 `Computes (inputs ℝ) 6 p`。[Degree32CubicModel.lean](../Legacy4371/MatrixCertificates/Degree32CubicModel.lean#L83-L123) 使用闭立方上的不动点，得到真实系数相等，再由导线次数界排除更高系数。[Computes](../Legacy4371/MatrixCertificates/MultiplicationDegree.lean#L19-L24) 允许冗余门。该结论给出确切计算的上界，未主张每个点的最小成本恰好为六。两块立方的最高系数都严格为正。这里没有把局部结论外推为全部 32 次目标的覆盖或稠密性，也未将后续缩放推论列作这 12 个模块的新增结论。

## 三、清洁重建和重放

只读使用独立构建的公共核心 `/home/nuodeng/mf25-4371/found.NFkMeKbL/core`。该目录对应提交 `a5a198e1b220c489102b2731ae0338fdfc3c084d`，其 `Legacy4371` 树与本次被审提交相同，树对象为 `7adeaab96b2b309a7cd7da74acf60d208a0df6de`。本轮从固定 Git 对象创建源码归档并逐项验证对象标识。归档只含两个源目录，SHA-256 为 `7df09cca21b74c5b19d96b93280c04d61b3287e7c7b82e9b4ad0108d089bd3f4`。被审模块在 `/home/nuodeng/mf25-4371/indep-ref.xPYTzZge/work` 全部重新编译，无旧版 `Refinements` 产物。公共核心的 128 个源文件和四个配置及验证文件逐项比较，384 个对象分片另做前后指纹核对。本轮没有重新构建这 128 个依赖模块。

| 检查对象 | 版本或 SHA-256 |
|---|---|
| Lean 4.37.1 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| mathlib | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| 依赖清单 | `73f3652fd83cfbc77796adecb06d33d43b0cde2ef36cb9beff2ea9d7515b59c4` |
| 核心源码和配置摘要 | `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c` |
| 核心三类对象分片汇总 | `c2b195898b044ea8186e93cf9440c62109699d918a165c7dbd6856e7a0f3ca8a` |
| [AUDIT.json](../Refinements/AUDIT.json) | `3359831879d3315a70aeffd701cce8e9cfd027dcf42b1dcdb2c3bbd92f26f137` |
| [DECLARATIONS.tsv](../Refinements/DECLARATIONS.tsv) | `9af47c4876c06641c957913c86929da2792ea1c269b8c52c87fdb026ffaaf194` |

核心源码及对象摘要均取相对路径到文件 SHA-256 的映射，以键排序、无额外空白的 JSON 再作 SHA-256。核对全部依赖的提交及跟踪文件状态。另核对共享核心对象清单文件原字节的 SHA-256 为 `327abd3428a7d7826954da36200e54eca7fba2be47490468e41f0b5c1c394b6a`。单线程驱动没有调用被审包的 `check.py` 来判定通过。每个编译和重放进程单独持有共享互斥锁，结束后立即释放。成功项的源码、三种编译对象和检查输出均保留指纹。

本轮重新编译全部 12 个模块，`--trust=0`、`-DwarningAsError=true`，无警告。11 个证明模块共 241 条本地声明，含 204 个 theorem 条目及编译器生成项。审计模块使用 `import all` 载入私有项。逐名对照 `#print axioms` 和 `Lean.collectAxioms`，28 项无公理，175 项只含 `propext`，2 项使用 `propext` 和 `Classical.choice`，36 项另用 `Quot.sound`。并集只含这三项。检查源码中的 95 条具名证明，其中通用估计 15 条，两组各 33 条逐行证明与 7 条汇总证明。没有发现 `sorry`、`admit`、`native_decide` 或自定义公理。

12 个新编译模块分别由 `leanchecker --verbose` 按导入重放，每次只报告指定模块，全部通过。独立生成的 `AUDIT.json` 和 `DECLARATIONS.tsv` 与冻结版逐字节相同。全过程从 UTC 14:47 至 15:33，含等待其他重放释放文件锁的时段。逐项声明记录 `records/rows.json` 的 SHA-256 为 `4410887eed83d6a1d646c2ffca656b981d395129f3e6e5e840014438254289a6`。

### 复核步骤

在固定提交的源码检出中，以 `CORE` 指向相同指纹的依赖构建。`LEAN_PATH` 依次包含空白工作目录、`CORE/.lake/build/lib/lean`、锁文件列出的各依赖的 `.lake/build/lib/lean` 和工具链库目录。下面列出单线程复核的主体。实际驱动还验证输入与输出指纹，检查每一步的退出状态，并解析 `Audit` 的输出。

```bash
set -euo pipefail
export LEAN_NUM_THREADS=1
core="$CORE"
tmp=$(mktemp -d)
git archive ec2b79305a88ce294d54c2a4b65ef7644dc6ebdd Monograph/Refinements | tar -xf - -C "$tmp"
cd "$tmp/Monograph"
cp "$core/lean-toolchain" .
export LEAN_PATH="$PWD:$core/.lake/build/lib/lean"
for pkg in "$core"/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
done
export LEAN_PATH="$LEAN_PATH:$(lean --print-prefix)/lib/lean"
lock="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$lock")"
mods=(Estimates Boundary0 Boundary1 Boundary2 Boundary3 Sparse0 Sparse1 Sparse2 Sparse3 Boundary Sparse Audit)
for m in "${mods[@]}"; do
  flock "$lock" lean --trust=0 -DwarningAsError=true \
    -o "Refinements/$m.olean" "Refinements/$m.lean" > "$m.stdout"
done
for m in "${mods[@]}"; do
  flock "$lock" leanchecker --verbose "Refinements.$m"
done
```

从包含两个指定提交的检出中运行下列命令。脚本需要 Python 3.10 或更高版本及 Git，不需要第三方包。脚本 SHA-256 为 `aaec28f3793ce202d3d7dba79f9ccc93ca06d6cd99a2e78924788f902acc88e5`。监测误接线的负例在内存中分别改变一个预条件矩阵整数、交换两个活动槽位、改变一个区间上端点、替换一处第 9 行的引用。四种变更均被拒绝，未改写输入。

```bash
python3 -IB Monograph/Audit/recompute_refinements.py
```

原证书的普通 Python 复核分别运行 `python -IB MultiplicationBudget/degree32/degree31_boundary/verify.py` 和 `python -IB MultiplicationBudget/degree32/cubic/verify.py`。独立复算的逐行结果以 `[[残差界],[绝对行和],[收缩行界]]` 排列，各子表按行号递增，紧凑 JSON 的 SHA-256 在边界例为 `f7092da1cac64cbd7f30b75b1246d67c2322c340e689e0ea855c92ddd0900804`，在稀疏例为 `0baafe99c35aa144d5005ea4b4330b0014b9052285d143058664013236fb5220`。
