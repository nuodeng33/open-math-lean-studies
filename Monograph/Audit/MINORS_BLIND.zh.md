# 第一章独立复核 · 三个 32 次图的系数雅可比子式

**独立复核通过。** 检查对象是提交 `60817707db85fae2ee47e4f8145973de4f710656` 的 `Monograph/Minors`，目录树 `304e1bbde9fc8e5daf1d4ed49aefd98a1ec40826`。首先独立阅读研究快照 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [分类稿第 5–13 行](../../MultiplicationBudget/degree32/classification.md#L5-L13)、[参数顺序及秩论证](../../MultiplicationBudget/degree32/classification.md#L53) 和 [原始验证程序](../../MultiplicationBudget/degree32/classify.py)。先用整数多项式求值重算三个子式，再核对 Lean 定义、证书表和证明。研究快照与被审提交的这两份原文件字节相同。

## 一、独立数值复算

三个图的前四对因子次数为 \((1,1),(2,2),(4,4),(4,8)\)。两因子都在自己的最高次寄存器上取系数 1。每个可选的低次非常数寄存器各有一项权重，顺序为门、左右因子、低次寄存器的递增编号。最后八项依次读取 \(1,X\) 和六个乘积。以 Python 的 `Random(1)` 在 1 到 100 中生成 35 个整数，与 Lean [origin](../Legacy4371/MatrixCertificates/MultiplicationRank32Model.lean) 逐个核对。

对第 \(j\) 个权重加 \(t=0,1,\ldots,33\)，在整数多项式环逐次相乘。各个完整输出系数 \(f(t)\) 对该单个参数的次数至多 32，因为参数首次出现时线性，随后每过一门至多翻倍。原程序使用乘积法则。独立脚本使用前向差分，按牛顿插值式得到
\[
f'(0)=\sum_{m=1}^{32}(-1)^{m-1}\frac{\Delta^m f(0)}m .
\]
每项做整数整除检查，并核对第 33 阶差分为零。在模 101 的列空间中从左至右用不做除法的消元选择最早独立的 33 列。三个图都只跳过从零计数的第 29、30 列，即 \(X^2\) 及四次寄存器的输出权重列。按递增顺序取列，对完整整数方阵做 Bareiss 消元，保留交换行的符号。最后才把精确整数行列式约化到模 101。

| 第五、六门因子次数 | 系数子式模 101 | 取样子式模 101 | 取列后的整数矩阵 SHA-256 |
|---|---:|---:|---|
| \(4\times12,\ 16\times16\) | 48 | 35 | `bf8063708fea6db1af2e998cb6cac08885372578972ad6bf76d79a7069cd454b` |
| \(8\times12,\ 12\times20\) | 30 | 85 | `2b8b4072b84d416511a05bf05d12b219e9cafeb0785be1bb2adc009b35d86691` |
| \(12\times12,\ 8\times24\) | 59 | 83 | `18cedd0f4d5cecb36912b25629ac02d816222384d57011a88efea657d8bfa4fd` |

以上矩阵按 33 行、每行 33 个十进制整数排列，以无额外空白的 JSON 计算摘要。对每个图，另核对了原 `classify.py` 的完整 \(33\times35\) 模雅可比矩阵，合计 3,465 个条目、全部选列及行列式余数均一致。

### 取样证书单独核对

令 \(J\) 为整数系数子矩阵，\(V_{ik}=i^k\)，其中 \(0\le i,k\le32\)。计算 \(A=VJ\pmod {101}\) 并逐项核对旧核心 `MultiplicationRank32Cert16/20/24` 的 `a` 行。再从 [Sample16](../Minors/Sample16.lean)、[Sample20](../Minors/Sample20.lean)、[Sample24](../Minors/Sample24.lean) 读取三角表，检查下三角对角线全为 1、上下三角外侧全为 0，并把 \(LU\) 与交换第 0 行和第 32 行后的 \(A\) 逐项比较。两轮分别比对了 3,267 个条目。故 \(\det A=-\prod_i U_{ii}\)。直接算得 \(\det V=\prod_{j>i}(j-i)\equiv87\)，其逆元为 36。上表两列余数正好相差因子 87。另在内存中分别改动一个原始权重、一个取样条目、一个上三角条目及一处行列式的符号，四个变更均被拒绝。

## 二、实导数与模整数之间的对应

1. 对照 [wire、chosen、jParam](../Legacy4371/MatrixCertificates/MultiplicationRank32Model.lean) 和 [weights、output、coordinates](../Legacy4371/MatrixCertificates/MultiplicationRank32Coefficients.lean)。实变量是以 `origin` 为中心的 33 个偏移量。`chosen` 把下标 \(j<29\) 送到 \(j\)，其余送到 \(j+2\)。`coordinates` 输出 0 到 32 次的真实单项式系数。
2. [Integral](../Minors/Integral.lean) 的 `tangentPoly` 用整数系数多项式上的一阶方向量沿同一条电路传播。`tangent_degree` 给出次数上界，`grid_mul_intJac` 给出整数取样矩阵恒等式。`grid_mul_cast` 对任意交换环保留等式。由此核对的系数列没有在 32 次以上做无依据的截断。
3. [Derivative](../Minors/Derivative.lean) 的 `grid_mul_derivative` 在实数上经可逆范德蒙德线性映射建立取样方向量与实际 Fréchet 导数的关系。`intJac_is_derivative` 由左乘同一可逆矩阵后的等式消去 \(V\)，得到实导数矩阵就是整数矩阵的实嵌入。`intJac_mod` 才转入有限域。
4. [Factor](../Minors/Factor.lean) 中 `factor_det` 有一次行交换产生的负号。`grid_determinant` 给出取样因子。在 [Result](../Minors/Result.lean) 中 `coefficient_minor_mod` 还原分类稿中的三个余数，`manuscript_minor` 断言每个实行列式都是某整数的实嵌入且有指定余数。三者均非零，可供原稿的局部开像论证使用。这一批只审查三个指定子式，未由局部满秩推断全局稠密，也未把抽样中其余低秩现象用作维数上界。

## 三、复核记录

| 项目 | SHA-256 |
|---|---|
| `classification.md` | `04ae55fa06e8282ea41bad359e6d5d19c25dffc5f5b427806c0dbc58fdb109be` |
| `classify.py` | `871e3cd4698e562333f2fd056369e21518185a353b1ea1b51fe3f05dbe696fe4` |
| [独立脚本](recompute_minors.py) | `88bc89483768e41e03e28e3da14bd2982ad0f3727b395dca7f433388314ccde2` |
| `git archive` 两目录归档 | `8405aea8b215f94496917bb5b350872ae535c4037d3e8fa1e3efc1b5f8ab05d4` |
| [检查程序](../Minors/check.py) | `0aa9a767c8a7e7d444e629c54c016343dc31325beb93862a77f1ba976e31d9f3` |
| [审计清单](../Minors/AUDIT.json) | `7391b12b8ef778957111379927c91624589aacd5820eae0452e3c4369d29e792` |
| [声明表](../Minors/DECLARATIONS.tsv) | `2d3e0f3280119cec6937d0f0aa448716887e9667a41c8ab9be37a64b63e5d7db` |

在包含指定 Git 对象的检出中运行两个命令。第一项只需 Git 和 Python 3.10 以上的标准库。第二项加上原始程序的逐项比较，需要本地保持原稿代码和 NumPy。本次用 Python 3.12.14 与 NumPy 2.3.5。两个命令都通过。

```bash
python3 -IB Monograph/Audit/recompute_minors.py
python3 -IB Monograph/Audit/recompute_minors.py --compare-reference
```

### 清洁重建

在 `60817707db85fae2ee47e4f8145973de4f710656` 归档 `Monograph/Minors` 与 `Monograph/Legacy4371`。对照 Git 对象验证归档内文件。复用独立构建的公共核心，在 `/home/nuodeng/mf25-4371/blind-p1.CcQK1Jdl/core` 建立专用副本。按 `Legacy4371/verify.py` 的核心边界，根目录与 `MatrixCertificates` 下合计 128 个 Lean 源文件，另有四个配置和验证文件。`Connections` 属于独立包，本次没有导入。核心源码及配置的摘要为 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`，384 个 `.olean`、`.olean.private`、`.olean.server` 分片的摘要为 `c2b195898b044ea8186e93cf9440c62109699d918a165c7dbd6856e7a0f3ca8a`。两项均以相对路径到文件 SHA-256 的映射按键排序，以无额外空白的 JSON 再作 SHA-256，重建前后相同。

使用 Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36` 和 mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。`lake-manifest.json` 的 SHA-256 为 `73f3652fd83cfbc77796adecb06d33d43b0cde2ef36cb9beff2ea9d7515b59c4`。以下命令在归档根目录运行，`CORE` 指向上述副本，`d` 用于保存本次输出。只比较冻结清单，不写回。

```bash
export LEAN_NUM_THREADS=1 GIT_OPTIONAL_LOCKS=0
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
core="$CORE"
d=$(mktemp -d)
python3 -B Monograph/Minors/check.py --core-build "$core" --report "$d/Minors.rows.json"
```

在空白证明目录重新编译全部 8 个模块，使用 `--trust=0`、`-DwarningAsError=true`、`-DautoImplicit=false`、`-DrelaxedAutoImplicit=false`，无警告。逐个调用 `leanchecker -v` 按导入重放，重放清单覆盖全部 8 个模块。`#print axioms` 与程序收集的依赖逐名吻合。审计覆盖 782 条本地声明，含 545 个 theorem 条目及编译器生成项。3 项无公理，301 项只使用 `propext`，2 项只使用 `Quot.sound`，其余 476 项使用全部标准三项。 公理并集为 `propext`、`Classical.choice`、`Quot.sound`。未发现 `sorry`、`admit`、`native_decide` 或自定义公理。

`AUDIT.json` 和 `DECLARATIONS.tsv` 均与冻结版逐字节一致。另从单独保存的逐项依赖记录重查模块归属、声明唯一性、源码位置和直接依赖，独立重建的 122 条具名证明表再次吻合。`Minors.rows.json` 的 SHA-256 为 `79d77dd07416da9ff4f44f5e033570a894e0a69873fec158733291d9754aae8e`。
