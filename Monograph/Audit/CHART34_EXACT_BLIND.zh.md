# 第一章独立复核 · 34 个权重的实系数图

**独立复核通过。** 被审目录为提交 `be33c24d449a79ca581f253f84f465bc2560b5e9` 下的 `Monograph/Chart34Exact`，树对象 `1fa078a846f8d0d48ab40189e2588c958cbb4272`。先从 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的[研究稿](../../MultiplicationBudget/README.md#L174-L176)、[系数程序](../../MultiplicationBudget/jacobian32.py)和[差分程序](../../MultiplicationBudget/sample_check.py)重建原目标。固定的是从零计数的 29 号权重，值为 5。末项权重 33 在样点同样取 5，但一直是可动参数。两者互换会改变雅可比和局部覆盖结论。

## 一、独立求导、插值和整数行列式

[独立脚本](recompute_chart34.py)从 \(1,X,X^2\) 开始，在每个 \(X=0,\ldots,32\) 用整数标量按原次序再做五次乘法。五门主因子的寄存器下标分别为 \((2,2),(3,3),(4,3),(5,4),(6,5)\)。第一对中的第二因子正好是 \(X^2\)，余下 26 个自由权重按顺序分配给各因子。最后用八个权重读出全部寄存器。交换因子至主次数小者在前，补上固定零，所得排列逐项等于上游 [embed34](../Extensions/Chart34.lean)。

对任一权重加整数位移 \(z\) 后，输出作为 \(z\) 的多项式次数至多为 32。独立计算用 33 个点的拉格朗日插值导数

\[
  f'(0)=\sum_{k=1}^{32}(-1)^{k+1}\binom{32}{k}\frac{f(k)-f(0)}k .
\]

用公分母 \( \operatorname{lcm}(1,\ldots,32)\) 精确整除，得到全部 34 列。再对每列在 \(X\) 方向以逐阶差分恢复下降阶乘系数，展开至单项式基，并在全部采样点代回。保留第 0 到 28 列和第 30 到 33 列。Bareiss 消元给出的系数行列式为

```text
638092254807037485905976499493035760888671875000000
```

设系数矩阵为 \(C\)，取值矩阵为 \(A\)，网格矩阵为 \(V\)。核验了整数等式 \(\det A=(\prod_{i<j}(j-i))\det C\)。模 101 的三个值依次为 \(53,66,87\)，满足 \(87\cdot53\equiv66\)。此外复核了两份旧表中 \(A\) 与逆矩阵的所有项和双侧乘积。

独立计算后再读取 [Sample](../Chart34Exact/Sample.lean) 的上下三角数据。交换 \(A\) 的第 0 和第 32 行，逐项比较 \(LU\) 的 1089 项。下三角对角元均为 1，上三角对角元乘积为 35，换行后还原 \(-35=66\)（模 101）。在内存中分别把 \(L_{24,15}\) 与 \(U_{32,32}\) 加 1，两次都被拒绝。对照包内记录时按行以单个空格隔开十进制整数并以 LF 结束，系数矩阵和模 101 的取值矩阵两项摘要完全一致。

## 二、从环上的差分回到实局部覆盖

- [Displacement](../Chart34Exact/Displacement.lean) 中，\(e=101\) 在模 \(101^2\) 的环上满足 \(e^2=0\)。在乘法中保留一次项即可。`delta_val` 进一步确认标准非负代表元恰为 \(101(A_{ij}\bmod101)\)。因此商在自然数上取，整个步骤不需要在该环上消去零因子。
- [Integral](../Chart34Exact/Integral.lean) 验证方向多项式的次数与整数矩阵分解。经 [Derivative](../Chart34Exact/Derivative.lean) 的严格导数及可逆网格变换得到实系数导数矩阵。其整数提升与 [Rank](../Chart34Exact/Rank.lean) 的模素数计算共同推出满秩 33。`map_nhds` 使用实逆函数定理。
- [Leading](../Chart34Exact/Leading.lean) 与 [Weights](../Chart34Exact/Weights.lean) 验证首项系数就是 33 号权重，偏移参数恰好遍历所有满足权重 29 为 5 的点。`local_coverage` 对目标要求次数至多 32，故比较前 33 个系数足以识别整条多项式。
- [Main](../Chart34Exact/Main.lean) 的 `joint_neighborhood` 对权重容差 \(r>0\) 先选一个系数球，再对球中任意系数向量给出实际电路。其所有权重与样点的距离均小于 \(r\)，权重 29 固定，权重 33 落在 \((4,6)\)，故实际次数正好 32。局部结论本身不足以推出实全空间的稠密性。

## 三、输入与重建记录

独立计算使用 Python 3.12.14 标准库和 Git。在仓库根运行 `python3 -IB Monograph/Audit/recompute_chart34.py --compare-reference`，另核了 LU 与包内摘要。独立矩阵的摘要采用无额外空白的嵌套 JSON 数组，取值矩阵在此处保留完整整数。

| 对象 | SHA-256 |
|---|---|
| 研究稿 | `45026114ddab4828187bb4646d89a28c6956101a5de06c5f2361eab2114906cd` |
| `jacobian32.py` | `bf372faf745a82349dec76d33b19d92177e7fbca75da6f93a895e1f60aba5f3d` |
| `sample_check.py` | `8e8b7d2314b45744603c178e764895503a28d200bc560f5f2620dc578193513f` |
| `recompute_chart34.py` | `b0a0e76210f2b7ad9ecea853c0cdc316713405b3d86f94b7addbb59af3000e58` |
| 系数矩阵 | `e639f4396f02fbf65dce21db3ff4ea3ad747b6422cf03817e4deab3e39c1057f` |
| 取值矩阵 | `717922c74064cc7af2f81bdaa6f73c619a05f7e6f09ed162826353b74e5b53e2` |
| [检查程序](../Chart34Exact/check.py) | `e4897779c9a8c13ea1d80f9903dcef620c26699945a11b2ee5bdd41f3b4a5f39` |
| [包内复算程序](../Chart34Exact/chart34.py) | `a6b98602ea39db21ae48524fd49d90eab105b5605d47e76cd8fdbcdfc14e1eae` |
| [审计清单](../Chart34Exact/AUDIT.json) | `151c156a60287d7189659edce6c98e0f6a9e7c39cffb0af4aea557fac53c8f9e` |
| [声明表](../Chart34Exact/DECLARATIONS.tsv) | `da2dace7f97793f298c8c8d0d518603bc033bb22e27002769968b77973c5bb19` |

### 清洁重建

本次独立归档包含受审目录 15 个文件和上述三份研究输入，归档 SHA-256 为 `481a058f4f8b305a839e06b5125257dc4baeb0475289f3e1bde27255188c6c27`。受审目录逐文件比对 Git 对象，两个上游目录与已重建的 `1751021eb809241104698ed18dc1e690f37560d5` 版本树相同，`Extensions` 为 `295c18bf747371cf13a5866599eb130a578932c8`，`Legacy4371` 为 `7adeaab96b2b309a7cd7da74acf60d208a0df6de`。复用独立构建的公共核心，在 `/home/nuodeng/mf25-4371/blind-p1.CcQK1Jdl/core` 建立专用副本。按 `Legacy4371/verify.py` 的核心边界，根目录与 `MatrixCertificates` 下合计 128 个 Lean 源文件，另有四个配置和验证文件。`Connections` 属于独立包，本次没有导入。核心源码及配置的摘要为 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`，384 个 `.olean`、`.olean.private`、`.olean.server` 分片的摘要为 `c2b195898b044ea8186e93cf9440c62109699d918a165c7dbd6856e7a0f3ca8a`。两项均以相对路径到文件 SHA-256 的映射按键排序，以无额外空白的 JSON 再作 SHA-256，重建前后相同。

使用 Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36` 和 mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。`lake-manifest.json` 的 SHA-256 为 `73f3652fd83cfbc77796adecb06d33d43b0cde2ef36cb9beff2ea9d7515b59c4`。以下命令在归档根目录运行，`CORE` 指向上述副本，`d` 用于保存本次输出。只比较冻结清单，不写回。

```bash
export LEAN_NUM_THREADS=1 GIT_OPTIONAL_LOCKS=0
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
core="$CORE"
d=$(mktemp -d)
python3 -B Monograph/Chart34Exact/check.py --core-build "$core" --research MultiplicationBudget --replay-lock "$MF25_REPLAY_LOCK" --build-dir "$d/Chart34Exact-build" --report "$d/Chart34Exact.rows.json"
```

从空目录重新编译 10 个新模块和所需的 4 个上游模块，使用 `--trust=0`、`-DwarningAsError=true`、`-DautoImplicit=false`、`-DrelaxedAutoImplicit=false`，无警告。14 个模块均经 `leanchecker -v` 按导入逐个重放。逐项核对 `#print axioms`，711 条声明含 513 个 theorem 条目，其中 477 条依赖标准三项，209 条只用 `propext`，2 条只用 `Quot.sound`，23 条无公理依赖。三项为 `propext`、`Classical.choice`、`Quot.sound`。未发现 `sorry`、`admit`、`native_decide` 或自定义公理。

两份冻结清单均与独立重建输出逐字节一致。另以单独保存的声明依赖记录重查唯一性、归属、源码位置和直接依赖，重建的 165 条具名证明全部吻合。排除上游后有 391 条声明、86 条具名证明。`Chart34Exact.rows.json` 的 SHA-256 为 `e7acb7980b0c3aa8a3649461b7d8b33b60fdbeeb49a64782573835e6bde1669c`。
