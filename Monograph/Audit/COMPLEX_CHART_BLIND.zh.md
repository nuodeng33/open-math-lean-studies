# 第一章独立复核 · 四个 32 次系数图的共同复主开集

**独立复核通过。** 受审目录为提交 `556ed583d005819bf5179087c9dfa10413f962e7` 下的 `Monograph/ComplexChart`，树对象 `0bb86e4f3f5dd45bbe89911267dbc97c01b681d0`。基准是 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [32 次雅可比说明](../../MultiplicationBudget/README.md#L174-L176) 和 [32 次分类稿](../../MultiplicationBudget/degree32/classification.md#L49-L61)。

## 一、从研究稿独立推导的目标

先固定实结论的强度。34 权重图只需用固定第 29 号权重为 5、前后其余 33 个权重可动的切片。三张 35 权重图分别取次数历史中 \(16,20,24\) 的倒数第二个主元。四个实系数像各含一个非空实开球。它们的实开球不必相交。

设 \(P\) 是相应复系数图，若一个复多项式 \(H\) 满足 \(H(P(x))=0\)，则 \(H\) 在实系数球上为零。一个小开长方体包含于球内。依次固定其他坐标，利用一元多项式在无穷集上消失只能为零，可知 \(H=0\)。因此每个复图的坐标环映射都单射。这里只用实开球在代数意义下的稠密性。

有限型多项式映射的像可构造，且在单射条件下包含泛点。取含泛点的一个局部闭片，其闭条件全部恒成立，故像中含某个非空主开集。对这个主开集中的复点，还需把素理想原像提升到复参数点。可取含相应素理想的极大理想，借代数闭性写成点理想，逐坐标得到复原像。

将四个主开集的定义多项式与第 32 次系数变量相乘。因系数多项式环无零因子，乘积仍非零。非消失集在通常的复拓扑中稠密，同样可以在复开球内取坐标圆盘的笛卡尔积，逐变量证明。每个被选中的系数向量都有四种实际实现，目标次数正好为 32。四个图各自的输入权重可以不同。

## 二、与 Lean 中的对象和量词比对

- [Principal](../ComplexChart/Principal.lean) 的 `spectrum_open` 确实从含泛点的可构造片取得非零多项式。`finite_presentation` 用了源和目标变量都有限。`lift_point` 逐项检查 \(X_i-y_i\) 代入参数图后属于选取的极大理想。在 [Common](../ComplexChart/Common.lean) 中，`pointwise_constructible` 对点集给出整个可构造集的拉回等式。
- [Dominance](../ComplexChart/Dominance.lean) 的 `real_open_injective` 使用实嵌入后各坐标的无穷集。`dense_principal` 单独证明复拓扑稠密。`dense_exact_outputs` 还乘上最高坐标变量，避免让次数下降的点充当同次逼近。
- [Circuit](../ComplexChart/Circuit.lean) 的 `wire_computes` 在任意域上从 \(1,X\) 逐门生成。取并扩大的线性空间在每一步都保留此前寄存器。复数情形 `wire_degree` 用和取最大、积取和来给次数上界，三张图的最高上界均为 32。因而给定全部 33 个系数就确定了整条多项式。
- [Specialize](../ComplexChart/Specialize.lean) 的 `specialize` 同时处理符号权重和单变量 \(X\) 的系数。`real_specialize` 检查实参数嵌入复数后得到同一系数向量。[Weights](../ComplexChart/Weights.lean) 先用实证书的列序给出仿射参数，再把原始图补零并排列到 `product20`。`fixed29` 对任意复参数都成立。原图的实局部数据另见[独立整数复算](CHART34_EXACT_BLIND.zh.md)。
- `common_principal` 和 `common_dense` 给出可同时实现的集合。`actual_circuit` 把扩展后的图退回原 34 权重电路。`same_degree_with_fixed_slot` 对任意 32 次复多项式和任意正容差，给出同次、六门可计算且满足固定权重条件的近似，并保证同一系数向量属于其余三图的精确像。

本次确认的是复数上的同次稠密性。推论不包含所有复点恰可实现，也不包含全实系数空间的稠密性。实开球之外的实解问题需另行处理。

## 三、输入指纹

| 文件 | SHA-256 |
|---|---|
| `MultiplicationBudget/README.md` | `45026114ddab4828187bb4646d89a28c6956101a5de06c5f2361eab2114906cd` |
| `degree32/classification.md` | `04ae55fa06e8282ea41bad359e6d5d19c25dffc5f5b427806c0dbc58fdb109be` |
| [检查程序](../ComplexChart/check.py) | `c536c568e4b907e9060d8f25ccf6cc4f2207a3d7b89f67031234d1b68acd09fd` |
| [公共包检查程序](../verify_package.py) | `cfa69953ae9ff097e8a5b1a554ccb7d600c2108a5a9291d78938f9bd61ee15d3` |
| [审计清单](../ComplexChart/AUDIT.json) | `ad0299989f919cfd6901edfac09089cf3c9fbbd4a2accb7f6d6adf5dcaf3559c` |
| [声明表](../ComplexChart/DECLARATIONS.tsv) | `4881fc808cbf8d833cce597a9cf27b17ec59274c380a9ccf11f7dc74805808f5` |

### 清洁重建

独立冻结的 7 个 Lean 源文件、两份清单和两个检查程序合计 11 个文件，归档 SHA-256 为 `b8fe0597263bf728a411ac2cceafccdef873bda4f33bf391a38e1bf6d9766f38`。逐一核对 `556ed583d005819bf5179087c9dfa10413f962e7` 中的相应对象。所需上游 `Extensions` 与 `Legacy4371` 分别取自独立归档的 `1751021eb809241104698ed18dc1e690f37560d5`。与被审提交的树对象相同，分别为 `295c18bf747371cf13a5866599eb130a578932c8` 与 `7adeaab96b2b309a7cd7da74acf60d208a0df6de`。复用独立构建的公共核心，在 `/home/nuodeng/mf25-4371/blind-p1.CcQK1Jdl/core` 建立专用副本。按 `Legacy4371/verify.py` 的核心边界，根目录与 `MatrixCertificates` 下合计 128 个 Lean 源文件，另有四个配置和验证文件。`Connections` 属于独立包，本次没有导入。核心源码及配置的摘要为 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`，384 个 `.olean`、`.olean.private`、`.olean.server` 分片的摘要为 `c2b195898b044ea8186e93cf9440c62109699d918a165c7dbd6856e7a0f3ca8a`。两项均以相对路径到文件 SHA-256 的映射按键排序，以无额外空白的 JSON 再作 SHA-256，重建前后相同。

使用 Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36` 和 mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。`lake-manifest.json` 的 SHA-256 为 `73f3652fd83cfbc77796adecb06d33d43b0cde2ef36cb9beff2ea9d7515b59c4`。以下命令在归档根目录运行，`CORE` 指向上述副本，`d` 用于保存本次输出。只比较冻结清单，不写回。

```bash
export LEAN_NUM_THREADS=1 GIT_OPTIONAL_LOCKS=0
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
core="$CORE"
d=$(mktemp -d)
python3 -B Monograph/ComplexChart/check.py --core-build "$core" --replay-lock "$MF25_REPLAY_LOCK" --build-dir "$d/ComplexChart-build" --report "$d/ComplexChart.rows.json"
```

从空证明目录开始，先重建并逐项重放 4 个 `Extensions` 模块，再严格编译和重放 7 个 `ComplexChart` 模块。编译选项为 `--trust=0`、`-DwarningAsError=true`、`-DautoImplicit=false`、`-DrelaxedAutoImplicit=false`，无警告。所有模块均以 `leanchecker -v` 按导入重放。新包 124 条声明全部核对 `#print axioms`，含 69 个 theorem 条目。87 条依赖标准三项，11 条仅用 `propext`，1 条仅用 `propext` 与 `Quot.sound`，25 条无公理依赖。公理并集仅 `propext`、`Classical.choice`、`Quot.sound`。未发现 `sorry`、`admit`、`native_decide` 或自定义公理。

冻结版 `AUDIT.json` 和 `DECLARATIONS.tsv` 与重建结果逐字节一致。另基于逐项依赖记录独立检查模块归属、行号、名称和直接依赖，重新构造的 39 条具名证明行全部吻合。`ComplexChart.rows.json` 的 SHA-256 为 `d6b2150e05fcbeccb2d101a3ffb5e6e10265e0700dd43c5ce5eb69312fdcd42d`。
