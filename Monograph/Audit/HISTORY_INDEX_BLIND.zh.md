# 第一章独立复核 · 89 条可实现的因子次数历史

**独立复核通过。** 被审目录为提交 `a62d646c636a1032738ddc2856bcfc2044733435` 的 `Monograph/HistoryIndex`，树对象 `25fbfbdb69fc291d21967406dc1b9810500592c5`。研究基准是 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [32 次分类稿](../../MultiplicationBudget/degree32/classification.md#L15-L47) 和 [原始枚举脚本](../../MultiplicationBudget/degree32/classify.py#L11-L38)。原稿的主问题是分类能贡献内点的图。这里审查的是更细的索引，它保留门的时间顺序和每门的两个实际因子次数，允许冗余门、任意常数和最后一步超过目标次数。原稿的 20 条严格增长路径与五种重复高度只是其中的两部分。

## 一、独立从消去主元枚举

首先按原稿中的倍增与额外步骤推导分类数。再用[独立复算脚本](recompute_history_index.py) 从可用实线性空间的主元次数集合 \(S\) 开始搜索。此搜索不预设额外乘积的位置，也不预设任何连续倍增。初始 \(S=\{0,1\}\)。对每对 \(a\le b\) 属于 \(S\) 的因子度数，分别考虑以下转移。

- \(a=0\) 时乘积已在旧空间，包括零因子。
- 当 \(a>0\) 且 \(a+b\notin S\) 时，首项次数 \(a+b\) 无法由旧空间消掉，只增加这个主元。
- 当 \(a>0\) 且 \(a+b\in S\) 时，减去同主元的适当倍数直到剩余为零或落到缺口。枚举允许冗余，也允许任意尚缺且小于 \(a+b\) 的主元。每次扩张的维数至多增加一。这里可以多列不一定发生的消去结果，保证包括一切真实计算。

剪枝只用当前最大次数和剩余步数的倍增上界。各层访问数为 \(1,3,8,21,48,95,178\)。能读出 32 次主元的终态，五步出现一次，六步出现 152 次。保留每步的有序时间标签和乘积是否增加维数的布尔向量，去重后得到 89 组标签、99 种标签与布尔向量的组合。

反向验证逐条从单项式寄存器构造程序，另尝试把某一步的第二因子由 \(X^b\) 改为 \(X^b+X\)，前提是 \(b>1\) 且 \(X^{a+b}\) 已可用。此时可相减读出 \(X^{a+1}\)。所有后续门需有可用的指定因子单项式，并最终可读出 \(X^{32}\)。对每个标签，实际构造得到的维数变化标志集合，恰好等于前述容许消去的上界搜索给出的集合。这个吻合针对标签及标志，无需假定每条容许消去的中间主元轨迹都能实现。

## 二、交叉核对全部行与重复计数

| 历史种类 | 数量 | 说明 |
|---|---:|---|
| 五次连续倍增 | 1 | 唯一长度为五的历史 |
| 六步严格增长且终点 32 | 20 | 包含三条主路径 |
| 含常数因子的额外一步 | 27 | 可用零或非零常数 |
| 等次数的额外重复 | 15 | 允许延迟到稍后位置 |
| 不等正次数的额外一步 | 20 | 前移后落到十条被排除的严格路径 |
| 超过 32 的末门 | 6 | 新乘积不参与该目标的读出 |

[Insertion](../HistoryIndex/Insertion.lean) 中 `Fits.realize` 给出有序的真实因子列表，常数可任意取值。`insertion_iff` 处理合法插入位置上的可行性。[Exhaust](../HistoryIndex/Exhaust.lean) 的 `cut_extra` 利用首个不增长步骤及原来的前后段，在保持标签的前提下推出五个倍增与一次插入的形式。若末门超过 32，读出已属于此前空间，前五门必须倍增。`admissible_iff` 与 [Enumeration](../HistoryIndex/Enumeration.lean) 的 `index_program_iff` 给出双向刻画，每条可行历史都可以读出同一个见证 \(X^{32}\)。

[Collision](../HistoryIndex/Collision.lean) 对六个插入位置分别有 \(3,6,10,15,21,28\) 种原始选择。共 83 种，转为标签去重得 78 条。五种在相同倍增门之前或之后插入，标签相同。十种早插入的不等正次数已在严格增长表。规范插入逐位置有 \(2,4,7,11,16,28\) 条，共 68 条。加上 20 条严格增长历史与一条五次连续倍增，得到 89 条互异历史。`feasible_card` 和 `five_and_six` 明确计数可实现标签，而无须对实参数的取值计数。

## 三、乘积性质、参数上界和查询

[Redundant](../HistoryIndex/Redundant.lean) 证明常数乘积属于旧空间，第一次倍增后所有至多二次多项式已可读出。若两个因子的正次数不等，则乘积次数严格夹在某个二的幂与其两倍之间，故不属于只经历倍增的旧空间。等次重复时，[Novel](../HistoryIndex/Novel.lean) 用实际旧空间的成员关系刻画新旧两种可能。对于 \(a=b>1\) 的重复，可选 \(X^aX^a\) 产生旧乘积，或选 \(X^a(X^a+X)\)，减去 \(X^{2a}\) 后留下新的 \(X^{a+1}\)。

[Main](../HistoryIndex/Main.lean) 的 `options_correct` 对规范插入给出两个独立存在性标志。68 条中，32 条仅可为旧乘积，10 条有两种实现，26 条仅可增加方向。增加方向是相对插入前的空间而言，末门超出目标时仍属于这一类型。

[Cost](../HistoryIndex/Cost.lean) 和 [Lookup](../HistoryIndex/Lookup.lean) 对常数和超过目标的末门用五步的 25 参数界，对等次重复按对应的重复高度计价。其余正次数插入取原位置上界与前移后严格路径上界中较小者。逐条复算后，20 个不等正次数的规范插入均可直接用前移后的界。

| 参数上界 | 25 | 28 | 30 | 31 | 32 | 33 |
|---|---:|---:|---:|---:|---:|---:|
| 历史数 | 39 | 10 | 10 | 10 | 17 | 3 |

`query_present`、`query_absent` 与 `query_spec` 对任意标签给出查询含义。查无条目表示长度超过六或其恰为 32 次的程序像为空。返回值是有限多项式覆盖的参数上界，33 恰对应有内点的三个主标签。小于 33 的所有条目共用一个非零多项式障碍，关系还延伸到各自的闭包。此表不声称其他每行的最小覆盖维数或某个特定多项式的最低门数。

## 四、复核记录

运行 `python3 -IB Monograph/Audit/recompute_history_index.py`，使用 Python 3.12.14 的标准库、Git 和相邻的[独立严格路径复算](recompute_histories.py)。后者的输入、上界推导和复核见 [Histories 复核记录](HISTORIES_BLIND.zh.md)。索引脚本自行生成全部八列，逐字节比对 `HISTORIES.tsv`。额外在内存中删除一条完整历史、删掉一条双见证历史的一种可行性标志，二者均被拒绝。

| 项目 | SHA-256 |
|---|---|
| `classification.md` | `04ae55fa06e8282ea41bad359e6d5d19c25dffc5f5b427806c0dbc58fdb109be` |
| `classify.py` | `871e3cd4698e562333f2fd056369e21518185a353b1ea1b51fe3f05dbe696fe4` |
| `recompute_histories.py` | `00dbcc914a11582634ddd076838b99cfb27b40cdac97031d5f852d40554bff1f` |
| `recompute_history_index.py` | `179c9d5525040b2ceb526db068104235b721edd7c76432531f9e2e4f201391e8` |
| [检查程序](../HistoryIndex/check.py) | `592c9fd80be255d1f83f5884cf9b8d11a48908101aae991ba67a56bd7ba5e050` |
| [包内单项式枚举脚本](../HistoryIndex/history_index.py) | `6e32b250951adf0ca20441e9629f26595ef73cb6551dd6bc1d06037e2fc497a7` |
| [历史表](../HistoryIndex/HISTORIES.tsv) | `becb1feaa0f1fa3eba1a7bbbb477a1591a841123d1b541a99eb9f268819ce803` |
| [审计清单](../HistoryIndex/AUDIT.json) | `5ede5a0970efe6e8b9ce6925cb69a8362b78da1a329856bd569a3976d21a066b` |
| [声明表](../HistoryIndex/DECLARATIONS.tsv) | `7a5c623b262268650c1dcd27d3e1c328947c318b6f861085c663d18c357ed0a7` |

上游使用同一独立审查中从空目录完整重建的 `Histories`。两次提交中的 `Histories` 树相同，均为 `8b265773159eff134aa8514991a3d12003c39c0f`。下列命令的 `HISTORIES_BUILD` 指向包含 `Histories` 子目录的该次构建根目录。上游 23 个源文件和 69 个对象分片的指纹，在下游复核前后逐一相同。按文件名到 SHA-256 的映射排序后取紧凑 JSON，其 SHA-256 为 `917ebba989ef93ec7341da8214728974d67eccceda18fa4bd3c8d14c1e433b63`。

### 清洁重建

在 `a62d646c636a1032738ddc2856bcfc2044733435` 归档 `Monograph/HistoryIndex`、`Monograph/Histories` 与 `Monograph/Legacy4371`。归档 SHA-256 为 `daa315a1139988a620f107891703d33482eaeddd2d517752bf1342b13ab05068`。对照 Git 对象验证归档内文件。复用独立构建的公共核心，在 `/home/nuodeng/mf25-4371/blind-p1.CcQK1Jdl/core` 建立专用副本。按 `Legacy4371/verify.py` 的核心边界，根目录与 `MatrixCertificates` 下合计 128 个 Lean 源文件，另有四个配置和验证文件。`Connections` 属于独立包，本次没有导入。核心源码及配置的摘要为 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`，384 个 `.olean`、`.olean.private`、`.olean.server` 分片的摘要为 `c2b195898b044ea8186e93cf9440c62109699d918a165c7dbd6856e7a0f3ca8a`。两项均以相对路径到文件 SHA-256 的映射按键排序，以无额外空白的 JSON 再作 SHA-256，重建前后相同。

使用 Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36` 和 mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。`lake-manifest.json` 的 SHA-256 为 `73f3652fd83cfbc77796adecb06d33d43b0cde2ef36cb9beff2ea9d7515b59c4`。以下命令在归档根目录运行，`CORE` 指向上述副本，`d` 用于保存本次输出。只比较冻结清单，不写回。

```bash
export LEAN_NUM_THREADS=1 GIT_OPTIONAL_LOCKS=0
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
core="$CORE"
d=$(mktemp -d)
python3 -B Monograph/HistoryIndex/check.py --core-build "$core" --histories-build "$HISTORIES_BUILD" --replay-lock "$MF25_REPLAY_LOCK" --build-dir "$d/HistoryIndex-build" --report "$d/HistoryIndex.rows.json"
```

在空白证明目录重新编译全部 10 个模块，使用 `--trust=0`、`-DwarningAsError=true`、`-DautoImplicit=false`、`-DrelaxedAutoImplicit=false`，无警告。逐个调用 `leanchecker -v` 按导入重放，重放清单覆盖全部 10 个模块。`#print axioms` 与程序收集的依赖逐名吻合。审计覆盖 213 条本地声明，含 146 个 theorem 条目及编译器生成项。其中 119 条使用三项标准公理，52 条只用 `propext`，8 条只用 `propext` 与 `Quot.sound`，另 34 条无公理依赖。 公理并集为 `propext`、`Classical.choice`、`Quot.sound`。未发现 `sorry`、`admit`、`native_decide` 或自定义公理。

`AUDIT.json` 和 `DECLARATIONS.tsv` 均与冻结版逐字节一致。另从单独保存的逐项依赖记录重查模块归属、声明唯一性、源码位置和直接依赖，独立重建的 63 条具名证明表再次吻合。`HistoryIndex.rows.json` 的 SHA-256 为 `e1ae4780bcc16bc0385e0cbb94ad56667e7ff13e52398b9570ea05f0831aa065`。
