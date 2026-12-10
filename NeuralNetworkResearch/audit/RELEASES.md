# 三篇 MAIS 预印本的发布物与 Lean 证据审计

核验日期为 2026 年 12 月 11 日（北京时间）。三条 Zenodo 记录均公开，`/versions` 各自只列出一个 `v1`，DataCite 均为 `findable`，并指向各自的系列 DOI。重新下载了九份正式附件，逐一计算的字节数和 MD5 全部与 Zenodo API 一致。相同的附件清单也见于 `/files` 和绕开缓存的记录请求。两条 A4/A5 记录的独立稿件与复现包内稿件有一处已记载的 AI 披露差异。O5 的附件、附带稿件与发布存档逐字节一致。[A4 记录 API](https://zenodo.org/api/records/25040600) · [A5 记录 API](https://zenodo.org/api/records/25040669) · [O5 记录 API](https://zenodo.org/api/records/25053990)

## 发布文件、版本与来源

| 论文 | 正式版本 DOI | 系列 DOI | Zenodo 所指证明提交 | 已核对的发布存档 |
| --- | --- | --- | --- | --- |
| Clipped projections in bottleneck ReLU reconstruction | [25040600](https://doi.org/10.5281/zenodo.25040600) | [25040599](https://doi.org/10.5281/zenodo.25040599) | [39e6318](https://github.com/nuodeng33/open-math-lean-studies/commit/39e63183002f2785f005470cc74b92be34d5e07b) | [5ae7ec8](https://github.com/nuodeng33/open-math-lean-studies/tree/5ae7ec82207dc7e68d086d2a504a06905e61258a/NeuralNetworkResearch/release/clipped-projections) |
| Weight decay and selection of accurate ReLU circuits on finite multiplication tables | [25040669](https://doi.org/10.5281/zenodo.25040669) | [25040668](https://doi.org/10.5281/zenodo.25040668) | [39e6318](https://github.com/nuodeng33/open-math-lean-studies/commit/39e63183002f2785f005470cc74b92be34d5e07b) | [5ae7ec8](https://github.com/nuodeng33/open-math-lean-studies/tree/5ae7ec82207dc7e68d086d2a504a06905e61258a/NeuralNetworkResearch/release/group-decay) |
| Normalized logits and representation selection on finite multiplication tables | [25053990](https://doi.org/10.5281/zenodo.25053990) | [25053989](https://doi.org/10.5281/zenodo.25053989) | [3a4ce09](https://github.com/nuodeng33/open-math-lean-studies/commit/3a4ce09acae2f98884dff7d4fa407751348d39b0) | [ea7761e](https://github.com/nuodeng33/open-math-lean-studies/tree/ea7761e/NeuralNetworkResearch/release/o5-selection-law) |

GitHub 提交 API 对两个证明提交均返回 HTTP 200，提交 SHA 和 tree SHA 均与本地 Git 对象相同。从归档下载件解出的 Lean 源码和随包核验日志与相应固定提交的 blob 相同，计 A4 四个 Lean 文件、A5 三个、O5 三十三个。A4/A5 归档的项目说明、打包用 Lake 目标等有 `PROVENANCE.json` 记载的调整。三份 ZIP 均通过 CRC 检验，内部 `SHA256SUMS` 覆盖清单本身以外的全部文件并全部通过，分别为 30、33、54 项。项目以作者名下的 CC BY 4.0 预印本公开。[A4/A5 发布历史](https://github.com/nuodeng33/open-math-lean-studies/blob/03766ee/NeuralNetworkResearch/release/STATUS.md) · [O5 发布目录](https://github.com/nuodeng33/open-math-lean-studies/tree/ea7761e/NeuralNetworkResearch/release/o5-selection-law)

### 实际下载文件的校验值

| 文件 | 字节 | MD5 | SHA-256 |
| --- | ---: | --- | --- |
| `clipped-projections.pdf` | 116234 | `9623a87052c6a133ad0fe24349498bc1` | `5823676f151f4c3c8f2ad1a29b1dd3fc0b3c4a4229ffc99bb725e81f504467b4` |
| `clipped-projections.tex` | 30116 | `21177c6248d43ba4dd6510989ea4da5b` | `40642adb5494205a4d69448ab19ef2d3c00413f1c5e83ed841054ca564614960` |
| `clipped-projections-reproduction.zip` | 305964 | `e2d376878851e0a331cab2469982455a` | `6c4a86b4d58970884385a78ad7dbe1f96f818df58bf923079c4e0cd3db7bdb96` |
| `group-decay.pdf` | 137846 | `6ad344d97c40033313630d53093ada6b` | `0c83609305b943d94a79f0e04dfb748b1b291aca84329a0c235c7d678e9b6de8` |
| `group-decay.tex` | 44893 | `f481b04790199ec9f268e0a8c6019c66` | `832347b6858c757483327de6fe18aacd5f6600527d428cccb05a2080292768e9` |
| `group-decay-reproduction.zip` | 435025 | `a5ef2e94c62941744c8aaa10fbc0ea71` | `a3898a707c8927714abf1c72ce2101f195482b1a89706ef3d40feab4fdf08914` |
| `o5-selection-law.pdf` | 116431 | `89797ae3edd15d980e70e4381a035188` | `41ef5c48c4faf2d31d69f11f1d630161b99f4ee140da821f4587af9bb7ec2b0b` |
| `o5-selection-law.tex` | 32845 | `555847c8f1774dcf1235508f3f947813` | `41e2c80a6640c6ad7b696e643e36ceec1bccf430ec0cce7ba348890fad7325bc` |
| `o5-selection-law-reproduction.zip` | 299537 | `8993254fb5951ee132e1fb0ca7641489` | `204ce12a0217a31fef3ad78339919f2256eaa375193647a2cbfbd348f832a5f6` |

### A4 和 A5 的两套稿件

这两篇各三份正式附件都与更正存档 `5ae7ec82207dc7e68d086d2a504a06905e61258a` 一致。ZIP 还与初次发布存档 `e1f38dfd285fe6b5319db84383d3c20f8384ad5a` 一致。它们的独立 PDF/TeX 在原 v1 DOI 下于 12 月 10 日做了措辞更正，ZIP 仍包含初次稿件。较早的 `published-check` 缓存也是初次稿件，不能代替当前的独立公开 PDF/TeX。A4 第 277 行、A5 第 629 行各替换一句 AI 贡献说明，独立稿采用探索、写作和核验代码开发的协助表述，归档稿与 Zenodo 描述明确写了发展和检查论证、起草稿件以及编写和运行代码。TeX 的其余行完全相同。PDF 相比分别为 9 对 9 页和 12 对 12 页，归一化提取文本只在各末页变化，差异为同一披露句和排版断词。PDF 抽取工具对 CFF 数学字体有解码警告，因此数学正文相同性的主要证据是 TeX 全文逐行差分。[已公开的更正记录](https://github.com/nuodeng33/open-math-lean-studies/blob/03766ee/NeuralNetworkResearch/release/STATUS.md)

| ZIP 内初次稿件 | 字节 | MD5 | SHA-256 |
| --- | ---: | --- | --- |
| A4 PDF | 116279 | `c18432502d38c1ffbf511b5a4fd94172` | `015bb7d529a105d69ff52fd1e16343006cb43eb1944345f58342540d2642f4a7` |
| A4 TeX | 30146 | `cf09a7590bea2def09e679882dfa9e0c` | `732cf71a4699af235af248f9970fca87ef8930dae123df504277662f2f4bb8a0` |
| A5 PDF | 137877 | `aab7efdc70b1589a64d237a056c77bdb` | `4da8e32633071fd853907354e50b1fbe6520de8ef4addc9572fe321a1a0ac84f` |
| A5 TeX | 44923 | `9deb02341888f8b26cfcd501836dd0a4` | `9e23028b359ffee49a4f2c0227b8041ab7dfab18324de4d79f11f47fe94d595d` |

## A4 · O48 和 O49

- **论文结论。** O48 对无绑定的稀疏 ReLU 重建给出零杂质阈值。瓶颈宽度至少二时，完全对齐处有严格右跳，宽度一在 `S>3/7` 时也有严格右跳。第二问展示有不同对齐程度而重建损失相等的局部极小值。O49 在绑定、列稀疏度一的条件下严格改进两种校准成本，另给出对径成对模型的精确约化、高稀疏度时 `m=2n` 的全局最优和一维恢复约束结果。一般参数的最优值和通用恢复前沿仍超出该稿范围。[正式稿](https://zenodo.org/records/25040600/files/clipped-projections.pdf?download=1) · [O48 原题](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O48.md) · [O49 原题](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O49.md)
- **Lean 范围。** `MAIS.AlignmentFrontier.o48_part1`、`MAIS.AlignmentFrontier.frontier_strict`、`MAIS.Alignment.o48_part2`、`MAIS.Alignment.o48_part2_witnesses` 和 `MAIS.o49_block_witness` 分别对齐原两问、等损失见证和两种校准成本的严格比较。O48(2) 的 Lean 见证固定 \((m,k,S)=(2,1,1/2)\)，对齐为 \(1\) 和 \(1/2\)，常量预测器在两个邻域中的共同损失为 \(5/24\)。更强的全秩构造与右跳性质由手稿另证。`MAIS.o49_block_witness` 的终点是成对和剩余特征成本的显式不等式，完整网络拼装、全局平衡配对及恢复比较在经典论证中。随包四份日志共 25 条公理报告，仅出现 `propext`、`Classical.choice`、`Quot.sound`。部分早期日志的行尾混合工作副本哈希与存档 blob 不同，归档的 `PROVENANCE.json` 已明确记载。存档代码与固定提交一致。[原始归档](https://zenodo.org/records/25040600/files/clipped-projections-reproduction.zip?download=1)
- **v2 建议。** 现有数学结论和公开更正记录足以保留 v1。若要让每个 DOI 下可直接下载的稿件与复现包含稿完全一致，可发一份范围很小的 v2，由同一提交和同一 TeX 生成外部 PDF、TeX 及 ZIP 内副本，并在版本说明明示披露同步及数学正文的比较结果。科学更新可单列 Lean 新覆盖的结论，例如真正核验配对全局最优时再更新该节状态。无需把 O45/O51 并入这份 preprint 的版本。

## A5 · O52、O57 和相关有限群例子

- **论文结论。** 静态阈值由非平凡有限群的单神经元最大比率给出，正阈值处及以上零是唯一全局最小值，正次临界存在非零全局最小值。临界动力学给出参数范数 \(O((1+t)^{-1/2})\) 的上界。对恰有一个指数二子群的群，论文在临界及以上给出两件全时选集事件。对 \(S_5\)，两个宽度 128 的全活跃网络在 \(\lambda=5265/(84938\cdot120\sqrt2)\) 各有开放吸引邻域，在全部 14,400 个输入对上严格正确，最后键集分别为 \(\{\mathrm{std}\}\) 和 \(\{\mathrm{sgn},\mathrm{std}\}\)。在第二个衰减值的两个例子只给出并列最高分。固定正衰减时充分大的奇阶循环群上参数趋零，O52 的相对频谱计数仍需要分析消失中的 logits，增长素数族的频率计数规律仍开放。[正式稿](https://zenodo.org/records/25040669/files/group-decay.pdf?download=1) · [O52 原题](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O52.md) · [O57 原题](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O57.md)
- **Lean 范围。** `MAIS.Decay.decayObjective_exact_threshold`、`decayObjective_exact_threshold_unique`、`decayObjective_subcritical_minimizer`、`decayThreshold_eq_universal_of_index_two` 验证静态定理。`MAIS.CosetSelection.five_relu_logits`、`four_parity_relu_logits`、`s5_circuit_margins`、`s5_width128_circuits`、`s5_common_decay_classification` 验证具体分数、宽度、激活、分类间隔和共同衰减所用常数与等式。吸引邻域和谱选择的动力学证明仍是手稿中的经典论证。随包三份日志共 45 条公理报告，只有三项标准基础。[原始归档](https://zenodo.org/records/25040669/files/group-decay-reproduction.zip?download=1)
- **v2 建议。** 可与 A4 同批做披露及外部/内部稿件同步，理由是降低复现引用摩擦。科学上的 v2 应把静态阈值、有限 \(S_5\) 例子和增长素数律作为三条独立主张，并明确新增的形式化目标。既有有限例子与算术检查不构成对增长素数律的结论。

## O5 · 有限乘法表上的归一化选择律

- **论文结论。** 经典证明处理原模型的二次和 ReLU 激活。对 ReLU，先固定一个可测的完整 Clarke 轨道选择，排除至多可数的阈值后得到极限键集分布。对非平凡群，在足够小的通用阈值下该分布不是点质量。对指定的 \(SL_2(\mathbb F_{512})\)、宽度一、衰减和高斯尺度都取一、阈值 \(1/200\) 的例子，键集恒空。这个具体例子由静态上界 \(\sqrt{2}/511<1/200\) 强制得到。竞争且可检出的谱类之间的概率仍未算出。[正式稿](https://zenodo.org/records/25053990/files/o5-selection-law.pdf?download=1) · [O5 原题](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O5.md)
- **Lean 范围。** 随包 `O5KernelCheckpoint.lean` 用 `lean --trust=0`，归档日志记录退出码 0，列出 30 个声明和三项标准公理。`MAIS.SelectionLaw.exists_countable_threshold_exception` 以可测性和权重逐点收敛为输入。`MAIS.SelectionGaussianSupport.iidGaussian_limit_law_bounds_of_orthant_ball` 还以空集和非空集的全时轨道事件为输入。`MAIS.SelectionCutoff.widthOne_empty_keySet` 验证正交和阶数假设下的空键集上界，具体群表示及其与原概率模型的连接仍需经典论证。其余如 `MAIS.SelectionRadial.clarke_apply_radial`、`MAIS.SelectionFace.clarke_apply_tangent`、`MAIS.SelectionFiniteDescent.endpoint_of_certified_extraction` 与 `MAIS.SelectionCriticalLimit.critical_of_cluster_of_integral_velocity` 验证实际 Clarke 分析和若干有条件的渐近引理。完整极限选择律依赖论文经典证明，特别是轨道收敛、指数模态的构造、共振情形和 Łojasiewicz 连接。[核验证书范围](https://github.com/nuodeng33/open-math-lean-studies/blob/3a4ce09acae2f98884dff7d4fa407751348d39b0/NeuralNetworkResearch/Formal/O5-KERNEL-SCOPE.md) · [公开的历史公理报告](https://github.com/nuodeng33/open-math-lean-studies/blob/3a4ce09acae2f98884dff7d4fa407751348d39b0/NeuralNetworkResearch/Formal/verification-o5-kernel-checkpoint.txt) · [正式归档](https://zenodo.org/records/25053990/files/o5-selection-law-reproduction.zip?download=1)
- **v2 建议。** 当前 v1 的归档、证据与主张范围一致，无包件更正需要。若完成原轨道到现有条件引理的桥接，或算出有竞争的可检出谱类概率，再考虑研究性 v2。

## 本次复跑和边界

从实际下载 ZIP 的独立解压件重跑了六个 Python 入口，全部退出 0。A4 运行 `verify_static.py` 与 `MAIS-O49/verify_pair.py`。A5 运行 `papers/group-decay/verify.py` 和两个位置的 `verify_task_improving_selection.py`。O5 运行 `reproduce/python/verify_a5_audit.py`。这些测试覆盖了归档声明的精确算术及有限例子。

直接复跑 Lean 采用临时编译目录、Lean 4.24.0、Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` 和与每份归档 `lake-manifest.json` 相同的本机依赖提交。A4 四个模块和 A5 三个模块均以退出码 0 重建，并进一步运行独立的 `--trust=0` 导入核验。O5 三十二个归档源码模块也以退出码 0 重建，随后重新执行 `lean --trust=0 O5KernelCheckpoint.lean`，退出码 0。A4 的 25 条、A5 的 45 条和 O5 的 30 条检查点公理报告均与包内历史日志逐声明一致，只用 `propext`、`Classical.choice`、`Quot.sound`。复跑验证了归档声明及其明确假设。评审接受状态以 MAIS 的相关记录为准。
