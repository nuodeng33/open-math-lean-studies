# MAIS 发行与 Lean 工程审计

核验日期为 2026 年 12 月 11 日（北京时间）。这次审计同时覆盖 Zenodo 已发行文件、GitHub 固定投稿版本、主研究分支和暂停期间尚未提交的 O45/O51 证明。各自的证据使用各自的提交与工具链。

## 发行判定

| 论文 | v1 审计结果 | v2 建议 |
| --- | --- | --- |
| Clipped Projections · O48、O49 | 四个归档 Lean 模块通过复跑。O48 的原始两个子问题均有实际目标上的 Lean 证明。更强的满秩例子和 O49 的其余分类由论文承担。独立稿件和 ZIP 有已记录的披露措辞差异。 | 暂无数学勘误需要。需要统一稿件字节或有新增结果时再发。 |
| Weight Decay · O52、O57 | 三个归档 Lean 模块通过复跑。临界判据与具体组合证书已核对。论文仍有经典证明范围，独立稿件和 ZIP 有同类披露差异。 | 暂无数学勘误需要。统一归档时与新增证据一起评估。 |
| Normalized Logits · O5 | 32 个默认模块与独立内核检查点均复跑通过。检查点复核 30 个结构结论。完整轨迹收敛与若干渐近步骤仍由手证承担。 | 当前文件一致。等到数学结论或形式化范围有实质变化再发。 |

九份正式下载附件的校验值、真实固定提交、精确 Lean 声明和复现日志的范围见 [发行审计](RELEASES.md)。A4/A5 的稿件差异已在 [公开版本历史](https://github.com/nuodeng33/open-math-lean-studies/blob/1ec26409a946cbd070d0e712930f9d395a9a957e/NeuralNetworkResearch/release/STATUS.md) 记载，数学正文一致。

## 分支和未发表证明

| 层次 | 核验点 | 用途 |
| --- | --- | --- |
| 公开索引 | `main` 于 `1ec26409` | 公开 PDF、LaTeX、复现 ZIP、哈希、DOI 与候选稿导航。该快照无展开的神经网络 Lean 目录。 |
| 持续研究 | `research/mais-neural-network-math` 于 `484f198` | 展开的 A4/A5/O5 和 O4 研究，作为本次开发重构基线。 |
| O45/O51 投稿 | `codex/mais-o45-o51-solutions` 于 `19f0533` | 两篇固定 PDF 与投稿时的 Lean 范围。Zenodo 没有核实到对应记录，main 将两篇列在候选解一栏。 |
| O45/O51 独立推导 | `research/o45-o51-evidence-chatgpt` 于 `6d21d76` | 推导、精确回放与限时求解器记录。原样保留。 |
| 暂停时的 Lean 新增证明 | 本地 `codex/mais-o45-o51-formal-audit` 于 `7c49b39` | 由 `19f0533` 加上述工作树中的六个新模块形成。仅在审计副本修补 O51 的分母正性与一处 tactic；两份未提交的稿件保留在原工作树。 |

[公开论文索引](https://github.com/nuodeng33/open-math-lean-studies/blob/1ec26409a946cbd070d0e712930f9d395a9a957e/NeuralNetworkResearch/papers/README.md) · [O45 投稿](https://github.com/Math-for-AI-Safety/MAIS/issues/62#issuecomment-7594020159) · [O51 投稿](https://github.com/Math-for-AI-Safety/MAIS/issues/65#issuecomment-7594021318)

在暂停工作副本中运行七个目标 `MAISO45 MAISO45Kernel MAISO45Transfer MAISO51Moments MAISO51Sign MAISO51Candidates MAISO51Phase`。Lake 成功结束，47 项声明的审核只出现 `propext`、`Classical.choice`、`Quot.sound`。

- **O45** 的 `MAIS.O45Transfer.overcomplete_transfer_witness` 已把原题第二问接到实际训练和字典学习目标，两类训练最优解都存在，并具备各自的恢复量词。第一问已机检条件扇区积分和参考三角形单项式公式。构造所有扇区、一般裁剪多边形积分与量词消去仍需论文证明。
- **O51** 已机检全局异号定理、两种精确矩、32 个裁剪区的涵盖性，以及 `MAIS.O51Phase.mixed_global_has_polynomial_candidate` 对实际混合全局最优解的候选覆盖。候选根有限、完整临界面选根和应用到原模型的无条件临界极限仍需论文证明。
- `19f0533` 的 PDF 与公开描述仍指向投稿时的验证范围。审计分支的 Lean 文件单独版本化。尚未与开发重构分支合并，也尚未重编两个暂停的稿件。

## 开发 Lean 工程

本次保留 `.lean` 文件的导入名和现有公开定理。将共同的 ReLU 和稀疏均匀概率事实抽到两个基础模块，让 O49 和 O51 可以直接使用所需概率定理。O5 的线性投影和平方范数导数共用 Energy 内的实现。`RadialFlow.dot_coordinates` 与 `RadialFlow.hasDerivAt_normSq` 保留兼容声明；FaceOperator 直接使用 Energy 中的恒等式。点上的零门与有限掩码的子空间共用 `gateEquationPlane`，两种谓词和公开接口各自保留。

Lake 的五个默认目标按实际使用分为 `MAISModels`、`MAISA4`、`MAISA5`、`MAISO5` 和独立的 `MAISO92`。O5 的证明文件仍单独导入，保留径向增长、零点终态、角速度与面算子等独立用途。逐项对应的直接导入和调整理由见 [依赖审计](DEPENDENCIES.md)。

### 前后依赖

| 项目 | 基线 `484f198` | 审计开发分支 |
| --- | --- | --- |
| 展开 Lean 文件 | 44 | 46（增加两个基础文件） |
| Lake 库 | 43 | 5 |
| 项目内直接导入边 | 72 | 75（计新增基础模块） |
| `MAISPhaseSymmetry` 直接项目导入 | `MAISAlignmentFrontier` | `MAISReLU` 与 `MAISSparseUniform` |
| `MAISExtraStorage` 直接项目导入 | `MAISAlignmentFrontier` | `MAISClipping` 与 `MAISSparseUniform` |
| `MAISSelectionFaceOperator` 直接项目导入 | Energy、FaceTaylor、RadialFlow | Energy、FaceTaylor |
| 默认构建之外 | `O5KernelCheckpoint` 单独运行 | 同前 |

基线和重构分支在同一套固定 Lean 4.24.0 与 mathlib 上均通过默认 Lake 构建。前后 317 个公理审计声明名和公理集合逐项一致，只有三个标准公理。两处既有 lint 提示也一致。开发分支另以零信任模式重跑 O5KernelCheckpoint.lean，30 项公理集合与公开 v1 归档逐项一致。九个本机依赖提交均与 lake-manifest.json 一致。缓存状态和并发负载不同，本轮没有把两个耗时当作性能基准。

## 之后如何发行

- 研究源留在各研究分支。每次评审引用明确提交，原有数学问题可独立推进。空的或尚未通过验证的阶段留在开发分支。
- 每篇稿件固定两个版本标识。证明提交确定 Lean 和程序文本，发行提交确定实际上传的 PDF、TeX、ZIP 及 SHA-256。`main` 的论文索引指向版本 DOI 和发行记录。Zenodo 上传后用公开附件重算哈希，与发行提交逐一核对。
- 新复现 ZIP 只收入该稿的传递 Lean 导入闭包、必要 Python 脚本及数据、固定 `lean-toolchain` / `lake-manifest.json`、定理对应表与回放命令、校验清单和归档变换记录。Linux 与 Windows 缓存、临时文件、其他论文的完整工程留在归档之外。O5 等需要额外内核检查的稿件写明 `lean --trust=0` 的入口和核验边界。
- 既有 A4/A5 打包器和 `PROVENANCE.json` 继续复用。新版发行前要求独立 PDF/TeX 与 ZIP 内版本相同，有意保留不同字节时在清单记录来源与理由。现有 v1 的已记载差异与发布哈希不作改写。

## 保留的工作

O48 的 Fin 7 特例与一般网络的逐点坐标对应已核对。若迁移局部最优性，还需要有限乘积拓扑下的参数同胚和总体损失相等的 Lean 桥，当前独立证明均保留。`Plane`/`dot` 在固定 O45 审计分支仍与 Coherence 重复。开发基线上只有 Coherence 的这一接口，待 O45 合流时按同一定义替换即可。O5 动力学的其余模块有不同数学责任，保留现有证据。O4、MF-25 和 A01 的工作树与发行文件不在本次修改范围内。
