# MF-25 专著续作检查点 · 2026-12-22

## 开工与防冲突

Windows 专用工作树 E:\mf25-monograph-4371，分支 codex/mf25-monograph-4371，从 ef46547192ec4ab98e44eccaa0b099f2951e1455 创建。先查 git status / log，勿覆盖其他代理变更。研究分支单独工作树，只读 Git 对象。用户已明确持续授权仅向 origin 的 refs/heads/codex/mf25-monograph-4371 推送。指定单个普通快进 refspec，禁强推、禁创建 PR、禁写其他分支。原始任务见 [任务要求](TASK.zh.md)。交接压缩包仍缺，未检的候选不记分。

WSL Ubuntu 用户 nuodeng，~/mf25-4371/Lean 是专用编译副本。以 Windows 专用 Git 树为准，核对差异后将改动的源码同步到 WSL。勿覆盖 .lake/packages。第一轮另从空的项目输出目录重建，环境见 [实测记录](FORMALIZATION_STATUS.md)。灾备在 E:\mf25-lean-backups，使用 git bundle verify 验证本地包。Windows 自带 py 启动器的登记路径失效，可以用 Codex primary runtime dependencies 下 python/python.exe 或 WSL python3。

优先级以 [执行顺序](MONOGRAPH_PLAN.md) 为准。先做第一、八章，第二梯队为第十、九、五章，第三梯队为第七章。6、7、8 门的精确值与跨预算推导暂缓。

## 当前成果与下一个引理

1. [P2 分项状态](../StructureCompetition/Lean/Audit/STATUS_SYMMETRIC.md)。有效模型三个预算段的主要结论、实际分量闭像、最少策略数、Schatten 与算子范数、全范数严格差距、可缩性、私有开邻域和唯一典型成本已通过本轮机验。[独立审查](../StructureCompetition/Lean/Audit/REVIEW_EFFECTIVE_1_TO_N.zh.md) 仅复现到 ComponentErrors。完整复核见 [主结果盲审](../StructureCompetition/Lean/Audit/P2_BLIND_FINAL.zh.md)。逐文件结果见 lean-audit.json。
2. 已证明 08-P2-M1、M2，Support、SpectralPadding、SupportLift、StableMenus 分别负责支集压缩、零点一致小谱分解、任意位置递归局部提升、可缩及菜单误差。原始参数在 m<n 和方阵时的双向分类、定向分量、任意 m≥n 的满闭像分量，以及标记线投影的适当商和 m<n 的误差衔接均已机验。
3. P2 主结果完成原稿语义、内核、独立数学审查和独立盲审，已从主入口导出。盲审直接针对 bd25ca5e，其余增量边界见主题记录。P3 §5 分块已真实接入球面与球误差，见 STATUS_BLOCKS。P3 §2 极大闭像、§3 系数邻域统一下界与 §5 分块主结论均有[独立复现](../StructureCompetition/Lean/Audit/P3_BLIND_FINAL.zh.md)。p3coeff-lean.tar 对应 95 个模块、785 项打印和完整项目内重放。P3 其余缺口按盲审列项追踪。第七轮 cubic1b-lean.tar 覆盖 116 模块、929 项显式公理、2,990 个本地常量。全线、立方和三次切分的阈值与单切分距离已机验。第八轮 cubic2-lean.tar 的 SHA-256 为 5b69600379cccd4d356a57ebe7e60fe4c835263d45cb3e341b71be129db83e5c，139 模块、1,077 项打印、3,269 个本地常量及 139 项重放。§2 有限优化、紧集上的扩展值最小性、零高度极限、临界容差穷尽见专题记录，独立复现见 CUBIC_BLIND。第九轮 spacing-lean.tar 对应 164 模块、1,241 个显式目标、3,915 个本地常量。已完成贪心、受限最小化、二分和比较次数，及网格极限分布与反例，详见 ALGORITHM 和 SPACING 记录。第十轮 chapter8b-lean.tar 对应 191 个模块、1,416 个显式目标、4,447 个本地常量，含有理输入精确求解、Bottleneck 和 Profiles。第十一轮 chapter8c-lean.tar 已将 EdgeProblem 的间隙值接回 W，完成固定高度相变、计数分布、有限零误差区与常数极限。下一步接通临界尺度的有限边极限和最优分布。第十二轮临界相变 219 模块首次已过严格编译和公理扫描，重放与另一大任务同峰时内存耗尽，正在以每批 12 个模块分进程调用发行版 LeanChecker 复跑。专用树新增文件不能冒充已提交结果。
4. [历史 ABC](ABC/README.md) 已迁移 4 个历史文件，另有 3 个新模块。不得把修订稿有序 B 偶性登记为无条件结论。[第六章](Lean/LocalConvexity.lean) 仅条件推理。已核对研究线到 4a388239b340fae0a4715a08c4b71aff4461a71d，十次增量见 [独立清单](RESEARCH_DELTA.zh.md)。固定四树索引不随研究线漂移。
5. 审计生成器 verify.py 给 P2 新模块默认使用 StructureCompetition.RankOneAtom，若改命名空间须更新生成器。新模块应导入上一阶段所需文件，再由 StructureCompetition/Symmetric.lean 统一导出。新分支声明也须增补生成器并核对总根导出。不写入研究分支。按 [十章计划](MONOGRAPH_PLAN.md) 在 P2 后继续。不用文件数量估算完成率。
6. Legacy4371 第三批完成原七出口依赖和定量补证。核心 128 模块、4,086 个常量。Connections 18 模块、456 个常量，包含共享 LocalConvexity 原件。真实模型已覆盖 0 至 5 的 d=D，D(6)=32，d(6) 二分。局部凸性条件等价余七门 42、43、45 至 46 与八门 55、57 至 61 的五项几何输入，未证缺口传递。核心第三关范围见 [补审](Audit/FOUNDATIONS_EXTENDED_REFEREE.zh.md)。[Refinements](Refinements/README.zh.md) 已按文稿原数值补完两套 33 维闭立方，12 模块、241 个常量和 95 条具名证明通过，[独立复现已通过](Audit/REFINEMENTS_BLIND.zh.md)。[Minors](Minors/README.zh.md) 已把 48、30、59 接回系数坐标，8 模块、782 项打印和重放通过。[Histories](Histories/README.zh.md) 的逐标签分类 23 模块、[Extensions](Extensions/README.zh.md) 的射线与查询 8 模块、[EvenAnchor](EvenAnchor/README.zh.md) 的原稿 16 阶子式及五乘法程序 8 模块均已通过机验和重放。[HistoryIndex](HistoryIndex/README.zh.md) 给出 89 行，10 模块机验重放，另有 2,414 次实际因子交叉检查。Taylor32 正在核对原稿明列常数和实矩阵通用解释。第八章 8b 的 136 模块独立盲审见 GRID_ARITHMETIC_BLIND，8d4 与 8e 两批各自从空目录分批重放。
