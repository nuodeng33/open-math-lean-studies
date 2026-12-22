# MF-25 专著续作检查点 · 2026-12-22

## 开工与防冲突

Windows 专用工作树 E:\mf25-monograph-4371，分支 codex/mf25-monograph-4371，从 ef46547192ec4ab98e44eccaa0b099f2951e1455 创建。先查 git status / log，勿覆盖其他代理变更。研究分支单独工作树，只读 Git 对象。未获明确远端写入授权前只在本地提交。原始任务见 [任务要求](TASK.zh.md)。交接压缩包仍缺，未检的候选不记分。

WSL Ubuntu 用户 nuodeng，~/mf25-4371/Lean 是专用编译副本。以 Windows 专用 Git 树为准，核对差异后将改动的源码同步到 WSL。勿覆盖 .lake/packages。第一轮另从空的项目输出目录重建，环境见 [实测记录](FORMALIZATION_STATUS.md)。灾备在 E:\mf25-lean-backups，使用 git bundle verify 验证本地包。Windows 自带 py 启动器的登记路径失效，可以用 Codex primary runtime dependencies 下 python/python.exe 或 WSL python3。

## 当前成果与下一个引理

1. [P2 分项状态](../StructureCompetition/Lean/Audit/STATUS_SYMMETRIC.md)。有效模型三个预算段的主要结论、实际分量闭像、最少策略数、Schatten 与算子范数、全范数严格差距、可缩性、私有开邻域和唯一典型成本已通过本轮机验。[独立审查](../StructureCompetition/Lean/Audit/REVIEW_EFFECTIVE_1_TO_N.zh.md) 仅复现到 ComponentErrors。Spare 和 BoundaryErrors 另行独立审查。逐文件结果见 lean-audit.json。
2. 下一条证明义务为最大开放限制 M。建议新增 Symmetric/Support.lean，先证 support_rank_iff_independent。将非零槽过滤到支集，以 Fin k 重排后复用 raw_full_rank_iff。open_rank_support 与 stableCore_subset_openLocus 已给必要方向。充分性按槽数归纳，先将一个非零头部换到首位，separating_pivot 从总和精确取出该项，pivot_rank_drop 降低剩余预算。全零分支需证明任意秩至多 m 且趋零的目标有趋零的谱原子分解，非零项数等于秩。可从 Atoms.lean 的 range_effMap_eq_rankLocus 提取谱枚举并用 continuous_eigDesc 和单位特征向量界控制。最后用 Glaeser 的 isOpenMap_restrictToTarget_iff_subset_glaeserStep，另做收缩与稳定菜单等式。
3. 原始参数若方阵单零权，消去 n−1 个活跃项，证明余项落在保留的最后方向。双零权用逆矩阵反证。还需 m<n 的范围反例、实定向和复路径、射影标记适当商及完整误差。见 [源稿审计](../StructureCompetition/Lean/Audit/P2_SOURCE_REVIEW.zh.md)。
4. [历史 ABC](ABC/README.md) 已迁移 4 个历史文件，另有 3 个新模块。不得把修订稿有序 B 偶性登记为无条件结论。[第六章](Lean/LocalConvexity.lean) 仅条件推理。已核对研究线到 72e349106622b2c4d8e384cdbf3050d48a56ec59，三次增量见 [独立清单](RESEARCH_DELTA.zh.md)。固定四树索引不随研究线漂移。
5. 审计生成器 verify.py 给 P2 新模块默认使用 StructureCompetition.RankOneAtom，若改命名空间须更新生成器。新模块应导入上一阶段所需文件，再由 StructureCompetition/Symmetric.lean 统一导出。验收前保留原两个根边界。不写入研究分支。按 [十章计划](MONOGRAPH_PLAN.md) 在 P2 后继续。不用文件数量估算完成率。
