# MF-25 专著续作检查点 · 2026-12-22

## 开工与防冲突

Windows 专用工作树 E:\mf25-monograph-4371，分支 codex/mf25-monograph-4371，从 ef46547192ec4ab98e44eccaa0b099f2951e1455 创建。先查 git status / log，勿覆盖其他代理变更。研究分支单独工作树，只读 Git 对象。用户已明确持续授权仅向 origin 的 refs/heads/codex/mf25-monograph-4371 推送。指定单个普通快进 refspec，禁强推、禁创建 PR、禁写其他分支。原始任务见 [任务要求](TASK.zh.md)。交接压缩包仍缺，未检的候选不记分。

WSL Ubuntu 用户 nuodeng，~/mf25-4371/Lean 是专用编译副本。以 Windows 专用 Git 树为准，核对差异后将改动的源码同步到 WSL。勿覆盖 .lake/packages。第一轮另从空的项目输出目录重建，环境见 [实测记录](FORMALIZATION_STATUS.md)。灾备在 E:\mf25-lean-backups，使用 git bundle verify 验证本地包。Windows 自带 py 启动器的登记路径失效，可以用 Codex primary runtime dependencies 下 python/python.exe 或 WSL python3。

## 当前成果与下一个引理

1. [P2 分项状态](../StructureCompetition/Lean/Audit/STATUS_SYMMETRIC.md)。有效模型三个预算段的主要结论、实际分量闭像、最少策略数、Schatten 与算子范数、全范数严格差距、可缩性、私有开邻域和唯一典型成本已通过本轮机验。[独立审查](../StructureCompetition/Lean/Audit/REVIEW_EFFECTIVE_1_TO_N.zh.md) 仅复现到 ComponentErrors。Spare 和 BoundaryErrors 另行独立审查。逐文件结果见 lean-audit.json。
2. 已证明 08-P2-M1、M2，Support、SpectralPadding、SupportLift、StableMenus 分别负责支集压缩、零点一致小谱分解、任意位置递归局部提升、可缩及菜单误差。原始参数在 m<n 和方阵时的双向分类、定向分量、任意 m≥n 的满闭像分量，以及标记线投影的适当商和 m<n 的误差衔接均已机验。
3. 第四轮 p2i 已合并 LineSquare、LineSpare、Policies、RawThinNativeOperator、RawSquareSubmersion、RawSquareRankCone 等。还要单独核对 RawSquareAnalytic，登记独立盲审，明确范围并验收后再从 StructureCompetition、Audit 总入口导出。P3 §5 的四个 Block*.lean 在专用工作树另行开发，已单模块构建，下一步做审计入口、全量严格核验与独立复现。P3 §3 优先证明达到上界时所有临界点均为单根并给出欧氏系数开邻域内的统一正误差下界。
4. [历史 ABC](ABC/README.md) 已迁移 4 个历史文件，另有 3 个新模块。不得把修订稿有序 B 偶性登记为无条件结论。[第六章](Lean/LocalConvexity.lean) 仅条件推理。已核对研究线到 13eca4e588cd3954533418cfe376f1700dca5924，五次增量见 [独立清单](RESEARCH_DELTA.zh.md)。固定四树索引不随研究线漂移。
5. 审计生成器 verify.py 给 P2 新模块默认使用 StructureCompetition.RankOneAtom，若改命名空间须更新生成器。新模块应导入上一阶段所需文件，再由 StructureCompetition/Symmetric.lean 统一导出。验收前保留原两个根边界。不写入研究分支。按 [十章计划](MONOGRAPH_PLAN.md) 在 P2 后继续。不用文件数量估算完成率。
