# MF-25 专著续作检查点 · 2026-12-22

## 开工与防冲突

Windows 专用工作树 E:\mf25-monograph-4371，分支 codex/mf25-monograph-4371，从 ef46547192ec4ab98e44eccaa0b099f2951e1455 创建。先查 git status / log，勿覆盖其他代理变更。研究分支单独工作树，只读 Git 对象。未获明确远端写入授权前只在本地提交。原始任务见 [任务要求](TASK.zh.md)。交接压缩包仍缺，未检的候选不记分。

WSL Ubuntu 用户 nuodeng，~/mf25-4371/Lean 是专用编译副本。以 Windows 专用 Git 树为准，核对差异后将改动的源码同步到 WSL。勿覆盖 .lake/packages。第一轮另从空的项目输出目录重建，环境见 [实测记录](FORMALIZATION_STATUS.md)。灾备在 E:\mf25-lean-backups，使用 git bundle verify 验证本地包。Windows 自带 py 启动器的登记路径失效，可以用 Codex primary runtime dependencies 下 python/python.exe 或 WSL python3。

## 当前成果与下一个引理

1. [P2 状态](../StructureCompetition/Lean/Audit/STATUS_SYMMETRIC.md)。原有三模块和新加入 Theorem1、Elimination、RawAndQuotient、SignWords 已通过检查。下一个引理 wordFiber_pathConnected。已证明 word_constant 和 word_embedding。先在两个独立标架同步替换第 i 列，取两个剩余列张成空间之并以外的向量 w。左右可分别选 ±w 保证线段不中退化集合，原子终点相同。按槽迭代。再从组件双射计算 2^m 及各组件闭像，将真实 W 接入签名误差。
2. m>n 用 n 个基槽的开块、备槽交换与稠密性。M 需把低秩小余项拆到零槽。原始参数在方阵单零权处可消去 n−1 个活跃项，双零权处用逆矩阵反证。另证射影标记适当商。见 [源稿审计](../StructureCompetition/Lean/Audit/P2_SOURCE_REVIEW.zh.md)。
3. [历史 ABC](ABC/README.md) 第一次迁移 4 个历史文件，另有 3 个新模块。不得把修订稿有序 B 偶性登记为无条件结论。[第六章](Lean/LocalConvexity.lean) 仅条件推理。已登记 dc3d2c31 的两篇 56 次增量。按 [十章计划](MONOGRAPH_PLAN.md) 持续检查新增成果。
4. 逐项保留原文量词、SHA、依赖与四关结果。P2 完成后继续其他章节，独立审计未执行前不得签收。每个阶段保存检查点与可重建提交。
