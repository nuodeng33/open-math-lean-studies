# 审查边界

- [独立原稿评审](../StructureCompetition/Lean/Audit/P2_SOURCE_REVIEW.zh.md) 先审查数学原稿，再对照继承的三份 P2 文件。另有[独立盲审](../StructureCompetition/Lean/Audit/REVIEW_EFFECTIVE_1_TO_N.zh.md)，限明示的有效模型快照。实方阵的每个定向分量只能包含该定向的允许标架。列翻号保留输出。单槽真实分量不能直接代入两个签名的固定策略公式。
- [B 类审计](ABC/B_PARITY_AUDIT.zh.md) 区分原稿撤回处、修订稿数值步骤和未接通的几何前提。旧式两个偏差有有理多项式反例。保留全部无穷质量后的总体奇偶性仍未决。
- P0 组件定理的局部道路连通、有限性与稠密性，P1 的半代数维数下降仍须从原始设定导出。P3 §3 统一系数稳定性与 §5 分块解析连接已有[独立重建](../StructureCompetition/Lean/Audit/P3_BLIND_FINAL.zh.md)。详见 [未决表](OPEN_PROBLEMS.md)。
- 源稿提到的交接 ZIP 未随任务文本传入。11 条外部候选声明及其中脚本未比对。当前验证脚本由本树独立生成。不得据此标为通过交接包验证。
- 第一轮复算脚本遇到了多行公理输出。修复读取多行并逐项检查后重新执行通过。见 [复算入口](FORMALIZATION_STATUS.md)。
