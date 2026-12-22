# 三次相变的矩阵值与计数分布

原稿 [CUBIC-TRANSITION.md](../../CUBIC-TRANSITION.md) §§1–2，研究快照 `084c682fdabdd61b3dacb44b6bfecb195a22f322`，blob `fedcb3991f08f7fc44965fc5d020bd564cb2c026`。下表各声明均在 `StructureCompetition.CubicTransition`。源码见 [CubicTransition](../StructureCompetition/CubicTransition/)。

|编号|原稿与命题|声明及关键依赖|
|---|---|---|
|08-TR-2|式 (E)。对正维数、非负高度和任意非负比例，将至多 k 个不同计数的菜单等价地写成带端点的有序网格路径。每个内部点的坐标是计数除以维数，重合的墙保留零长边。|PathGrid 中的 `path_of_valid`、`gridMenu_valid`、`pathCosts_iff`，使用 `CubicMenus.CutPath` 与 `Spacing.Problem.Valid`。|
|08-TR-3|对 t≥1，整条路径的最大边代价是对应有限菜单误差的 t 次幂乘指定比例。对 k≥1 和夹在单位球面与闭单位球之间的紧集，取最小值后仍然相等。若 b=2a³ 且 a>0，鲁棒和稳定两种矩阵值都满足同一式。|PathValue 中的 `value_eq`、`optimum_eq`、`cubic_optimum_eq`，使用 `CutPath.path_maximum`、`menuCosts_least` 和 `cubic_menus`。|
|08-TR-4|菜单经验分布在所有实数处等于计数归一化后的经验分布，包含原子处的等号。对渐近最优菜单，网格定理的预算比极限和一致分布极限传递到切分菜单。|`empirical_eq`、`transfer_cuts`、`CutLimit.of_menuErr`。最后一个声明允许直接使用矩阵集族的菜单误差。|
|08-TR-5|§2 固定 0<ζ<1，b=ζ n^(−1/t)，k→∞，k/n→0，维数最终为正。两种矩阵值的 t 次幂乘 k 均趋于 J，所有达到这一极限的切分菜单点数与容量之比趋于一，经验分布一致趋于密度 H/J 的分布函数。|`fixed_matrix_limit`，由 `fixed_edge_spacing`、`transfer_matrices` 和 `transfer_cuts` 推出。球面和球之间的紧测试集可随维数变化。|
|08-TR-6|§1 高度至少满足 n^(1/t)b ≥ 1+1/(tk)，在任意正 n,k 下两种误差都为零，包含 α=1/t。|`mass_threshold`、`high_fold_count`、`high_fold_zero`、`critical_zero` 使用 Bernoulli 不等式和有限精确覆盖阈值。|
|08-TR-7|§§1–2 中的 I₁、I₂、漂移趋近临界值的首项及固定高度两个端点的极限。|`criticalI_one`、`criticalI_two`、`critical_levels_first_order`、`fixedJ_limit_zero`、`fixedJ_asymptotic_one`。见[积分与分配](PROFILES.zh.md)及[固定高度](FIXED_HEIGHT.zh.md)。|

数值缩放作用于真实菜单误差。排序把任意非空切分集合送到路径，反向从每个合法网格位置恢复计数。严格内部次序保证计数不会丢失，端点的角色标记用于区分一侧测试和两侧测试。有限最优值的证明分别用一个达到最小值的切分集合和所有合法网格菜单建立两个方向。

固定高度的有限网格论证允许 ζ=0。实际矩阵三次族的转移使用正的 a，故这里对固定高度的矩阵结论取 ζ>0。ζ 趋零与同时改变 k 和高度的临界极限分开处理。

本批干净构建与内核重放对应 chapter8c-lean.tar，SHA-256 为 `8247f7cea017ee660ebbd03a914fa72f2b815bbb080e93c338c796b95677acb7`。项目内 210 模块、公理清单 1,503 项、全部本地常量 4,639 项，只有三项标准公理的子集。[独立数学复审](TRANSITION_REFEREE.zh.md)和[固定高度盲审](TRANSITION_FIXED_BLIND.zh.md)已通过。α<1/t 的临界有限边、矩阵极限及实际分量计重分布见[后续证明](CRITICAL_TRANSITION.zh.md)。
