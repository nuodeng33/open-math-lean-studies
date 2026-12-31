# 同步误差与《计算中的结构竞争》P0、P1

入口为 MenuFinite.lean 中的 PeriodMenu.finite_bridge。若已有有限的实提升并给出各列首尾不同，可用 MenuMinimum.lean 中的 PeriodMenu.closed_paths。数学背景见 half-VII。

## 复验

固定 Lean 4.37.1 和 verify.py 所列 mathlib 依赖。运行

    python -B verify.py --repo REPO --packages PACKAGES --path-lean PATHLEAN

REPO 为含有专著提交 fe18309ba63388af480aa1ebd3190139ce9bdd05 的本地仓库，PACKAGES 为已编译标准依赖的 Lake packages 目录，PATHLEAN 为先前的 PathLean 源码目录，默认取同级 PathLean。脚本以 git show 读取九个专著模块，校验三个 PathLean 模块的源文件散列，另读本目录七模块含审计入口。在本目录的临时子目录内重建全部十九个模块，不使用预建专著或 PathLean 对象。

编译使用 --trust=0、-j1 和 -DwarningAsError=true。AUDIT.txt 记录 37 个本批定理的公理依赖、55 条实际证明项路径、逐模块及 --fresh 回放的结果。PATHS.txt 是独立读取证明项的观察程序，不由任何定理导入。以下两条链须同时存在。

* PeriodMenu.finite_bridge → PeriodMenu.additive_bridge → PeriodMenu.prices_of_hits → PeriodMenu.minimum → StructureCompetition.theorem1_simultaneous_minimum
* PeriodMenu.finite_bridge → PeriodMenu.additive_bridge → PeriodMenu.any_choice → PeriodPath.additive_gap → PeriodPath.continuous_gap

## 证明范围

1. MenuFrame 使用时间和对每条轨迹的残差组成最大度量，证明到第 j 条轨迹的集合距离恰等于同一时刻的第 j 份误差。
2. MenuComponents 证明参数输出是闭嵌入、稳健区域与稳定核均为全体，两类连接分量都是单标签时间区间。
3. MenuScore 证明任意正菜单大小的两种价格都等于直接的逐时刻同步最优误差，并计算全输出的自适应价格。
4. MenuMinimum 直接调用专著同时最小值定理，取得每一种连续满射重表示的两个价格下界。重表示后的稳健、稳定不等式各要求相应的分量类型非空。比较的自适应基准使用整个输出闭包。
5. MenuBridge 连接可数个互不相交的有理分支、端点实位移单射及闭环假设。对其中任何一张互异的有限闭合表，固定误差为二分之一。逐点覆盖误差不超过 ε 时，任一允许满射表示的单策略价格与全输出自适应价格相差至少 1/2−ε。只有当 ε<1/2 时才给严格优势。
6. MenuFinite 在给定实际可用标签子集的严格逐点覆盖后，用紧性取出有限无重复子表，连同上面全部结论一起交付。

本包没有把几何上的 Hodge 输入当作 Lean 中无条件成立的事实。Nori 连通性、原簇代数像、实际切片存在、单值满性及建立逐点严格覆盖的傅里叶与丢番图推理均在形式化范围之外。
