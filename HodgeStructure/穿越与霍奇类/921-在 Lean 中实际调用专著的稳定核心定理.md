# 在 Lean 中实际调用专著的稳定核心定理

**直接的证明项依赖。** 本包将 [有限任务的内禀误差](./920-将每个真实的第一步保留下来的连续表示下界.md) 形式化到任意完全不连通的选择空间上。它接受 $S:U\to\mathcal P(I)$，没有把选择空间预设为有限，也不要求能力映射连续。测试集取有限个实单位坐标向量，度量为上确界度量。

[`Profiles.intrinsic`](./Profiles/ProfilesIntrinsic.lean) 直接调用
[`StructureCompetition.theorem1_simultaneous_minimum`](https://github.com/nuodeng33/open-math-lean-studies/blob/fe18309ba63388af480aa1ebd3190139ce9bdd05/StructureCompetition/Lean/StructureCompetition/StableCore/CoreEquivalence.lean#L485)，给出两种分量误差在全部连续满射下的统一下界和一个共同达到者。这一步用到了原来的专著定理。若只知道每次选定的分量都只能服务一组任务，尚未推出有同一份新表示同时达到各预算的下确界。

## 一　前提在本包里如何实现

* [`Profiles.larger`](./Profiles/ProfilesTop.lean) 将任一选择的任务集扩到某一极大任务集。`active` 在全部输出的闭包内，直接排除闭包在该开片出现额外坐标。
* [`piece` 与 `supported`](./Profiles/ProfilesSection.lean) 将该相对开片的截面像送入原稳定核。[`stays` 与 `limits`](./Profiles/ProfilesLimit.lean) 让同一分量的输出同时逼近所需的所有目标。

* [`fixed` 与 `cell_miss`](./Profiles/ProfilesMiss.lean) 从完全不连通性和实际坐标距离得出遗漏任务的单位下界。[`binary`](./Profiles/ProfilesLower.lean) 将这些步骤合成零或一的精确价格。

## 二　与整格构造的接口

[`Profiles.barrier`](./Profiles/ProfilesBarrier.lean) 用两个具体假设。

1. 对每张长度 $j$ 的选择清单，存在同一个目标，使清单中每个选择都失败。
2. 对每个目标，各有一个可行选择。

结论是在任意允许的连续满射表示上，预算 $j$ 的稳健误差都至少为一。同时，在通用表示上，预算 $j$ 的价格恰为一，预算 $|I|$ 的价格恰为零。对原稳定核的两个数值也同时给出。假设一允许清单中重复选择，[`simultaneous`](./Profiles/ProfilesList.lean) 将其用于任意更短的有限集。

[第 913 份](./913-同一张簇上每个终点只需两步而中间选择数无界.md)的逐素数指定给出第一项，第二项来自共同中点在单个任务上的应用。几何有效性和这两项的数论构造保留为手证。[Columns](./Columns/) 检查估计达到零所需规模时用到的有限命中计数关系。两包检验的量词不同。

## 三　逐项复验

[验收记录](./Profiles/AUDIT.txt)包含 24 个模块，其中 9 个来自固定版本的专著。Lean 4.37.1 以 `--trust=0` 检查，37 个声明通过标准三公理检查，46 条证明项依赖路径通过，再逐模块回放并通过 `leanchecker --fresh ProfilesAudit`。从 `Profiles.barrier` 可以沿 `Profiles.intrinsic` 到达专著的 `theorem1_simultaneous_minimum`，进而到达 `W_M_le_W_R_comp` 和 `universal_attains`。

[返回本册目录](./README.md) · [研究入口与核验声明](../README.md)
