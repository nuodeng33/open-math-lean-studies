# 四个证明如何共用同一份引理

[返回主目录](../README.md) · [19 条实际路径](./AUDIT.txt#L259-L281) · [读取器](./Inspect.lean) · [复跑脚本](./verify.py)

取 $s$ 个**已知、不同、非零**的频率 $\lambda_i$，读数 $A_n=\sum_i w_i\lambda_i^n$。如果连续 $s$ 个读数为零，所有 $w_i$ 都为零。由相减可得连续 $s$ 个读数唯一确定权重。比较不同矩阵时，须先给一个共同的非零频率集合。

在一次 Lean 4.37.1 的核验中，我们只编译一份 [WindowCore.lean](../穿越与霍奇类/Window/WindowCore.lean)，声明名为 OrderWindow.shifted_injective。以下四条结果都在同一个环境中实际使用了这条声明。

|从哪个结论出发|沿哪一步回到共同引理|读数的用途|
|---|---|---|
|[谱迹下界](../穿越与霍奇类/Trace/TraceInput.lean)|[trace_window 与 visible](./AUDIT.txt#L262)|非幂零层不能在整个窗口里消失|
|[重复字块的恢复](../穿越与霍奇类/Window/WindowWord.lean)|[recover_F 与 recover_ray](./AUDIT.txt#L272)|在合法词长以内由部分读数恢复其余读数|
|[原重拟合条件的等价式](../穿越与霍奇类/Gram/GramCombined.lean)|[window_exact 与 recover](./AUDIT.txt#L259)|用加权边界读数保持原 CoversFits 的真假|
|[矩阵的连续表示下界](../穿越与霍奇类/Turn/TurnReal.lean)|[floor_bound、last_signal 与 cancel](./AUDIT.txt#L265)|控制能省下的极点阶数，再确定最少策略数|

## 专著的作用可另查一条路径

同一个 batch_score 的证明还经过 intrinsic_price、intrinsic_of_iff、[SupportChoice.minimum](../穿越与霍奇类/Support/SupportMenu.lean)，到达[专著库的同时最小值定理](https://github.com/nuodeng33/open-math-lean-studies/blob/fe18309ba63388af480aa1ebd3190139ce9bdd05/StructureCompetition/Lean/StructureCompetition/StableCore/CoreEquivalence.lean)。见[实际路径](./AUDIT.txt#L268)。对同一结论还检查了[矩阵根的存在与唯一性](./AUDIT.txt#L266-L267)和[全部截断的清分母条件](./AUDIT.txt#L274-L277)。

幂和恢复是经典的 Vandermonde 线性代数，见[证明及来源](../穿越与霍奇类/304-连续幂迹怎样限制每一阶的极点.md)。[专著](https://doi.org/10.5281/zenodo.25578336)提供的是允许连续满射重新表示时的下界。一般霍奇猜想、极一般 K3 的本原行列式与对数秩猜想尚未由此解决。

## 三种检查分别回答什么

1. **同一份源码。** 较早的对数秩提交所需的 1,057 个上游源文件全部在较新提交的 1,080 份依赖中，逐字节相同。专著的九个模块在两份相关快照中也逐字节相同，其中三个已经包含在 1,080 份依赖里。脚本在临时目录再编译其余六个、51 个本地研究模块和一个审计入口。其中仅有一个 WindowCore。
2. **实际调用。** Inspect.lean 从每个定理的已编译证明项出发，提取其中引用的常量，只沿指定命名空间里的定理向下查找。19 对起点与终点全部连通。日志每行列出一条具体路径。它不表示该证明在逻辑上唯一，也不表示没有别的依赖。读取器单独运行，未被数学证明或审计入口导入。
3. **内核接受。** 190 个去重后的指定声明的公理依赖都是 propext、Classical.choice、Quot.sound 的子集。使用 --trust=0 和警告作错误。leanchecker --fresh SharedAudit 对全部导入闭包从空环境回放通过。在读取器运行前后和内核回放后核对编译产物。190 不是新增定理数。

## 一次复跑

在包含本目录的完整仓库克隆中，准备与主册 Lean 工程相同的已构建 mathlib 依赖。在本目录运行

~~~sh
git fetch origin fe18309ba63388af480aa1ebd3190139ce9bdd05
git fetch origin 4085fe24c51306c3879b7a29f88487609187628c
git fetch origin 0c7a1e67cf2924d5985c0183ab73cf4d4e392556
python -X utf8 -B verify.py --repo /path/to/open-math-lean-studies --packages /path/to/.lake/packages
~~~

脚本读取本地 Git 对象，不切分支。默认从源码构建 1,080 个上游模块。如有与 [Gram 工程](../穿越与霍奇类/Gram/verify.py) 所记摘要完全匹配的上游缓存，可另传 --cache 指定它。本次实跑使用后者，58 个附加模块从源码重建。没有从源码重编全部 mathlib。日志和本页属于 AI 辅助研究核验记录，尚待独立同行复核。
