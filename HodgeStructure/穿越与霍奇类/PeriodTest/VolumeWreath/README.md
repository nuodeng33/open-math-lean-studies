# VolumeWreath

这里验证 297、300–301 的有限分次基、体积重数和配对筛选。Lean 4.37.1，依赖固定版本 mathlib。没有形式化几何、霍奇理论、Schur–Weyl 对偶或有限群上同调的实现。

## 各入口与手证

* `VolumeWreath.Palette` 取任意一张有限齐次基、每枚的次数及共同下界 `a`。几何初始基用 `a=2`，第 i 次的原基给 `grade=i+2`。下界不必取到。`r` 是恰好在此下界的枚数。
* `Word k` 是重数和为 k 的全体非负整数表，和 a 同奇偶的字母重数至多一。基轨道给这样的单词这一点用 300 第一节的手证。程序没有将下一层的最低权及重数当成输入。`step` 取 k=r+1，`next_min` 证明所有新权至少为 ka+1。`volume` 取 k=r，`volume_only` 证明最低表唯一。
* `RealForm` 是基上的对合及一枚分次数，其与共轭位置分次数之和给总次数。用它递推到每个组，`top_parity` 和 `total_even` 证明当前下界的奇偶及最终体积偶重。
* `Palette.main` 对任意 n 断言末次用 r 组时，给定最低总重下只有唯一一张重数表，且展开到原坐标后，初次权恰 a+n 的每枚原坐标用一次，严格更高的均不用。总次数不超过总叶数乘 a+n。`isolate` 还可对一次性赋给全部目标及更高枚的任意非负费用验算。
* `Palette.constant_on_grade` 说明任何同一初次权的两枚基向量最后的次数相同。`Palette.pair_lower` 用真实递推得到的表，选出更低的若干组各添一份，使所有低枚次数为偶数，而目标与高枚的次数分别仍为一与零。300 手证中为使偶次严格为正又附加的双份组是另一步。
* `VolumeWreath.peel` 校验 301 的多次数表。若候选次数是指定表的置换，配对后各和满足规定的两倍次数，则逐枚已完全相同。`peel_moment` 只要求两个表的二次矩相同。固定点及实际未收缩的两位置满足这些约束的理由见 301。

## 回放

在同版 Lean 目录下运行

```
python verify.py --packages <mathlib及其依赖的共同上级目录> --fresh
```

`verify.py` 只使用列明的 12 份 Lean 及固定依赖。在空目录以 `--trust=0 -j1 -DwarningAsError=true` 重建这些文件。审计 90 份声明（其中 61 条 theorem），许可的基础公理为 `propext`、`Classical.choice`、`Quot.sound`。再经单独观察器 `PATHS.txt` 检查实际证明依赖中的 42 条路径，运行本地模块内核重放及 `leanchecker --fresh VolumeWreathAudit`。命令是否成功以所附完整 AUDIT 末行及 SHA 为准。没有把 mathlib 自身的全部源文件重新编译。
