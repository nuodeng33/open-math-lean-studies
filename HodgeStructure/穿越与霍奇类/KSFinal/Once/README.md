# 固定八维投影的一次恢复

[Ambient](../Ambient/README.md) 固定了输入端自伴化和单算子的一元多项式。本层允许在收缩前后使用所有周期共同保留的有理自同态。等权四式可以直接使用，反号权重和原来的冲突权重也全部适用。

| 问题 | 结论与对应文件 |
|---|---|
| 要求每个周期都能使用，哪些有理系数留下来 | [七个有理平面足以检验全部周期](KSFinalAllPeriods.lean)，全体解是四维交换子与标记轴乘该交换子的和 |
| 一组系数能否独立于判别式与周期 | [一组固定有理迹对偶基](KSFinalUniform.lean)，对每个非零有理参数和每个输入都成立 |
| 原表到底做哪几步 | [普通矩阵公式](KSFinalOriginal.lean)，在每个输入上等于原表的八维迹投影 |
| 任意实周期能否沿用这些系数 | [周期上的同一公式](KSFinalOncePeriod.lean) 调用 KSSpectral 的矩阵周期恒等式 |
| 在规定的背景操作中，能否完全删掉四式 | [不能](KSFinalReadCost.lean)，[两条测试输入](KSFinalNoZero.lean)给出固定目标的下界 |
| 哪些结论可以传回几何 | [证明与边界](RECOVERY.md)，包括有理性、齐性、伴随和几何使用前提 |

这是矩阵及周期的代数形式化。验证了给定四式如何恢复固定目标，并未在 Lean 中构造循环。一次的下界仅在写明的表达式代数中成立。

## 核验

在本目录运行以下命令。

```sh
python -X utf8 verify.py
```

默认依赖布局与同级的 Ambient 包相同。可选 `--packages /path/to/.lake/packages` 和 `--table-root /path/to/穿越与霍奇类`。脚本核对 Git 提交，按固定顺序从源码重编 188 个本地模块，含本目录 23 个文件及 57 份 Nine、KSFull、KSSpectral 的实际表与周期来源。编译使用 Lean 4.37.1、`--trust=0 -j1 -DwarningAsError=true`。五份声明清单共 758 项，其中新增 114 项，公理限 `propext`、`Classical.choice`、`Quot.sound`。另有 [105 条指定证明路径](PATHS.txt) 在观察器中核查，再用 `leanchecker --fresh KSFinalOnceCheck` 回放整个导入闭包。[回放记录](verified.txt) 列出每份源码的 SHA-256 和审计输出。
