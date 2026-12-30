# 一个四次域标架检测全部有理张量次数

在先前的八轴模型里，给定任意正有理参数 $d$，取固定实数域 $E=\mathbb Q(\sqrt 2,\sqrt 3)$。本目录给出一对明确的 $E$ 坐标单位正交向量 $x,y$。用它们定义的一个实周期，可以检验整族周期的有理张量不变性。这个结论对每一个张量次数同时成立。

| 核验内容 | 主入口 |
|---|---|
| 四次域标架和确切的最低坐标域次数 | [optimal_field](KSFinalQuarticPeriod.lean) |
| 同一周期上的正定有理极化、全部次数、二式分类与四式检验 | [single_period](KSFinalQuarticPeriod.lean) |
| 本实周期复化后的四阶特征权、两个实际有理张量的分离值 | [typed_separation](KSFinalComplexTypes.lean) |
| 全部有理张量次数的统一检验 | [universal_tensor](KSFinalEveryTensor.lean) |
| 四个有理系数生成全部 28 个旋转方向 | [lie_generation](KSFinalLieClosure.lean) |
| 在单个周期的全部有理自同态操作下，固定目标的误差与一次恢复 | [individual_risk](KSFinalQuarticResult.lean) |

分三部分阅读。

1. [四次域标架](FIELD.md) 给出直接公式和最低次数证明。下界甚至只依赖全部坐标在实数中的有理线性张成维数。
2. [全部张量次数](LIE.md) 说明如何从四个有理系数恢复无穷小旋转。另有一份独立的内积估计，专门处理自同态。
3. [二式和四式](DIVISORS.md) 给出一个与 $d$ 无关的有理线性泛函。其在全部有理 $(1,1)$ 二式乘积上取零，在两份实际观测上分别取 $1$ 和 $-5632$。

域次数指八维二次空间中**正交标架的坐标域**。不主张阿贝尔簇在这个数域上定义。张量结论核验的是实周期的导子方程，有理系数和每个张量槽均明确写出。四次张量结论另以复数域检验特征权。未把非除子生成的结论当成非代数性，也未把上面任何一项当成完整霍奇猜想的证明。

## 核验

从本目录运行 `python -X utf8 verify.py`，可选 `--packages /path/to/.lake/packages` 和 `--table-root /path/to/穿越与霍奇类`。脚本从已有依赖和 295 份项目源码创建临时环境，包含本目录 37 份文件。重编使用 Lean 4.37.1 及 `--trust=0 -j1 -DwarningAsError=true`。七份公理清单共 1,223 个声明，本层新增 239 个，只允许 `propext`、`Classical.choice`、`Quot.sound`。六个前置清单的声明数和名称散列固定，本层按明确清单逐项检查。

[只读观察器](PATHS.txt)检查 171 条指定的实际证明项依赖。最终用 `leanchecker --fresh KSFinalQuarticCheck` 回放导入闭包。[核验记录](verified.txt)列出源码散列、清单与结果。几何解释和文献比较不计入内核结论。
