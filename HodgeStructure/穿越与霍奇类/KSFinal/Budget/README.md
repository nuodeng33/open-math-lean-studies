# 指定坐标域里的同步周期检验

在八维二次空间、三十二维旋表示和固定的实际有理四式上，区分两项任务。检验全部有理张量需要总次数至少四。只为一个指定投影制造无法免费消除的误差，次数三已经够用。

令 $d>0$ 为任意有理数，取有限个实子域 $K_i$。每个样本用一对在八维二次空间里正交、各自长度平方为一、坐标属于指定域的实向量，给出真正的实矩阵 $J_i$。记 $b=\sum_i[K_i:\mathbb Q]$。相同的域可以重复出现，各次可选不同标架。

| 端点 | 核验内容 |
|---|---|
| [total_degree](KSFinalExactBudget.lean) | 对有限次域，存在一组标架同时识别每个次数的每个有理张量，当且仅当 $b\ge 4$。仅要求识别所有有理端同态时，最低总次数也为四 |
| [fields_all 和 fields_complete](KSFinalExactBudget.lean) | 对有限个任意实子域的版本。若任一域有无限有理维数，上界自动适用 |
| [polarized 和 all_tests](KSFinalCommon.lean) | 每组实际标架的复结构、有理极化和复化四式检验，以及完整族的共同二式、分离值与投影误差 |
| [three_not_four](KSFinalJointHalf.lean) | 任意非空族总次数为三时，可使固定观测与共同二式乘积严格分离，且免费运算对固定投影的最优误差为 $1/2$，读一次精确。同一预算下任何标架族都漏掉某个有理端同态 |
| [genuine_cubic 和 single_cubic](KSFinalCubicPoint.lean) | 单个 $\mathbb Q(\sqrt[3]2)$ 标架及任意三次实子域的存在性。这里允许该点的全部有理 Hodge 自同态，并给出遗漏的非普遍有理轴 |
| [rationals_three 和 rationals_four](KSFinalDegreeThree.lean) | 分别专门化到三组和四组有理标架 |
| [free_of_divisors](KSFinalJointDivisor.lean) | 若观测四式属于共同二式乘积的张成，固定投影可在没有额外四式读取时精确实现 |

## 怎么读

1. [共同张量与费用](MIXED.md) 给出八维表使用的构造，解释为何一个有理参数适用于无穷多个张量次数。
2. [单个目标与全部张量](THREE.md) 比较共同因子和逐点重选因子。**四维有理支集的分解及由此得到的次数三必要性是数学推导，未计入本层 Lean 端点。** 次数三的充分性、总次数四的充要性均有本层形式化。
3. [一般维数的推导](GENERAL.md) 对签名 $(2,n-2)$ 且含正单位有理标架的标准表示给出 $\lceil n/2\rceil$ 判据和有限候选数上界。该推导单列，不计入本层三十二维表的核验。

所有张量量词都指有理坐标和实无穷小作用。标架的坐标域并不指定相应阿贝尔簇的定义域。各样本上的共同因子是对同一标记空间比较时始终保留类型的有理二式。固定投影误差采用三十二维矩阵的 Frobenius 诱导算子范数，免费运算包括全部共同 Hodge 自同态的左右乘、迹乘恒等及伴随所生成的有理代数。一次读取指固定四式收缩。这里没有为几何实现的次数给出下界，也没有把非除子生成解释为非代数。

## 核验

从本目录运行 `python -X utf8 verify.py`，可选 `--packages /path/to/.lake/packages` 和 `--table-root /path/to/穿越与霍奇类`。脚本新建临时目录，逐一重编具有固定依赖的 317 份源码，其中本目录 22 份。使用 Lean 4.37.1 和 `--trust=0 -j1 -DwarningAsError=true`。八组公理清单共 1,385 项，本层增加 162 项。仅允许 `propext`、`Classical.choice`、`Quot.sound`。前七组的声明数及名称散列固定，本层逐项核对。

[只读观察器](PATHS.txt)检查 154 条指定的证明项依赖。最后执行 `leanchecker --fresh KSFinalBudgetCheck`，并校验全部导入文件在观察和回放前后的散列。[核验记录](verified.txt)给出源码散列及各层结果。
