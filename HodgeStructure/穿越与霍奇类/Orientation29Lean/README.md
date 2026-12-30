# 二十九阶的三位取向、圆分单位和两个素域比较

本包仅使用 Lean 4.37.1 的 Init。用 [verify.py](./verify.py) 在空临时目录重编并回放，直接执行 `python verify.py`。核验器校验 Lean 版本及提交，使用 `--trust=0 -j1 -DwarningAsError=true`，逐个检查本包声明的公理，单独运行 [PATHS.txt](./PATHS.txt) 的只读观察器核对证明项路径，执行模块回放和 `leanchecker --fresh`。完整[记录](./AUDIT.txt)包括 10 个模块、145 个声明、39 条证明项路径。

## 一　固定线性观测的最优值

* [Readings](./CubicBits/Readings.lean) 从所有 $0<a\le b\le c\le d<29$ 且总和模二十九为零的表出发，给出 restore。正号位、负号位分别是四项剩余和为 $87,29$ 的位置。给定绝对值掩码和三位读数，就能还原所有十四处总和，至多差一份共同换号。候选解码表 buckets 直接用各张原表重新验证。
* [Optimal](./CubicBits/Optimal.lean) 的 two_miss 排除所有两次固定的、换号不变的二元线性奇偶测试，见证可以令两次回答全零，故也排除了第二次只根据第一位回答选择观测的方案。
* [Upper](./CubicBits/Upper.lean) 的 three_invariant 与 three_suffice 核对掩码 $10725,5590,13932$ 达到上述下界。[Artin](./CubicBits/Artin.lean) 在任意非零三维二元向量上检查三位读数的作用可逆，artin_restore 从相同作用值推回整表。几何和类域解释见[数学说明](../Orientation29/09-有限观测最少三位正是同一八次层.md)。
* [Kummer](./CubicBits/Kummer.lean) 用循环卷积检验模四平方，检查分子和分母的实符号、所有非空子积两种符号都出现、第三次共轭的指数差，以及在二十九和五十九处的读数。实际的八次扩张、非分歧性和 Artin 映射仍在[几何稿](../Orientation29/01-七个实单位给一个八次扩张.md)。

## 二　两处非 CM 计算

* [Lanes](./CubicBits/Lanes.lean) 从模 $4931$ 的生成元六、模 $5801$ 的生成元三生成各元素的特征指数，以十六位为槽计算整行的二十九个出现次数。
* [TraceTest](./CubicBits/TraceTest.lean) 以辅助素数 $291103$ 的二次分裂编码比较全部 $43$ 份候选代表的两边各六个余类。[AllRows](./CubicBits/AllRows.lean) 的 all_comparisons 证明每一份有效有序输入经同乘单位和重排，得到一份实际通过全部两侧比较的代表。[Constants](./CubicBits/Constants.lean) 核对试除、生成元幂、六个分式值及逐槽算术。
* [打包算法](../Orientation29/12-有限域逐槽压缩的算术核对.md)从槽宽、进借位和循环移位验证它恰计算原有限域表达式。任意长度打包引理仍属手证。[逐点脚本](../Orientation29/check_orientation.py)不用打包表示作另一份整数计算。

## 边界

本包不包含类域论、Deligne 绝对霍奇定理、代数对应、Hodge 群、CM 判别及整条几何结论的 Lean 形式化。另有一组 $233$ 处的单素数筛选，只在[独立数学说明](../Orientation29/14-任意有理交比的二十九阶全部混合幂.md)及其配套程序中，不计入本包。
