# 四个二值读数、同时选向与公共球面的独立 Lean 核验

使用 Lean 4.37.1 和固定 mathlib。此包不导入其他研究包的 Lean 文件。以下是上同调论证中的**有限算术及代数环节**，没有将有理霍奇猜想、复乘预印本或代数对应的全部几何宣称为已形式化。

## 主要结果

1. [Survey](./BoundedAlignment/Survey.lean) 把四项最小正剩余之和除以分母作为读数，即 $\mu+2$。活动位是读数等于二。分别在 $19,23,89,419$ 四处观察，按位权 $1,2,4,8$ 得到编码。line_all 从完整剩余系的带号核查推出任意自然数单位倍的一致性。
2. [Moves](./BoundedAlignment/Moves.lean) 给出各个可复算的转换。每次比较都把表提高到 $6L$，$L$ 是该组的共同模数。标签 $0,1,2$ 是 XZ、ZX、XZX，$3,4$ 是 TW、WT，$5,6$ 是 FH、HF，$7$ 是模十四的三次实际内插应用，$8$ 是模二十八到十四的两步转移。第八种逐步复核两步真实操作，还另外验证首尾带号函数逐项相等。对 $7,8$ 两种操作如何从一次结构真实实现，见[数学说明](../UniformAngles/02-四个二值观测与同一终点.md)。每个 XZX 中间的 CM 线相消，故计一次。其余代价亦按该组数学说明计。
3. [Profiles](./BoundedAlignment/Profiles.lean) 明列 $76$ 张具体表和每一条路线，核对输入互异、操作有定义、目标带号函数相同至**同一个全局符号**以及各条路线代价至多二。simultaneous 给同一输入的全体相容表同时选择统一的目标。没有依赖 Python 的求值结果作断言，列出的候选路线由 Lean 内核逐步检查。
4. [Separation](./BoundedAlignment/Separation.lean) 的 four_bits 证明两组编码相同当且仅当在共同模数 $332640$ 全部单位上的活动函数相同。代码中该关系叫 joint。targets 检查恰有十二种编码且 $6L\le504$、$6L\mid332640$，witnesses 给十二张两两可分的实际表。minimum_size 证明任何能精确区分这些活动函数的输出至少有十二种可能，three_impossible 排除每一种三位编码。主入口 uniform 证明所有与给定表活动函数相同的表都能在代价二内抵达同一具体带号读数。它调用上述完整逐项检查而非只列目标表。
5. [Degrees](./BoundedAlignment/Degrees.lean) 证明四项排序给出实际重排、三个标记点的容量不等式迫共同球面恰有三处奇点、两类普通原像计数迫覆盖次数只可为 $1,2,3,4,6$，以及一次去掉半整数角的关键整数判断。
6. [Schwarz](./BoundedAlignment/Schwarz.lean) 在任意特征零域上证明参考联络的换元、两个标量不变量的恢复及极点系数公式。[Quartic](./BoundedAlignment/Quartic.lean) 检查三次判别式、四次参数关系、无穷远标量扭曲、乘积公式及 Dickson 换元。[Weight](./BoundedAlignment/Weight.lean) 检查平均式用到的单点二次多项式恒等式、规范化次序及最后的数值上界。

## 核验方式

运行标准 Python 的命令 `python verify.py --packages <.lake/packages 路径>`。[核验器](./verify.py) 校验版本与依赖提交，逐文件在全新临时目录以零信任重编，核对本包声明的公理和指定证明项依赖路径，再逐本包模块重放并执行 leanchecker 的 fresh 检验。只读观察器 [PATHS.txt](./PATHS.txt) 单独运行。完整结果在 [AUDIT.txt](./AUDIT.txt)。

## 尚未形式化的部分

从任意分母推到这一份含 $76$ 行的表仍用[数学证明](../StaticAngles/01-全体分母的整数穷尽.md)和独立整数程序。Lean 的 simultaneous、uniform 都显式假定输入在 population 中。[交叉核对](../UniformAngles/check_uniform.py) 再独立生成这份输入，比较两边精确集合。联络的全局有理性、Riemann–Hurwitz 的几何输入、分支置换的分类、四次局部系及对应的实际代数性亦见手证。
