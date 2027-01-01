# 352–354 的形式图芽核验

[独立包](./GermProof/verify.py) 使用 Lean 4.37.1 和脚本固定的 mathlib 等依赖。参数为 --packages 指向已编译的 .lake/packages 目录。每次在新目录构建 9 个模块，--trust=0、-j1、警告作错误。[实测日志](./GermProof/AUDIT.txt) 的 SHA256 为 e390a0853bce7dd9e7184885f3f07559f077ec41876b79cc03bb14771c516f7d。共审 28 条声明，仅见标准公理 propext、Classical.choice、Quot.sound 的子集。单独运行的观察程序查得从总定理至其余 27 条的证明项路径。各模块重放及 leanchecker --fresh GermAudit 通过，峰值提交量 3631 MiB。

## 一　形式输入

[Germ.Chart](./GermProof/GermParams.lean) 接受任意特征零域、长度至少四且各项介于零与一之间的有理分数表，两份零常项的形式幂级数。其一次项按 Frobenius 指数变量三阶递推，常规输入为 $(c_2,c_3)$，外平方输入为 $(-c_2,-c_3/2)$。正数表的严格不等式 $e_2^2>e_1e_3$ 及两枚一次项不同时消失均在包内证明。

[Germ.Chart.Link](./GermProof/GermLink.lean) 给两份正阶参数 $x,y$，阶 $b,c$。给维数至少四的矩阵，左上元归一，首行余项为零，向右下递推比例 $b/c$。另给一份首分量为一的形式解列 $v$。要求 $Jv$ 和 $v$ 前四分量分别在去掉公共对数后给出所定的二、三阶对数项与 $x,y$ 的复合。代码把对数项乘以对应阶数以清分母。

## 二　实际输出

[Germ.Chart.Link.universal](./GermProof/GermLink.lean) 从上述输入推出 $b=c$，并从原来两份 Chart 单独选出一份可逆形式幂级数和逆。无论再给哪份合格参数、解列和矩阵，都在这一张图上。证明包含三角截断、对数变换、消去常项、级数复合阶数与双向形式逆。

包中没有证明几何变分必给上述归一化数据。周期方程、解析延拓、曲线正规化的次数、奇点排除及循环支撑仍见 352–355 手证。
