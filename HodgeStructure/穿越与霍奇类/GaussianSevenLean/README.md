# GaussianSevenLean

[几何手证与计算](../GaussianSeven/README.md)的局部形式化。Lean 4.37.1，仅用 Lean 自带模块。执行

~~~text
python verify.py
~~~

[核验输出](./AUDIT.txt)列出 47 个声明、公理检查、11 条证明项调用路径、6 个本地模块与 fresh 内核回放。每个本地文件从干净目录以 --trust=0、单线程、警告视为错误重新编译。可选环境变量 GAUSSIAN_SEVEN_LOCAL_GUARD=1 在 Windows 上启用进程启动前的物理与提交内存检查。

| 模块 | 已证明部分 |
|---|---|
| [Signature](./GaussianSeven/Signature.lean) | 三个类的年龄与权，给定 Chevalley–Weil 维数等式后得到签名和零不变量的维数判定 |
| [Mobius](./GaussianSeven/Mobius.lean) | 在零、线、含六条线的平面模型上对任意有限带符号权表作加权消去，从三项已清分母的读数推出正值并取得一枚正权对象 |
| [Correction](./GaussianSeven/Correction.lean) | 三个已给分数的合并、唯一值、余数和七次调标的环等式 |
| [Widths](./GaussianSeven/Widths.lean) | 从两个极端圆权及奇偶条件得到支撑所需整数移位，奇秩相邻签名的中心阶整除 |
| [Blocks](./GaussianSeven/Blocks.lean) | 对任意块指标，由所有共轭方程推出相同净次数，二次重复的多项式恒等式，819 份的系数反例 |

有限数据表、整数递推程序、平坦格几何、覆盖与群的存在性、GRR、酉群与周期微分、实际代数对应、霍奇群分类和所有一般几何应用均未在这里形式化。严禁据本包宣称整项霍奇结论已有端到端 Lean 核验。
