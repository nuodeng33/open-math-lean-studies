# 361、362、364 的共同椭圆曲面公式核验

[独立脚本](./TrigProof/verify.py) 使用 Lean 4.37.1、固定 mathlib 等依赖和 --packages 传入的依赖目录。对新目录中 8 个模块逐个以 --trust=0、-j1 和警告即错误重编。审计 30 条声明，只含标准公理 propext、Classical.choice、Quot.sound 的子集。独立的只读观察程序将两条总定理连到另外 28 条声明，包含显式坐标构造体的定义。全部模块重放、leanchecker --fresh TrigAudit 均通过。[日志](./TrigProof/AUDIT.txt) 的 SHA256 为 3cc748ca5f426429c2b658869a05e4472406b7090155fc3bf40df34c13e2ed65。峰值提交量 3027 MiB。

[Trig.hesse_coupling](./TrigProof/TrigCorrespond.lean) 在任意特征零域上核验 361–362 的变换。首侧从三次平面方程的 Fourier 坐标以及三次根开始，推导三次范数积、变换后的标准方程和一般开坐标中的映射。另一侧从两枚根的积和原曲面方程推到同一参数的三次方程，包含两个根式倒数之差的系数公式。

[Trig.legendre_coupling](./TrigProof/TrigCorrespond.lean) 核验 364 两边给同一 Legendre 曲线。首侧输入 $R,w,z$ 和 $U$ 的仿射坐标关系，另一侧输入 $a,b$ 互逆及对应四根的曲面方程。推得两端映射及 $dL/V$ 按 $w$ 求导的两个系数恒等式。导数的代数数值写成具体有理表达式，未把 Kähler 微分本身编码入包中。

均是代数坐标层正式证明。开闭部比较、图的推拉、相对迹、特征投影和单值等仍为手证。
