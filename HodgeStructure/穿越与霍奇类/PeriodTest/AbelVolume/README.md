# AbelVolume

[第 312 份](../312-abel-point.md) 中欧拉卷积最高项计算的 Lean 4.37.1 核验。主入口为 [AbelVolume.indicator](./AbelVolumeMain.lean)。

取 Abel 同构后的同一份 Jacobian。用乘法表示张量积。A 是点群，R 为可构造函数的欧拉卷积环，δ 将一点送到对应的点函数，χ 为全体欧拉积分再乘卷积单位，w 是常数一函数。

令 h=k+1 为一般处的局部系统秩，e=2g−2。列表 L 每一项是一枚跳点，在重数 m 时重复 m 次。P 为对称幂母函数截断至 e 次的有符号项，第 e 次只保留 K 表示的典范点。T 是从第 e 次开始的常数尾去掉 w 与位移后任意有限截断，只要求其直到 ke+length(L) 的各系数恰为 (−1)^i(b+i)，其中 b=g−1。设 r=he+length(L)。

证明给出
$$
 [X^r]\left((P+wX^eT)^h\prod_{u\in L}(1+\delta(u)X)\right)
       =\delta\left(K^h\prod_{u\in L}u\right).
$$

* Tail 从有符号一次序列逐项推出二阶及高阶差分消失，只要求 r−e≥2。
* Action 计算平方零项的展开、卷积中的常值项积分规则及截断顶项。允许零因子。
* Peak 消掉一次出现常值尾的项。
* Jumps 处理任意有重数的跳点表。
* Main 由各阶欧拉积分二项式输入、w 的积分及点函数的卷积规则得到最终点函数式。

输入仍包括几何卷积模型、普通对称幂积分表、Riemann–Roch 给出的尾及指定点、点函数乘法性、秩一扭与反常层部分。这些在第 312 份作手证，当前 Lean 只证明上式，不涉及 Chow 循环的构造。

核验时用此目录的 lean-toolchain 及 verify.py 固定的依赖提交。在本目录中将下方占位符替换为 mathlib 依赖包的父目录后运行。

```powershell
python -B verify.py --packages '<path-to-packages>' --fresh
```

逐项检查声明公理与最终定理到每一份前置项的实际依赖路径，随后回放本地六个模块及完整依赖。PATHS.txt 是独立观察程序，没有被任何证明模块导入。AUDIT.txt 记录本轮回放。
