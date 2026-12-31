# 二阶周期检验的代数核

入口为 `SecondJet.JetInput.secondJet`。在主笔记的记号下，给出三个齐次次数 $d,d,s-d$ 上的检验
$$
 M(ab c)=0,\qquad a,b\in I_d,\quad c\in I_{s-d}.
$$
在 $s\ge2d-2$ 时，结论是存在系数矩阵 $A$ 使
$$
 F=\sum_{i,j} A_{ij}h_i h_j,\qquad
 \deg A_{ij}=d-e_i-e_j,\qquad A+A^\top\text{ 在多项式环上可逆}.
$$
负次数系数为零，零多项式允许属于任一齐次分量。

模块 | 已核验的推导
---|---
JetMonomial | 一次元生成的代数中，将检验拆到每个需要的三生成元单项式，含 $s=2d-2$ 的端点。
JetPair、JetInput | 在完美对偶及降极点公式下构造配对，逐项推出低行矩阵等式及两组 Euler 消去式。
JetRows、JetDegree、JetSquare | 在有零因子的交换环上从非零行列式选不同列，配平次数，补足高行，得到 $F\in I^2$。
JetQuadratic、JetConormal、JetRecover | 取齐次系数，微分重建，转移梯度行列式，证明对称部分可逆。
JetPolar | 区分 Jacobian 环 $T$ 和消去商环 $R=S/I$，通过中间次乘法和自交把 $\det C\ne0$ 从 $T$ 转移到 $R$。

输入界面 `TraceData`、`JetInput`、`DegreePart` 保留了标准分次、Gorenstein 对偶、Euler 及降极点恒等式、正则列及嵌套正则列的行列式性质。主定理的 self 参数表达 $\rho(b)\rho(P)$ 是 $\rho(P)^2$ 的倍数。这由一维顶次和原始有理类的非零自交给出。程序没有从复几何推出这些输入，亦没有把矩阵的双曲分拆、平坦族循环类与支撑写入 Lean，故不属于霍奇猜想或几何重构全链的形式化证明。

在已装固定版本的 Lean 和 mathlib 库时可运行

```powershell
python verify.py --packages '指向 .lake/packages 的路径'
```

脚本在临时目录从源码逐个编译，用 `--trust=0 -j1 -DwarningAsError=true` 检查模块的公理列表、证明依赖、局部模块内核回放与 `leanchecker --fresh`。`PATHS.txt` 仅负责读出主结论到各支撑定理的依赖路径，证明不导入它。
