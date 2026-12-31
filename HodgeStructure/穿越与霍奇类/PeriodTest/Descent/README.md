# 有限阶带支撑下降的代数核

主入口为 `RelativeDescent.returnPairing`。这里验证权和极点阶的有限三角递推、首行迹、终端闭性和指定测试之间的配对传递。几何对象的存在、Serre 对偶、支撑比较及其霍奇解释仍为手证输入。

* `FiniteRows` 和 `SupportTriangle` 用三个算子表示 Čech 微分 $c$、普通外微分 $d$ 与乘 $df$ 的算子 $t$。三角形的第 $p$ 行保留 $1\le k\le r+2-p$。由 $d^2=t^2=dt+td=0$ 推出下一行方程右端闭，逐行利用输入的低次正合求原像。最后一行 $p=r$ 恰好保留 $k=1,2$ 两格，足以检验 $d x_{r,1}+t x_{r,2}=0$。代码没有把最后一行的这个等式预设为条件。
* `RadialTrace` 从乘 $f$、乘 $f^{-1}$、Leibniz 和 Euler 收缩关系推出逆幂的求导公式、带阶乘的极点约分和水平权零读数的返还。代码中的 integral k 使用 $k! / f^{k+1}$，下标从零开始。
* `SupportTrace` 和 `CechConnection` 把正权顶次积分的 Stokes 恒等式送回负权首行。配对分离和有限层到环境顶次上同调的单射保留为输入。由此求出一组权零的带支撑代表并验证逐项闭性。
* `TraceGrid`、`TraceTransfer` 和 `ReturnPairing` 将三角递推对转置边界的配对写成有限求和。主结论同时对任意多份配对测试成立，使用同一份闭代表。测试对象必须提供正权顶形式的替换、归一化迹以及具有规定范围的转置边界。这里的转置用复形的线性对偶表示。没有假定任意 Čech 顶余链均已有一个与外微分严格交换的层迹。

## 怎样复核

```powershell
python verify.py --packages '指向 .lake/packages 的路径'
```

脚本核对固定依赖版本，在新临时目录按 `--trust=0 -j1 -DwarningAsError=true` 重编译，核对每条定理的公理、主定理到全部支撑定理的实际依赖路径，最后回放本地模块及 `leanchecker --fresh`。`PATHS.txt` 仅用于观察证明路径，证明文件不导入它。
