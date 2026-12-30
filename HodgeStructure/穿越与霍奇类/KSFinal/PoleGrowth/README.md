# 一阶递推的缺口强制后续行列式逐阶增长

[几何手证](../PolarBridge/TANGENTCOST.md)把 K3 候选实际产生的一阶极点，转成两档首一递推的精度差。这里用 Lean 4.37.1 实际推导这份精度差如何产生一整段精确行列式费用。几何与形式化的分界见下。

## 结论

系数域 $K$ 为任意含有理数的域，取导子 $\partial$。从任意 $x\in K[[t]]$ 取逐系数 Taylor 列，再在真实截断环模 $t^{n+1}$ 读出。

* [first_gap](KSFinalPlPrices.lean) 给出的假设是中央最低首一递推次数为 $s$，而一次层的首一递推次数至少为 $s+g$。该谓词只检查第零和第一阶。
* [first_interval](KSFinalPlIncrement.lean) 得到首个 $s+j$ 阶 Hankel 行列式的消失阶恰为 $j$，只需 $0\le j\le g$。
* [growth、determinant_growth](KSFinalPlExact.lean) 分别对全部子式和一枚可动中心子式证明，在第 $n$ 阶同时消掉所有 $r+1$ 阶子式的最小 $r$ 恰为 $s+n$，只需 $0\le n\le g$。若 $n>g$ 仍有下界 $s+g$。
* [reselect](KSFinalPlExact.lean) 允许每阶取任意非空候选族，只要该阶每个候选都满足同一份第零与第一阶界。每阶最低费用仍然是这个精确值。不同阶的候选不要求彼此相容，也不必共用初始数据。
* [long_range、long_minimum](KSFinalPlLengths.lean) 使用相同的统一定理和 K3 几何手证中的整数。整数按阶乘和幂实际计算，使用 Lean 内核化简。精确的区间上界为
$$
       59228758477329853731709789957410679257670625787003142441035581444742215120608456431996565667281108992000000 .
$$
这一层是代数定理的算术实例，仍需假设几何导出的 first_gap 条件。

## 回放与范围

保留同一父目录下的 [OneDet](../OneDet/README.md) 与 [RamifiedJet](../RamifiedJet/README.md)。使用脚本所列依赖版本运行

~~~text
python verify.py --packages /path/to/project/.lake/packages
~~~

[脚本](verify.py) 在空临时目录中重编 20 个 Lean 模块，选项为 --trust=0、-j1、-DwarningAsError=true。检查[28 项声明](KSFinalPoleGrowthCheck.lean) 只用 propext、Classical.choice、Quot.sound 范围内的公理，另检验[43 条证明项路径](PATHS.txt) 并作 leanchecker --fresh 内核回放。回执为 verified.txt。

[可见分组](../PolarBridge/VISIBLE.md)、局部上同调、K3 具体几何、初始极点迫使的递推下界均是手证。本包没有把这些环节宣称为 Lean 端到端，也未假设霍奇猜想本身。
