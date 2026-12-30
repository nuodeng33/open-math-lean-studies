# 同一个四次观测的精确恢复次数

先看 [COST.md](COST.md) 中的数学定义和证明。恢复目标是迹正交投影 $P$。观测 $R$ 是先将输入自伴化，再与实际四次张量缩并所得的算子，$H$ 为已知输入自伴投影。这里的次数指满足 $p(R)H=P$ 的单变量多项式 $p$ 的最低次数。

## 核心结论

- [KSFinalExact](KSFinalExact.lean) 中的 `KSFinal.Frame.exact_regular` 是正则偶 Clifford 模的完整代数声明。二次空间秩 $d=n+1\ge4$，一次空间维数 $m=2^n$。同一个非零四次交替形式在所有周期圆及 Spin 下不变，具有所需的坐标表达，从它读出 $d$ 并恢复投影的最低多项式次数恰为 $n+2=d+1$。上界与下界使用同一个模型、同一个输入和同一个目标。
- [KSFinalMeasured](KSFinalMeasured.lean) 中的 `Forms.axis_count` 对 $d\ge2$ 直接计算 $R(1)$。`Forms.measured_degree` 对所有合格的 $m>4$ 体系给出一个精确恢复多项式。其次数为 $d+1$，且不超过 $\lfloor\log_2(m^2)\rfloor+2$。
- [KSFinalSharp](KSFinalSharp.lean) 中的 `Triple.sharp_packet` 取任意一套满足关系的原有矩阵。三份复制后，其中第三份将方向同时变号，对实际四次观测所得的最小次数等于 $d+1$。这里并未假设每个未复制体系都达到等号。

## 依赖顺序

1. [KSFinalDegree](KSFinalDegree.lean) 用一个多项式在互异残余值上的根数控制次数。[KSFinalCost](KSFinalCost.lean) 由偶数方向子族的符号空间估计方向数。
2. [KSFinalTriple](KSFinalTriple.lean) 至 [KSFinalAmplified](KSFinalAmplified.lean) 在三阶块矩阵中构造所有残余特征值。[KSFinalTransport](KSFinalTransport.lean) 与 [KSFinalFlatten](KSFinalFlatten.lean) 传入通常矩阵，接回实际四次观测。
3. [KSFinalCompanion](KSFinalCompanion.lean) 至 [KSFinalCostLaw](KSFinalCostLaw.lean) 证明一套可实现四种符号组合的辅助算子就足以使下界达到。每个候选还要有独立的变号对称性以保证迹正交。
4. [KSFinalRight](KSFinalRight.lean) 至 [KSFinalFourSigns](KSFinalFourSigns.lean) 在真正的正则表示上实现全部四种符号组合。最后 [KSFinalExact](KSFinalExact.lean) 将这一路与同一个四次交替形式的上界合并。

## 重放与边界

请保留父目录和同级的 [Power](../Power/README.md) 源码。在本目录运行

```sh
python verify.py --packages ../../Lean/.lake/packages
```

脚本核对九份依赖的 Git 提交，将三个来源的 80 个模块按依赖序在临时空目录重编。采用 Lean 4.37.1、`--trust=0 -j1 -DwarningAsError=true`，分别审计父目录 226 个、Power 194 个、本目录 89 个公开声明。另编 [PATHS.txt](PATHS.txt) 中只读观察器，验证 85 条定理路径。最后执行 `leanchecker --fresh KSFinalSharpCheck`。核对哈希与结果见 [verified.txt](verified.txt)。

这是四次交替张量及其允许的一类恢复运算的精确结论。没有证明任意非线性或多变量算法的代价下界，没有把数学上的多项式次数当作直线程序乘法次数。也没有给出任意周期上 $\Omega$ 的代数循环或外部 K3 曲面的 Kuga–Satake 对应。
