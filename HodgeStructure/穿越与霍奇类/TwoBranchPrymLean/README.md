# 两点覆盖的四份有限域证书

对应[数学手证](../TwoBranchPrym/README.md)。运行 `python verify.py`，使用 Lean 4.37.1。在临时目录逐模块以 `--trust=0 -j1 -DwarningAsError=true` 重编，按源码次序核查 91 个命名声明的公理至多为标准三项，检查 44 条证明项的引用路径，执行 13 个本地模块回放和 `leanchecker --fresh`。本次输出在 [AUDIT.txt](./AUDIT.txt)，只读路径检查器为 [PATHS.txt](./PATHS.txt)。Windows 可选本机内存门控变量 `BRANCH_PRYM_LOCAL_GUARD=1`。

## 一　四个剩余域

[Plane](./BranchPrym/Plane.lean) 用直线方程 $z=ax+by$。每枚直线列出四个点的下标和交点多项式比例系数 $k$，按位置计重。内核在 $t=0,1,2,3,4$ 核查
$$
       F(1,t,a+bt)=k\prod_{j=1}^4(x_j t-y_j)
$$
及各点在曲线、直线上的条件。两边次数至多四，手证中这些值确定整个齐次四次式。另核查 $(\xi^e)(-a-b)^{(q-1)/p}=1$，即取 $L=z-ax-by$ 的直线相位。每行数据均用 `decide +kernel` 验算。

* [F61](./BranchPrym/F61.lean)、[F71](./BranchPrym/F71.lean) 用 31、49 条直线给出加权零系数和非零右端。由[一般证书](./BranchPrym/Certificate.lean)在相应特征的非零交换环中排除方程组的解。仅列实际使用的点。
* [F19](./BranchPrym/F19.lean)、[F31](./BranchPrym/F31.lean) 用 11、21 条直线给出一次项，另取两条直线删去与两分歧点共线的另两个点，保留六个有重数位置。内核分别核对全部基域点数、直线及组合。六点列表可按删去每行第一枚下标独立核对。
* [B19](./BranchPrym/B19.lean)、[B31](./BranchPrym/B31.lean) 另给 22、26 条直线的方阵和逆矩阵。[Rank](./BranchPrym/Rank.lean) 证明任一相应特征交换环上的齐次零和解逐点为零。此处只核查 Weil 界所需的整数不等式。由它排除有理 $p$ 挠点的几何推论在手证第七份。

## 二　组合至射影迹差

[Trace](./BranchPrym/Trace.lean) 计算平方零参数下的六次射影迹。[Combine](./BranchPrym/Combine.lean) 以对应直线方程、迹、行列式及逆特征公式为输入，直接得到 $q^3(I(T)-I(T^{-1}))=-\epsilon$。定理 `BranchPrym.first_marker` 和 `BranchPrym.second_marker` 实际调用了各自的系数组合证书。[Lift](./BranchPrym/Lift.lean) 单独计算二步商上三次、五次的幂等式及节点链垂直次数。

把点值识别为相交除子、把约束解释为 Kummer 覆盖、由 Weil 界推出局部存在、由投影差传给无限层等仍是数学手证。[Python](../TwoBranchPrym/check_twopoints.py) 的全表消元和二、三次扩域点数是独立复算。
