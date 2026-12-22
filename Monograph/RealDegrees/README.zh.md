# 01-RD · 十一张实单项式邻域证书

依据研究提交 `53f90cfff7cc298c0101556d4853dc8b110cabbc` 的 [REAL-SPECTRA-67.md §§1–3](https://github.com/nuodeng33/open-math-lean-studies/blob/53f90cfff7cc298c0101556d4853dc8b110cabbc/MultiplicationBudget/general-degree/REAL-SPECTRA-67.md)，Git blob `2b5780a3f1aee1d42c4f882ea6bbe4e110b7a4a9`。固定输入 [real67.json](real67.json) 与原稿同一对象 `13d6b84ad90759bd90a1fe02d688d7f60f096642`。底层 `MatrixFormal` 来源仍是 `084c682fdabdd61b3dacb44b6bfecb195a22f322`。

**结论**　对表中每个 r，任取实系数多项式 p，若 `p.natDegree = r`，则从 1、X 和免费实线性组合出发，可以用表中数量的乘法精确得到 p。以下每份源码中主定理的全名为 `MultiplicationBudget.RealDegrees.Dr.universal`，将 r 换成十进制整数。

|乘法数|次数与证书|核验行数|
|---:|---|---:|
|5|[15](D15.lean)、[16](D16.lean)、[17](D17.lean)|51|
|6|[21](D21.lean)、[22](D22.lean)、[23](D23.lean)、[24](D24.lean)、[25](D25.lean)、[26](D26.lean)、[27](D27.lean)、[28](D28.lean)|204|

## 从实际门到任意实目标

与原稿使用相同门序。为了直接复用固定核心的两点差商证明，本包把每个门的乘积原样存下来。原稿中消去旧主元的线性组合改在下次读出时执行。候选点由原稿中心作单位三角换基得到，再舍入到分母 $S=2^{80}$。最后读出含常数和全部主元。因此检查的是 $r+1$ 个真实系数，包括最高项与全部低阶项。读出可动列和预条件矩阵重新选择。原稿采用的 $2^{-174}$ 网格与 $2^{-72}$ 半径另有自己的数据，不能混用两套界。

1. [Program](Program.lean) 的 `run_computes` 按门递归，只有两次读出的相乘增加预算。系数列用完整卷积。[Transfer](Transfer.lean) 的 `coeffs_rel` 对不同系数类型证明关系保持。`length_eq` 与 `matches_poly` 一同保证没有丢弃高次项。
2. [System](System.lean) 的 `Chart.system_center`、`Chart.system_cover` 在中心与整个闭盒上使用同一程序。后者对盒内任意两个点给出逐行差商，每一项落在相应闭区间内。区间乘法向外舍入。
3. [Box](Box.lean) 的 `Certificate.Row` 同时核对实际中心、差商、预条件误差及两项范数界。设 B 是候选预条件矩阵，J 是任意被包住的两点差商，e 是单项式目标。每行经内核计算给出
   $$
   \|I-BJ\|_\infty\le 1/4,\qquad
   \|B(F(0)-e)\|_\infty\le 2^{20}/S,\qquad
   \|B\|_\infty\le 2^{18}.
   $$
   源半径为 $2^{28}/S$，目标半径为 $256/S$。由 $2^{20}+2^{18}\cdot256+2^{26}\le2^{28}$ 得压缩自映射。区间推论由核心的 [roots_of_raw](../Legacy4371/MatrixCertificates/IntervalRoot.lean) 给出，包括 B 的单射性。`Certificate.near` 得到整个实闭盒的精确原像。
4. `Certificate.exact_all` 调用 [exact_coverage_of_local_monomial](../Legacy4371/MatrixCertificates/MultiplicationScaling.lean) 先把任意恰 r 次目标缩放到盒内，再还原输入和最终读出。允许负首项和退化低项。这里没有假定所求目标一般、首一或者具有指定实根。

## 重现

在仓库根目录运行，环境变量 `CORE_BUILD` 指向 [Legacy4371](../Legacy4371/README.zh.md) 的已核验空目录构建结果。检查器以 Lean 4.37.1、固定 Mathlib、单线程、`--trust=0` 与警告视作错误运行。

~~~sh
work=$(mktemp -d)
python3 -IB Monograph/RealDegrees/propose.py
python3 -IB Monograph/Audit/recompute_real_degrees.py
python3 -IB Monograph/verify_package.py RealDegrees --core-build "$CORE_BUILD" \
    --build-dir "$work/real" --report "$work/constants.json"
~~~

[候选生成](propose.py) 在默认模式逐字节复核证书源码。独立的[反向递推](../Audit/recompute_real_degrees.py) 与[数学审查](../Audit/REAL_DEGREES_REFEREE.zh.md) 重建了全部权重，另检查了置零首行的 11 个负例。数值不等式由 `decide +kernel` 核对，Python 生成器和浮点计算都不在 Lean 证明前提中。所有本地常量连同私有及编译器生成项由 [Audit](Audit.lean) 逐项打印公理，结果见 [AUDIT.json](AUDIT.json) 和 [DECLARATIONS.tsv](DECLARATIONS.tsv)。本批没有核验原表中的七乘行。
