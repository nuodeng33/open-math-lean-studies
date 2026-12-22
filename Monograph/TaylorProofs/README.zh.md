# 第一章　Taylor32 的证书、平方根与矩阵程序

[原稿](../../MultiplicationBudget/degree32/taylor_exp/manuscript.tex#L32-L128) 取 `084c682fdabdd61b3dacb44b6bfecb195a22f322`，Git blob 为 `bad821bbda594150f56ead8b1129745a4ee01cea`。[证书](../../MultiplicationBudget/degree32/taylor_exp/certificate.json) 的 Git blob 为 `60475f42b1982ecbba38789eed8cb70362921c45`，SHA-256 为 `6d70b50b9fdf2f8c07d83076fac2b9f9043ad88a81a48f46590f0debbf2f3794`。多项式成本主定理沿用 [Taylor32.exact_cost](../Legacy4371/MatrixCertificates/Taylor32Cost.lean)。以下编号中的 Lean 声明默认前缀为 `MultiplicationBudget.Taylor32.Paper.`。

## 01-TQ　六乘法证书的精确量化

令 $T_{32}=∑_{k=0}^{32}X^k/k!$，$q=32!T_{32}(24X-1)/24^{32}$，$S=2^{80}$。以 35 个权重的二进有理数中心为原点，变量 $x$ 表示 33 个激活位置的偏移量。固定的是从零开始计数的第 1 和 23 号位置。$F$ 按 $0,…,32$ 次给出原电路的单项式系数，$y_0$ 表示逐项取最近 $1/S$ 格点的目标。$B$ 表示实预条件矩阵。

|原稿步骤|模块与声明|已证内容|
|---|---|---|
|第 46–56 行|[Coefficients](Coefficients.lean) 的 `coeff_binomial`、`unique_nearest`、`max_error`|用错排数公式写出每个系数，证明最近格点唯一。用 $1/S$ 为单位时，最大误差恰为 $6299288565754553/13177032454057536$，在 2 次项达到。|
|第 56–72 行|[Derivative](Derivative.lean) 的 `MultiplicationBudget.SharpCube.derivative_mem` 与 `derivative_bound`|在真实电路上求严格 Fréchet 导数，把每个坐标方向的导数放入已验证的区间，再证明诱导无穷范数界。源立方含边界。|
|第 62–78 行|[Quantitative](Quantitative.lean) 的 `certificate`、`residual`、`derivative`、`norm_exact`、`movement`|对 $‖x‖_∞≤2^{-42}$，$S‖B(F(0)-y_0)‖_∞≤3474$，$S‖I-BDF(x)‖_∞≤28787868873310678$，$S‖B‖_∞=190567282795231309306265600$。第 23 行的绝对行和达到最大值。目标误差各坐标至多 $1/S$ 时，更新后的偏移范数至多 $10178/S$。|
|第 74–79 行|[Preconditioner](Preconditioner.lean) 的 `residue`、`nonsingular`、`nonzero`，以及 `invertible`|整数分子按模 101 做四次换行和三角分解。每行都与原始整数矩阵比对。行列式余数是 55，故整数行列式非零。实线性算子的双射性还由割线误差独立证明。|
|第 49–56、76–81 行|[Realization](Realization.lean) 的 `unique_offset`、`unique_real_solution`、`offset_small`、`labelled_solution`|闭盒内每个允许目标有唯一实偏移解。该解给出 $q$ 的多项式恒等，六门因子次数依次为 $(1,1),(2,2),(4,4),(4,8),(8,12),(12,20)$。唯一性仅限指定盒及该参数化。|

反代换与末端缩放见 [Taylor32.six_products](../Legacy4371/MatrixCertificates/Taylor32Result.lean)。这里不涉及机器舍入后的数值稳定性。

## 01-TS　五门障碍的形式幂级数版本

对照第 83–124 行。令 $u=X^{-1}$。把原稿的 $L$ 写成 $X^{16}B(u)$，$B(0)=1$。这样 $L^2=q$ 等价于 $B(u)^2=u^{32}q(1/u)$。Lean 用 `Polynomial.reflect`、`PowerSeries ℝ` 表述该等式。

* [SquareRoot](SquareRoot.lean) 的 `square`、`agree` 和 `unique_root` 用全阶递推给出常数项为 1 的平方根存在唯一性。两平方在第 0 至 $n$ 阶一致时，两个根的第 $n$ 阶也一致。
* [Obstruction](Obstruction.lean) 的 `inverse_coefficient` 核对第 0 至 17 阶的有理数卷积。所得第 17 项是 $-4514400312954241/277326388342554624$，即 $L$ 的 $X^{-1}$ 项。
* 若首一 16 次 $s$ 满足 $\deg(q-s^2)≤14$，则 `square_error` 证明 $u^{18}$ 整除 $B(u)-u^{16}s(1/u)$，`forced_zero` 推出第 17 项为零。结合 [TaylorLower.five_centered_square](../Legacy4371/MatrixCertificates/Taylor32Five.lean) 得到 `no_five`。这和历史包通过多项式候选根的第 15 次误差作反证的路线相互核对。

## 01-TM　同一套实权重

[MatrixProgram](MatrixProgram.lean) 对应第 32–42 行。完整前缀为 `MultiplicationBudget.MatrixProgram.`。用 `UniversalQuery.Weights` 表示每个因子和末读出的实线性组合，`execute` 在原矩阵上依次乘出各寄存器。由 `map_execute` 得到 `fixed_size` 和 `all_sizes`。下界只需在每一个实标量矩阵上代入程序，再由无限域上的多项式恒等定理恢复原模型。

`matrix_taylor_exact` 给出一套六乘法实权重同时适用于所有阶实方阵。对任一固定正阶，若一套权重对该阶全部输入都实现 $T_{32}$，则程序至少用六乘法。下界不涉及只要求在单个给定矩阵上正确的程序。

## 重建与审查

先依 [核心说明](../Legacy4371/README.zh.md) 保留已核验的核心构建。另起空目录运行

~~~sh
python3 -B Monograph/TaylorProofs/check.py --core-build "$CORE_BUILD" \
  --build-dir "$FRESH_DIR" --report "${TMPDIR:-/tmp}/taylor-details.json"
~~~

检查器从 [Refinements](../Refinements/README.zh.md)、[Extensions](../Extensions/README.zh.md)、[Histories](../Histories/README.zh.md) 的已核验源码重建实际依赖的 13 个上游模块，逐一重放。随后对本包 9 个模块执行同样的严格编译和重放。每个模块均使用 Lean 4.37.1、`--trust=0`、警告视为错误。通过 [410 项常量公理核对](AUDIT.json) 和 [90 项具名证明清单](DECLARATIONS.tsv)，只依赖三项标准公理的子集。审查见[独立数学复审](../Audit/TAYLOR_PROOFS_REFEREE.zh.md)。复跑默认核对本包两份记录，维护者可用 `--record` 更新。
