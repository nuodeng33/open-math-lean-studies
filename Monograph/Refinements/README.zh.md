# 第一章两组 33 维证书的定量核验

固定研究快照 `084c682fdabdd61b3dacb44b6bfecb195a22f322`。原稿见 [degree30/manuscript.tex 第 234–240 行](../../MultiplicationBudget/degree30/manuscript.tex#L234-L240)及[第 314–323 行](../../MultiplicationBudget/degree30/manuscript.tex#L314-L323)。参数、预条件器和整数区间取自 [Legacy4371](../Legacy4371/README.zh.md) 已核验的 B 类 20 次寄存器参数图。保留原版证明，另用文稿中的紧界重做定量核对。

记 $S=2^{80}$。表中残差为预条件后中心残差的上界，收缩和位移也是上界。只有算子范数一列为精确值。四列数均须除以 $S$。

|编号与中心|残差|收缩|算子范数|位移|
|---|---:|---:|---:|---:|
|01-31-Q · $X^{32}+X^{31}$|117354|564658619451106653598995|13073965564867713784225784289|114875362513244308|
|01-32-Q · $X^{32}+κX^3$|2136|580226194220600339741156|228908110928064975364982995|6731077574324244995|

这里 $κ=-788978928213/70368744177664$。在参数空间和系数空间都取上确界范数。第一组收缩因子小于 1/2，算子范数小于 10815，整个目标闭立方上的位移小于源半径 $2^{-23}$。第二组对应 0.48、190 和 3/524288。

## 证明链

1. [Estimates.lean](Estimates.lean) 定义 `MultiplicationBudget.SharpCube.Valid`。中心值与区间割线对实际程序计算。每行分别约束误差矩阵、预条件后的中心残差、预条件器绝对行和。整数乘法后按有向舍入给出位移上界，保留边界等号。
2. `MultiplicationBudget.SharpCube.exact_norm` 的上界由所有行的绝对行和推出。下界取最大行的符号向量，因而在实算子范数中取得。最大行为从零开始的第 9、23 行。另由 `preconditioner_injective` 得到方阵单射。
3. [Boundary.lean](Boundary.lean) 的 `MultiplicationBudget.Boundary31.Sharp.certificate` 和 [Sparse.lean](Sparse.lean) 的 `MultiplicationBudget.Cubic32.Cert.Sharp.certificate` 各核验 33 行，分为四个内核计算模块。每个命名空间分别导出 `residual`、`norm_exact`、`strict_contraction`、`movement`、`paper_bounds` 和 `sharp_cover`。
4. `MultiplicationBudget.SharpCube.covers` 使用 `covers_raw_of_bounds` 的实不动点和六门可计算性。两个 `sharp_cover` 的量词是任意次数至多 32 的实多项式，只要求所有 33 个系数分别距指定中心不超过 $2^{-38}$、$2^{-26}$。结论是 `Computes (inputs ℝ) 6 p`。此处是两块局部覆盖，不给出所有 32 次目标的稠密性。

## 复现

在干净检出中使用 Lean 4.37.1 和锁定的 Mathlib。已具备完整受检核心目录时可以从最后一行开始。省略 `--core-build` 时检查器另建并核验核心。

```sh
cd Monograph/Legacy4371
lake exe cache get
python3 -B verify.py --build-dir .lake/clean-core
python3 -B ../Refinements/check.py --core-build .lake/clean-core
```

[check.py](check.py) 在空目录逐源严格编译，警告视为错误，并按模块重放。实际记录为 [12 个模块、241 项公理打印](AUDIT.json) 和 [95 条具名证明及直接依赖](DECLARATIONS.tsv)。`Audit.lean` 以 `import all` 纳入私有常量，逐项比对 `#print axioms` 与 `Lean.collectAxioms`，只允许三项标准公理的子集。初次审计缺少 `module` 声明，修复后从空目录完整重跑。
