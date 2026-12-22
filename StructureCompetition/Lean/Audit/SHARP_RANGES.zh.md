# 第八章 §3 · 降支、严格极值与私人区间

对应 [MATRIX-POLYNOMIAL.md §3](../../MATRIX-POLYNOMIAL.md#3-sharp-degree-bound-and-stability)。本轮从 Lean 已有的升支覆盖、次数上界和系数邻域定理出发，单独给出原稿中的逐支几何关系。声明均在 `StructureCompetition.MatrixPolynomial` 中。这里沿用原稿正首项约定，见 [两种首项符号](LEADING_SIGN.zh.md)。

## 任意取等多项式的逐支结论

设 \(\tau=(\deg p+1)/2\)，以零开始编号，记 \(A_i=\overline J_{2i}\) 为升支闭值域，\(D_i=\overline J_{2i+1}\) 为降支闭值域。共有 \(\tau\) 个升支和 \(\tau-1\) 个降支。

* `SharpRanges.lean` 用升支单独覆盖整条实线，加上覆盖数的取等条件证明每个 \(A_i\) 不可删去。`rise_private_exists` 因而给出只在该升支中的点 \(z_i\)。`RisePrivate.after_max` 和 `RisePrivate.before_min` 从两端逐支推进，得出 \(z_i\) 严格高于前面各极大值、严格低于后面各极小值。
* `SharpRangesGeometry.lean` 的 `sharp_descent_eq` 证明 \(D_i=A_i\cap A_{i+1}\)，包括相接的两个端点和最外层的无界升支。`sharp_descents_ordered` 给出强分隔。只要 \(i<j\)，每个 \(x\in D_i\) 和 \(y\in D_j\) 都满足 \(x<y\)。
* `SharpRangesPrivate.lean` 的 `sharp_private_points` 证明所选的 \(z_i\) 严格递增，对全部原始分支均有 \(z_i\in\overline J_b\iff b=2i\)。`sharpPoly_geometry` 将结论应用于式中指定的积分多项式族，包括一次多项式。此时只有一个升支，没有待检查的降支。

## 原稿中的积分族

`SharpRangesFamily.lean` 的 `sharpPoly_integral` 对所有实参数、所有实上限证明
\[
p_\epsilon(x)=\int_0^x\prod_{i=1}^{r-1}\big((u-i)^2-\epsilon^2\big)\,du.
\]
它核对了形式反导数的零点值和导数，再使用微积分基本定理。\(r=1\) 的空积和 \(x<0\) 都包含在该命题中。

当 \(0<\epsilon<1/4\) 时，`sharpPoly_extrema_order` 把每对 \((i+1)-\epsilon,(i+1)+\epsilon\) 精确识别为排序后的第 \(2i,2i+1\) 个极值点。`descent_turns` 与 `sharpPoly_pair_turns` 证明前者严格局部极大，后者严格局部极小。降支值域之间的严格分隔使用充分小正参数所给的取等条件，未将该条件扩大到整个 \(0<\epsilon<1/4\)。

## 在系数开邻域内保持的余量

`SharpRangesStable.lean` 的 `sharp_private_stability` 先固定见证 \(z\)，再选完整 \(D+1\) 维系数空间中的开邻域、测试半径 \(R>0\) 与公共余量 \(\delta>0\)。在整个邻域内，对每个见证同时成立

\[
\begin{aligned}
 z_i\in \overline J_b^{\,\delta}&\iff b=2i,\\
 |y-z_i|\le\delta&\ \Longrightarrow\
       (y\in\overline J_b\iff b=2i),\\
 |y-z_i|<\delta&\ \Longrightarrow\
       (y\in J_b\iff b=2i).
\end{aligned}
\]

第一行检验扩大值域，第二、三行检验原来的闭、开值域。所有邻近多项式仍有满数互异实临界点，降支仍严格有序且等于邻支交集，并对每个 \(L\ge R\) 保持 \(\tau_\delta(L)=\tau\)。`sharpPoly_private_neighborhood` 给出逐个充分小正参数的对应系数邻域。邻域和正余量均可依赖该中心。结合已有的 [系数空间稳定性](STATUS_COEFFICIENTS.zh.md) 与式 (4)，同一标量排除余量控制所有阶数的次阈值菜单。

## 机械核对

在独立 WSL 目录、Lean 4.37.1 和 mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` 中构建。五个模块的 20 条公开定理及引理逐一核对 `#print axioms`，仅出现 `propext`、`Classical.choice` 和 `Quot.sound`。逐源 `--trust=0` 启用警告转错误。每个模块的新常量均已在各自的导入环境中重放。以下命令按本页范围列出重放目标。实际检查逐模块加互斥锁。

```bash
export LEAN_NUM_THREADS=1
d=StructureCompetition.MatrixPolynomial
lake build "$d.SharpRangesFamily"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
for f in StructureCompetition/MatrixPolynomial/SharpRanges*.lean; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dpp.unicode.fun=true "$f"
done
for mod in "$d.SharpRanges" "$d.SharpRangesFamily" "$d.SharpRangesGeometry" "$d.SharpRangesPrivate" "$d.SharpRangesStable"; do
  leanchecker --verbose "$mod"
done
```

| 源文件 | 公开定理及引理 | SHA-256 |
|---|---:|---|
| `SharpRanges.lean` | 5 | `fea559c9ebd098410596a6aa03fe42ce382adff1df62f222886a44721c96da43` |
| `SharpRangesFamily.lean` | 5 | `ea2f2d97cbeeadd484596cf12e49e8a30eccf3a51d4d35b72d11712e20b06b4f` |
| `SharpRangesGeometry.lean` | 5 | `87f5ffa7a80bc0082150111b4b79e1c1490b438c24449cc9dd16eca958ff7fa1` |
| `SharpRangesPrivate.lean` | 4 | `67e6118773dc1372ae434354e10e34e582de9996e94846111df787ea1f31bceb` |
| `SharpRangesStable.lean` | 1 | `54b5ce62234b5b1bad1713e6852cf2f65d00362199849555ef0b89f012a81cc4` |
