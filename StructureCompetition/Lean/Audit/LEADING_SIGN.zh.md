# 第八章 · 奇次矩阵多项式的首项符号

[研究稿 MATRIX-POLYNOMIAL.md](../../MATRIX-POLYNOMIAL.md) 在导言中允许把 \(p\) 变为 \(-p\) 以规范首项。以下声明在 `StructureCompetition.MatrixPolynomial` 下，从原始多项式的实际求值直接验证这一归一化。`OddRealPoly` 只有实多项式 \(p\) 和次数为奇数两个输入，实对称、复 Hermitian 统一使用 `[RCLike 𝕜]`。

## 原映射与正首项代表

`LeadingSign.lean` 中的 `positive` 在首项为正时取 \(p\)，首项为负时取 \(-p\)。奇次排除了零首项。归一化保持次数。记所得代表为 \(p_+\)，输出等距变换 \(E\) 为恒等或整体取负。矩阵求值的定义为 \(E\circ p_+\)，`evaluate_val` 验证底层矩阵恰为原系数多项式的 `Polynomial.aeval`，数据始终是原矩阵。`continuous_evaluate`、`surjective_evaluate` 与 `proper_evaluate` 给出连续、满射和适当性。

`turns_iff` 与 `cut_iff` 证明分支的分隔点正是原多项式的严格局部极值，取负时极小和极大的角色互换。`LeadingSignTransport.lean` 的 `loci` 将三个集合都写成原 \(p\) 的谱条件。输出反射不改变每个输入点的邻域开性。稳定核夹在相等的稳健开集与逐点开集之间。

## 词和闭输出

* `LeadingSignRanges.lean` 的 `branchImage` 直接以 \(p(I_i)\) 定义，`branchClosure` 对它取闭包。`Covers` 检查每个标量目标距某一选中闭值域内的点至多为 \(\delta\)。`covers_iff` 对每个原字母子集分别给出与规范化区间检验的等价。`tau_eq`、`coverCount_ball`、`coverCount_global` 证明全线零容差、对称区间及全线任意非负容差下的最小覆盖数均保持。
* `LeadingSignOrder.lean` 通过反转对角元后特征多项式相同，证明 \(\lambda_i(-Y)=-\lambda_{n+1-i}(Y)\)，包括重数。负首项时反转的是输出位置，输入分支仍按原序编号。`feasible_iff` 用原开值域中的严格递增实数列刻画可行性。
* `LeadingSignWords.lean` 的 `component_input` 指定归一化前后的分量包含完全相同的输入点。`word_spec` 说明每个位置由哪个原输入分支产生，`word_bijective` 给出实际分量与可行词的双射。`closed_output` 按原输出的升序特征值和原分支闭像证明式 (2)。

## 计数、误差和表示

`LeadingSignCounts.lean` 的 `exact_count` 对原分量的闭像覆盖基数集合给出最小元 \(\binom{n+\tau-1}{n}\)。`count_le_degree` 是原次数下的上界。`ball_curve`、`sphere_curve` 和 `global_curve` 覆盖式 (4) 和式 (5) 的两支。球和球面要求半径为正，球面要求正阶。误差判据使用非负容差和正菜单预算。`global_infinite` 在扩展非负实数中给出最优全空间误差为无穷的充要条件 \(\tau>1\) 且 \(j\le n\)。

`LeadingSignNorm.lean` 中的 `large_ball_all_norms` 先固定共同测试球的半径阈值，再量化所有实范数。对同一批算子范数球内目标，用任意该范数计算误差，自适应误差为零，低于阈值的正预算严格正，达到或超过阈值为零。

`LeadingSignPolicies.lean` 的 `native_policy` 给出原映射两种分量规则的误差相等。`compact_minimality` 对任意非空紧测试集、正预算和连续满射成立，使用上层相应分量类型非空的明确条件。`global_minimality` 在扩展非负实数上不需要这一条件，`global_minima` 给出恒等表示同时取到两种最小值。`any_global_cover` 直接下界任意连续满射上层表示的实际有限稳健闭覆盖基数，不要求上层全部分量有限。这里没有由满射性推断上层稳健像稠密。

## 机械核对

在独立 WSL 目录、Lean 4.37.1 和 mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` 中构建。八个新增模块的 62 条公开定理与引理均按声明名核对 `#print axioms`，仅出现 `propext`、`Classical.choice` 和 `Quot.sound`。逐源 `--trust=0` 检查启用警告转错误。每个模块的新常量均已在各自的导入环境中重放。以下命令按本页范围列出重放目标。实际检查逐模块加互斥锁。

```bash
export LEAN_NUM_THREADS=1
d=StructureCompetition.MatrixPolynomial
lake build "$d.LeadingSignWords" "$d.LeadingSignNorm"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
for f in StructureCompetition/MatrixPolynomial/LeadingSign*.lean; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dpp.unicode.fun=true "$f"
done
for mod in "$d.LeadingSign" "$d.LeadingSignCounts" "$d.LeadingSignNorm" "$d.LeadingSignOrder" "$d.LeadingSignPolicies" "$d.LeadingSignRanges" "$d.LeadingSignTransport" "$d.LeadingSignWords"; do
  leanchecker --verbose "$mod"
done
```

| 源文件 | 公开定理及引理 | SHA-256 |
|---|---:|---|
| `LeadingSign.lean` | 13 | `016fc24c4bd4e90891435f9ee55f14a7322ba49858b3852b922ca11f97e095c8` |
| `LeadingSignCounts.lean` | 9 | `5c295511d85d90fb0df3988d6f9cc3aeaba62895f184b3daa5f862bde3c0b89d` |
| `LeadingSignNorm.lean` | 4 | `693fac936143688fabc858a7d749516c7f8f6c2dba90e73e6099e7c55a967e16` |
| `LeadingSignOrder.lean` | 6 | `9dade47dce9324c9b49a04dcc8793deeba33b101e01c1bffcb2ad2f8b63469be` |
| `LeadingSignPolicies.lean` | 6 | `0a57d461fa41605f227d0747b416e9ae7835bcf8c84b4a79245e6d6914a1dd88` |
| `LeadingSignRanges.lean` | 9 | `f0d33924e2af15ff96724abe0011cfdad8d6cba0cca23c90de9548cd3037ab40` |
| `LeadingSignTransport.lean` | 10 | `adef450a1ddf6e0ca7fc3d4a2dd70909986cbc6bb5a8dcee6d7f56b2e61f8987` |
| `LeadingSignWords.lean` | 5 | `13c164ee35e048eac500b446f3ce023b9c0e2df96d879c52a9344ab05807d992` |
