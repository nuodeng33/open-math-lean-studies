# 第五章任意子族能量与原模型缺口量级独立复现

**第四关通过。** 复查入口 `Variations.Main` 和 `Variations.Energy`，固定研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322`。由 `git show` 独立取得 [ENERGY](../../MultiplicationBudget/general-degree/ENERGY.md) 与 [ROBUST-GROWTH](../../MultiplicationBudget/general-degree/ROBUST-GROWTH.md)，SHA-256 分别为 `f63cc19a52fc9f9d86d8752b6b25c514865500435ac783b62cc0ee09f4589177` 和 `825627097a82d295806f0c0e467e6acf5d5c18a1c1355e2f35b5ccfd3a3a36b6`。

## 量词与边界

* `estimate` 先由真实输出没有非零有理恒等式得到**同一个**特征零域点、程序、有效门数 \(n\le m\)、输出与费用。其后同时量化任意 \(I\subseteq\{0,\ldots,n-1\}\) 和整数 \(1\le d_0\le M\)，仅要求 \(i\in I\) 的新主元次数 \(z_i\le M\)。结论为
  \[
  r+\sum_{i<n}c_i\le n^2+4n+1,\qquad
  \sum_{i\in I}(c_i+1)\ge
  \frac{(|I|-d_0)_+^2}{\log_2 M-\log_2 d_0+2}.
  \]
  包含空集和 \(d_0=M\)。用 `Subset` 累加子族密度时，全部未选中乘积仍留在旧空间内。门的编号从零开始，旧空间维数 \(i+2\)。费用 \(c_i\) 直接采用先后固定两输入的导子变分像余维，省去将相对超越次数写作中介的步骤。这里验得原稿能量不等式和总预算，并未另外证明两套费用定义逐项等价。
* `Valid.restrict_total` 沿全部门望远镜相消。任意额外固定标量集合 \(F\) 的总增费最多 \(|F|\)，允许标量依赖后续门。两批保留乘积各 \(6N\) 个，损失 \(4N\) 个维度后至少一批仍有 \(4N\) 行。锚行至多 \(N\)，其系数并集至多 \(2N^2\)。`Selected.afford` 在至少 \(3N\) 个落选行中找到增费不超过 \(N\) 的一行，连同本行系数至多 \(2N\) 和原费用小于 \(N\)，总额不超过 \(4N\)。微分使用的是该行与更早锚行的关系。`Robust` 在每轮对全部允许损失的子空间量化。`Ready.ladder` 每用 \(18N\) 个可用门，就把移位独立数下界 \(j\) 提到 \(j+\max(1,\lfloor j/2\rfloor)\)。
* 核对取整时，记 \(H(n)=n^2+4n+1\)，\(E=H(n)-r\)。`Valid.quadratic` 对 \(n>0\) 取 \(N=\lfloor 4E/n\rfloor+1\)，于是 \(4E\le nN\le4E+n\)。\(N>n\) 另证，\(n=0\) 直接处理。`finite_bound` 从 \(n\) 转到 \(m\)。对 \(m>1\) 令 \(T=\log_2m,\ s=2+18/\log_2(3/2)\)。`quantitative` 给出
  \[
  m^2\le[16(m^2-r)+84m](sT+60).
  \]
  其中 \(84m\) 覆盖 \(68m+16\)，不依赖 \(r\)。若 \(r\ge m^2-cm^2/T\)，则 \(1\le(16c+84T/m)(s+60/T)\)，右端趋于 \(16cs\)。故对任意固定 \(c<1/(16s)\)，充分大的每个 \(m\) 和任意满足条件的 \(r\) 都有一个非零有理多项式，同时在至多 \(m\) 次乘法、输出次数恰为 \(r\) 的全部真实系数向量上取零。多项式可随 \(m,r\) 变化。接回原模型用自动次数上界 \(2^m\)，允许超出目标后的抵消。
* 前向上界来自 `TaperedConstruction`。`bounds`、`order` 对任意逐点夹于 \(d,D\) 的序列 \(a\) 给出 \((m^2-a(m))T/m^2\) 的下极限至少 \(1/(16s)\)，上极限至多 \(1\)，以及缺口 \(\Theta(m^2/T)\)。本批未确定首项常数，也未给出 \(D-d\) 的同阶下界。

## 独立重建

在私有副本及空输出目录运行，复用通过独立核验的 `Legacy4371` 核心。

```bash
export LEAN_NUM_THREADS=1
python3 -IB Variations/check.py --core-build "$CORE" --build-dir "$PWD/checked" \
  --report "$PWD/records.json" --replay-lock "$PWD/local-replay.lock"
```

Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，`--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`。独立复核源码字节与编译及 `leanchecker -v` 重放名单。每项各一次，含 11 个 Connections、24 个 BudgetAsymptotics、43 个 TaperedConstruction、29 个 ReverseBounds、20 个 CutRanks、32 个 Variations。按行号与源码名复核 156 条具名证明的公理和直接依赖，与 TSV 一致。480 个互异常量中有 358 个定理常量。436 项仅依赖 `propext`、`Classical.choice`、`Quot.sound`，22 项无公理，16 项仅 `propext`，6 项仅 `propext` 与 `Quot.sound`。

|对象|SHA-256|
|---|---|
|32 个 Lean 源与校验器的文件名到摘要映射|`48891c7f26d7b7ca810024ad287729a3f017913b6e831f57bcb7e5fb4ee254ad`|
|127 个上游模块名到摘要映射|`6a2b1e4cd3c12304a0c777e309060b5a5c4bcc3a94b5923bda9e1c4697284035`|
|`AUDIT.json`|`bff54fbd239abea64e2b82ca8418172feabc3d7f0470950add6a6ca95884eb1c`|
|`DECLARATIONS.tsv`|`c6bf4d416a2d465483ee57146b71a222f78fe6b3b0e3c2394c9174bd8b0be1af`|
|独立生成逐常量记录|`f0f5811e9b057b401038ad313116681e6d809ee36806985beb569bc2fe5f20f6`|

映射按键排序后以紧凑 JSON 取摘要。另在外部 `Outside.lean` 取具体有理常数 \(1/640\) 并在奇偶交替的两种边界上试用总定理。三条证明独立编译、重放并打印公理，仅有三项标准公理。文件 SHA-256 为 `3a53a95b37a785e413631843e0f9ccc9081a89a4aef9b51567b5dd27e28eec13`。

```lean
module
import Variations.Main

open Filter Asymptotics MultiplicationBudget MultiplicationBudget.Variations
open AlgebraicBoundary SecondTerm
noncomputable section
namespace Outside

theorem lower_constant : (1:ℝ)/640 < constant := by
  have h := (Real.logb_le_logb (by norm_num : (1:ℝ) < 2)
    (show (0:ℝ) < 2 by norm_num) (show (0:ℝ) < (3/2:ℝ)^2 by norm_num)).mpr
      (show (2:ℝ) ≤ (3/2:ℝ)^2 by norm_num)
  rw [Real.logb_self_eq_one (by norm_num), Real.logb_pow] at h
  have hh : 1 ≤ 2*growthLog := by simpa [growthLog] using h
  have hb : Variations.slope ≤ 38 := by
    unfold Variations.slope
    have hl : 18/growthLog ≤ 36 := (div_le_iff₀ growth_pos).mpr (by linarith only [hh])
    linarith only [hl]
  have := slope_pos
  rw [constant,lt_div_iff₀ (by positivity)]
  linarith only [hb]

theorem rational_threshold :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, (m:ℝ)^2-(1/640:ℝ)*m^2/T m ≤ r →
      ∃ q : MvPolynomial (Fin (r+1)) ℚ, q ≠ 0 ∧
        ∀ v ∈ exactOutputs m r, MvPolynomial.aeval v q = 0 :=
  obstruction lower_constant

def eitherBound (m : ℕ) := if Even m then d m else D m

theorem mixed : (fun m : ℕ => (m:ℝ)^2-eitherBound m) =Θ[atTop]
    (fun m : ℕ => (m:ℝ)^2/T m) := by
  apply MultiplicationBudget.Variations.order
  · intro m
    unfold eitherBound
    split
    · exact le_rfl
    exact d_le_D _
  intro m
  unfold eitherBound
  split
  · exact d_le_D _
  exact le_rfl

end Outside
end
```
