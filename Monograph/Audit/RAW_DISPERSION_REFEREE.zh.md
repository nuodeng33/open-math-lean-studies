# 第五章　从主元到离散概率律的独立数学复核

**第三关通过。** 复核对象是 `MultiplicationBudget.RawDispersion` 的五个 Lean 源和校验脚本。按文件名和内容摘要构成排序紧凑 JSON 再取 SHA-256，冻结值为 `8879840ef67f36079866fddf63c4a136f5bcc7a33a7e871a65b0e16822796369`。比较稿件为 [SHIFT-DISPERSION 式 (1)](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/MultiplicationBudget/general-degree/SHIFT-DISPERSION.md)，费用按同一提交 [ENERGY §1](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/MultiplicationBudget/general-degree/ENERGY.md)。随机变量的定量分离见 [Packing 复核](PACKING_REFEREE.zh.md)。

## 原始接口与非负费用

在特征零域上，$V_0=\langle1,X\rangle$，每一步任取两个旧读出相乘，乘积必须在旧空间外。把两输入按次数排好，所有有限步乘积次数的最大值为本条路线提供界，不对不同路线或不同预算加共同次数界。最终空间内某个多项式的前 $r+1$ 个系数在 $\mathbb Q$ 上代数独立即可。原稿以确切次数 $r$ 出发，附加的高位系数自由不削弱此应用。

核查时把 $E=n^2+4n+1-r$ 写在实数上。由原始记录的 `history_short` 得 $r\le n^2+4n+1$，故代码的自然数减法和原式一致。外部证明没有把这个不等式设为假设。对 $0<c<1$，当 $(E+n)\log_2n\le cn^2$ 时，取足够大的 $n$ 即有 $r\ge n^2-cn^2/\log_2n$，足以进入 `regime`。代码还允许 $c\le0$，此时最终前提不成立。

## 量词与端点

固定 $c$ 后，$h\ge12$、$\delta=1/h$、$C_0=32h$、$C=\mathrm{budget}(h)$、$\eta=12h/(16h^2)$ 以及充分大的下限都先于域、路线和独立点。取 $g=\lfloor n/h\rfloor$。从 $n\le2hg$ 和 $0\le\gamma\le1/h$ 得
$$
 n-2g\le \lfloor(1-\gamma)n\rfloor\le n.
$$
由旧空间包含关系，初始主元的每个非零代表仍在后续空间中，次数不变。同一支持集和同一权重同时适用，包含两个端点。对任意 $\varepsilon>0$，再选 $0<\gamma<\min(\varepsilon,\delta)$ 即可恢复原稿的任意小参数陈述。

## 概率和卷积

有限等概率标签可以有重复次数。按标号映射的像取 $S$，每个像点的权重恰为该纤维大小除以标签总数。非空纤维保证严格正，所有权重相加为一，支持集中的次数至少为四。对每个 $L$，独立样本空间的纤维是 $L$ 个单次纤维的笛卡儿积，所以按像点求和恰是完整的权重乘积，`support` 保留每个卷积原子的等式。对每个 $L\ge C\log_2n$、每个自然数 $z$，该原子不超过 $n^{-(2+\eta)}$。负整数处为空事件。这里使用的是独立同分布样本，不涉及自适应后缀的新随机选择。

## 独立 Lean 入口

以下内容写为 UTF-8、LF、末尾一个换行的 `External.lean` 后，SHA-256 为 `c5c0e577f98857b509fb4d0f216dcc4bd3e3c22c33308ba653f44a1379f2f232`。在含有本包及已验证上游的导入路径中，以 Lean 4.37.1、`--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 编译，通过 `leanchecker -v External`。三项公理打印均为标准三项。

```lean
import RawDispersion.Arbitrary

open Polynomial Filter
open MultiplicationBudget
namespace ExternalReview

variable {F : Type} [Field F] [CharZero F]

theorem no_negative_deficit {V : ℕ → Submodule F F[X]} {n r : ℕ} {y : F[X]}
    (p : DiffuseObstruction.Prefixes V n) (hy : y ∈ V n)
    (hi : AlgebraicIndependent ℚ (fun i : Fin (r+1) => y.coeff i.val)) :
    r ≤ n^2 + 4*n + 1 := by
  obtain ⟨P,b,h,rfl⟩ := p.route
  exact CutRanks.history_short (h.history le_rfl) hy hi

theorem actual_raw_law (c : ℝ) (hc : c < 1) :
    ∃ δ a b e : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < a ∧ 0 < b ∧ 0 < e ∧
      ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (K : Type) (_ : Field K) (_ : CharZero K)
        (V : ℕ → Submodule K K[X]) (y : K[X]), V 0 = Submodule.span K {1,X} →
        (∀ i < n, ∃ f ∈ V i, ∃ g ∈ V i, f*g ∉ V i ∧
          V (i+1) = V i ⊔ Submodule.span K {f*g}) →
        y ∈ V n → AlgebraicIndependent ℚ (fun i : Fin (r+1) => y.coeff i.val) →
        (((n:ℝ)^2 + 4*n + 1 - r) + n) * Real.logb 2 n ≤ c*n^2 →
        ∃ (S : Finset ℕ) (w : S → ℝ), (∑ j, w j) = 1 ∧
          (∀ j : S, 0 < w j ∧ w j ≤ a/n) ∧
          (∀ γ : ℝ, 0 < γ → γ ≤ δ → ∀ j : S, 0 < j.val ∧
            ∃ p ∈ V ⌊(1-γ)*n⌋₊, p ≠ 0 ∧ p.natDegree = j.val) ∧
          ∀ L : ℕ, b*Real.logb 2 n ≤ L → ∀ z : ℕ,
            (∑ q : Fin L → S, if (∑ i, (q i).val) = z then ∏ i, w (q i) else 0)
              ≤ (n:ℝ)^(-(2+e)) := by
  obtain ⟨δ,a,b,e,hδ,u,ha,hb,he,h⟩ := RawDispersion.uniform hc
  refine ⟨δ,a,b,e,hδ,u,ha,hb,he,?_⟩
  filter_upwards [h] with n hn
  intro r K _ _ V y start gates hit ind paid
  have p : DiffuseObstruction.Prefixes V n := ⟨start,gates⟩
  have bound := no_negative_deficit p hit ind
  have eq : ((n^2 + 4*n + 1 - r:ℕ):ℝ) = (n:ℝ)^2 + 4*n + 1 - r := by
    rw [Nat.cast_sub bound]
    push_cast
    rfl
  rw [← eq] at paid
  obtain ⟨S,w,prob,atom,tail,support⟩ := hn r K _ _ V y p hit ind paid
  refine ⟨S,w,prob.mass,atom,?_,tail⟩
  intro γ hγ le j
  obtain ⟨high,mem⟩ := support γ hγ.le le j.val j.property
  exact ⟨by omega,mem⟩

#print axioms no_negative_deficit
#print axioms actual_raw_law
#print axioms MultiplicationBudget.RawDispersion.arbitrary
end ExternalReview
```
