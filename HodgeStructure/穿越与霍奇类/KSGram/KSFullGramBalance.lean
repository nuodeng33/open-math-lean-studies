import KSFullGramFiber

namespace KSGram
open KSFull KSClifford Finset
open scoped Matrix
noncomputable section

variable {u v w : V6} (t : Triple u v w)
    {U : Submodule ℝ V6} {I : Type*} [Fintype I] {F : I → M ℝ} {c : I → ℝ}

namespace Triple
include t

theorem balance (a : u ∈ U) (b : v ∈ U) (d : w ∈ U)
    (lf : ∀ i, fixed U (F i)) (e : (∑ i, c i • sq4 (F i)) = zL ℝ) :
    (∑ i, c i * inner A (F i) ^ 2) = -8650752 := by
  have p := congrArg (gap (mixed u v) A) e
  rw [map_sum,t.toOrtho.gapExact] at p
  simp only [map_smul,smul_eq_mul,fun i => t.ordinary a b d (lf i),mul_neg,sum_neg_distrib] at p
  exact neg_eq_iff_eq_neg.mp p

theorem needsNegative (a : u ∈ U) (b : v ∈ U) (d : w ∈ U)
    (lf : ∀ i, fixed U (F i)) (e : (∑ i, c i • sq4 (F i)) = zL ℝ) :
    ∃ i, c i < 0 ∧ inner A (F i) ≠ 0 := by
  by_contra! no
  have p : 0 ≤ ∑ i, c i * inner A (F i) ^ 2 := by
    apply sum_nonneg
    intro i _
    rcases lt_or_ge (c i) 0 with h|h
    · simp [no i h]
    exact mul_nonneg h (sq_nonneg _)
  rw [t.balance a b d lf e] at p
  norm_num at p

theorem noPositive (a : u ∈ U) (b : v ∈ U) (d : w ∈ U)
    (lf : ∀ i, fixed U (F i)) (hc : ∀ i, 0 ≤ c i) :
   (∑ i, c i • sq4 (F i)) ≠ zL ℝ := by
  intro e
  obtain ⟨i,k,_⟩ := t.needsNegative a b d lf e
  exact k.not_ge (hc i)

end Triple
end
end KSGram
