module

public import LogRank.PairLawAverage

/-! Compare reciprocal powers of two with the fraction of labels in a specified event. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairLaw

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick
variable {a b c p δ ε t : ℝ}

variable [Fintype X] [Fintype Y] {S T : Finset X} {g h : X → ℝ}

def tiny (n : ℕ) : ℝ := ((2:ℝ)^n)⁻¹

theorem tiny_pos (n : ℕ) : 0 < tiny n := by unfold tiny; positivity

theorem tiny_le (n : ℕ) : tiny n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem tiny_rev (h : k ≤ n) : tiny n ≤ tiny k := by
  unfold tiny
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)

omit [Fintype X] in
theorem ind_nn (S : Finset X) (x : X) : 0 ≤ ind S x := by unfold ind; split <;> norm_num

omit [Fintype X] in
theorem ind_le (S : Finset X) (x : X) : ind S x ≤ 1 := by unfold ind; split <;> norm_num

theorem chance (S : Finset X) : mean (ind S) = prob S := by
  rw [as_sum,prob]
  simp [ind]

theorem prob_nn (S : Finset X) : 0 ≤ prob S := by unfold prob; positivity

theorem on_set (S : Finset X) (g : X → ℝ) :
    mean (fun i => ind S i*g i) = prob S*Moment.avg S g := by
  by_cases h : S.Nonempty
  · rw [as_sum,prob]
    simp only [ind,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [div_mul_eq_mul_div,Moment.avg_times h]
  simp [not_nonempty_iff_eq_empty.mp h,prob,ind,as_sum]

variable [Nonempty X]

theorem big_iff : tiny n ≤ prob S ↔ Fintype.card X ≤ 2^n*S.card := by
  have hp : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [tiny,prob,le_div_iff₀ hp,inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast Iff.rfl

theorem nonempty (h : tiny n ≤ prob S) : S.Nonempty :=
  Finset.card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le (big_iff.mp h)))

theorem compl (S : Finset X) : prob Sᶜ = 1-prob S := by
  rw [← chance,← chance,← const (X := X) 1,← diff]
  exact eq_of fun i => by by_cases h : i ∈ S <;> simp [ind,h]

omit [Nonempty X] in
theorem union (S T : Finset X) : prob (S ∪ T) ≤ prob S + prob T := by
  simp only [prob,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le S T) (by positivity)

end LogRank.PairLaw
