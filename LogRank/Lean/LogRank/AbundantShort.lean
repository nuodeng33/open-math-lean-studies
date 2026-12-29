module

public import LogRank.AbundantPrice
public import LogRank.FrontierLog

/-! Tilt by the inverse splitting scale so the number of possible short supports depends logarithmically on t. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

open Real
def small (U : Finset X) (d : ℕ) := U.powerset.filter fun A => A.card ≤ d

theorem tilted {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (U : Finset X) (d : ℕ) :
    ((small U d).card:ℝ)*u^d ≤ (u+1)^U.card := by
  have he (A : Finset X) (hA : A ∈ small U d) : u^d ≤ u^A.card :=
    pow_le_pow_of_le_one hu.le hu' (mem_filter.mp hA).2
  calc
    _ = ∑ _ ∈ small U d, u^d := by simp
    _ ≤ ∑ A ∈ small U d, u^A.card := sum_le_sum he
    _ ≤ ∑ A ∈ U.powerset, u^A.card := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity)
    _ = _ := by simpa using sum_pow_mul_eq_add_pow u 1 U

theorem short {U : Finset X} (hu : U.card ≤ 8*t*l)
    (hd : (4+height t)*d ≤ l) : (small U d).card ≤ 2^(2*l) := by
  let a := 4+height t
  let v := (2:ℝ)^a
  have hv : 1 ≤ v := one_le_pow₀ (by norm_num)
  have hx : 16*(t:ℝ) ≤ v := by
    unfold v a
    rw [pow_add]
    norm_num
    exact_mod_cast (lt_two_height t).le
  have h₁ := tilted (inv_pos.mpr (zero_lt_one.trans_le hv)) (inv_le_one_of_one_le₀ hv) U d
  have h₂ : log ((v⁻¹+1)^U.card) ≤ log ((2:ℝ)^l) := by
    rw [log_pow,log_pow]
    have hv' := log_le_sub_one_of_pos (show 0 < v⁻¹+1 by positivity)
    have h₃ : (U.card:ℝ)*v⁻¹ ≤ l*(1/2:ℝ) := by
      rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
      have hh : (U.card:ℝ) ≤ 8*t*l := by exact_mod_cast hu
      linarith only [hh,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) l)]
    exact (mul_le_mul_of_nonneg_left (show log (v⁻¹+1) ≤ v⁻¹ by linarith) (Nat.cast_nonneg _)).trans
      (h₃.trans (mul_le_mul_of_nonneg_left Frontier.log_ge (Nat.cast_nonneg _)))
  have h₃ := (Real.log_le_log_iff (by positivity) (by positivity)).mp h₂
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at h₁
  have h₄ : v^d ≤ 2^l := by
    unfold v
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hd
  have he := h₁.trans (mul_le_mul h₃ h₄ (by positivity) (by positivity))
  rw [← pow_add,← two_mul] at he
  exact_mod_cast he

end LogRank.Abundant
