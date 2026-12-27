module

public import LogRank.SignalCriterion

/-! A finite layer estimate. Splitting at the smallest surviving
likelihood and telescoping the reciprocal scale carries the
rectangular inequality to unbounded densities. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset

theorem layer_unit {m s : ℝ} (hs : 0 ≤ s) (hm : s ≤ m) :
    (m-s)/(1+m)^2 + 1/(1+m) ≤ 1/(1+s) := by
  have h₁ : 0 < 1+m := by linarith
  have h₂ : 0 < 1+s := by linarith
  field_simp
  nlinarith [sq_nonneg (m-s)]

variable {X : Type} {f g u : X → ℝ} {c : ℝ}

theorem layer (hg : ∀ i, 0 ≤ g i) (hc : 0 ≤ c)
    (h : ∀ (A : Finset X) (m : ℝ), 0 ≤ m →
      (∑ i ∈ A, (f i - 2*Real.log (1+m)*g i)) ≤ c/(1+m)^2)
    (A : Finset X) {s : ℝ} (hs : 0 ≤ s) (hu : ∀ i ∈ A, s ≤ u i) :
    (∑ i ∈ A, (u i-s)*(f i-2*Real.log (1+u i)*g i)) ≤ c/(1+s) := by
  classical
  induction A using Finset.strongInductionOn generalizing s with
  | _ A ih =>
    by_cases ha : A.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp ha]; positivity
    obtain ⟨i,hi,hmin⟩ := A.exists_min_image u ha
    let m := u i
    have hsm : s ≤ m := hu _ hi
    have hm := hs.trans hsm
    let F j := f j-2*Real.log (1+u j)*g j
    have h₁ : (∑ j ∈ A, F j) ≤ c/(1+m)^2 := by
      apply le_trans _ (h A m hm)
      apply sum_le_sum
      intro j hj
      apply sub_le_sub_left
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (by linarith only [show m ≤ u j from hmin j hj]))
        (by norm_num)) (hg j)
    have h₂ : (∑ j ∈ A, (u j-m)*F j) ≤ c/(1+m) := by
      rw [← sum_erase_add _ _ hi,show u i-m=0 from sub_self _,zero_mul,add_zero]
      exact ih _ (erase_ssubset hi) hm (fun j hj => hmin _ (mem_of_mem_erase hj))
    change (∑ j ∈ A, (u j-s)*F j) ≤ _
    calc
      _ = (m-s)*(∑ j ∈ A, F j) + ∑ j ∈ A, (u j-m)*F j := by
        rw [mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ (m-s)*(c/(1+m)^2)+c/(1+m) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hsm)) h₂
      _ = c*((m-s)/(1+m)^2+1/(1+m)) := by ring
      _ ≤ c*(1/(1+s)) := mul_le_mul_of_nonneg_left (layer_unit hs hsm) hc
      _ = _ := by ring

end LogRank.Signal
