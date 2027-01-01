module

public import LogRank.GroveStrong
public import LogRank.CanopyDeep

/-! The fixed error guarantee follows from the full auxiliary estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grove

open Finset Real
open scoped Classical
open Matrix Moment Compression Canopy
variable {H J X Y Z I : Type} [Fintype H] [Fintype J] [Fintype Z]
  {U V : Finset X} {T : Finset Y} {x : X → H → ℝ} {η ε L c : ℝ}
  {s : Finset I} {v : I → H → ℝ} {m n k b r : ℕ}


open LogRankConjecture
variable {f : X → Y → Bool} {y : Y → H → ℝ} {a d t u : ℕ}

theorem Strong.small (h : Strong m 2000 r U x) : SmallProducts m r U x := by
  intro J Z _ _ Q _ hq
  obtain ⟨V,hV,hc,hv⟩ := h Q
  have hp : 1 ≤ (r:ℝ)+1 := by simp
  refine ⟨V,hV,hc.trans (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hp (by omega)))
      (Nat.cast_nonneg _)),fun i hi u hu => ?_⟩
  have h₀ : test Q (branch x i u m) = test (action Q x i) u := by
    rw [test,test,action_mul]
  rw [h₀]
  refine (test_mass _ hu).trans ((hv i hi).trans ?_)
  refine (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 1/((r:ℝ)+1)^(2000+2:ℕ))).trans_eq ?_
  rw [pow_add ((r:ℝ)+1) 2000 2]
  field_simp

end LogRank.Grove
