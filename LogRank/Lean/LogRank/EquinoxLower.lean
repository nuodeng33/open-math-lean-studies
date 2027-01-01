module

public import LogRank.EquinoxObtain

/-! Deleting a few labels cannot remove too much normalized squared mass. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Equinox

open Finset Real
open scoped Classical
open Matrix Angle Compression LogRankConjecture Volume Subtable
variable {X Y H Z J : Type} {f : X → Y → Bool}
  {U V : Finset X} {T W : Finset Y} {L A B c : ℝ} {r n k : ℕ}


open Moment
variable [Fintype H] [Fintype J] {x : X → H → ℝ} {y : Y → H → ℝ}

theorem Peak.relative (h : Peak f L U T) (hv : V.Nonempty) (hw : W.Nonempty) :
    1 - penalty U V T W / L ≤ norm f V W / norm f U T := by
  have hh := (h.compare hv hw).trans (mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos
      (div_pos (norm_pos f hv hw) (norm_pos f h.row h.col))) h.pos.le)
  have hz := (div_le_iff₀ h.pos).mpr
    (show -(penalty U V T W) ≤ (norm f V W / norm f U T - 1) * L from
      hh.trans_eq (mul_comm _ _))
  rw [neg_div] at hz
  linarith only [hz]

theorem Aligned.left_lower (h : Aligned f U T x y) (hp : Peak f L U T)
    (hv : V.Nonempty) (hi : V ⊆ U) :
    1 - 2*log ((U.card:ℝ) / V.card)/L ≤ Moment.avg V (fun i => en (x i)) := by
  have hs := nuclear_charge (layer V x) (layer T y)ᵀ
  rw [h.exact hv h.col hi Subset.rfl,mass_trans,layer_mass,layer_mass,h.right,mul_one] at hs
  have he := hp.relative hv h.col
  rw [penalty,div_self (card_real h.col).ne',log_one,add_zero] at he
  rw [mul_div_assoc]
  linarith only [hs,he,sq_nonneg (norm f V T / norm f U T - 1)]

theorem erase_sum {A : X → ℝ} {i : X} (hi : i ∈ U)
    (h : Moment.avg U A = 1) :
    (U.erase i).card * Moment.avg (U.erase i) A + A i = (U.card:ℝ) := by
  have hc := avg_times (show U.Nonempty from ⟨i,hi⟩) A
  rw [h,mul_one] at hc
  by_cases h' : (U.erase i).Nonempty
  · rw [avg_times h',sum_erase_add _ _ hi]
    exact hc.symm
  rw [not_nonempty_iff_eq_empty] at h'
  have hh := sum_erase_add U A hi
  rw [h',sum_empty,zero_add] at hh
  rw [h',card_empty,Nat.cast_zero,zero_mul,zero_add,hh,hc]

end LogRank.Equinox
