module

public import RA18.MixtureCritical
public import RA18.SparseDecodeNear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! An exact second-moment reformulation, including attainment of the true rank-three threshold. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Mixture
open Matrix Finset Decoder
open scoped Classical
variable {n r : ℕ} {V : Frame n r} {w : Fin n → ℝ}


theorem original_iff :
    Original ↔ ∀ (r n : ℕ), 3 ≤ r → 2*r ≤ n → n ≤ r*(r+1)/2 →
      ∀ V : Frame n r, Vᵀ * V = 1 → ∀ F : Table n r, Correlation V F := by
  constructor
  · intro h r n hr hn _ V hv
    let : NeZero n := ⟨by omega⟩
    exact sharp_iff.mp (sharp_of_weighted (weighted_of_original h (by omega)) hv)
  intro hg
  by_contra hf
  obtain ⟨r,n,U,T,hr,hn,hc,hb⟩ := failure_iff.mp hf
  let : NeZero n := ⟨by omega⟩
  exact bad_not_sharp hb (sharp_iff.mpr (hg r n hr hn hc U hb.1))

theorem three_iff :
    (∀ k : ℕ, 3 < k → Claim k 3) ↔
      ∀ V : Frame 6 3, Vᵀ * V = 1 → ∀ F : Table 6 3, Correlation V F := by
  constructor
  · intro h V hv
    apply sharp_iff.mp
    apply sharp_of_weighted _ hv
    by_contra hf
    obtain ⟨k,hk,hn⟩ := Decoder.original_three.mpr (Decoder.weighted_three.mp hf)
    exact hn (h k hk)
  intro h k hk
  by_contra hf
  obtain ⟨U,T,hb⟩ := Decoder.original_three.mp ⟨k,hk,hf⟩
  exact bad_not_sharp hb (sharp_iff.mpr (h U hb.1))

theorem six_value :
    ∃ (t : ℝ) (U : Frame 6 3) (F : Table 6 3),
      0 < t ∧ t ≤ 1 ∧ Uᵀ * U = 1 ∧
      (t = 1 ↔ ∀ n : ℕ, 3 < n → Claim n 3) ∧
      Guarantee 3 t ∧ Reaches U F t ∧ Cap U F t ∧
      ∀ b : ℝ, 0 < b →
        ((∀ G : Table 6 3, Correlation (rescale U b) G) ↔ b ≤ t) := by
  obtain ⟨B,U,T,h⟩ := Decoder.six_threshold
  dsimp only at h
  obtain ⟨hv,_,_,_,_,ho,hm,ht,he,_⟩ := h
  obtain ⟨hg,⟨F,hf⟩,hl⟩ := critical hm hv ho
  exact ⟨_,U,F,sum_pos (fun i _ => hm.pos i) univ_nonempty,ht,hv,he,hg,hg 6 U hv F,hf,hl⟩

/-- One fixed table detects the complete upper cut of the common game.
The response mixture is chosen after observing the entire table. -/
theorem six_cut :
    ∃ (t : ℝ) (U : Frame 6 3) (F : Table 6 3),
      0 < t ∧ t ≤ 1 ∧ Uᵀ * U = 1 ∧
      (t = 1 ↔ ∀ n : ℕ, 3 < n → Claim n 3) ∧
      ∀ b : ℝ, 0 < b →
        (Correlation (rescale U b) F ↔ b ≤ t) ∧
        (Guarantee 3 b ↔ b ≤ t) := by
  obtain ⟨t,U,F,hp,ht,hu,he,hg',_,hc,hl⟩ := six_value
  refine ⟨t,U,F,hp,ht,hu,he,fun b hb => ?_⟩
  have hh : Correlation (rescale U b) F ↔ b ≤ t :=
    ⟨fun h => le_of_not_gt fun hlt => hc.blocks hlt ((single hb).mpr h),
      fun h => (hl b hb).mpr h F⟩
  refine ⟨hh,fun hg => hh.mp ((single hb).mp (hg 6 U hu F)),fun h n _ V hv G => ?_⟩
  let a := b/t
  have ha : 0 < a := div_pos hb hp
  have hA : a ≤ 1 := (div_le_one hp).mpr h
  have hB : b = a * t := (div_mul_cancel₀ b hp.ne').symm
  obtain ⟨T,p,hT,hP,hS,hE⟩ := hg' n V hv G
  refine ⟨T,fun J => a * p J,hT,fun J hJ => mul_pos ha (hP J hJ),?_,?_⟩
  · intro i
    simp only [mul_assoc,← mul_sum]
    exact (mul_le_of_le_one_right ha.le (hS i)).trans hA
  simp only [mul_assoc,← mul_sum,hE,hB]

end RA18.Weight.Mixture
