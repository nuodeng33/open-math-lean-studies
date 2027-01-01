module

public import LogRank.SlalomCore

/-! Calibrate the right input and then suppress the high-energy left directions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

variable {H L X : Type} [Fintype H] [Fintype L] [Fintype X]
    {v : X → H → ℝ} {w : X → L → ℝ}
    {S T : Matrix (H × L) (H × L) ℝ} {P : Matrix L L ℝ} {J G : Matrix H H ℝ}
    {m D e f a η ρ ε δ β : ℝ} {k : ℕ}

theorem bank_mean [Nonempty X]
    (hs : Shrink (samples w) ((Fintype.card X:ℝ)*a/D) P)
    (ha : 0 < a) (hd : 0 < D)
    (hi : (∑ i, ∑ j, en (S *ᵥ pair (v i) (w j))) ≤ (Fintype.card X:ℝ)^2 * ρ) :
    (∑ i, en (bank S P *ᵥ v i)) ≤ (Fintype.card X:ℝ) * (D/a*ρ) := by
  apply le_of_mul_le_mul_left _ hs.pos
  rw [Finset.mul_sum]
  have hh (i : X) :
      (Fintype.card X:ℝ)*a/D * en (bank S P *ᵥ v i) ≤
        ∑ j, en (S *ᵥ pair (v i) (w j)) := by
    rw [bank_energy]
    refine (hs.left_mass (sectionOf S (v i))).trans_eq ?_
    rw [mass_after]
    exact sum_congr rfl fun j _ => congrArg en (section_apply _ _ (w j))
  apply (sum_le_sum fun i _ => hh i).trans (hi.trans_eq ?_)
  field_simp

theorem bank_drop (h : Shrink (bank S P)ᵀ (D*η/a) G) (ha : 0 < a)
    (hd : 0 < D) (hη : 0 < η)
    (hm : (∑ i, en (bank S P *ᵥ v i)) ≤ (Fintype.card X:ℝ) * (D/a*ρ)) :
    (∑ i, en (G *ᵥ v i)) ≤ (Fintype.card X:ℝ) * (ρ/η) := by
  apply le_of_mul_le_mul_left _ h.pos
  rw [Finset.mul_sum]
  have hh (i : X) := h.output (v i)
  simp only [transpose_transpose] at hh
  apply (sum_le_sum fun i _ => hh i).trans (hm.trans_eq ?_)
  field_simp

def joint (S : Matrix (H × L) (H × L) ℝ) (J : Matrix H H ℝ) (P : Matrix L L ℝ) :=
  S * kronecker J P

theorem joint_apply (S : Matrix (H × L) (H × L) ℝ) (J : Matrix H H ℝ)
    (P : Matrix L L ℝ) (y : H → ℝ) (x : L → ℝ) :
    joint S J P *ᵥ pair y x = S *ᵥ pair (J *ᵥ y) (P *ᵥ x) := by
  rw [joint, ← mulVec_mulVec]
  exact congrArg (S *ᵥ ·) (apply_pair J P y x)

theorem joint_toll [DecidableEq H] (h : Shrink (bank S P)ᵀ β G) :
    Toll (joint S (1-G) P) β := by
  intro y
  have he : sectionOf (joint S (1-G) P) y = sectionOf S ((1-G) *ᵥ y) * P := by
    ext i j
    have hv := joint_apply S (1-G) P y (Pi.single j 1)
    rw [← section_apply, ← section_apply S, mulVec_mulVec] at hv
    simpa only [mulVec_single_one, col_apply] using congrFun hv i
  rw [he, ← bank_energy, sub_mulVec, one_mulVec]
  have hh := h.minimal y y
  rw [transpose_transpose, sub_self, mulVec_zero, show en (0 : ((H × L) × L) → ℝ) = 0
    from zero_dotProduct _, zero_add] at hh
  exact (le_add_of_nonneg_right (mul_nonneg h.pos.le (en_nn _))).trans hh

end LogRank.Slalom
