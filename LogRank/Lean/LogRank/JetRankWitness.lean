module

public import LogRank.JetRankShapes

/-! The matrix producing a witness power depends only on the test, with a bounded coefficient for each sample. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

open Compression
variable {Y H L K : Type} [Fintype H] [Fintype L] [Fintype K]
  {V : Finset Y} {Q : Matrix K (H × L) ℝ} {n : ℕ}
  (C : CrossWitness Q ((n:ℝ)^64) (n:ℝ)⁻¹ V)

def jointCode (g : ℕ) (i : V) : Slots (L × K) (H × K) g → ℝ :=
  pair (mono (pair (C.w i) (C.c i)) g) (mono (pair (C.v i) (C.c i)) g)

theorem jointCode_apply (g : ℕ) (i : V) :
    jointShape Q g *ᵥ jointCode C g i = sideBySide C.v C.w g i := by
  have hk (A : Matrix (Fin g → H) (Fin g → L × K) ℝ)
      (D : Matrix (Fin g → L) (Fin g → H × K) ℝ) (u : (Fin g → L × K) → ℝ)
      (v : (Fin g → H × K) → ℝ) :
      kronecker A D *ᵥ pair u v = pair (A *ᵥ u) (D *ᵥ v) := apply_pair A D u v
  rw [jointShape,jointCode,hk,matrixPower_apply,matrixPower_apply,
    leftShape_read (C.lift i),rightShape_read (C.lift i),C.apply_left,C.apply_right]
  rfl

theorem jointCode_energy (g : ℕ) (i : V) :
    en (jointCode C g i) ≤ ((n:ℝ)^4)^g := by
  have he : en (C.c i) ≤ (n:ℝ)^2 := by simpa only [en,inv_inv] using C.budget i
  rw [jointCode,en_pair,en_mono,en_mono,en_pair,en_pair,
    show en (C.w i) = 1 from C.right i,show en (C.v i) = 1 from C.left i,
    one_mul,← mul_pow]
  exact pow_le_pow_left₀ (mul_self_nonneg _)
    ((mul_self_le_mul_self (en_nn _) he).trans_eq (by ring)) _

include C in
theorem witness_mass_pos (i : V) : 0 < Angle.mass Q := by
  have hh := times_en (leftShape Q) (pair (C.w i) (C.c i))
  rw [leftShape_read (C.lift i),C.apply_left,show en (C.v i) = 1 from C.left i,
    leftShape_mass] at hh
  exact pos_of_mul_pos_left (zero_lt_one.trans_le hh) (en_nn _)

end LogRank.Jet
