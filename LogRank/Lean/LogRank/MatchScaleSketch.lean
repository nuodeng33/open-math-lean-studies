module

public import LogRank.MatchScaleWitness

/-! A sketch of every starting tensor power, using the two maps of the same witness. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.MatchScale

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d p t a e r : ℕ}

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y}

namespace Witness
variable (C : Witness Q d t V)

def code (g : ℕ) (i : V) : Slots (L × Z) (H × Z) g → ℝ :=
  pair (mono (pair (C.w i) (C.c i)) g) (mono (pair (C.v i) (C.c i)) g)

theorem code_apply (g : ℕ) (i : V) :
    jointShape Q g *ᵥ C.code g i = sideBySide C.v C.w g i := by
  have hk (A : Matrix (Fin g → H) (Fin g → L × Z) ℝ)
      (D : Matrix (Fin g → L) (Fin g → H × Z) ℝ) (u : (Fin g → L × Z) → ℝ)
      (v : (Fin g → H × Z) → ℝ) :
      kronecker A D *ᵥ pair u v = pair (A *ᵥ u) (D *ᵥ v) := apply_pair A D u v
  rw [jointShape,code,hk,matrixPower_apply,matrixPower_apply,
    leftShape_read (C.lift i),rightShape_read (C.lift i),C.apply_left,C.apply_right]
  rfl

theorem code_energy (g : ℕ) (i : V) : en (C.code g i) ≤ (((t^d:ℕ):ℝ)^4)^g := by
  have he : en (C.c i) ≤ ((t^d:ℕ):ℝ)^2 := C.budget i
  rw [code,en_pair,en_mono,en_mono,en_pair,en_pair,
    show en (C.w i) = 1 from C.right i,show en (C.v i) = 1 from C.left i,
    one_mul,← mul_pow]
  exact pow_le_pow_left₀ (mul_self_nonneg _)
    ((mul_self_le_mul_self (en_nn _) he).trans_eq (by ring)) _

include C in
theorem mass_pos (i : V) : 0 < Angle.mass Q := by
  have hh := times_en (leftShape Q) (pair (C.w i) (C.c i))
  rw [leftShape_read (C.lift i),C.apply_left,show en (C.v i) = 1 from C.left i,
    leftShape_mass] at hh
  exact pos_of_mul_pos_left (zero_lt_one.trans_le hh) (en_nn _)

theorem sketch (hn : 0 < t^d) (hr : Angle.mass Q ≤ r) (g : ℕ) :
    Sketch (sideBySide C.v C.w g) (rankPrice r (t^d) ^ g) (1/2^g) := by
  have hm : Angle.mass (jointShape Q g) ≤ ((r:ℝ)^2)^g := by
    rw [jointShape_mass]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (Angle.mass_nn Q) hr 2) _
  have hh := generated_sketch _ _ _ hm (C.code_energy g)
    (by positivity : 0 < ((2 * ((t^d:ℕ):ℝ)^4)^g)⁻¹) (C.code_apply g)
  have hd : ((r:ℝ)^2)^g / ((2 * ((t^d:ℕ):ℝ)^4)^g)⁻¹ = rankPrice r (t^d) ^ g := by
    rw [div_inv_eq_mul,← mul_pow,rankPrice]
    congr 1
    ring
  have he : ((2 * ((t^d:ℕ):ℝ)^4)^g)⁻¹ * (((t^d:ℕ):ℝ)^4)^g = 1/2^g := by
    rw [mul_pow]
    field_simp
  rwa [hd,he] at hh

end Witness

end LogRank.MatchScale
