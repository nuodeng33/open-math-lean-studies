module

public import LogRank.LensLeftFit

/-! Only the left list needs a separate rank bound. The right code uses the given lift. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Lens.Left

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression MatchScale
variable {d p t a e r : ℕ}

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}

namespace Witness
variable (C : Lens.Left.Witness Q d t V)

def code (g : ℕ) (i : V) : Slots H (H × Z) g → ℝ :=
  pair (mono (C.v i) g) (mono (pair (C.v i) (C.c i)) g)

def shape (D : Matrix H H ℝ) (Q : Matrix Z (H × L) ℝ) (g : ℕ) :
    Matrix (Slots H L g) (Slots H (H × Z) g) ℝ :=
  kronecker (matrixPower D g) (matrixPower (rightShape Q) g)

theorem code_apply {D : Matrix H H ℝ} (hd : ∀ i, D *ᵥ C.v i = C.v i) (g : ℕ) (i : V) :
    shape D Q g *ᵥ C.code g i = sideBySide C.v C.w g i := by
  have hk (A : Matrix (Fin g → H) (Fin g → H) ℝ)
      (G : Matrix (Fin g → L) (Fin g → H × Z) ℝ) (u : (Fin g → H) → ℝ)
      (v : (Fin g → H × Z) → ℝ) :
      kronecker A G *ᵥ pair u v = pair (A *ᵥ u) (G *ᵥ v) := apply_pair A G u v
  rw [shape, code, hk, matrixPower_apply, matrixPower_apply, hd,
    rightShape_read (C.lift i), C.apply_right]
  rfl

theorem code_energy (hn : 0 < t^d) (g : ℕ) (i : V) :
    en (C.code g i) ≤ (((t^d:ℕ):ℝ)^4)^g := by
  rw [code, en_pair, en_mono, en_mono, en_pair, show en (C.v i) = 1 from C.left i,
    one_pow, one_mul, one_mul]
  exact pow_le_pow_left₀ (en_nn _) ((C.budget i).trans
    (pow_le_pow_right₀ (by exact_mod_cast hn) (by decide))) _

include C in
theorem mass_pos (i : V) : 0 < Angle.mass Q := by
  have hh := times_en (rightShape Q) (pair (C.v i) (C.c i))
  rw [rightShape_read (C.lift i), C.apply_right, show en (C.w i) = 1 from C.right i,
    rightShape_mass] at hh
  exact pos_of_mul_pos_left (zero_lt_one.trans_le hh) (en_nn _)

theorem sketch (hn : 0 < t^d) (hr : Angle.mass Q ≤ r) (hv : listRank C.v ≤ r) (g : ℕ) :
    Sketch (sideBySide C.v C.w g) (rankPrice r (t^d) ^ g) (1/2^g) := by
  obtain ⟨D,_,_,hmD,hdD⟩ := rank_project C.v
  have hm : Angle.mass (shape D Q g) ≤ ((r:ℝ)^2)^g := by
    rw [shape, mass_kron, matrixPower_mass, matrixPower_mass, rightShape_mass, hmD,
      ← mul_pow, sq]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) (Angle.mass_nn Q))
      (mul_le_mul (Nat.cast_le.mpr hv) hr (Angle.mass_nn Q) (by positivity)) _
  have hh := generated_sketch _ _ _ hm (C.code_energy hn g)
    (by positivity : 0 < ((2 * ((t^d:ℕ):ℝ)^4)^g)⁻¹) (C.code_apply hdD g)
  have hd : ((r:ℝ)^2)^g / ((2 * ((t^d:ℕ):ℝ)^4)^g)⁻¹ = rankPrice r (t^d) ^ g := by
    rw [div_inv_eq_mul,← mul_pow,rankPrice]
    congr 1
    ring
  have he : ((2 * ((t^d:ℕ):ℝ)^4)^g)⁻¹ * (((t^d:ℕ):ℝ)^4)^g = 1/2^g := by
    rw [mul_pow]
    field_simp
  rwa [hd,he] at hh

end Witness

end LogRank.Lens.Left
