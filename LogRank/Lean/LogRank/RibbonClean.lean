module

public import LogRank.GradeList
public import LogRank.SharpCrossGrade

/-! Transport and energy accounting at an arbitrary probe amplitude.
The measurement tolerance is independent of that amplitude. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Ribbon

open Finset Matrix Real

open Jet Moment Rounds Compression Grade
open scoped Classical
variable {X Y Z I V : Type} {b k j m r d C G e : ℕ} [Fintype Z] [Fintype I] [Fintype V]
    {z : X → Z → ℝ} {z' : X → V → ℝ} {w : Z → ℕ} {u : V → ℕ}
    {γ β S : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {T U : X → Finset Y}

def Exposed (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (γ β : ℝ)
    (R : X → Square.Op Z d) (S : ℝ) (b : ℕ)
    (P : X → Y → Matrix (Key Z d) I ℝ) (U : X → Finset Y) :=
  ∀ x, ∀ y ∈ U x, opLE
    (F₀ (d := d) w G (γ • β • z) x * spun (transfer w G z γ β R S x *
      divide γ β (P x y))) ((↑(b^16):ℝ)⁻¹)

theorem clean_next {φ : Morph (next w G) G (enlarge w G z γ β R S) u z' d}
    (hγ : 1 ≤ γ) (hβ : 1 ≤ β) (he : ∀ x y, E₀ (d := d) w G z x * P x y = 0)
    (hg : Exposed w G z γ β R S b P U)
    (h : Clean φ (remain w G z γ β R S P) U γ j b) :
    Clean ((move w G z γ R S hβ).chain φ) P U γ (j+1) b := by
  intro x y hy A hA H hc hp s hs hs'
  cases s with
  | zero =>
    rw [Square.measure_zero z x _ _ (ordinary_zero x y (he x y))]
    exact mul_nonneg (slotCost_nn _ _) (Angle.mass_nn _)
  | succ s =>
    have hsa : (s:ℝ) ≤ A := (Nat.cast_le.mpr (Nat.le_succ s)).trans hs'
    have hh := h x y hy A hA H hc hp s (by omega) hsa
    have hp' (i) : (φ.opᵀ * (damp V d A * H)).col i ∈
        pos (next w G) G (enlarge w G z γ β R S) x :=
      φ.pulls x (hp i)
    have hh' : φ.opᵀ * (damp V d A * H) = damp (W Z d) d A * (φ.opᵀ * H) := by
      rw [← Matrix.mul_assoc,φ.commutes,Matrix.mul_assoc]
    rw [hh'] at hp' hh
    have hco : Contractive φ.op := φ.energy
    have hcm : Contractive (φ.opᵀ * H) := by
      intro v
      rw [Moment.test,← mulVec_mulVec]
      exact (hco.trans _).trans (hc _)
    change Square.measure ((φ.op * (J Z d * damp Z d β))ᵀ * (damp V d A * H))
      (P x y) (s+1) ≤ _
    rw [transpose_mul,Matrix.mul_assoc,hh',transpose_mul,damp_symm,Matrix.mul_assoc]
    apply (transfer_measure w G z γ β R S x _ (φ.opᵀ * H)
      hγ hA s hsa hcm hp' (hg x y hy)).trans
    have hc'' := adv_mass_left hco.trans H
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hh
      (mul_le_mul_of_nonneg_left hc'' (sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 2))
    rw [← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (slotCost_next j b) (Angle.mass_nn H)

theorem next_energy (hβ : 1 ≤ β) (hR : ∀ x, Angle.mass (R x) ≤ 1)
    (h : ∀ x, en (z' x) ≤ (β^2)^j *
      (en (enlarge w G z γ β R S x) + (j:ℝ) * S^2))
    (x : X) : en (z' x) ≤ (β^2)^(j+1) *
      (en (z x) + (↑(j+1):ℝ) * S^2) := by
  have h₁ := enlarge_bound w G z γ β R S x (hR x)
  change en _ ≤ en (β • z x) + _ at h₁
  rw [Square.en_factor] at h₁
  apply (h x).trans
  rw [pow_succ _ j,Nat.cast_succ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add (β^2),add_mul,one_mul]
  have h₂ : 1 ≤ β^2 := one_le_pow₀ hβ
  apply le_trans (add_le_add_left h₁ _)
  rw [add_assoc,add_comm (S^2)]
  exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) h₂)

end LogRank.Ribbon
