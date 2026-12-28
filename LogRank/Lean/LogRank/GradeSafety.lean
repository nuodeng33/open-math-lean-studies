module

public import LogRank.GradeRemaining

/-! All measurement inequalities hold for every later choice of the positive probe. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

open Rounds Compression
variable {V' : Type} [Fintype Z] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {w : Z → ℕ} {u : V → ℕ} {u' : V' → ℕ}
variable [Fintype I] {γ β : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {U T : X → Finset Y}

def Clean (e : Morph w G z u z' d) (P : X → Y → Matrix (Key Z d) I ℝ)
    (U : X → Finset Y) (γ : ℝ) (t b : ℕ) := ∀ x, ∀ y ∈ U x, ∀ (A : ℝ), γ ≤ A →
  ∀ H : Square.Op V d, Contractive H →
    (∀ i, (damp V d A * H).col i ∈ pos u G z' x) → ∀ s ≤ t, (s:ℝ) ≤ A →
      Square.measure (e.opᵀ * (damp V d A * H)) (P x y) s ≤ slotCost t b * Angle.mass H

def Exposed (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (γ β : ℝ)
    (R : X → Square.Op Z d) (b : ℕ)
    (P : X → Y → Matrix (Key Z d) I ℝ) (U : X → Finset Y) :=
  ∀ x, ∀ y ∈ U x, opLE
    (F₀ (d := d) w G (γ • β • z) x * spun (transfer w G z γ β R (cutScale (b^16)) x *
      divide γ β (P x y))) ((↑(b^16):ℝ)⁻¹)

theorem clean_start (he : ∀ x y, E₀ (d := d) w G z x * P x y = 0) :
    Clean (Morph.ident w G z d) P U γ 0 b := by
  intro x y _ A _ H _ _ s hs _
  rw [Nat.eq_zero_of_le_zero hs,Square.measure_zero z x _ _ (ordinary_zero x y (he x y))]
  exact mul_nonneg (slotCost_nn _ _) (Angle.mass_nn _)

theorem clean_next {e : Morph (next w G) G (enlarge w G z γ β R (cutScale (b^16))) u z' d}
    (hγ : 1 ≤ γ) (hβ : 1 ≤ β) (he : ∀ x y, E₀ (d := d) w G z x * P x y = 0)
    (hg : Exposed w G z γ β R b P U)
    (h : Clean e (remain w G z γ β R (cutScale (b^16)) P) U γ t b) :
    Clean ((move w G z γ R (cutScale (b^16)) hβ).chain e) P U γ (t+1) b := by
  intro x y hy A hA H hc hp s hs hs'
  cases s with
  | zero =>
    rw [Square.measure_zero z x _ _ (ordinary_zero x y (he x y))]
    exact mul_nonneg (slotCost_nn _ _) (Angle.mass_nn _)
  | succ s =>
    have hsa : (s:ℝ) ≤ A := (Nat.cast_le.mpr (Nat.le_succ s)).trans hs'
    have hh := h x y hy A hA H hc hp s (by omega) hsa
    have hp' (i) : (e.opᵀ * (damp V d A * H)).col i ∈
        pos (next w G) G (enlarge w G z γ β R (cutScale (b^16))) x :=
      e.pulls x (hp i)
    have hh' : e.opᵀ * (damp V d A * H) = damp (W Z d) d A * (e.opᵀ * H) := by
      rw [← Matrix.mul_assoc,e.commutes,Matrix.mul_assoc]
    rw [hh'] at hp' hh
    have hco : Contractive e.op := e.energy
    have hcm : Moment.Contractive (e.opᵀ * H) := by
      intro v
      rw [Moment.test,← mulVec_mulVec]
      exact (hco.trans _).trans (hc _)
    change Square.measure ((e.op * (J Z d * damp Z d β))ᵀ * (damp V d A * H))
      (P x y) (s+1) ≤ _
    rw [transpose_mul,Matrix.mul_assoc,hh',transpose_mul,damp_symm,Matrix.mul_assoc]
    apply (transfer_measure w G z γ β R (cutScale (b^16)) x _ (e.opᵀ * H)
      hγ hA s hsa hcm hp' (hg x y hy)).trans
    have hc'' := adv_mass_left hco.trans H
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hh
      (mul_le_mul_of_nonneg_left hc'' (sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 2))
    rw [← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (slotCost_next t b) (Angle.mass_nn H)

end LogRank.Grade
