module

public import LogRank.RefineEnergy

/-! Measure column error, alphabet width and row energy separately at every step. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 70000

variable [Fintype Z] [Fintype V] {w : Z → ℕ}
  {z : X → Z → ℝ} {z' : X → V → ℝ} {T U : X → Finset Y}

def Track (f : X → Y → Bool) (z : X → Z → ℝ) (w : Z → ℕ) (T : X → Finset Y)
    (B s j a K G C : ℕ) : Prop :=
  1 ≤ G ∧ RangeOK w G ∧ Width (B^17) C w z ∧ (∀ x, (T x).Nonempty) ∧
    (∀ x, en (z x) ≤ radius B s j) ∧ ∀ x, ∀ y ∈ T x, Grade.Fits f z w (B^32) a K G x y

theorem lift_bound (h : Parameters k s B) (hz : ∀ x, en (z x) ≤ radius B s j)
    (hl : ∀ x, en (z' x) ≤ ((1+(2*(k:ℝ))⁻¹)^2)^(2*k) *
      (en (z x)+(↑(2*k):ℝ)*(cutScale ((B^17)^16))^2)) (x : X) :
    en (lift s z' x) ≤ radius B s (j+1) := by
  change en ((s:ℝ)^132 • ((s:ℝ)^262 • z' x)) ≤ _
  rw [Square.en_factor,Square.en_factor]
  have hh := (hl x).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hz x) (h.charge j)) (by positivity))
  rw [← two_mul,← mul_assoc] at hh
  have hp : 0 ≤ radius B s j := by unfold radius;positivity
  have ht := hh.trans (mul_le_mul_of_nonneg_right h.factor hp)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity))
    (by positivity)).trans_eq
  rw [radius,radius,pow_succ _ j]
  ring

end LogRank.Refine
