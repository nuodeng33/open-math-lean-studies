module

public import LogRank.JadeInput

/-! All suffixes of a single admissible coefficient vector inherit its approximate projection condition. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
variable {Z : Type} [Fintype Z] {d k n s j N m : ℕ}
    {f u v : Coef Z d} {P H B C : Op Z d} {R L X η ξ t : ℝ}


theorem suffix (u x y : Coef Z d) :
    hankel (hankel u *ᵥ x) *ᵥ y = hankel u *ᵥ concat y x := by
  have h (z : Coef Z d) :
      z ⬝ᵥ (hankel (hankel u *ᵥ x) *ᵥ y) = z ⬝ᵥ (hankel u *ᵥ concat y x) := by
    rw [hankel_dot,hankel_dot,dotProduct_comm,hankel_dot,
      clean_of (by rw [concat_nil,clean_nil,zero_mul]),concat_assoc]
  funext i
  simpa [dotProduct,Pi.single_apply,ite_mul] using h (Pi.single i 1)

theorem extend {ε : ℝ} (hh : Cost (hankel u - P*hankel u) (ε^2))
    {x : Coef Z d} (he : ε^2 * ((d:ℝ)+1) * en x ≤ η^2) :
    Cost (hankel (hankel u *ᵥ x) - P*hankel (hankel u *ᵥ x)) (η^2) := by
  intro y
  have h := hh (concat y x)
  rw [sub_mulVec,← mulVec_mulVec] at h
  rw [sub_mulVec,← mulVec_mulVec,suffix]
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (concat_cost y x) (sq_nonneg _)).trans
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right he (en_nn y))

end LogRank.Jade
