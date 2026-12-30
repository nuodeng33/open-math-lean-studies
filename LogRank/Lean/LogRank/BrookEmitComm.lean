module

public import LogRank.BrookEmitDiff

/-! The creation commutator as an explicit sum over the letters already created. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d k n m : ℕ}
    {T : Matrix I (V × J) ℝ} {δ : ℝ}

/-- The terms in which the derivative meets one of the newly created letters. -/
def meetLetter (i : I) : {n : ℕ} → (Tape I n → FieldOf I) → FieldOf I
  | 0, _ => 0
  | _+1, X => raiseMany (fun x => X (Match.cons i x)) +
    raiseOne (fun j => meetLetter i (fun x => X (Match.cons j x)))

theorem within_meetLetter {X : Tape I n → FieldOf I} (i : I) (hx : ∀ x, Within k (X x)) :
    Within (k+n) (meetLetter i X) := by
  induction n with
  | zero => exact Within.zero _
  | succ n ih =>
    rw [meetLetter]
    refine Within.add ((within_raiseMany (fun x => hx (Match.cons i x))).mono ?_)
      (within_raiseOne (fun j => ih (fun x => hx (Match.cons j x))))
    omega

theorem raiseOne_add (X Y : I → FieldOf I) :
    raiseOne (fun i => X i + Y i) = raiseOne X + raiseOne Y := by
  simp only [raiseOne,mul_add,sum_add_distrib]

theorem part_raiseMany {X : Tape I n → FieldOf I} (i : I) (hx : ∀ x, Within k (X x)) :
    part i (raiseMany X) =
      raiseMany (fun x => part i (X x)) + meetLetter i X := by
  induction n with
  | zero => rw [raiseMany_zero,raiseMany_zero,meetLetter,add_zero]
  | succ n ih =>
    have hp (j : I) := within_raiseMany (fun x => hx (Match.cons j x))
    have h (j : I) := ih (fun x => hx (Match.cons j x))
    rw [raiseMany_succ,part_raiseOne i hp,meetLetter,raiseMany_succ]
    simp only [h,raiseOne_add]
    exact add_left_comm ..

end LogRank.Square.Fast.Brook
