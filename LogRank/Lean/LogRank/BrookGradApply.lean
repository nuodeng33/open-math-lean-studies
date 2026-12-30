module

public import LogRank.BrookEmitDiff

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

variable {V : Type} [Fintype J] {h : ℕ}

/-- Apply a matrix of word derivatives to the auxiliary labels. -/
def applyWord (T : Matrix V (J × Tape I h) ℝ) (X : J → FieldOf I) (o : V) : FieldOf I :=
  ∑ j, ∑ x, (T o (j,x) : ℂ) • wordPart x (X j)

theorem within_applyWord (T : Matrix V (J × Tape I h) ℝ) {X : J → FieldOf I}
    (hx : ∀ j, Within k (X j)) (o : V) :
    Within (k-h) (applyWord T X o) :=
  Within.sum _ fun j _ => Within.sum _ fun x _ => (within_wordPart (hx j) x).smul _

end LogRank.Square.Fast.Brook
