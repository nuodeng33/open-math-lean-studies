module

public import LogRank.ArcBase

/-! Fourth moments and rectangular arrays of marked positions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s n m j N : ℕ}
    {f v : Coef Z d} {t r δ η X A ρ : ℝ} {G H J P : Op Z d} {B : Bi Z d}


def four {I U : Type} [Fintype I] [Fintype U] (N : ℕ) (X : U → (I → ℂ) → ℂ) : ℝ :=
  ∑ i, ∑ j, sqMean N (fun g => X i g * X j g)

def strokes {U : Type} (r : ℝ) (M : Matrix (Key Z d) U ℝ) (H : Op Z d)
    (f : Coef Z d) (s h : ℕ) (p : Tape U h) (g : Option (Key Z d) → ℂ) :=
  poly (liftT r H (cuts M f h p) s) g

theorem four_jets (r : ℝ) (M H : Op Z d) (f : Coef Z d) (s h N : ℕ) :
    four N (strokes r M H f s h) = vsq N (doubled r M H f s h) := by
  rw [vsq,Fintype.sum_prod_type]
  rfl

end LogRank.Square.Fast.Arc
