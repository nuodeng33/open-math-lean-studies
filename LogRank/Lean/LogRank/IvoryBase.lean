module

public import LogRank.JadeInput
public import LogRank.FoldRead

/-! Extend a word operator by the identity on all the added letters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Ivory

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Fold

variable {Z V : Type} [Fintype Z] [Fintype V] {d : ℕ}

def lift (e : Z ↪ V) (P : Op Z d) : Op V d :=
  inject d e * P * (inject d e)ᵀ + (1 - inject d e * (inject d e)ᵀ)

theorem missing (e : Z ↪ V) (P : Op Z d) (A : Op V d) :
    A - lift e P * A =
      Fold.inject d e * ((Fold.inject d e)ᵀ * A - P * ((Fold.inject d e)ᵀ * A)) := by
  rw [lift,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub]
  simp only [Matrix.mul_assoc]
  abel

end LogRank.Ivory
