module

public import LogRank.FastInvForms
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Inhomogeneous real-coefficient polynomial observables on the finite complex test space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J U V : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]
    {d k m n : ℕ}


abbrev FieldOf (I : Type) := (I → ℂ) → ℂ

/-- A sum of real homogeneous forms, all of degree at most the given bound. -/
inductive Within (d : ℕ) : FieldOf I → Prop
  | form {n : ℕ} {F : FieldOf I} (h : n ≤ d) (hf : Form n F) : Within d F
  | add {F G : FieldOf I} (hf : Within d F) (hg : Within d G) : Within d (F + G)

/-- The derivative in one letter, keeping all other arguments fixed. -/
def part (i : I) (F : FieldOf I) : FieldOf I :=
  fun g => deriv (fun z : ℂ => F (g + Pi.single i z)) 0

/-- Real pairing. -/
def bracket (d : ℕ) (F G : FieldOf I) : ℝ :=
  ∑ x : Nodes I d, prob x * ((F (coord x)) * conj (G (coord x))).re

/-- The weighted sum of the energies of the first derivatives. -/
def load (d : ℕ) (b : I → ℝ) (F : FieldOf I) : ℝ :=
  ∑ i, b i * sqMean d (part i F)

def variableAt (i : I) : FieldOf I := fun g => g i

end LogRank.Square.Fast.Brook
