module

public import TensorFrontiers.TR19.Rigidity.Planes
public import TensorFrontiers.TR19.Quaternion.Bridge

/-! Rectangular matrix slices for three real tensor factors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil Module
open scoped RealInnerProductSpace Matrix Classical

namespace TensorFrontiers.TR19.Small

variable {a b c : ℕ}

abbrev Table (a b c : ℕ) := Fin a → Matrix (Fin b) (Fin c) ℝ

def slice (A : Table a b c) (x : Fin a → ℝ) : Matrix (Fin b) (Fin c) ℝ :=
  ∑ i, x i • A i

def mass (A : Table a b c) := ∑ i, matSq (A i)

def Feasible (A : Table a b c) : Prop :=
  ∀ x : Fin a → ℝ, ∀ y : Fin b → ℝ,
    vecSq (y ᵥ* slice A x) ≤ vecSq x * vecSq y

def score (a b c : ℕ) : ℕ :=
  ∑ i : Fin a, ∑ j : Fin b, if (i.val ^^^ j.val) < c then 1 else 0

def swap (A : Table a b c) : Table b a c :=
  fun j => Matrix.of fun i => A i j

def asTensor (A : Table a b c) : Tensor ![a,b,c] := fun t => A (t 0) (t 1) (t 2)


end TensorFrontiers.TR19.Small
