module

public import TensorFrontiers.TR10.Cubic.Instance.Geometry
public import TensorFrontiers.TR10.Cubic.Instance.DualChecks

/-! A counterexample to the complex border-rank version of Comon's question. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Instance


open Verify Normalize

theorem topology : DualData p ∧ Paired p ∧ Connected p :=
  concrete_dual geometric (present signed) (two signed opposite) complete.1

def exampleData : Witness 1428 9215 where
  large := by decide
  F := face
  p := p
  c := c
  f := fInt
  b := bInt
  near := near
  signed := signed
  tetra := geometric
  balance := balanced signed opposite
  dual := topology.1
  pair := topology.2.1
  connected := topology.2.2
  facts := localFacts
  cochain := closed
  cup := cup
  periods := periods

def coordinates : Fin 10643 ≃ Fin 1428 ⊕ Fin 9215 :=
  (@finSumFinEquiv 1428 9215).symm

/-- The displayed tensor is determined by the oriented faces and the
cochains. The other integer tables are proof witnesses only. -/
def tensor : Tensor 3 10643 := encode coordinates exampleData.data.T

theorem counterexample :
    Symmetric tensor ∧ Border tensor 9215 ∧ ¬ SymBorder tensor 9215 :=
  exampleData.obstruction coordinates

theorem not_comon : ¬ Comon 3 10643 :=
  fun h => counterexample.2.2 ((h tensor counterexample.1 9215).mp counterexample.2.1)

end TensorFrontiers.TR10.Cubic.Instance
