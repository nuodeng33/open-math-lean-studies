import HodgeWindowOutput
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma

namespace HodgeWindow

open Module

variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I]
  {B : Type*} (q : B → ℕ)

abbrev Slot := (b : B) × Fin (q b)

def coord (i : I) : I → K := fun j => if i = j then 1 else 0

def pairing (v w : I → K) : K := ∑ i, v i * w i

theorem coord_eval (i : I) (x : I → K) : pairing (coord i) x = x i := by
  simp [pairing, coord]

theorem coord_sq (i : I) : pairing (coord (K:=K) i) (coord i) = 1 := by
  rw [coord_eval]; simp [coord]

omit [DecidableEq I]

def coefficient (z : Slot q → I → K) (b : B) (a : ℕ) : I → K :=
  if h : a < q b then z ⟨b,a,h⟩ else 0

/-- Index 0 stores degree one. This is the coefficient of degree j+1
in the self-pairing of a vector series with zero constant term. -/
def quadratic (z : Slot q → I → K) (s : Slot q) : K :=
  ∑ i ∈ Finset.range s.2.val, pairing (coefficient q z s.1 i)
                                (coefficient q z s.1 (s.2.val-1-i))

theorem linear_slot (z : Slot q → I → K) (b : B) (h : 0 < q b) :
    quadratic q z ⟨b,0,h⟩ = 0 := by simp [quadratic]

theorem second_slot (z : Slot q → I → K) (b : B) (h : 1 < q b) :
    quadratic q z ⟨b,1,h⟩ =
    pairing (z ⟨b,0,by omega⟩) (z ⟨b,0,by omega⟩) := by
  have g : 0 < q b := by omega
  simp [quadratic, coefficient, g]

end HodgeWindow
