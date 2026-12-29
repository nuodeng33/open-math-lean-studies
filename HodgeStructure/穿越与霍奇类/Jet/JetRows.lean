import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace JetChoices

open Matrix Finset

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

/-- Two coordinate differentials at every position. -/
structure Rows (ι K : Type) [Field K] where
  A : ι → ι → K
  B : ι → ι → K

def mix (r : Rows ι K) (a b : ι → K) : Matrix ι ι K :=
  Matrix.of fun i => a i • r.A i + b i • r.B i

def slide (r : Rows ι K) (t : ι → K) : Matrix ι ι K :=
  Matrix.of fun i => r.A i + t i • r.B i

def Full (r : Rows ι K) := ∃ a b, (mix r a b).det ≠ 0

def bit (s : ι → Bool) (i : ι) : K := if s i then 1 else 0

omit [Fintype ι] [DecidableEq ι] in
theorem rowSum (r : Rows ι K) (a b : ι → K) (i : ι) :
    (mix r a b) i = ∑ j : Bool,
      (if j then b i else a i-b i) • (r.A i + (if j then (1:K) else 0) • r.B i) := by
  funext l
  rw [Fintype.sum_bool]
  simp [mix]
  ring

theorem binaryStep (r : Rows ι K) (h : Full r) :
    ∃ s : ι → Bool, (slide r (bit s)).det ≠ 0 := by
  obtain ⟨a,b,hab⟩ := h
  let C : ι → Bool → (ι → K) := fun i j =>
    (if j then b i else a i-b i) • (r.A i + (if j then (1:K) else 0) • r.B i)
  let F := (Matrix.detRowAlternating (R := K) (n := ι)).toMultilinearMap
  have hn : F (fun i => ∑ j, C i j) ≠ 0 := by
    have hz : (fun i => ∑ j, C i j) = (fun i => mix r a b i) := funext fun i => (rowSum r a b i).symm
    rw [hz]
    exact hab
  rw [F.map_sum (α := fun _ => Bool) C] at hn
  obtain ⟨s,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  refine ⟨s,?_⟩
  intro heq
  apply hs
  change F (fun i => (if s i then b i else a i-b i) • (slide r (bit s)) i) = 0
  rw [F.map_smul_univ (fun i => if s i then b i else a i-b i) (fun i => (slide r (bit s)) i)]
  have hx : F (fun i => (slide r (bit s)) i) = 0 := heq
  rw [hx, smul_zero]

end JetChoices
