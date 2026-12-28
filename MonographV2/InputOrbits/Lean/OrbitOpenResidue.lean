import OrbitOpenColumns
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Evaluate the real first variations at integers and certify the resulting square matrix. -/
namespace MF25.FullOrbit
open Polynomial StructureCompetition.PrefixFamilies Matrix Filter Topology
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 2000000

abbrev Square (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev K := ZMod 101
instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩
def digit (a k : ℕ) : K := ((a >>> (7*k)) % 128 : ℕ)
def rows {n : ℕ} (A : List ℕ) : Square n K := fun i j => digit (A.getD i.val 0) j.val
def cols {n : ℕ} (A : List ℕ) : Square n K := fun i j => digit (A.getD j.val 0) i.val

variable {n : ℕ}

theorem int_to_real (M : Square n ℤ) (A B : Square n K)
    (cast : ∀ i j, (M i j : K) = A i j) (inv : A*B=1) :
    Function.Injective (M.map fun z => (z:ℝ)).mulVec := by
  have h : M.det ≠ 0 := by
    intro e
    have hu := congrArg Matrix.det inv
    have he : M.map (fun z => (z:K)) = A := Matrix.ext cast
    rw [det_mul,det_one,←he,←Int.cast_det,e,Int.cast_zero,zero_mul] at hu
    exact zero_ne_one hu
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  rw [Matrix.isUnit_iff_isUnit_det,←Int.cast_det]
  exact isUnit_iff_ne_zero.mpr (by exact_mod_cast h)

theorem first.certified_cover {r : ℕ} {f : VectorAt r → ℝ[X]} {p : Col (r+1)}
    (hf : first f p) (hd : ∀ x, (f x).natDegree ≤ r)
    (M : Square (r+1) ℤ) (A B : Square (r+1) K)
    (heval : ∀ i j, (M i j : ℝ) = (p j).eval (i.val : ℝ))
    (cast : ∀ i j, (M i j : K) = A i j) (inv : A*B=1)
    {U : Set (VectorAt r)} (hU : U ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 (vector r (f 0)), ∃ x ∈ U, vector r (f x) = y := by
  apply Jet.eval_cover hf hd _ hU
  intro v hv
  apply int_to_real M A B cast inv
  rw [Matrix.mulVec_zero]
  funext i
  change (∑ j, (M i j : ℝ)*v j) = 0
  simp_rw [heval]
  have h := hv i
  simp only [comb,eval_finsetSum,eval_mul,eval_C] at h
  simpa only [mul_comm] using h

#print axioms int_to_real
#print axioms first.certified_cover
end
end MF25.FullOrbit
