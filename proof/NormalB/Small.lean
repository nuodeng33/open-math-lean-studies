module

public import NormalB.Basis

/-! The quadratic frame and the quartic with its shared cubic coefficient. -/
@[expose] public section
namespace MultiplicationBudget.NormalB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

abbrev Two (K : Type) := K × K
abbrev Three (K : Type) := Two K × K
abbrev Four (K : Type) := Three K × K
abbrev Five (K : Type) := Four K × K
abbrev Six (K : Type) := Five K × K
abbrev Seven (K : Type) := Six K × K

variable {K : Type} [Field K]

def first : K →ₗ[K] K[X] where
  toFun c := c • X
  map_add' x y := add_smul x y X
  map_smul' a x := (mul_smul a x X)

def second : Two K →ₗ[K] K[X] := join first (X^2)

def quartic (g : K) : K[X] := X^4 + C g * X^3

def third (g : K) : Three K →ₗ[K] K[X] := join second (quartic g)

theorem basis_one : Basis (first (K := K)) 1 := by
  refine ⟨?_,fun c => (natDegree_smul_le c X).trans (natDegree_X.le),?_⟩
  · intro c d he
    have := congrArg (fun p : K[X] => p.coeff 1) he
    simpa [first,smul_eq_C_mul] using this
  intro x
  simp [first,smul_eq_C_mul]

theorem pivot_X2 : Pivot (X^2 : K[X]) 2 :=
  ⟨monic_X_pow _,natDegree_X_pow _,by simp⟩

theorem basis_two : Basis (second (K := K)) 2 :=
  basis_one.next pivot_X2 (by decide)

theorem pivot_quartic (g : K) : Pivot (quartic g) 4 := by
  have he : quartic g = (X*X+C g*X)*(X*X) := by rw [quartic];ring
  rw [he,← pow_two (X : K[X])]
  have h := Head.quadratic g
  rw [←pow_two] at h
  exact Pivot.mul ⟨h.monic,h.deg,by simp⟩ pivot_X2

lemma basis_three (g : K) : Basis (third g) 4 :=
  basis_two.next (pivot_quartic g) (by decide)

end
end MultiplicationBudget.NormalB
