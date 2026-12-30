module

public import LogRank.BrookFireBase
public import LogRank.BrookEmitSupport

/-! The filters at the two ends and the nozzle on the other letters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
namespace Fire

variable {I : Type} [Fintype I] {d h n : ℕ}

/-- Input and output diagonal factors at the distinguished edge. -/
def screened (A : BranchMap I h) (a c : I → ℝ) : BranchMap I h :=
  diagonal a * A * kronecker (diagonal c) (1 : Matrix (Tape I h) (Tape I h) ℝ)

/-- The diagonal on the remaining letters. -/
def scaleTape (A : BranchMap I h) (τ : I → ℝ) : BranchMap I h :=
  A * diagonal (fun p => ∏ j, τ (p.2 j))

def branch (A : BranchMap I h) (τ a c : I → ℝ) : BranchMap I h :=
  scaleTape (screened A a c) τ

theorem screened_apply (A : BranchMap I h) (a c : I → ℝ) (o i : I) (x : Tape I h) :
    screened A a c o (i,x) = a o * A o (i,x) * c i := by
  rw [screened,Matrix.mul_apply,Fintype.sum_prod_type]
  simp [Matrix.diagonal_mul,Matrix.diagonal_apply,Matrix.one_apply,mul_ite]

theorem scaleTape_apply (A : BranchMap I h) (τ : I → ℝ) (o i : I) (x : Tape I h) :
    scaleTape A τ o (i,x) = A o (i,x) * ∏ j, τ (x j) := by
  rw [scaleTape,Matrix.mul_diagonal]

theorem branch_apply (A : BranchMap I h) (τ a c : I → ℝ) (o i : I) (x : Tape I h) :
    branch A τ a c o (i,x) = a o * A o (i,x) * c i * ∏ j, τ (x j) := by
  rw [branch,scaleTape_apply,screened_apply]

theorem scaleTape_turn (A : BranchMap I h) (τ : I → ℝ) :
    Exchange.turn (scaleTape A τ) =
      Exchange.turn A * diagonal (fun p => ∏ j, τ (p.1 j)) := by
  ext i p
  rw [Matrix.mul_diagonal]
  exact scaleTape_apply A τ p.2 i p.1

theorem branch_support (A : BranchMap I h) (τ a c : I → ℝ)
    {s : Finset I} (ha : ∀ o, o ∉ s → a o = 0) :
    RowSupport (branch A τ a c) s := by
  rintro o ho ⟨i,x⟩
  rw [branch_apply,ha o ho,zero_mul,zero_mul,zero_mul]

end Fire
end LogRank.Square.Fast.Brook
