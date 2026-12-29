module

public import LogRank.BlockQuadRule

/-! Control a full joint array by summing the adjoint quadratic forms. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockQuad

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt
variable {s t l α β ρ γ : ℝ}

variable [Fintype I]

variable {u : I → ℝ} {R : Matrix I I ℝ} {D : I → Matrix I I ℝ}

/-- This upper bound uses an unnormalized total to allow adjoining fresh indices. -/
def Upper [Fintype Y] (B : Y → I → ℝ) (t : ℝ) : Prop :=
  ∀ v, ∑ y, (v ⬝ᵥ B y)^2 ≤ t*(v ⬝ᵥ v)

def fee (R : Matrix I I ℝ) := ∑ j, R j ⬝ᵥ R j

def Price (R : Matrix I I ℝ) (D : I → Matrix I I ℝ) (l : ℝ) : Prop :=
  fee R ≤ l ∧ ∀ v, ∑ j, ((D j)ᵀ *ᵥ v) ⬝ᵥ ((D j)ᵀ *ᵥ v) ≤ l*(v ⬝ᵥ v)

def attach (D : I → Matrix I I ℝ) (B : Y → I → ℝ) (p : Y × I) :=
  D p.2 *ᵥ B p.1

variable [Fintype Y] {B : Y → I → ℝ}

theorem Upper.next (H : Upper B t) (ht : 0 ≤ t) (h : Price R D l) :
    Upper (attach D B) (t*l) := by
  intro v
  rw [Fintype.sum_prod_type,sum_comm,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.2 v) ht)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  simpa only [attach,dotProduct_mulVec,mulVec_transpose] using H ((D j)ᵀ *ᵥ v)

theorem Upper.fee (H : Upper B t) (R : Matrix I I ℝ) :
    ∑ y, (R *ᵥ B y) ⬝ᵥ (R *ᵥ B y) ≤ t * BlockQuad.fee R := by
  unfold BlockQuad.fee
  rw [mul_sum]
  have he (y) : (R *ᵥ B y) ⬝ᵥ (R *ᵥ B y) = ∑ j, (R j ⬝ᵥ B y)^2 :=
    sum_congr rfl fun _ _ => (sq _).symm
  simp_rw [he]
  rw [sum_comm]
  exact sum_le_sum fun j _ => H (R j)

theorem Upper.start (H : Upper B t) :
    ∑ y, B y ⬝ᵥ B y ≤ t*(Fintype.card I) := by
  have h := H.fee 1
  simpa [BlockQuad.fee,dotProduct,Matrix.one_apply] using h

end LogRank.BlockQuad
