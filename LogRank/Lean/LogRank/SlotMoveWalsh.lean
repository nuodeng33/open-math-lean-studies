module

public import LogRank.SlotMoveShift
public import LogRank.SlotTable

/-! A signed Hadamard form on arbitrary vector labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMove

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick
variable {s t ρ : ℝ}

variable [Fintype X] [Fintype Y] [Fintype Z] {F : X → X → ℝ} {L R : Matrix X Z ℝ}

def Walsh (F : X → X → ℝ) : Prop :=
  ∀ i j, ∑ y, F i y * F j y = if i = j then (Fintype.card X:ℝ) else 0

theorem Walsh.product (h : Walsh F) :
    Matrix.of F * (Matrix.of F)ᵀ = (Fintype.card X:ℝ) • (1 : Matrix X X ℝ) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply,h i j,
    Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_zero,mul_one]

theorem Walsh.cost (h : Walsh F) (L : Matrix X Z ℝ) :
    mass ((Matrix.of F)ᵀ * L) = (Fintype.card X:ℝ) * mass L := by
  rw [← mass_trans,transpose_mul,transpose_transpose,mass,transpose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.of F),h.product,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,
    trace_smul,smul_eq_mul]
  exact congrArg (fun v => (Fintype.card X:ℝ)*v) (mass_trans L)

theorem total (hu : ∀ i, L i ⬝ᵥ L i ≤ t) : mass L ≤ (Fintype.card X:ℝ) * t := by
  simpa only [mass_sum,dotProduct,sq,sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun i _ => hu i))

theorem Walsh.test (h : Walsh F) (ht : 0 ≤ t)
    (hl : ∀ i, L i ⬝ᵥ L i ≤ t) (hr : ∀ j, R j ⬝ᵥ R j ≤ t) :
    (∑ i, ∑ j, F i j * (L i ⬝ᵥ R j)) ≤
      (Fintype.card X:ℝ) * √(Fintype.card X:ℝ) * t := by
  have hh := trace_cauchy ((Matrix.of F)ᵀ * L) R
  rw [h.cost,Matrix.mul_assoc] at hh
  have he : ((Matrix.of F)ᵀ * (L*Rᵀ)).trace =
      ∑ i, ∑ j, F i j * (L i ⬝ᵥ R j) := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,of_apply,dotProduct]
    rw [sum_comm]
  rw [he] at hh
  apply le_of_sq_le_sq _ (by positivity)
  apply hh.trans
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (total hl) (by positivity))
    (total hr) (mass_nn _) (by positivity)).trans ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

end LogRank.SlotMove
