module

public import LogRank.SwapDualAll
public import LogRank.StatePickNorm
public import LogRank.WeaveBudget

/-! Contract each fiber by a polar factor. All inner products transform by the same rule. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMove

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick
variable {s t ρ : ℝ}

variable [Fintype I] [Fintype J] [Fintype Z] [Fintype U] [Fintype V]

def vector (P : Matrix I Z ℝ) : I × Z → ℝ := fun p => P p.1 p.2

theorem vector_dot (P Q : Matrix I Z ℝ) :
    vector P ⬝ᵥ vector Q = (P*Qᵀ).trace := by
  simp only [dotProduct,Fintype.sum_prod_type,vector,Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply]

theorem factor (M : Matrix U I ℝ) {R : Matrix I I ℝ}
    (hp : R.PosSemidef) (hr : R * R = Mᵀ * M) :
    ∃ L : Matrix I U ℝ, PolarTest Lᵀ ∧ L * M = R := by
  obtain ⟨N,hN,hk,he⟩ := inverse_range hp
  let L := N * Mᵀ
  have hl : L * Lᵀ = N*R := by
    unfold L
    rw [transpose_mul,transpose_transpose,hN,← Matrix.mul_assoc,Matrix.mul_assoc N Mᵀ,
      ← hr,← Matrix.mul_assoc N,← he,hk,he]
  refine ⟨L,SwapDual.flip (PolarTest.of_projection ?_),?_⟩
  · rw [hl,Matrix.mul_assoc N,← Matrix.mul_assoc R,hk]
  unfold L
  rw [Matrix.mul_assoc,← hr,← Matrix.mul_assoc,← he,hk]

def carry (L : Matrix I U ℝ) (A : Matrix U Z ℝ) := vector (L * batch A)

theorem carry_bound {L : Matrix I U ℝ} (hL : PolarTest Lᵀ)
    {A : Matrix U Z ℝ} (ht : 0 ≤ t) (hA : ∀ i, A i ⬝ᵥ A i ≤ t) :
    carry L A ⬝ᵥ carry L A ≤ t := by
  rw [carry,vector_dot,← mass,← mass_trans,transpose_mul]
  exact (hL _).trans ((mass_trans _).trans_le (uniform_mass ht hA))

theorem carry_dot (L R : Matrix I U ℝ) {A B : Matrix U Z ℝ} {M N : Matrix U J ℝ}
    (h : ∀ i j, A i ⬝ᵥ B j = s*(M i ⬝ᵥ N j)) :
    carry L A ⬝ᵥ carry R B = s*(carry L M ⬝ᵥ carry R N) := by
  have hm : A * Bᵀ = s • (M * Nᵀ) := by
    ext i j
    exact h i j
  have he : batch A * (batch B)ᵀ = s • (batch M * (batch N)ᵀ) := by
    simp only [batch,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,hm,smul_comm s]
  simp only [carry,vector_dot,transpose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (batch A),he,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,
    Matrix.mul_assoc]

end LogRank.SlotMove
