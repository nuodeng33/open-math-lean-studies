module

public import RA18.SparseIndexAcute
public import RA18.SparseIndexMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Price vectors on either side of an extremal exchange chart
point into a common acute region after the expanding map. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Index
open Matrix Finset
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  {T : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ} {g : ℝ}

theorem Mode.cluster (h : Mode T g u v) (hn : ∀ j, 0 ≤ v j)
    (P : Matrix ι τ ℝ)
    (hy : ∀ j, sq ((Tᵀ * P) j) ≤ 1)
    (ht : (Fintype.card κ:ℝ)-1 + ∑ i, sq (P i) < ∑ j, sq ((Tᵀ * P) j)) :
    (∀ j, 0 < v j) ∧ (∀ j, 0 < (Tᵀ * P) j ⬝ᵥ (Pᵀ *ᵥ u)) ∧
      ∀ j k, j ≠ k → 0 < (Tᵀ * P) j ⬝ᵥ (Tᵀ * P) k := by
  let X := Pᵀ *ᵥ u
  let Y := Tᵀ * P
  have hs (k : τ) : (∑ j, (Y j k)^2) ≤ (∑ i, (P i k)^2) + (g^2-1)*(X k)^2 := by
    have he : X k = u ⬝ᵥ Pᵀ k := dotProduct_comm _ _
    rw [he]
    exact h.bound (Pᵀ k)
  have hl : (∑ j, sq (Y j)) ≤ (∑ i, sq (P i)) + (g^2-1)*sq X := by
    have he := sum_le_sum (s := univ) fun k _ => hs k
    rw [sum_add_distrib,← mul_sum,sum_comm,sum_comm (s := univ)
      (f := fun k i => (P i k)^2)] at he
    exact he
  have hf : (Fintype.card κ:ℝ)-1 < (g^2-1)*sq X := by
    change (Fintype.card κ:ℝ)-1 + ∑ i, sq (P i) < ∑ j, sq (Y j) at ht
    linarith only [hl,ht]
  have hc : 0 < Fintype.card κ := by
    by_contra! he
    have hz := Nat.eq_zero_of_le_zero he
    have := Fintype.card_eq_zero_iff.mp hz
    have hq := h.right
    simp [sq] at hq
  have hx : 0 < sq X := by
    by_contra! he
    have hq : (1:ℝ) ≤ Fintype.card κ := by exact_mod_cast hc
    rw [le_antisymm he (sq_nonnegative _),mul_zero] at hf
    linarith only [hf,hq]
  have hh : ∑ j, v j * (Y j ⬝ᵥ X) = g * sq X := by
    change v ⬝ᵥ (Y *ᵥ X) = g*sq X
    rw [dotProduct_mulVec,← mulVec_transpose]
    unfold Y
    rw [transpose_mul,transpose_transpose,← mulVec_mulVec,h.forward,mulVec_smul,
      smul_dotProduct,smul_eq_mul]
    exact congrArg (fun a => g*a) (sq_dot X).symm
  exact acute h.large hx (by linarith only [hf,hx]) h.right hn hy hh

end RA18.Weight.Index
