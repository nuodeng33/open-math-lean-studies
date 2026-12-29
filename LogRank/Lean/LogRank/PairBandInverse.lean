module

public import LogRank.PairBandWindow

/-! Invert the covariance on the chosen band alone, leaving zero eigenvalues untouched. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick PairLaw BinaryGrowth
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype Z] {P Q M : Matrix Z Z ℝ} {z : Matrix X Z ℝ}

namespace Spectrum
variable (V : StatePick.View M) {d : Z → ℝ}

theorem lower {i : ℕ} {j : Z} (hj : j ∈ window V i) : tiny i / 2 < V.d j := by
  have h : tiny (i+1) < V.d j :=
    lt_of_not_ge fun hv => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,hv⟩)
  simpa only [PairLaw.tiny,pow_succ,_root_.mul_inv_rev,div_eq_mul_inv,mul_comm] using h

theorem recover (i : ℕ) :
    ∃ B : Matrix Z Z ℝ, Bᵀ = B ∧ B*M = blockOf V (window V i) ∧
      limit (B*M*B) (2/tiny i) := by
  let S := window V i
  let d : Z → ℝ := fun j => if j ∈ S then (V.d j)⁻¹ else 0
  have hd (j : Z) (hj : j ∈ S) : 0 < V.d j :=
    lt_trans (half_pos (tiny_pos i)) (lower V hj)
  have he : (fun j => d j * V.d j) = ind S := by
    funext j
    by_cases hj : j ∈ S
    · simp [ind,d,hj,(hd _ hj).ne']
    simp [ind,d,hj]
  refine ⟨rebuild V.O d,symmetric _ _,?_,?_⟩
  · conv => lhs; rhs; rw [V.eq]
    rw [build_prod V.right,he];rfl
  rw [sandwich]
  apply cap V
  intro j
  have h₀ := tiny_pos i
  by_cases hj : j ∈ S
  · have h₁ : (V.d j)⁻¹ ≤ 2/tiny i := by
      rw [← one_div,div_le_div_iff₀ (hd _ hj) h₀]
      linarith only [lower V hj]
    simpa only [d,hj,ite_true,inv_mul_cancel₀ (hd _ hj).ne',one_mul] using h₁
  simp only [d,hj,ite_false,zero_mul]
  positivity

end Spectrum

end LogRank.PairBand
