module

public import LogRank.CanopyDense

/-! A common cutoff for the left input and output of an arbitrary rectangular contraction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyFree

open Finset Real Matrix Jet Moment Module Compression Canopy
open scoped Classical
variable {K d e g p m n : ℕ} {R a b δ : ℝ}

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {U : Finset Y} {x : Y → H → ℝ} {Q : Matrix Z (H × L) ℝ}
    {A B P D : Matrix L L ℝ}

/-- The same aggregate estimate as on the right, with the physical inputs exchanged. -/
theorem left_control (Q : Matrix Z (H × L) ℝ) (u : H → ℝ) (v : L → ℝ) :
    test Q (tens u v) ≤ test (leftShape Q)ᵀ u * en v := by
  let E := Q.submatrix id (Equiv.prodComm L H)
  have hm : rightShape E = leftShape Q := rfl
  have ht : test Q (tens u v) = test (sectionAt E u) v := by
    rw [← section_test]
    have he : E *ᵥ tens v u = Q *ᵥ tens u v := by
      ext i
      simp only [E,Matrix.submatrix_apply,id,Equiv.prodComm_apply,mulVec,dotProduct,
        Fintype.sum_prod_type,tens]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [Prod.swap]; ring
    rw [test,test,he]
  have hh := Square.mass_cost (sectionAt E u) v
  rw [CanopySplit.section_mass,hm] at hh
  rw [ht]
  exact hh

theorem cut_mass {I J : Type} [Fintype I] [Fintype J] {M : Matrix I J ℝ}
    (hk : 0 < K) (hm : Angle.mass M ≤ (K:ℝ)^p) :
    ∃ W : Angle.Functions I, ∃ F : Angle.Frame W, finrank ℝ W ≤ K^(p+2401) ∧
      ∀ w, test Mᵀ (w - F.op *ᵥ w) ≤ (1/(K:ℝ)^2401) * en w := by
  apply PrismLift.cut M (by positivity)
  apply hm.trans_eq
  rw [Nat.cast_pow,pow_add,mul_assoc,mul_one_div,div_self (by positivity),mul_one]

end LogRank.CanopyFree
