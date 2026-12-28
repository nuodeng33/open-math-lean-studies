module

public import LogRank.GradeWiden

/-! Charge the new coordinates through the asymmetric split. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}


def leftD (Z : Type) (d : ℕ) (γ : ℝ) :=
  kronecker (damp Z d γ) (1 : Matrix (Key Z d) (Key Z d) ℝ)

variable [Fintype Z]

theorem leftD_apply (γ : ℝ) (v : Duo Z d → ℝ) (a c : Key Z d) :
    (leftD Z d γ *ᵥ v) (a,c) = (γ^a.val.length)⁻¹ * v (a,c) := by
  have hd : leftD Z d γ =
      diagonal (fun q : Key Z d × Key Z d => (γ^q.1.val.length)⁻¹) := by
    ext ⟨i,j⟩ ⟨u,v⟩
    change damp Z d γ i u * (1 : Matrix (Key Z d) (Key Z d) ℝ) j v = _
    by_cases hi : i = u <;> by_cases hj : j = v <;> simp [damp,Matrix.one_apply,hi,hj]
  rw [hd,mulVec_diagonal]

def charge (γ S : ℝ) (v : Key (W Z d) d → ℝ) (p : Key Z d) :=
  (cut Z d)ᵀ *ᵥ leftD Z d γ *ᵥ ((-S⁻¹) • Jet.read v p)

theorem charge_bound {γ β : ℝ} (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹)
    (S : ℝ) (v : Key (W Z d) d → ℝ) :
    ∑ p, test (damp Z d β) (charge γ S v p) ≤ (S^2)⁻¹ * (v ⬝ᵥ v) := by
  have hp (p : Key Z d) : test (damp Z d β) (charge γ S v p) ≤
      (S^2)⁻¹ * (Jet.read v p ⬝ᵥ Jet.read v p) := by
    have he : test (damp Z d β) (charge γ S v p) =
        test (skewCut Z d γ β) ((-S⁻¹) • Jet.read v p) := by
      rw [test,test,charge,mulVec_mulVec,mulVec_mulVec]
      rfl
    rw [he,test_mul,neg_sq,inv_pow]
    exact mul_le_mul_of_nonneg_left (skew_cut_contractive Z d hγ hβ _) (by positivity)
  apply (sum_le_sum (s := univ) fun p _ => hp p).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Jet.read_bound _) (by positivity)

end LogRank.Grade
