module

public import LogRank.JetProjection

/-! Delete the constant coefficient, which is a fixed vector of the evaluation projection. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {X : Type} [Fintype Z] (z : X → Z → ℝ) (x : X)

theorem empty_one (Z : Type) (d : ℕ) : one Z d (empty Z d) = 1 := by simp [one]

theorem one_dot (v : Key Z d → ℝ) : one Z d ⬝ᵥ v = v (empty Z d) := by
  classical
  simp [dotProduct,one,ite_mul]

theorem E_empty (v : Key Z d → ℝ) : (E z x *ᵥ v) (empty Z d) = v (empty Z d) := by
  rw [← one_dot (E z x *ᵥ v),dotProduct_mulVec,← mulVec_transpose,E_symm,E_one,one_dot]

def erase (v : Key Z d → ℝ) := v - v (empty Z d) • one Z d

omit [Fintype Z] in
theorem erase_empty (v : Key Z d → ℝ) : erase v (empty Z d) = 0 := by
  rw [erase,Pi.sub_apply,Pi.smul_apply,empty_one,smul_eq_mul,mul_one,sub_self]

theorem E_erase (v : Key Z d → ℝ) : E z x *ᵥ erase v = erase (E z x *ᵥ v) := by
  rw [erase,erase,mulVec_sub,mulVec_smul,E_one,E_empty]

def F : Matrix (Key Z d) (Key Z d) ℝ :=
  E z x - vecMulVec (one Z d) (one Z d)

theorem F_symm : (F (d := d) z x)ᵀ = F z x := by
  rw [F,transpose_sub,E_symm,transpose_vecMulVec]

theorem F_apply (v : Key Z d → ℝ) : F z x *ᵥ v = erase (E z x *ᵥ v) := by
  rw [F,sub_mulVec,erase,E_empty]
  congr 1
  funext k
  change (∑ i, one Z d k * one Z d i * v i) = v (empty Z d) * one Z d k
  simp only [mul_assoc]
  rw [← Finset.mul_sum,← dotProduct,one_dot,mul_comm]

theorem F_apply' (v : Key Z d → ℝ) : F z x *ᵥ v = E z x *ᵥ erase v := by
  rw [F_apply,E_erase]

theorem F_empty (v : Key Z d → ℝ) : (F z x *ᵥ v) (empty Z d) = 0 := by
  rw [F_apply,erase_empty]

theorem F_mem (v : Key Z d → ℝ) : F z x *ᵥ v ∈ space z x := by
  rw [F_apply']
  exact E_mem _ _ _

theorem F_fix {v : Key Z d → ℝ} (hv : v ∈ space z x) (he : v (empty Z d) = 0) :
    F z x *ᵥ v = v := by
  rw [F_apply,E_fix z x hv,erase,he,zero_smul,sub_zero]

theorem F_idem : F (d := d) z x * F z x = F z x := by
  apply mulVec_injective
  funext v
  rw [← mulVec_mulVec]
  exact F_fix _ _ (F_mem _ _ _) (F_empty _ _ _)

theorem F_contractive : Contractive (F (d := d) z x) :=
  proj_contractive (F_symm _ _) (F_idem _ _)

theorem E_F : E (d := d) z x * F z x = F z x := by
  apply mulVec_injective
  funext v
  rw [← mulVec_mulVec,E_fix _ _ (F_mem _ _ _)]

theorem F_E : F (d := d) z x * E z x = F z x := by
  simpa only [transpose_mul,E_symm,F_symm] using congrArg transpose (E_F (d := d) z x)

end LogRank.Jet
