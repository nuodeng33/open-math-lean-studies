module

public import LogRank.JetWiden

/-! Restriction of enlarged evaluations respects the two anchored polynomial spaces. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {X : Type} [Fintype Z] (z : X → Z → ℝ)
  (R : X → Matrix (Key Z d) (Key Z d) ℝ) (S : ℝ) (x : X)

theorem J_space {v : Key (W Z d) d → ℝ} (hv : v ∈ space (widen z R S) x) :
    (J Z d)ᵀ *ᵥ v ∈ space z x := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    rw [J_widen_eval]
    exact eval_mem _ _ _
  | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [mulVec_add]
    exact Submodule.add_mem _ ha hb
  | smul c v _ h =>
    rw [mulVec_smul]
    exact Submodule.smul_mem _ c h

theorem J_positive {v : Key (W Z d) d → ℝ} (hv : v ∈ positive (widen z R S) x) :
    (J Z d)ᵀ *ᵥ v ∈ positive z x := by
  rw [mem_positive] at hv ⊢
  exact ⟨J_space _ _ _ _ hv.1,by rw [J_read,old_empty,hv.2]⟩

theorem B_mem (v : Key (W Z d) d → ℝ) : (B z R S x)ᵀ *ᵥ v ∈ space z x := by
  rw [B_trans]
  exact J_space _ _ _ _ (E_mem _ _ _)

theorem B_empty (v : Key (W Z d) d → ℝ) :
    ((B z R S x)ᵀ *ᵥ v) (empty Z d) = v (empty (W Z d) d) := by
  rw [B_trans,J_read,old_empty,E_empty]

theorem B_positive {v : Key (W Z d) d → ℝ} (hv : v (empty (W Z d) d) = 0) :
    (B z R S x)ᵀ *ᵥ v ∈ positive z x :=
  (mem_positive _ _).mpr ⟨B_mem _ _ _ _ _,(B_empty _ _ _ _ _).trans hv⟩

theorem E_B_trans : E z x * (B z R S x)ᵀ = (B z R S x)ᵀ := by
  apply mulVec_injective
  funext v
  rw [← mulVec_mulVec,E_fix _ _ (B_mem _ _ _ _ _)]

theorem B_E : B z R S x * E z x = B z R S x := by
  simpa only [transpose_mul,E_symm,transpose_transpose] using
    congrArg transpose (E_B_trans z R S x)

theorem B_one : (B z R S x)ᵀ *ᵥ one (W Z d) d = one Z d := by
  simpa only [sub_self,eval_zero] using B_eval z R S x x

theorem F_B_trans : F z x * (B z R S x)ᵀ = (B z R S x)ᵀ * F (widen z R S) x := by
  have he : (B z R S x)ᵀ * E (widen z R S) x = (B z R S x)ᵀ := by
    rw [B,transpose_mul,E_symm,Matrix.mul_assoc,E_idem]
  apply mulVec_injective
  funext v
  rw [← mulVec_mulVec,← mulVec_mulVec,F_apply,E_fix _ _ (B_mem _ _ _ _ _),F_apply,
    erase,erase,B_empty,E_empty,mulVec_sub,mulVec_smul,B_one,mulVec_mulVec,he]

theorem B_F : B z R S x * F z x = F (widen z R S) x * B z R S x := by
  simpa only [transpose_mul,F_symm,transpose_transpose] using
    congrArg transpose (F_B_trans z R S x)

end LogRank.Jet
