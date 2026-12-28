module

public import LogRank.JetBounds

/-! Orthogonal projection onto all evaluations at differences from one anchor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {I X : Type} [Fintype I] {P : Matrix I I ℝ}

theorem proj_decomposition (hs : Pᵀ = P) (hi : P * P = P) (v : I → ℝ) :
    (v - P *ᵥ v) ⬝ᵥ (v - P *ᵥ v) + test P v = v ⬝ᵥ v := by
  have he : test P v = v ⬝ᵥ (P *ᵥ v) := by rw [test_cov,hs,hi]
  simp only [sub_dotProduct,dotProduct_sub]
  rw [dotProduct_comm (P *ᵥ v) v,show (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = _ from he,he]
  ring

theorem proj_contractive (hs : Pᵀ = P) (hi : P * P = P) : Contractive P := by
  intro v
  exact (le_add_of_nonneg_left (Angle.nn _)).trans_eq (proj_decomposition hs hi v)

theorem proj_residual (hs : Pᵀ = P) (hi : P * P = P) (v : I → ℝ) :
    (v - P *ᵥ v) ⬝ᵥ (v - P *ᵥ v) ≤ v ⬝ᵥ v :=
  (le_add_of_nonneg_right (test_nonneg _ _)).trans_eq (proj_decomposition hs hi v)

variable (z : X → Z → ℝ) (x : X)

def space : Angle.Functions (Key Z d) :=
  Submodule.span ℝ (Set.range (fun i : X => eval (d := d) (z i - z x)))

theorem eval_mem (i : X) : eval (z i - z x) ∈ space (d := d) z x :=
  Submodule.subset_span ⟨i,rfl⟩

theorem one_mem : one Z d ∈ space z x := by
  simpa only [sub_self,eval_zero] using eval_mem (d := d) z x x

variable [Fintype Z]

def E : Matrix (Key Z d) (Key Z d) ℝ :=
  (Classical.choice (Angle.frameOfSpace (space z x))).op

theorem E_symm : (E (d := d) z x)ᵀ = E z x :=
  (Classical.choice (Angle.frameOfSpace (space z x))).trans

theorem E_idem : E (d := d) z x * E z x = E z x :=
  (Classical.choice (Angle.frameOfSpace (space z x))).idem

theorem E_contractive : Contractive (E (d := d) z x) :=
  proj_contractive (E_symm _ _) (E_idem _ _)

theorem E_range : LinearMap.range (E (d := d) z x).mulVecLin = space z x :=
  (Classical.choice (Angle.frameOfSpace (space z x))).image

theorem E_mem (v : Key Z d → ℝ) : E z x *ᵥ v ∈ space z x :=
  (E_range z x).le ⟨v,rfl⟩

theorem E_fix {v : Key Z d → ℝ} (hv : v ∈ space z x) : E z x *ᵥ v = v :=
  (Classical.choice (Angle.frameOfSpace (space z x))).fix hv

theorem E_eval (i : X) : E (d := d) z x *ᵥ eval (z i - z x) = eval (z i - z x) :=
  E_fix z x (eval_mem z x i)

theorem E_one : E z x *ᵥ one Z d = one Z d := E_fix z x (one_mem z x)

end LogRank.Jet
