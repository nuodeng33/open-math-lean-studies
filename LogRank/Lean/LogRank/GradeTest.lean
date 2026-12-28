module

public import LogRank.GradeSplit
public import LogRank.CutRankSupport

/-! A split test whose adjoint uses the original coefficient array. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

variable [Fintype Z] (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (x : X)
variable (γ β : ℝ)

def base (C : Matrix L (Key Z d) ℝ) : Matrix (Key Z d) (Key Z d × L) ℝ :=
  let D := skewCut Z d γ β
  (D - E₀ w G z x * D) * kronecker (F₀ w G (γ • β • z) x) Cᵀ

theorem base_trans (C : Matrix L (Key Z d) ℝ) (v : Key Z d → ℝ)
    (he : E₀ w G z x *ᵥ v = 0) :
    (base w G z x γ β C)ᵀ *ᵥ v =
    kronecker (F₀ w G (γ • β • z) x) C *ᵥ (skewCut Z d γ β)ᵀ *ᵥ v := by
  have hk : (kronecker (F₀ (d := d) w G (γ • β • z) x) Cᵀ)ᵀ =
      kronecker (F₀ w G (γ • β • z) x) C := by
    change kronecker (F₀ (d := d) w G (γ • β • z) x)ᵀ C = _
    rw [F₀_symm]
  have hr (D : Matrix (Key Z d) (Key Z d × Key Z d) ℝ) :
      (D - E₀ w G z x * D)ᵀ *ᵥ v = Dᵀ *ᵥ v := by
    rw [transpose_sub,transpose_mul,E₀_symm,sub_mulVec,← mulVec_mulVec,he,mulVec_zero,sub_zero]
  dsimp only [base]
  rw [transpose_mul,hk,← mulVec_mulVec,hr]

variable [Fintype L]

theorem base_action (C : Matrix L (Key Z d) ℝ) (v : Key Z d × L → ℝ) :
    base w G z x γ β C *ᵥ v =
    let u := (skewCut Z d γ β) *ᵥ kronecker (F₀ w G (γ • β • z) x) Cᵀ *ᵥ v
    u - E₀ w G z x *ᵥ u := by
  dsimp only [base]
  rw [← mulVec_mulVec,sub_mulVec,← mulVec_mulVec _ (E₀ w G z x)]

theorem base_tens (C : Matrix L (Key Z d) ℝ) (a : Key Z d → ℝ) (h : L → ℝ) :
    base w G z x γ β C *ᵥ tens a h =
    let u := damp Z d β *ᵥ mix (damp Z d γ *ᵥ F₀ w G (γ • β • z) x *ᵥ a) (Cᵀ *ᵥ h)
    u - E₀ w G z x *ᵥ u := by
  rw [base_action,kron_tens,skewCut,← mulVec_mulVec,kron_tens,one_mulVec,← mulVec_mulVec]
  rfl

theorem base_short {C : Matrix L (Key Z d) ℝ} (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹) (hc : Contractive C) :
    Contractive (base w G z x γ β C) := by
  intro v
  rw [test,base_action]
  apply (proj_residual (E₀_symm ..) (E₀_idem ..) _).trans
  exact (skew_cut_contractive Z d hγ hβ _).trans
    (adv_contract_kron (F₀_short w G (γ • β • z) x) hc.trans v)

end LogRank.Grade
