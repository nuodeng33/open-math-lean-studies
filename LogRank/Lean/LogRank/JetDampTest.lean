module

public import LogRank.JetDampSpread
public import LogRank.JetAdvBlock

/-! Residual against the unscaled space, followed on the adjoint side by a
damped split and by the projection for the doubled letters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {X Z L : Type} [Fintype Z] {d : ℕ} (z : X → Z → ℝ) (x : X)

def dampBase (C : Matrix L (Key Z d) ℝ) : Matrix (Key Z d) (Key Z d × L) ℝ :=
  let D := damp Z d 2 * (cut Z d)ᵀ
  (D - E z x * D) * kronecker (F ((2:ℝ) • z) x) Cᵀ

theorem damp_base_trans (C : Matrix L (Key Z d) ℝ) (v : Key Z d → ℝ)
    (he : E z x *ᵥ v = 0) :
    (dampBase z x C)ᵀ *ᵥ v =
    kronecker (F ((2:ℝ) • z) x) C *ᵥ cut Z d *ᵥ damp Z d 2 *ᵥ v := by
  have hk : (kronecker (F (d := d) ((2:ℝ) • z) x) Cᵀ)ᵀ =
      kronecker (F ((2:ℝ) • z) x) C := by
    change kronecker (F (d := d) ((2:ℝ) • z) x)ᵀ C = _
    rw [F_symm]
  have hr (D : Matrix (Key Z d) (Key Z d × Key Z d) ℝ) :
      (D - E z x * D)ᵀ *ᵥ v = Dᵀ *ᵥ v := by
    rw [transpose_sub,transpose_mul,E_symm,sub_mulVec,← mulVec_mulVec,he,mulVec_zero,sub_zero]
  dsimp only [dampBase]
  rw [transpose_mul,hk,← mulVec_mulVec,hr,transpose_mul,
    transpose_transpose,damp_symm,← mulVec_mulVec]

variable [Fintype L]

theorem damp_base_action (C : Matrix L (Key Z d) ℝ) (v : Key Z d × L → ℝ) :
    dampBase z x C *ᵥ v =
    let u := (damp Z d 2 * (cut Z d)ᵀ) *ᵥ kronecker (F ((2:ℝ) • z) x) Cᵀ *ᵥ v
    u - E z x *ᵥ u := by
  dsimp only [dampBase]
  rw [← mulVec_mulVec,sub_mulVec,← mulVec_mulVec _ (E z x)]

theorem damp_base_tens (C : Matrix L (Key Z d) ℝ) (a : Key Z d → ℝ) (w : L → ℝ) :
    dampBase z x C *ᵥ tens a w =
    let u := damp Z d 2 *ᵥ mix (F ((2:ℝ) • z) x *ᵥ a) (Cᵀ *ᵥ w)
    u - E z x *ᵥ u := by
  rw [damp_base_action,kron_tens,← mulVec_mulVec]
  rfl

theorem damp_base_short {C : Matrix L (Key Z d) ℝ} (hc : Contractive C) :
    Contractive (dampBase z x C) := by
  intro v
  rw [test,damp_base_action]
  apply (proj_residual (E_symm _ _) (E_idem _ _) _).trans
  exact (damp_cut_contractive Z d _).trans
    (adv_contract_kron (F_contractive ((2:ℝ) • z) x) hc.trans v)

end LogRank.Jet
