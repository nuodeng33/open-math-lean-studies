module

public import LogRank.JetAdvBlock

/-! The residual unshuffle test is a contraction on all tensors, including nonsimple inputs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {X L : Type} [Fintype Z] (z : X → Z → ℝ) (x : X)

def advBase (C : Matrix L (Key Z d) ℝ) : Matrix (Key Z d) (Key Z d × L) ℝ :=
  ((2:ℝ)^d)⁻¹ • (((cut Z d)ᵀ - E z x * (cut Z d)ᵀ) * kronecker (F z x) Cᵀ)

theorem adv_base_trans (C : Matrix L (Key Z d) ℝ) (v : Key Z d → ℝ)
    (he : E z x *ᵥ v = 0) :
    (advBase z x C)ᵀ *ᵥ v =
    ((2:ℝ)^d)⁻¹ • (kronecker (F z x) C *ᵥ cut Z d *ᵥ v) := by
  have hk : (kronecker (F (d := d) z x) Cᵀ)ᵀ = kronecker (F z x) C := by
    change kronecker (F (d := d) z x)ᵀ C = _
    rw [F_symm]
  rw [advBase,transpose_smul,transpose_mul,hk,transpose_sub,transpose_mul,
    transpose_transpose,E_symm,smul_mulVec,← mulVec_mulVec,sub_mulVec,
    ← mulVec_mulVec,he,mulVec_zero,sub_zero]

variable [Fintype L]

theorem adv_base_action (C : Matrix L (Key Z d) ℝ) (v : Key Z d × L → ℝ) :
    advBase z x C *ᵥ v =
    let u := (cut Z d)ᵀ *ᵥ kronecker (F z x) Cᵀ *ᵥ v
    ((2:ℝ)^d)⁻¹ • (u - E z x *ᵥ u) := by
  rw [advBase,smul_mulVec,← mulVec_mulVec,sub_mulVec,← mulVec_mulVec]

theorem adv_base_tens (C : Matrix L (Key Z d) ℝ) (a : Key Z d → ℝ) (w : L → ℝ) :
    advBase z x C *ᵥ tens a w =
    let u := mix (F z x *ᵥ a) (Cᵀ *ᵥ w)
    ((2:ℝ)^d)⁻¹ • (u - E z x *ᵥ u) := by
  rw [adv_base_action,kron_tens]
  rfl

theorem adv_base_short {C : Matrix L (Key Z d) ℝ} (hc : Contractive C) :
    Contractive (advBase z x C) := by
  intro v
  rw [advBase,test_scale]
  apply adv_normalize
  rw [test,← mulVec_mulVec,sub_mulVec,← mulVec_mulVec]
  refine (proj_residual (E_symm _ _) (E_idem _ _) _).trans ?_
  exact (cut_transpose_bound _).trans
    (mul_le_mul_of_nonneg_left (adv_contract_kron (F_contractive z x) hc.trans v)
      (by positivity))

end LogRank.Jet
