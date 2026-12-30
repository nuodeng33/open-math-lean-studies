module

public import LogRank.StatePickView

/-! The unnormalised two-dimensional state used for one binary signal. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Matrix

def qubit (s : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun i j => (if i then s else 1) * (if j then s else 1) / 2

theorem qubit_psd (s : ℝ) : (qubit s).PosSemidef := by
  let u : Bool → ℝ := fun i => if i then s else 1
  have he : qubit s = (2 : ℝ)⁻¹ • vecMulVec u (star u) := by
    ext i j
    rw [qubit,of_apply,Matrix.smul_apply,smul_eq_mul,star_trivial,vecMulVec_apply]
    exact div_eq_inv_mul _ _
  rw [he]
  exact (posSemidef_vecMulVec_self_star u).smul (by norm_num)

theorem qubit_trace (s : ℝ) : (qubit s).trace = (1 + s^2)/2 := by
  simp [trace,qubit]
  ring

end LogRank.Photon
