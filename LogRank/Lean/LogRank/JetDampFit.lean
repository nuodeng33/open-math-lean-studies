module

public import LogRank.JetDampProbe
public import LogRank.JetRankAdvance

/-! The old coefficients represent the new sample in the adjoint of
the damped test. Their norm and their span bound are unchanged. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {X Y Z I L : Type} [Fintype Z] {d : ℕ} (z : X → Z → ℝ) (x : X)

def dampSample (P : Matrix (Key Z d) I ℝ) : Matrix (Key Z d) (Key Z d × I) ℝ :=
  F ((2:ℝ) • z) x * spun (spread (damp Z d 2 * P))

variable [Fintype I]

theorem damp_sample_mass (P : Matrix (Key Z d) I ℝ) :
    Angle.mass (dampSample z x P) ≤ Angle.mass P :=
  (adv_mass_left (F_contractive _ _) _).trans
    ((spun_mass _).trans_le (damp_spread_mass P))

theorem listRank_damp_sample (P : Y → Matrix (Key Z d) I ℝ) :
    listRank (fun y => flat (dampSample z x (P y))) ≤ listRank (fun y => flat (P y)) := by
  let D y := damp Z d 2 * P y
  apply (listRank_matrix (F ((2:ℝ) • z) x) (fun y => spun (spread (D y)))).trans
  exact (listRank_spun (fun y => spread (D y))).trans
    ((listRank_spread D).trans (listRank_matrix _ P))

theorem damp_sample_stack (C : Matrix L (Key Z d) ℝ) (P : Matrix (Key Z d) I ℝ) :
    dampSample z x P * (stack C I)ᵀ =
      F ((2:ℝ) • z) x * spun (C * spread (damp Z d 2 * P)) := by
  rw [dampSample,Matrix.mul_assoc,adv_spun_stack]

theorem damp_fit (C : Matrix L (Key Z d) ℝ) (P : Matrix (Key Z d) I ℝ)
    (he : E (d := d) z x * P = 0) :
    flat (dampSample z x P * (stack C I)ᵀ) =
    (advBlock (dampBase z x C) I)ᵀ *ᵥ flat P := by
  funext ⟨a,b,i⟩
  have hv : E z x *ᵥ P.col i = 0 := by
    change (E (d := d) z x * P).col i = 0
    rw [he]
    rfl
  rw [damp_sample_stack,adv_block_trans,damp_base_trans z x _ _ hv,
    show damp Z d 2 *ᵥ P.col i = (damp Z d 2 * P).col i from rfl,adv_kron_read]
  rfl

end LogRank.Jet
