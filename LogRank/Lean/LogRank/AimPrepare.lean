module

public import LogRank.AimHalf

/-! Prepare the population and probe using only the list of prescribed directions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Aim

open Finset Real Matrix Jet Moment
open scoped Classical
variable {d e r t : ℕ}

variable {H Y : Type} [Fintype H] {T : Finset Y}

def column (v : H → ℝ) : Matrix H Unit ℝ := Matrix.of fun i _ => v i

theorem column_mass (v : H → ℝ) : Angle.mass (column v) = v ⬝ᵥ v := by
  simp [Angle.mass_sum, column, dotProduct, sq]

theorem column_probe {K L : Type} [Fintype K] [Fintype L]
    (Q : Matrix K (H × L) ℝ) (w : L → ℝ) (v : H → ℝ) :
    probe Q (column v) w = test Q (tens v w) := by
  simp [probe, column, Matrix.col]
  rfl

theorem prepare (v : Y → H → ℝ) (hR : Frost.Scale d e t)
    (hT : T.Nonempty) (hv : ∀ i, v i ⬝ᵥ v i = 1) (hvr : listRank v ≤ r) :
    ∃ U ⊆ T, ∃ R : Matrix H H ℝ, Regular ((t:ℝ)^(4*d+16)) v U ∧
      ProbeFrame (fun i => column (v i)) U R ∧
      log ((T.card:ℝ) / U.card) ≤ (t:ℝ)^(4*d+16) * log ((r:ℝ) + 1) := by
  have hn : 1 < t := by have := (base_room hR).large; omega
  have hK : (1:ℝ) < (t:ℝ)^(4*d+16) := one_lt_pow₀ (by exact_mod_cast hn) (by omega)
  obtain ⟨U,hs,hc,h⟩ := rank_regular hK hT (fun i => (hv i).le) hvr
  obtain ⟨R,hf⟩ := frame_for h.1 (fun i => (column_mass (v i)).trans_le (hv i).le)
  exact ⟨U,hs,R,h,hf,hc⟩

end LogRank.Aim
