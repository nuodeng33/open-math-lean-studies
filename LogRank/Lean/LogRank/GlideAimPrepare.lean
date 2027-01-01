module

public import LogRank.GlideAimTail

/-! Select the population and frame before choosing the later test maps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.GlideAim

open Finset Real Matrix Jet Moment
open scoped Classical
variable {d E r t u k : ℕ}

variable {H Y : Type} [Fintype H] {T : Finset Y}

open Aim (column column_mass)

theorem prepare (v : Y → H → ℝ) (hR : Room d E u t k)
    (hT : T.Nonempty) (hv : ∀ i, v i ⬝ᵥ v i = 1) (hvr : listRank v ≤ r) :
    ∃ U ⊆ T, ∃ R : Matrix H H ℝ, Regular ((t:ℝ)^(4*d+16)) v U ∧
      ProbeFrame (fun i => column (v i)) U R ∧
      log ((T.card:ℝ) / U.card) ≤ (t:ℝ)^(4*d+16) * log ((r:ℝ) + 1) := by
  have hn : 1 < t := by have := (base_room hR).large; omega
  have hK : (1:ℝ) < (t:ℝ)^(4*d+16) := one_lt_pow₀ (by exact_mod_cast hn) (by omega)
  obtain ⟨U,hs,hc,h⟩ := rank_regular hK hT (fun i => (hv i).le) hvr
  obtain ⟨R,hf⟩ := frame_for h.1 (fun i => (column_mass (v i)).trans_le (hv i).le)
  exact ⟨U,hs,R,h,hf,hc⟩

end LogRank.GlideAim
