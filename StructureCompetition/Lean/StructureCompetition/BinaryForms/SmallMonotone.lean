module

public import StructureCompetition.BinaryForms.SmallDerivatives

/-! Strict increase of the Chebyshev energy in degrees three through five on the complete candidate interval. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {a : ℝ}

theorem quartic_start : cos (step 4)^2=1/2 := by
  norm_num [step,cos_pi_div_four]
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem quintic_start : cos (step 5)^2=(3+Real.sqrt 5)/8 := by
  norm_num [step,cos_pi_div_five]
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]

theorem normFour_strict : StrictMonoOn normFour (Ioo (cos (step 4)^2) 1) := by
  rw [quartic_start]
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun s _ =>
    (normFour_deriv s).continuousAt.continuousWithinAt)
  intro s hs
  obtain ⟨h₁,h₂⟩ := interior_subset hs
  rw [(normFour_deriv s).deriv]
  exact lt_of_lt_of_le (by linarith only [h₂]) (quartic_bound h₁.le)

theorem normFive_strict : StrictMonoOn normFive (Ioo (cos (step 5)^2) 1) := by
  rw [quintic_start]
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun s _ =>
    (normFive_deriv s).continuousAt.continuousWithinAt)
  intro s hs
  have hh := quintic_bound (interior_subset hs).1.le
  rw [(normFive_deriv s).deriv]
  exact hh.1.trans_le hh.2

theorem small_increasing (hd : 3≤d) (hu : d≤5) (ha : |a|=1) (s : ℝ) :
    StrictMonoOn (fun b => energy d (a • cheb d b s)) (Ioo (cos (step d)) 1) := by
  have hp := cos_step_pos hd
  have hh {b : ℝ} (hb : b∈Ioo (cos (step d)) 1) :
      |b|≤1 ∧ b^2∈Ioo (cos (step d)^2) 1 :=
    ⟨(abs_of_pos (hp.trans hb.1)).trans_le hb.2.le,
      pow_lt_pow_left₀ hb.1 hp.le (by decide),pow_lt_one₀ (hp.trans hb.1).le hb.2 (by decide)⟩
  intro b hb c hc h
  have he := pow_lt_pow_left₀ h (hp.trans hb.1).le (by decide : 2≠0)
  obtain ⟨h₁,h₂⟩ := hh hb
  obtain ⟨h₃,h₄⟩ := hh hc
  dsimp only
  rcases (show d=3 ∨ d=4 ∨ d=5 by omega) with rfl|rfl|rfl
  · rw [energy_three ha h₁,energy_three ha h₃]
    exact normThree_strict he
  · rw [energy_four ha h₁,energy_four ha h₃]
    exact normFour_strict h₂ h₄ he
  rw [energy_five ha h₁,energy_five ha h₃]
  exact normFive_strict h₂ h₄ he

end
end StructureCompetition.BinaryForms
