import PhysicalJetFinal

/-! Near a mixed physical site the moving reciprocal position has derivative
equal to the kernel speed. The two lifts therefore separate in this coordinate
already, before considering equality of the shapes. -/
namespace MF25.Crossing44.Reconstructed
open StructureCompetition Physical45 Physical45.CompensationRoots Transition45
open Physical45.CompensationRoots.BoxCheck.Four
open MF25.RayJet MF25.NILWitness Filter Topology Set
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

open Marks45

theorem zero_position {x : Marks45.Chart} (hσ : sigmaCLM x ≠ 0) (hπ : piCLM x = 0) :
    ∃ m : Marks45.Chart → ℝ, AnalyticAt ℝ m x ∧ m x = 0 ∧
      (∀ᶠ y in 𝓝 x, Marks45.root y (m y)) ∧ (m = plus ∨ m = minus) := by
  have hd : 0 < discriminant x := by
    change 0 < (sigmaCLM x)^2-4*piCLM x
    rw [hπ,mul_zero,sub_zero]
    exact sq_pos_of_ne_zero hσ
  have hr : Marks45.root x 0 := by
    change (0:ℝ)^2-sigmaCLM x*0+piCLM x = 0
    rw [hπ]
    ring
  have et : ∀ᶠ y in 𝓝 x, 0 < discriminant y := distinct_open.eventually_mem hd
  have ha := (ordered_smooth hd).analyticAt
  rcases (position_roots hd.le).mp hr with he|he
  · refine ⟨plus,?_,he.symm,et.mono fun _ e => (position_roots e.le).mpr (Or.inl rfl),Or.inl rfl⟩
    exact ((piCLM.analyticAt _).comp ha)
  refine ⟨minus,?_,he.symm,et.mono fun _ e => (position_roots e.le).mpr (Or.inr rfl),Or.inr rfl⟩
  exact ((sigmaCLM.analyticAt _).comp ha)

theorem position_jet {x : Marks45.Chart} {m : Marks45.Chart → ℝ}
    {U : ℝ → Marks45.Chart} {b : ℝ}
    (hσ : sigmaCLM x ≠ 0) (am : AnalyticAt ℝ m x) (m0 : m x = 0)
    (root : ∀ᶠ y in 𝓝 x, Marks45.root y (m y))
    (hu : AnalyticAt ℝ U 0) (z0 : U 0 = x)
    (dp : piCLM (deriv U 0) = b * sigmaCLM x) :
    HasDerivAt (m ∘ U) b 0 := by
  have hm := (am.comp_of_eq hu z0).differentiableAt.hasDerivAt
  have hs := sigmaCLM.hasFDerivAt.comp_hasDerivAt 0 hu.differentiableAt.hasDerivAt
  have hp := piCLM.hasFDerivAt.comp_hasDerivAt 0 hu.differentiableAt.hasDerivAt
  have h := ((hs.mul hm).sub (hm.mul hm))
  have e : (sigmaCLM ∘ U) * (m ∘ U) - (m ∘ U) * (m ∘ U) =ᶠ[𝓝 (0:ℝ)] piCLM ∘ U := by
    have ht : Tendsto U (𝓝 (0:ℝ)) (𝓝 x) := z0 ▸ hu.continuousAt.tendsto
    filter_upwards [ht.eventually root] with t r
    change (m (U t))^2-sigmaCLM (U t)*m (U t)+piCLM (U t) = 0 at r
    change sigmaCLM (U t)*m (U t)-m (U t)*m (U t) = piCLM (U t)
    linarith only [r]
  have v := h.unique (hp.congr_of_eventuallyEq e)
  have ec : (m ∘ U) 0 = 0 := by rw [Function.comp_apply,z0,m0]
  have es : (sigmaCLM ∘ U) 0 = sigmaCLM x := by rw [Function.comp_apply,z0]
  rw [ec,es,dp] at v
  have d : deriv (m ∘ U) 0 = b := by
    apply mul_left_cancel₀ hσ
    linarith only [v]
  rw [d] at hm
  exact hm

#print axioms zero_position
#print axioms position_jet
end
end MF25.Crossing44.Reconstructed
