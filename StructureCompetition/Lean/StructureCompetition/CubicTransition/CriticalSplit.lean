module

public import StructureCompetition.CubicTransition.CriticalScale

/-! The scalar objective as a necessary condition and strictly feasible positive splits. -/
@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set Spacing CubicMenus

variable {d k φ : ℕ → ℕ} {n u v N : ℕ} {s : Role}
variable {t α c a b x y z X G U V S K m w : ℝ}


lemma allocation_power (ht : 1 ≤ t) (hc : 0 ≤ c) (hm : 0 ≤ m) (hs : 0 < S) :
    (c^(1/t)*(m^(1+1/t)*S^(-(1/t))))^t = c*m^(t+1)/S := by
  have ht' : 0 < t := by linarith
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hc,← Real.rpow_mul hm,← Real.rpow_mul hs.le,
    neg_mul,add_mul,one_div_mul_cancel ht'.ne',one_mul,Real.rpow_one,Real.rpow_neg_one]
  ring

lemma tangent_objective (ht : 1 ≤ t) (hc : 0 ≤ c) (hm : 0 ≤ m) (hs : 0 < S)
    (h : t*(c^(1/t)*(m^(1+1/t)*S^(-(1/t)))) ≤ G-S-t*α) :
    c*m^(t+1) ≤ criticalObjective t α G S := by
  have ht' : 0 < t := by linarith
  rw [criticalObjective,← div_le_iff₀' hs,← allocation_power ht hc hm hs]
  apply Real.rpow_le_rpow (by positivity) _ ht'.le
  exact (le_div_iff₀' ht').mpr (h.trans (le_max_left _ _))

lemma tangent_slack (ht : 1 ≤ t) (hc : 0 < c) (hm : 0 < m) (hs : 0 < S)
    (h : c < criticalObjective t α G S / m^(t+1)) :
    m^(1+1/t)*S^(-(1/t)) < (G-S-t*α)/(t*c^(1/t)) := by
  have ht' : 0 < t := by linarith
  rw [lt_div_iff₀ (by positivity),criticalObjective,← div_lt_iff₀' hs,
    ← allocation_power ht hc.le hm.le hs] at h
  rw [Real.rpow_lt_rpow_iff (by positivity) (by positivity) ht',
    lt_div_iff₀' ht'] at h
  have hpos : 0 < t*(c^(1/t)*(m^(1+1/t)*S^(-(1/t)))) := by positivity
  rw [lt_div_iff₀' (by positivity),mul_assoc]
  exact (lt_max_iff.mp h).resolve_right hpos.not_gt

theorem critical_spare_split (ht : 1 ≤ t) (hG : 0 ≤ G) (hX : X ∈ Icc (0:ℝ) 1)
    (hc : 0 < c) (hlt : c < criticalL t α G X) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧ U+V < G ∧
      U+V + (X*(t*criticalShift t α c U) + (1-X)*(t*criticalShift t α c V)) < G := by
  obtain ⟨S,hS,h⟩ := criticalL_slack ht α hG hX hc hlt
  have hm := tangent_slack ht hc (criticalM_pos ht hX) hS.1 h
  obtain ⟨U,V,hU,hV,hs,hw⟩ := critical_weight_slack ht hX hS.1 hm
  have ht' : 0 < t := by linarith
  rw [lt_div_iff₀' (by positivity)] at hw
  refine ⟨U,V,hU,hV,hs.trans_lt hS.2,?_⟩
  rw [hs]
  unfold criticalShift
  linarith only [hw]

end StructureCompetition.CubicTransition
