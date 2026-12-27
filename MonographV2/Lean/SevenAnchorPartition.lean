import SevenAnchorUniqueCover
import SevenAnchorWeights
import SevenAnchorNormalizedLaw
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2500000

private theorem anchorChartRegion_measurable {n:ℕ} (w:Fin (n+1)→ℕ) (σ:ℝ) :
    MeasurableSet (anchorChartRegion w σ) := by
  have hr : Measurable (anchorRadius w) := by unfold anchorRadius;fun_prop
  have h0 : MeasurableSet {y:Fin (n+1)→ℝ | y 0=σ * |y 0|} :=
    measurableSet_eq_fun (measurable_pi_apply 0) (by fun_prop)
  have h1 : MeasurableSet {y:Fin (n+1)→ℝ | 0 < |y 0|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have h2 : MeasurableSet {y:Fin (n+1)→ℝ | |y 0| ≤ 1} :=
    measurableSet_le (by fun_prop) measurable_const
  let U : Fin (n+1)→Set (Fin (n+1)→ℝ) :=
    fun i=>if i=0 then univ else {y | |y i| < (anchorRadius w y)^w i}
  have hU:∀ i,MeasurableSet (U i) := by
    intro i
    unfold U
    split
    · exact MeasurableSet.univ
    · exact measurableSet_lt (by fun_prop) (hr.pow_const _)
  have he : anchorChartRegion w σ =
      {y | y 0=σ * |y 0|} ∩ ({y | 0 < |y 0|} ∩ ({y | |y 0| ≤ 1} ∩ ⋂ i,U i)) := by
    ext y
    change (_ ∧ _ ∧ _ ∧ (∀ i:Fin (n+1),i ≠ 0 → |y i| < (anchorRadius w y)^w i)) ↔ _
    simp only [mem_inter_iff,mem_ofPred_eq,mem_iInter]
    constructor
    · rintro ⟨ha,hb,hc,hd⟩
      refine ⟨ha,hb,hc,?_⟩
      intro i
      by_cases hi:i=0
      · simp [U,hi]
      · simpa [U,hi] using hd i hi
    · rintro ⟨ha,hb,hc,hd⟩
      refine ⟨ha,hb,hc,?_⟩
      intro i hi
      simpa [U,hi] using hd i
  rw [he]
  exact h0.inter (h1.inter (h2.inter (MeasurableSet.iInter hU)))

theorem originalAnchorRegion_measurable {n:ℕ} (w:Fin (n+1)→ℕ) (a:Fin (n+1)) (σ:ℝ) :
    MeasurableSet (originalAnchorRegion w a σ) := by
  have hm : Measurable (fun y:Fin (n+1)→ℝ=>fun i=>y (Equiv.swap 0 a i)) := by
    apply Measurable.of_eval
    intro i
    exact measurable_pi_apply _
  exact hm (anchorChartRegion_measurable _ _)

private theorem anchorRegion_sign {n:ℕ} (w:Fin (n+1)→ℕ) (a:Fin (n+1)) (σ:ℝ)
    (y:Fin (n+1)→ℝ) (h:y∈originalAnchorRegion w a σ) :
    y a=σ * |y a| ∧ 0 < |y a| := by
  change y (Equiv.swap (0:Fin (n+1)) a 0)=σ * |y (Equiv.swap (0:Fin (n+1)) a 0)| ∧
    0 < |y (Equiv.swap (0:Fin (n+1)) a 0)| ∧ _ at h
  simpa only [Equiv.swap_apply_left] using And.intro h.1 h.2.1

/-- The two signs and distinct maximizing anchors are pairwise disjoint
in the true physical coefficient coordinates. -/
theorem originalAnchorRegion_disjoint {n:ℕ} (w:Fin (n+1)→ℕ) (hw:∀i,0<w i)
    (a b:Fin (n+1)) (σ τ:ℝ) (hne:(a,σ)≠(b,τ)) :
    Disjoint (originalAnchorRegion w a σ) (originalAnchorRegion w b τ) := by
  apply Set.disjoint_left.mpr
  intro y ha hb
  by_cases hab:a=b
  · subst b
    have h1:=anchorRegion_sign w a σ y ha
    have h2:=anchorRegion_sign w a τ y hb
    have he:σ=τ:=mul_right_cancel₀ (ne_of_gt h1.2) (h1.1.symm.trans h2.1)
    exact hne (by rw [he])
  · have h1:=originalAnchor_strict_max w hw y a σ ha b (Ne.symm hab)
    have h2:=originalAnchor_strict_max w hw y b τ hb a hab
    exact (lt_asymm h1 h2)

#print axioms originalAnchorRegion_measurable
#print axioms originalAnchorRegion_disjoint
end
end ChapterSixVolume
