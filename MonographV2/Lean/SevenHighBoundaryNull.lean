import SevenHighProbabilityBound
import SevenTKNormalizedFubini
open MeasureTheory Set
open scoped ENNReal
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1500000

/-- The two omitted high-coordinate chart axes are exactly null in the
literal original probability square, for every physical shift c. -/
theorem sevenHighBoundary_null (c:ℝ) :
    cubeLaw (Fin 2) {y | y 0=0 ∨ y 1=c*y 0} =0 := by
  let U : Set (ℝ×ℝ):={p | p.1=0}
  let V : Set (ℝ×ℝ):={p | p.2=c*p.1}
  have hU:MeasurableSet U:=measurableSet_eq_fun measurable_fst measurable_const
  have hV:MeasurableSet V:=measurableSet_eq_fun measurable_snd (measurable_fst.const_mul _)
  have hzero:(volume:Measure (ℝ×ℝ)) U=0 := by
    have hU' : U=({0}:Set ℝ) ×ˢ univ := by ext p; simp [U]
    rw [hU']
    change ((volume:Measure ℝ).prod (volume:Measure ℝ)) ({0} ×ˢ univ)=0
    rw [Measure.prod_prod]
    simp
  have hgraph:(volume:Measure (ℝ×ℝ)) V=0 := by
    change ((volume:Measure ℝ).prod (volume:Measure ℝ)) V=0
    rw [Measure.prod_apply hV]
    have hsec:∀x:ℝ,(Prod.mk x) ⁻¹' V={c*x}:=by intro x;ext y;rfl
    simp_rw [hsec,measure_singleton,lintegral_zero]
  have huv:(volume:Measure (ℝ×ℝ)) (U∪V)=0 := measure_union_null hzero hgraph
  let e: (Fin 2→ℝ) ≃ᵐ (ℝ×ℝ) := MeasurableEquiv.finTwoArrow
  have hp:MeasurePreserving e volume volume:=volume_preserving_finTwoArrow ℝ
  have hset: {y:Fin 2→ℝ | y 0=0∨y 1=c*y 0}=e ⁻¹' (U∪V) := by ext y;rfl
  have hv:(volume:Measure (Fin 2→ℝ)) {y | y 0=0∨y 1=c*y 0}=0 := by
    rw [hset,hp.measure_preimage (hU.union hV).nullMeasurableSet,huv]
  rw [sevenHighCube_eq,smul_apply]
  have hr : ((volume:Measure (Fin 2→ℝ)).restrict (univ.pi (fun _=>Icc (-1:ℝ) 1)))
    {y | y 0=0∨y 1=c*y 0}=0 := by
    have hb : ((volume:Measure (Fin 2→ℝ)).restrict (univ.pi (fun _=>Icc (-1:ℝ) 1)))
      {y | y 0=0∨y 1=c*y 0} ≤ (volume:Measure (Fin 2→ℝ)) {y | y 0=0∨y 1=c*y 0} :=
        Measure.restrict_le_self _
    exact le_antisymm (hb.trans_eq hv) zero_le
  rw [hr,smul_zero]

#print axioms sevenHighBoundary_null
end
end ChapterSixVolume
