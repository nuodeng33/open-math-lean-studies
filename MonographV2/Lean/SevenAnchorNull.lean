import VolumeCDF
open Set MeasureTheory
open scoped ENNReal
namespace ChapterSixVolume
noncomputable section

/-- The normalized anchor tie loci are null: at fixed other coordinate,
positive integer powers of the absolute value leave at most two points. -/
theorem unitLaw_singleton (x : ℝ) : unitLaw {x}=0 := by
  unfold unitLaw
  rw [smul_apply,Measure.restrict_apply (measurableSet_singleton x)]
  have hh : volume ({x}∩Icc (-1:ℝ) 1) ≤ volume {x} := measure_mono inter_subset_left
  have h : volume ({x}∩Icc (-1:ℝ) 1)=0 := by
    simpa using hh
  rw [h,smul_eq_mul,mul_zero]

def anchorTie (a b : ℕ) : Set (ℝ×ℝ) := {p | |p.1|^a=|p.2|^b}

theorem anchorTie_null (a b : ℕ) (hb : 0<b) :
    (unitLaw.prod unitLaw) (anchorTie a b)=0 := by
  have hmeas : MeasurableSet (anchorTie a b) := by
    unfold anchorTie
    apply measurableSet_eq_fun <;> fun_prop
  rw [Measure.prod_apply hmeas]
  have hsec (x : ℝ) : unitLaw (Prod.mk x ⁻¹' anchorTie a b)=0 := by
    by_cases he : (Prod.mk x ⁻¹' anchorTie a b).Nonempty
    · obtain ⟨y,hy⟩ := he
      have hsub : Prod.mk x ⁻¹' anchorTie a b ⊆ {y,-y} := by
        intro z hz
        change |x|^a=|z|^b at hz
        change |x|^a=|y|^b at hy
        have hab : |z|=|y| := (pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) hb.ne').mp (hz.symm.trans hy)
        have hz' : z=y ∨ z=-y := abs_eq_abs.mp hab
        simpa using hz'
      have hm := measure_mono (μ:=unitLaw) hsub
      have hpair : unitLaw ({y,-y}:Set ℝ)=0 := by
        have hu := measure_union_le (μ:=unitLaw) ({y}:Set ℝ) ({-y}:Set ℝ)
        rw [unitLaw_singleton,unitLaw_singleton,add_zero] at hu
        exact le_antisymm hu bot_le
      exact le_antisymm (hpair ▸ hm) bot_le
    · rw [Set.not_nonempty_iff_eq_empty.mp he,measure_empty]
  simp_rw [hsec]
  simp

#print axioms anchorTie_null
end
end ChapterSixVolume
