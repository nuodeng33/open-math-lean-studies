import SevenAnchorPartition
import SevenAnchorNormalizedLaw
import SevenAnchorWeights
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2500000

/-- Literal physical unit coefficient cube volume and normalized law. -/
theorem sevenCube_restrict_eq_scale (n:ℕ) :
    (volume:Measure (Fin n→ℝ)).restrict (univ.pi (fun _=>Icc (-1:ℝ) 1)) =
      ((2:ℝ≥0∞)^n) • cubeLaw (Fin n) := by
  have h:=openUnitProduct_scale n
  simp_rw [restrict_Ioo_eq_restrict_Icc] at h
  calc
    _ = Measure.pi (fun _ : Fin n=>volume.restrict (Icc (-1:ℝ) 1)) := by
      change (Measure.pi (fun _ : Fin n=>(volume:Measure ℝ))).restrict
        (univ.pi (fun _=>Icc (-1:ℝ) 1))=_
      exact Measure.restrict_pi_pi _ _
    _ = _ := h

private theorem sevenCube_eq_restrict_scale (n:ℕ) :
    cubeLaw (Fin n)=((2:ℝ≥0∞)^n)⁻¹ •
      (volume:Measure (Fin n→ℝ)).restrict (univ.pi (fun _=>Icc (-1:ℝ) 1)) := by
  rw [sevenCube_restrict_eq_scale,smul_smul,ENNReal.inv_mul_cancel (by positivity) (by simp),one_smul]

private theorem anchorRegion_subset_cube {n:ℕ} (w:Fin (n+1)→ℕ) (σ:ℝ) :
    anchorChartRegion w σ ⊆ univ.pi (fun _=>Icc (-1:ℝ) 1) := by
  intro y hy
  change _ ∧ 0 < |y 0| ∧ |y 0| ≤ 1 ∧ _ at hy
  apply Set.mem_univ_pi.mpr
  intro i
  apply abs_le.mp
  by_cases hi:i=0
  · simpa [hi] using hy.2.2.1
  · have hr0:0≤anchorRadius w y:=Real.rpow_nonneg (abs_nonneg _) _
    have hr1:anchorRadius w y≤1:=
      Real.rpow_le_one (abs_nonneg _) hy.2.2.1 (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact (hy.2.2.2 i hi).le.trans (pow_le_one₀ hr0 hr1)

theorem anchorRegion_probability_moment {n:ℕ} (w:Fin (n+1)→ℕ) (σ:ℝ)
    (hσ:|σ| = 1) (hw:0<w 0) (m:ℕ)
    (f:(Fin n→ℝ)→ℝ≥0∞) (hf:Measurable f) :
    (∫⁻ y in anchorChartRegion w σ,
      ENNReal.ofReal ((anchorRadius w y)^m)*f (normalizedTail w y) ∂cubeLaw (Fin (n+1))) =
      ((2:ℝ≥0∞)^(n+1))⁻¹ *
        (ENNReal.ofReal ((w 0:ℝ)/((∑ i,w i)+m:ℕ)) *
         (2:ℝ≥0∞)^n * (∫⁻ z, f z ∂cubeLaw (Fin n))) := by
  rw [sevenCube_eq_restrict_scale,Measure.restrict_smul,
    Measure.restrict_restrict_of_subset (anchorRegion_subset_cube w σ),
    lintegral_smul_measure,anchorRegion_direction_moment w σ hσ hw m f hf]
  rfl

theorem sevenAnchorPermutation_apply (a:Fin 37) (y:Fin 37→ℝ) (i:Fin 37) :
    sevenAnchorPermutation a y i=y (Equiv.swap 0 a i) := by
  unfold sevenAnchorPermutation
  let e:=Equiv.swap (0:Fin 37) a
  have h:=MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin 37=>ℝ) e y (e i)
  have he:e (e i)=i:=Equiv.swap_apply_self _ _ _
  rw [he] at h
  exact h

theorem sevenAnchorPermutation_cube_preserving (a:Fin 37) :
    MeasurePreserving (sevenAnchorPermutation a) (cubeLaw (Fin 37)) (cubeLaw (Fin 37)) :=
  measurePreserving_piCongrLeft (fun _ : Fin 37=>unitLaw) (Equiv.swap 0 a)

theorem originalAnchorRegion_is_preimage (a:Fin 37) (σ:ℝ) :
    originalAnchorRegion originalSevenWeight a σ =
      sevenAnchorPermutation a ⁻¹' anchorChartRegion (reindexedSevenWeight a) σ := by
  ext y
  have he:sevenAnchorPermutation a y=fun i=>y (Equiv.swap 0 a i):=funext (sevenAnchorPermutation_apply a y)
  change _ ↔ sevenAnchorPermutation a y∈anchorChartRegion (reindexedSevenWeight a) σ
  rw [he]
  rfl

/-- Exact directional moment on the original physical probability cube,
at an arbitrary actual maximizing index and sign, with the original
reindexed weights. Actual target-domain restriction is not dropped. -/
theorem originalAnchor_probability_moment (a:Fin 37) (σ:ℝ) (hσ:|σ| = 1) (m:ℕ)
    (f:(Fin 36→ℝ)→ℝ≥0∞) (hf:Measurable f) :
    (∫⁻ y in originalAnchorRegion originalSevenWeight a σ,
       ENNReal.ofReal ((anchorRadius (reindexedSevenWeight a) (sevenAnchorPermutation a y))^m)*
         f (normalizedTail (reindexedSevenWeight a) (sevenAnchorPermutation a y))
           ∂cubeLaw (Fin 37)) =
      ((2:ℝ≥0∞)^37)⁻¹ *
        (ENNReal.ofReal ((originalSevenWeight a:ℝ)/(812+m:ℕ)) *
         (2:ℝ≥0∞)^36 * (∫⁻ z, f z ∂cubeLaw (Fin 36))) := by
  rw [originalAnchorRegion_is_preimage]
  rw [(sevenAnchorPermutation_cube_preserving a).setLIntegral_comp_preimage_emb
    (sevenAnchorPermutation a).measurableEmbedding
    (fun y=>ENNReal.ofReal ((anchorRadius (reindexedSevenWeight a) y)^m)*f (normalizedTail (reindexedSevenWeight a) y)) _]
  rw [anchorRegion_probability_moment _ _ hσ (reindexedSevenWeight_pos a 0) m f hf,
    reindexedSevenWeight_sum,reindexedSevenWeight_zero]

#print axioms sevenCube_restrict_eq_scale
#print axioms originalAnchor_probability_moment
end
end ChapterSixVolume
