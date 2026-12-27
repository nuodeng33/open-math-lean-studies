import SevenAnchorPartition
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2500000

def actualAnchorSign (b:Bool) : ℝ := if b then 1 else -1
theorem actualAnchorSign_injective : Function.Injective actualAnchorSign := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exfalso
    norm_num [actualAnchorSign] at h
  · exfalso
    norm_num [actualAnchorSign] at h
  · rfl

def actualAnchorPartitionSet (p:Fin 37×Bool) : Set (Fin 37→ℝ) :=
  originalAnchorRegion originalSevenWeight p.1 (actualAnchorSign p.2)

private theorem unitLaw_cube_exact : unitLaw (Icc (-1:ℝ) 1)=1 := by
  rw [unitLaw,smul_apply,Measure.restrict_apply measurableSet_Icc,inter_self,Real.volume_Icc]
  norm_num [smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private theorem originalCube_ae :
    ∀ᵐ y ∂cubeLaw (Fin 37),∀ i:Fin 37,|y i|≤1 := by
  let s: Set (Fin 37→ℝ):=univ.pi (fun _=>Icc (-1:ℝ) 1)
  have hs:MeasurableSet s:=MeasurableSet.univ_pi (fun _=>measurableSet_Icc)
  have hmass:cubeLaw (Fin 37) s=1 := by
    unfold cubeLaw s
    rw [Measure.pi_pi]
    simp only [unitLaw_cube_exact,Finset.prod_const_one]
  have hae:∀ᵐ y ∂cubeLaw (Fin 37),y∈s := by
    rw [ae_iff]
    change cubeLaw (Fin 37) sᶜ=0
    rw [measure_compl hs (by rw [hmass]; simp),measure_univ,hmass,tsub_self]
  filter_upwards [hae] with y hy i
  exact abs_le.mpr ((Set.mem_univ_pi.mp hy) i)

/-- Actual anchor regions cover the entire original probability cube up
to a null set, not just an abstract weighted radius domain. The all-zero
point is among the already null weighted ties. -/
theorem actualAnchorPartition_ae :
    ∀ᵐ y ∂cubeLaw (Fin 37), y∈ ⋃ p:Fin 37×Bool,actualAnchorPartitionSet p := by
  have hties:∀ᵐ y ∂cubeLaw (Fin 37),
      y∉{y | ∃ a b,b≠a ∧ originalWeightedRadius originalSevenWeight y a=originalWeightedRadius originalSevenWeight y b} := by
    rw [ae_iff]
    simpa only [not_not,Set.mem_ofPred_eq] using cubeLaw_weightedTie_null (n:=36) originalSevenWeight originalSevenWeight_pos
  filter_upwards [originalCube_ae,hties] with y hy ht
  have hnz:∃ i,y i≠0 := by
    by_contra h
    push Not at h
    apply ht
    refine ⟨0,1,by decide,?_⟩
    unfold originalWeightedRadius
    simp only [h,abs_zero]
    have h0:((originalSevenWeight (0:Fin 37):ℝ)⁻¹)≠0 :=
      inv_ne_zero (by exact_mod_cast (originalSevenWeight_pos 0).ne')
    have h1:((originalSevenWeight (1:Fin 37):ℝ)⁻¹)≠0 :=
      inv_ne_zero (by exact_mod_cast (originalSevenWeight_pos 1).ne')
    rw [Real.zero_rpow h0,Real.zero_rpow h1]
  have ht':∀ a b,b≠a → originalWeightedRadius originalSevenWeight y a≠originalWeightedRadius originalSevenWeight y b :=
    fun a b hab he=>ht ⟨a,b,hab,he⟩
  obtain ⟨a,σ,hσ,hregion⟩:=originalAnchor_cover originalSevenWeight originalSevenWeight_pos y hy hnz ht'
  have hs:σ=1∨σ= -1 := abs_eq_abs.mp (hσ.trans abs_one.symm)
  rcases hs with hs|hs
  · refine mem_iUnion.mpr ⟨(a,true),?_⟩
    simpa [actualAnchorPartitionSet,actualAnchorSign,hs] using hregion
  · refine mem_iUnion.mpr ⟨(a,false),?_⟩
    simpa [actualAnchorPartitionSet,actualAnchorSign,hs] using hregion

theorem actualAnchorPartition_disjoint :
    Pairwise (fun p q=>Disjoint (actualAnchorPartitionSet p) (actualAnchorPartitionSet q)) := by
  intro p q hpq
  apply originalAnchorRegion_disjoint originalSevenWeight originalSevenWeight_pos
  intro h
  apply hpq
  apply Prod.ext
  · exact congrArg (fun z:Fin 37×ℝ=>z.1) h
  · exact actualAnchorSign_injective (congrArg (fun z:Fin 37×ℝ=>z.2) h)

/-- Exact whole probability-cube decomposition for every nonnegative
measurable failure event, by actual sign and maximizing anchor. -/
theorem actualAnchorPartition_lintegral (f:(Fin 37→ℝ)→ℝ≥0∞) :
    (∫⁻ y,f y ∂cubeLaw (Fin 37)) =
       ∑ p:Fin 37×Bool,∫⁻ y in actualAnchorPartitionSet p,f y ∂cubeLaw (Fin 37) := by
  calc
    _ = ∫⁻ y in ⋃ p:Fin 37×Bool,actualAnchorPartitionSet p,f y ∂cubeLaw (Fin 37) := by
      rw [Measure.restrict_eq_self_of_ae_mem actualAnchorPartition_ae]
    _ = ∑' p:Fin 37×Bool,∫⁻ y in actualAnchorPartitionSet p,f y ∂cubeLaw (Fin 37) :=
      lintegral_iUnion (fun p=>originalAnchorRegion_measurable _ _ _) actualAnchorPartition_disjoint f
    _ = _ := tsum_fintype _

#print axioms actualAnchorPartition_ae
#print axioms actualAnchorPartition_disjoint
#print axioms actualAnchorPartition_lintegral
end
end ChapterSixVolume
