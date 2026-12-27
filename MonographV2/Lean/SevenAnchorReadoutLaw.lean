import SevenAnchorWeights
import SevenQSignLaw
import SevenMixedPrefixLaw
import VolumeCDF
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2500000

/-- The complete actual normalized direction law when a given physical
coordinate is the unique maximum, averaged over the fair anchor sign. -/
def originalAnchorLaw (a:Fin 37) (j:Fin 37) : Measure ℝ :=
  if j=a then signLaw else unitLaw

instance originalAnchorLaw_finite (a j:Fin 37) : IsFiniteMeasure (originalAnchorLaw a j) := by
  constructor
  unfold originalAnchorLaw
  split
  · unfold signLaw
    rw [smul_apply,add_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),Measure.dirac_apply_of_mem (mem_univ _)]
    rw [show (1+1:ℝ≥0∞)=2 by norm_num,one_div,
      ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞)≠0) (by simp : (2:ℝ≥0∞)≠⊤)]
    simp
  · rw [unitLaw_univ]
    simp

def originalJoin : ℝ×(Fin 36→ℝ) ≃ᵐ (Fin 37→ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 37=>ℝ) 0).symm

theorem originalJoin_law :
    MeasurePreserving originalJoin (signLaw.prod (cubeLaw (Fin 36)))
      (Measure.pi (originalAnchorLaw 0)) := by
  have hp:=measurePreserving_piFinSuccAbove (originalAnchorLaw 0) 0
  have h0:originalAnchorLaw 0 0=signLaw:=by simp [originalAnchorLaw]
  have ht:(fun i:Fin 36=>originalAnchorLaw 0 ((0:Fin 37).succAbove i))=fun _=>unitLaw:=by
    funext i
    simp [originalAnchorLaw,Fin.zero_succAbove,Fin.succ_ne_zero]
  have hp' : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 37=>ℝ) 0)
      (Measure.pi (originalAnchorLaw 0)) (signLaw.prod (cubeLaw (Fin 36))) := by
    simpa only [h0,ht,cubeLaw] using hp
  exact MeasurePreserving.symm _ hp'

theorem originalAnchorPermutation_law (a:Fin 37) :
    MeasurePreserving (sevenAnchorPermutation a)
      (Measure.pi (originalAnchorLaw 0)) (Measure.pi (originalAnchorLaw a)) := by
  have hp:=measurePreserving_piCongrLeft (originalAnchorLaw a) (Equiv.swap (0:Fin 37) a)
  have h : (fun j=>originalAnchorLaw a (Equiv.swap (0:Fin 37) a j))=originalAnchorLaw 0 := by
    funext j
    unfold originalAnchorLaw
    have he : Equiv.swap (0:Fin 37) a j=a ↔ j=0 := by
      constructor
      · intro h
        apply (Equiv.swap (0:Fin 37) a).injective
        simpa using h
      · intro h
        subst j
        simp
    by_cases hj:j=0
    · subst j
      simp
    · simp only [hj,he.not.mpr hj,ite_false]
  simpa only [sevenAnchorPermutation,h] using hp

/-- If row42 itself is the anchor, its sign and all remaining rows have
exactly their original joint law. If a different original row is anchor,
the q coordinate is uniform and independent of the others' mixed law. -/
theorem originalAnchorSplit0_non42 (i:Fin 36) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 37=>ℝ) 0)
      (Measure.pi (originalAnchorLaw i.succ))
      (unitLaw.prod (Measure.pi fun j:Fin 36=>descMixedLaw (some i.val) j.val)) := by
  have hp:=measurePreserving_piFinSuccAbove (originalAnchorLaw i.succ) 0
  have h0:originalAnchorLaw i.succ 0=unitLaw:=by
    simp [originalAnchorLaw,Ne.symm (Fin.succ_ne_zero i)]
  have ht:(fun j:Fin 36=>originalAnchorLaw i.succ ((0:Fin 37).succAbove j))=
      (fun j:Fin 36=>descMixedLaw (some i.val) j.val) := by
    funext j
    rw [Fin.zero_succAbove]
    unfold originalAnchorLaw descMixedLaw
    by_cases h:j=i
    · subst j
      simp
    · have hn:i.val≠j.val := fun he=>h (Fin.ext he.symm)
      have hs:j.succ≠i.succ := fun he=>h (Fin.succ_injective _ he)
      simp [hn,hs]
  simpa only [h0,ht] using hp

/-- Actual fair sign + independent normalized tail, after the original
anchor permutation, gives exactly row42 uniform and the genuine mixed
36-slot product law. There is no probabilistic independence assumption. -/
theorem originalAnchorReadout_non42 (i:Fin 36) :
    MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 37=>ℝ) 0) ∘
          sevenAnchorPermutation i.succ ∘ originalJoin)
      (signLaw.prod (cubeLaw (Fin 36)))
      (unitLaw.prod (Measure.pi fun j:Fin 36=>descMixedLaw (some i.val) j.val)) := by
  have h:MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 37=>ℝ) 0) ∘
        sevenAnchorPermutation i.succ ∘ originalJoin)
      (signLaw.prod (cubeLaw (Fin 36)))
      (unitLaw.prod (Measure.pi fun j:Fin 36=>descMixedLaw (some i.val) j.val)) :=
    (originalAnchorSplit0_non42 i).comp ((originalAnchorPermutation_law i.succ).comp originalJoin_law)
  exact h

#print axioms originalJoin_law
#print axioms originalAnchorPermutation_law
#print axioms originalAnchorSplit0_non42
#print axioms originalAnchorReadout_non42
end
end ChapterSixVolume
