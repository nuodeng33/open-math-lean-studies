import RawOutputNorm
import RelativeSection
namespace MF01.General
open Polynomial Filter Set SignBudget
open scoped Topology
open MF01.FourBoundary
noncomputable section

def unitLocalGood (m:ℕ) (p:CenteredData):Prop :=
  (4≤m → chartGood (lowRaw p.u p.d)) ∧
  ∀ k,2≤k → k+3≤m → ∃ i j,minor (higherData (p.unitOutput m) m k).A (higherData (p.unitOutput m) m k).B i j≠0

theorem raw_normalized_local_section {m:ℕ} (hm:3≤m) (z:NormalizedSource m)
    (hg:unitLocalGood m (centerExtract z)) :
    ∃ (s:Coeff (2^m) → RawWeights m) (U:Set (Coeff (2^m))), IsOpen U ∧
      rawMap m z.val∈U ∧ ContinuousOn s U ∧ s (rawMap m z.val)=z.val ∧
      (∀ y∈U∩range (rawMap m),rawMap m (s y)=y) := by
  let p:=centerExtract z
  let q₀:=outAux m (rawMap m z.val)
  have hFbase:outUnit m q₀=p.unitOutput m:=outUnit_raw z (by omega)
  have hl:p.lambda≠0:=normalizedLambda_nonzero z
  have hminor:∀ k,2≤k → k+3≤m → ∃ i j,minor (higherData (outUnit m q₀) m k).A (higherData (outUnit m q₀) m k).B i j≠0 := by
    rw [hFbase]
    exact hg.2
  obtain ⟨s,V,hV,hq,hs,hbase,hout⟩:=centered_local_section (outUnit_smooth m) m hm q₀ p hl
    (a:=fun q=>q.2.1) (lam:=fun q=>q.2.2.1) (by fun_prop) (by fun_prop)
    (outCenter_raw z) (outLeading_raw z) hFbase hg.1 hminor
  let U:=outDomain m∩(outAux m ⁻¹' V)
  have hu:IsOpen U:= (outAux_on m).isOpen_inter_preimage (outDomain_open m) hV
  have hmap:MapsTo (outAux m) U V:=fun _ hy=>hy.2
  refine ⟨s∘outAux m,U,hu,⟨z.property.1,hq⟩,hs.comp ((outAux_on m).mono inter_subset_left) hmap,?_,?_⟩
  · change s q₀=z.val
    rw [hbase]
    exact centerExtract_compile z (by omega)
  · intro y hy
    have h:=hout (outAux m y) hy.1.2 (show outLeading m y≠0 from hy.1.1)
      (outUnit_attainable (by omega) y hy.1.1 hy.2)
    change (rawPoly m (s (outAux m y))).comp (X+C (-outCenter m y))=C (outLeading m y)*outUnit m (outAux m y) at h
    rw [outUnit_unshift y hy.1.1] at h
    have hP:=comp_shift_cancel _ _ _ h
    funext i
    change (rawPoly m (s (outAux m y))).coeff i=y i
    rw [hP,coeff_polyVec]

theorem raw_actual_local_section {m:ℕ} (hm:3≤m) (z:RawWeights m) (hz:z∈fullDegree m)
    (hg:unitLocalGood m (centerExtract (rawNormalizationHomeo m ⟨z,hz⟩).1)) :
    ∃ (s:Coeff (2^m) → RawWeights m) (U:Set (Coeff (2^m))), IsOpen U ∧ rawMap m z∈U ∧
      ContinuousOn s U ∧ s (rawMap m z)=z ∧
      (∀ y∈U∩range (rawMap m),rawMap m (s y)=y) := by
  let pp:=rawNormalizationHomeo m ⟨z,hz⟩
  have he:rawMap m pp.1.val=rawMap m z:=rawNormalization_output_eq m ⟨z,hz⟩
  obtain ⟨s,U,hu,hp,hs,hb,hout⟩:=raw_normalized_local_section hm pp.1 hg
  let g := fun w:RawWeights m=>gaugeRaw m pp.2.val w
  have hc : Continuous g := (continuous_gaugeRaw m).comp (continuous_const.prodMk continuous_id)
  have hd:g pp.1.val=z := congrArg Subtype.val ((rawNormalizationHomeo m).symm_apply_apply ⟨z,hz⟩)
  refine ⟨g∘s,U,hu,he ▸ hp,hc.comp_continuousOn hs,?_,?_⟩
  · change g (s (rawMap m z))=_
    rw [←he,hb]
    exact hd
  · intro y hy
    change rawMap m (gaugeRaw m pp.2.val (s y))=y
    rw [rawMap_gauge _ _ _ pp.2.property.1]
    exact hout y hy

theorem raw_actual_openLocus {m:ℕ} (hm:3≤m) (z:RawWeights m) (hz:z∈fullDegree m)
    (hg:unitLocalGood m (centerExtract (rawNormalizationHomeo m ⟨z,hz⟩).1)) :
    z∈openLocus (rawMap m) := by
  obtain ⟨s,U,hu,hp,hs,hb,hout⟩:=raw_actual_local_section hm z hz hg
  exact openLocus_of_local_section _ (continuous_rawMap m) z s hu hp hs hb hout
#print axioms raw_actual_local_section
#print axioms raw_actual_openLocus
end
end MF01.General
