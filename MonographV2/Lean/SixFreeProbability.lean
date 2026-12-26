import SixMomentAssembly
import MatrixCertificates.MultiplicationScaling
open Set MeasureTheory Polynomial MultiplicationBudget
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

instance sixRegionLaw_prob : IsProbabilityMeasure sixRegionLaw := by
  unfold sixRegionLaw
  infer_instance

def sixGammaZero : Set SixFullData := {p | p.1.1=0}
theorem sixGammaZero_measurable : MeasurableSet sixGammaZero := by
  have hm:Measurable (fun p:SixFullData=>p.1.1):=measurable_fst.comp measurable_fst
  exact hm (measurableSet_singleton (0:ℝ))

theorem sixGammaZero_null : sixRegionLaw sixGammaZero=0 := by
  have h0:unitLaw ({0}:Set ℝ)=0:=by
    have he:test 0 0=({0}:Set ℝ):=by ext x; simp [test]
    rw [←he,unitLaw_centered 0 (by norm_num)]
    norm_num
  have he:sixGammaZero=(({0}:Set ℝ)×ˢ(univ:Set SixData))×ˢ(univ:Set (ℝ×ℝ)):=by
    ext p; simp [sixGammaZero]
  rw [sixRegionLaw,he,Measure.prod_prod,Measure.prod_prod,h0,zero_mul,zero_mul]

def sixGood : Set SixFullData := (sixBadRegion∪sixGammaZero)ᶜ
theorem sixGood_measurable : MeasurableSet sixGood:=
  (sixBadRegion_measurable.union sixGammaZero_measurable).compl

theorem sixGood_probability : ENNReal.ofReal (99997403/100000000:ℝ) < sixRegionLaw sixGood := by
  let B:=sixBadRegion∪sixGammaZero
  have hm:MeasurableSet B:=sixBadRegion_measurable.union sixGammaZero_measurable
  have hB:sixRegionLaw B<ENNReal.ofReal (25961/1000000000:ℝ):=by
    refine (measure_union_le _ _).trans_lt ?_
    rw [sixGammaZero_null,add_zero]
    exact sixBadRegion_probability_strict
  have hBr:(sixRegionLaw B).toReal<(25961/1000000000:ℝ):=by
    have h:=(ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hB
    simpa [ENNReal.toReal_ofReal (by norm_num:(0:ℝ)≤25961/1000000000)] using h
  have hs:=congrArg ENNReal.toReal (prob_add_prob_compl (μ:=sixRegionLaw) hm)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),ENNReal.toReal_one] at hs
  have hreal:(99997403/100000000:ℝ)<(sixRegionLaw sixGood).toReal:=by
    change (sixRegionLaw B).toReal+(sixRegionLaw sixGood).toReal=1 at hs
    linarith
  apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mp
  simpa [ENNReal.toReal_ofReal (by norm_num:(0:ℝ)≤99997403/100000000)] using hreal

abbrev SixAllData := SixFullData × (Fin 4→ℝ)
def sixAllLaw : Measure SixAllData := sixRegionLaw.prod (cubeLaw (Fin 4))
def sixFreeCube : Set (Fin 4→ℝ) := rowEvent (fun _=>1)
def sixGoodAll : Set SixAllData := sixGood×ˢsixFreeCube

theorem sixFreeCube_probability : cubeLaw (Fin 4) sixFreeCube=1:=by
  unfold sixFreeCube
  rw [cubeLaw_rows _ (by intro i; norm_num)]
  simp

theorem sixGoodAll_measurable : MeasurableSet sixGoodAll :=
  sixGood_measurable.prod (rowEvent_measurable _)

theorem sixGoodAll_probability : ENNReal.ofReal (99997403/100000000:ℝ)<sixAllLaw sixGoodAll:=by
  rw [sixAllLaw,sixGoodAll,Measure.prod_prod,sixFreeCube_probability,mul_one]
  exact sixGood_probability

/-- The actual ordered active coordinates are gamma, even rows
30,28,...,6, odd rows 23,21,...,3, then 27,25; free rows 0,1,2,4.
Together they are exactly the original 31 nonleading, noncentered
coefficient indices. -/
abbrev SixDataIndex := Fin 13 ⊕ Fin 11
abbrev SixHeadIndex := Fin 1 ⊕ SixDataIndex
abbrev SixActiveIndex := SixHeadIndex ⊕ Fin 2
abbrev SixAllIndex := SixActiveIndex ⊕ Fin 4

def sixSlotIndex : SixAllIndex→Fin 31
  | .inl (.inl (.inl _))=>29
  | .inl (.inl (.inr (.inl i)))=>⟨30-2*i.val,by omega⟩
  | .inl (.inl (.inr (.inr i)))=>⟨23-2*i.val,by omega⟩
  | .inl (.inr i)=>⟨27-2*i.val,by omega⟩
  | .inr i=>⟨if i.val=3 then 4 else i.val,by split <;> omega⟩

theorem sixSlotIndex_bijective : Function.Bijective sixSlotIndex:=by decide +kernel
def sixSlotEquiv:SixAllIndex≃Fin 31:=Equiv.ofBijective sixSlotIndex sixSlotIndex_bijective

def sixDataSplit:(SixDataIndex→ℝ)≃ᵐSixData:=
  MeasurableEquiv.sumPiEquivProdPi (fun _=>ℝ)
theorem sixDataSplit_mp:MeasurePreserving sixDataSplit (cubeLaw SixDataIndex) sixDataLaw:=
  measurePreserving_sumPiEquivProdPi (fun _ : SixDataIndex=>unitLaw)

def sixHeadSplit:(SixHeadIndex→ℝ)≃ᵐ(ℝ×SixData):=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : SixHeadIndex=>ℝ)).trans
    ((MeasurableEquiv.funUnique (Fin 1) ℝ).prodCongr sixDataSplit)
theorem sixHeadSplit_mp:MeasurePreserving sixHeadSplit (cubeLaw SixHeadIndex) (unitLaw.prod sixDataLaw):=
  (measurePreserving_sumPiEquivProdPi (fun _ : SixHeadIndex=>unitLaw)).trans
    ((measurePreserving_funUnique unitLaw (Fin 1)).prod sixDataSplit_mp)

def sixActiveSplit:(SixActiveIndex→ℝ)≃ᵐSixFullData:=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : SixActiveIndex=>ℝ)).trans
    (sixHeadSplit.prodCongr (MeasurableEquiv.finTwoArrow : (Fin 2→ℝ)≃ᵐ(ℝ×ℝ)))
theorem sixActiveSplit_mp:MeasurePreserving sixActiveSplit (cubeLaw SixActiveIndex) sixRegionLaw:=
  (measurePreserving_sumPiEquivProdPi (fun _ : SixActiveIndex=>unitLaw)).trans
    (sixHeadSplit_mp.prod (measurePreserving_piFinTwo (fun _ : Fin 2=>unitLaw)))

def sixAllSplit:(SixAllIndex→ℝ)≃ᵐSixAllData:=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : SixAllIndex=>ℝ)).trans
    (sixActiveSplit.prodCongr (MeasurableEquiv.refl (Fin 4→ℝ)))
theorem sixAllSplit_mp:MeasurePreserving sixAllSplit (cubeLaw SixAllIndex) sixAllLaw:=
  (measurePreserving_sumPiEquivProdPi (fun _ : SixAllIndex=>unitLaw)).trans
    (sixActiveSplit_mp.prod (MeasurePreserving.id _))

def sixOriginalReorder:(Fin 31→ℝ)≃ᵐSixAllData:=
  (MeasurableEquiv.piCongrLeft (fun _ : SixAllIndex=>ℝ) sixSlotEquiv.symm).trans sixAllSplit

theorem sixOriginalReorder_mp:MeasurePreserving sixOriginalReorder (cubeLaw (Fin 31)) sixAllLaw:=
  (measurePreserving_piCongrLeft (fun _ : SixAllIndex=>unitLaw) sixSlotEquiv.symm).trans sixAllSplit_mp

/-- Exact field meanings, not an unspecified permutation. -/
theorem sixOriginalReorder_values (a:Fin 31→ℝ):
    (sixOriginalReorder a).1.1.1=a 29 ∧
    (∀ i:Fin 13,(sixOriginalReorder a).1.1.2.1 i=a ⟨30-2*i.val,by omega⟩) ∧
    (∀ i:Fin 11,(sixOriginalReorder a).1.1.2.2 i=a ⟨23-2*i.val,by omega⟩) ∧
    (sixOriginalReorder a).1.2.1=a 27 ∧ (sixOriginalReorder a).1.2.2=a 25 ∧
    (∀ i:Fin 4,(sixOriginalReorder a).2 i=a ⟨if i.val=3 then 4 else i.val,by split <;> omega⟩) := by
  let p := MeasurableEquiv.piCongrLeft (fun _ : SixAllIndex=>ℝ) sixSlotEquiv.symm a
  have hp (i:SixAllIndex):p i=a (sixSlotIndex i):=by
    have h:=MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : SixAllIndex=>ℝ) sixSlotEquiv.symm a (sixSlotEquiv i)
    rw [Equiv.symm_apply_apply] at h
    simpa only [p,sixSlotEquiv,Equiv.coe_ofBijective] using h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change p (.inl (.inl (.inl (0:Fin 1))))=a 29
    exact hp _
  · intro i
    change p (.inl (.inl (.inr (.inl i))))=_
    exact hp _
  · intro i
    change p (.inl (.inl (.inr (.inr i))))=_
    exact hp _
  · change p (.inl (.inr (0:Fin 2)))=a 27
    exact hp _
  · change p (.inl (.inr (1:Fin 2)))=a 25
    exact hp _
  · intro i
    change p (.inr i)=_
    exact hp _

def sixOriginalGood:Set (Fin 31→ℝ):=sixOriginalReorder ⁻¹' sixGoodAll
theorem sixOriginalGood_measurable : MeasurableSet sixOriginalGood:=
  sixOriginalReorder.measurable sixGoodAll_measurable

theorem sixOriginalGood_probability :
    ENNReal.ofReal (99997403/100000000:ℝ)<cubeLaw (Fin 31) sixOriginalGood := by
  unfold sixOriginalGood
  have h:=sixOriginalReorder_mp.map_eq
  rw [←Measure.map_apply sixOriginalReorder.measurable sixGoodAll_measurable,h]
  exact sixGoodAll_probability

def sixOriginalCube:Set (Fin 31→ℝ):=univ.pi (fun _=>Icc (-1:ℝ) 1)
theorem sixOriginalCube_measurable : MeasurableSet sixOriginalCube:=
  MeasurableSet.univ_pi (fun _=>measurableSet_Icc)

theorem sixOriginalCube_volume : volume sixOriginalCube=(2:ℝ≥0∞)^31:=by
  unfold sixOriginalCube
  rw [volume_pi_pi]
  norm_num [Real.volume_Icc,Finset.prod_const,Fintype.card_fin]

theorem sixOriginalCube_normalized :
    cubeLaw (Fin 31)=((1/2:ℝ≥0∞)^31)•volume.restrict sixOriginalCube:=by
  unfold cubeLaw
  apply Measure.pi_eq
  intro s hs
  rw [smul_apply,Measure.restrict_apply (MeasurableSet.univ_pi hs)]
  unfold sixOriginalCube
  rw [←Set.pi_inter_distrib,volume_pi_pi]
  simp_rw [unitLaw,smul_apply,Measure.restrict_apply (hs _),smul_eq_mul]
  rw [Finset.prod_mul_distrib,Finset.prod_const]
  simp [Fintype.card_fin]

/-- Strict published percentage in actual 31-dimensional coefficient
Lebesgue cube; no claim of legal circuit coverage until the chart
implication is separately discharged. -/
theorem sixOriginalGood_volume :
    ENNReal.ofReal (99997403/100000000:ℝ) <
      volume (sixOriginalGood∩sixOriginalCube)/volume sixOriginalCube:=by
  have h:=sixOriginalGood_probability
  rw [sixOriginalCube_normalized,smul_apply,Measure.restrict_apply sixOriginalGood_measurable,smul_eq_mul] at h
  rw [sixOriginalCube_volume,ENNReal.div_eq_inv_mul]
  simpa only [one_div,ENNReal.inv_pow] using h

/-- Final monotonicity interface. No measurability of the entire
polynomial output image is assumed. The still pending chart theorem
must discharge exactly the displayed original good/cube implication. -/
def sixOriginalCovered:Set (Fin 31→ℝ):=
  {a | Computes (inputs ℝ) 6 ((X^32:ℝ[X]) + ∑ i:Fin 31, C (a i)*X^i.val)}

theorem sixOriginalCovered_volume_of_chart
    (hchart:sixOriginalGood∩sixOriginalCube⊆sixOriginalCovered) :
    ENNReal.ofReal (99997403/100000000:ℝ) <
      volume (sixOriginalCovered∩sixOriginalCube)/volume sixOriginalCube := by
  refine sixOriginalGood_volume.trans_le ?_
  apply ENNReal.div_le_div_right
  exact measure_mono (show sixOriginalGood∩sixOriginalCube⊆sixOriginalCovered∩sixOriginalCube from
    fun a ha=>⟨hchart ha,ha.2⟩)

#print axioms sixGood_probability
#print axioms sixOriginalReorder_mp
#print axioms sixOriginalGood_volume
#print axioms sixOriginalCovered_volume_of_chart
end
end ChapterSixVolume
