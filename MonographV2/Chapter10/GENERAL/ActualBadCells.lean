import HigherTransport
import RawLocalSection
open Set Polynomial SignBudget
namespace MF01.General
noncomputable section

def fourthClosedBad (m:ℕ) : Set (ChartAmbient m) :=
  {x | (fourthFeature (ambientExtractData m x.1)) 0*(fourthFeature (ambientExtractData m x.1)) 1=0 ∧
    (fourthFeature (ambientExtractData m x.1)) 2*(fourthFeature (ambientExtractData m x.1)) 3=0}

theorem fourthClosedBad_closed (m:ℕ) : IsClosed (fourthClosedBad m) := by
  let F := fun x:ChartAmbient m=>ambientExtractData m x.1
  have h := ambientExtractData_smooth m
  have hd : ∀ j k,Continuous (fun x=> (F x).d j k) := fun j k=>(h.hd j k).continuous.comp continuous_fst
  have hu : ∀ j k,Continuous (fun x=> (F x).u j k) := fun j k=>(h.hu j k).continuous.comp continuous_fst
  exact (isClosed_eq ((hd 3 1).mul (hd 3 0)) continuous_const).inter
    (isClosed_eq (((hd 4 1).sub ((hd 4 2).mul (hu 3 1))).mul
      ((hd 4 0).sub ((hd 4 2).mul (hu 3 0)))) continuous_const)

lemma higherUFeature_smooth (m i:ℕ) :
    ContDiff ℝ 1 (fun x:ChartAmbient m=>higherUFeature (ambientExtractData m x.1) i) := by
  apply contDiff_pi.mpr
  intro k
  have h := ambientExtractData_smooth m
  fin_cases k
  · exact (h.hd (i-1) (i-3)).comp contDiff_fst
  · exact (h.hd (i-1) 1).comp contDiff_fst
  · exact (h.hd (i-1) 0).comp contDiff_fst

lemma higherVFeature_smooth (m i:ℕ) :
    ContDiff ℝ 1 (fun x:ChartAmbient m=>higherVFeature (ambientExtractData m x.1) i) := by
  apply contDiff_pi.mpr
  intro k
  have h := ambientExtractData_smooth m
  fin_cases k
  · exact ((h.hd i (i-3)).sub ((h.hd i (i-2)).mul (h.hu (i-1) (i-3)))).comp contDiff_fst
  · exact ((h.hd i 1).sub ((h.hd i (i-2)).mul (h.hu (i-1) 1))).comp contDiff_fst
  · exact ((h.hd i 0).sub ((h.hd i (i-2)).mul (h.hu (i-1) 0))).comp contDiff_fst

theorem higherSplitData_smooth (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) :
    ContDiff ℝ 1 (higherSplitData m i hi hm) := by
  apply ContDiff.prodMk
  · exact contDiff_fst.comp ((splitSlots_smooth _).comp (centeredAmbientExtract_smooth m))
  · exact (higherUFeature_smooth m i).prodMk (higherVFeature_smooth m i)

def higherClosedBad (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) : Set (ChartAmbient m) :=
  higherSplitData m i hi hm ⁻¹' higherDependence m i hi hm

theorem higherClosedBad_closed (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) :
    IsClosed (higherClosedBad m i hi hm) := by
  have h := higherBase_smooth m i hi hm
  exact (recursive_dependence_closed (higherBaseU m i hi hm) (higherBaseD m i hi hm)
    (higherBaseC1 m i hi hm) (higherBaseC2 m i hi hm) (i-3) (by omega)
    h.hu h.hd (fun k=>h.hd (i-1) k)
    (fun k=>(h.hd i k).sub ((h.hd i (i-2)).mul (h.hu (i-1) k)))).preimage
      (higherSplitData_smooth m i hi hm).continuous

abbrev ActualBadIndex (m:ℕ) := {i : Fin (m+1) // (4:ℕ) ≤ i.val}

def actualBad (m:ℕ) (i:ActualBadIndex m) : Set (ChartAmbient m) :=
  if h:i.val.val=4 then fourthRawBad m (by have := i.val.isLt; omega)
  else higherRawBad m i.val.val (by have := i.property; omega) (by have := i.val.isLt; omega)

def actualClosedBad (m:ℕ) (i:ActualBadIndex m) : Set (ChartAmbient m) :=
  if h:i.val.val=4 then fourthClosedBad m
  else higherClosedBad m i.val.val (by have := i.property; omega) (by have := i.val.isLt; omega)

lemma actualBad_eq_inter (m:ℕ) (i:ActualBadIndex m) :
    actualBad m i=chartDomain m∩actualClosedBad m i := by
  unfold actualBad actualClosedBad
  by_cases h:i.val.val=4
  · rw [dite_eq_left h,dite_eq_left h]; rfl
  · rw [dite_eq_right h,dite_eq_right h]; rfl

theorem actualBad_thin (m:ℕ) (i:ActualBadIndex m) :
    HasThinCover (CodimTwo (ChartAmbient m)) (actualBad m i) := by
  unfold actualBad
  split
  · exact fourthRawBad_thin _ _
  · exact higherRawBad_thin _ _ _ _

theorem actualClosedBad_closed (m:ℕ) (i:ActualBadIndex m) : IsClosed (actualClosedBad m i) := by
  unfold actualClosedBad
  split
  · exact fourthClosedBad_closed m
  · exact higherClosedBad_closed _ _ _ _

def actualGoodAmbient (m:ℕ) (p:SignPattern m) : Set (ChartAmbient m) :=
  ambientPatternSheet m p \ ⋃ i:ActualBadIndex m,actualBad m i

theorem actualGoodAmbient_open (m:ℕ) (p:SignPattern m) : IsOpen (actualGoodAmbient m p) := by
  have he : actualGoodAmbient m p=ambientPatternSheet m p \ ⋃ i:ActualBadIndex m,actualClosedBad m i := by
    ext x
    constructor
    · rintro ⟨hx,hbad⟩
      refine ⟨hx,?_⟩
      intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      apply hbad
      apply mem_iUnion.mpr
      refine ⟨i,?_⟩
      rw [actualBad_eq_inter]
      exact ⟨ambientSheet_subset_domain m p.1 _ _ hx,hi⟩
    · rintro ⟨hx,hbad⟩
      refine ⟨hx,?_⟩
      intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      rw [actualBad_eq_inter] at hi
      exact hbad (mem_iUnion.mpr ⟨i,hi.2⟩)
  rw [he]
  exact (ambientSheet_open m p.1 _ _).sdiff (isClosed_iUnion_of_finite (actualClosedBad_closed m))

theorem actualGoodAmbient_dense_path {m:ℕ} (hm:1≤m) (p:SignPattern m) :
    ambientPatternSheet m p⊆closure (actualGoodAmbient m p) ∧
      IsPathConnected (actualGoodAmbient m p) := by
  by_cases h:Nonempty (ActualBadIndex m)
  · let _ := h
    obtain ⟨g,s,hs⟩ := hasThinCover_iUnion (actualBad_thin m)
    apply dense_path_complement hs ?_ (ambientSheet_open m p.1 _ _)
      (ambientSheet_nonempty hm p.1 _ _) (ambientSheet_convex m p.1 _ _)
    have hdim:=chartAmbient_dim hm
    simp only [CodimTwo,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    omega
  · have he : (⋃ i:ActualBadIndex m,actualBad m i)=∅ := by
      ext x
      simp only [mem_iUnion,mem_empty_iff_false,iff_false]
      rintro ⟨i,_⟩
      exact h ⟨i⟩
    unfold actualGoodAmbient
    rw [he,sdiff_empty]
    exact ⟨subset_closure,(ambientSheet_convex m p.1 _ _).isPathConnected (ambientSheet_nonempty hm p.1 _ _)⟩

theorem actualGoodAmbient_robust {m:ℕ} (hm:3≤m)
    (hguard:∀ (p:SignPattern m) (z:{z:RawWeights m // z∈fullDegree m}),
      (rawChartHomeo m z).val∈actualGoodAmbient m p →
      unitLocalGood m (centerExtract (rawNormalizationHomeo m z).1)) (p:SignPattern m) :
    liftChartSet m (actualGoodAmbient m p) ⊆ robustLocus (rawMap m) := by
  apply (liftChartSet_open (actualGoodAmbient_open m p)).subset_interior_iff.mpr
  rintro w ⟨z,hz,rfl⟩
  exact raw_actual_openLocus hm z.val z.property (hguard p z hz)

theorem actual_high_budget_consumer {m:ℕ} (hm:3≤m)
    (hguard:∀ (p:SignPattern m) (z:{z:RawWeights m // z∈fullDegree m}),
      (rawChartHomeo m z).val∈actualGoodAmbient m p →
      unitLocalGood m (centerExtract (rawNormalizationHomeo m z).1))
    {S:Set (RawWeights m)}
    (hS:S=robustLocus (rawMap m) ∨ S=maximalLocus (rawMap m) ∨ S=openLocus (rawMap m))
    {x:RawWeights m} (hx:x∈S) :
    ∃ p, IsOpen (liftChartSet m (actualGoodAmbient m p)) ∧
      IsPathConnected (liftChartSet m (actualGoodAmbient m p)) ∧
      liftChartSet m (actualGoodAmbient m p)⊆connectedComponentIn S x ∧
      (∀ y∈outputClosure (rawMap m),∀ η>0,∃ θ∈liftChartSet m (actualGoodAmbient m p),
        profileDistance (rawMap m θ) y<η) ∧
      (∀ δ:Gap,sInf ((fun θ=>profile δ (rawMap m θ)) '' connectedComponentIn S x)=E m δ.val) :=
  actual_ambient_good_consumer (by omega) (actualGoodAmbient m) (fun _=>sdiff_subset)
    (fun p=>(actualGoodAmbient_dense_path (by omega) p).1) (actualGoodAmbient_open m)
    (fun p=>(actualGoodAmbient_dense_path (by omega) p).2)
    (actualGoodAmbient_robust hm hguard) hS hx

end
end MF01.General
