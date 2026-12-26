import FiniteChart
open Set Filter Topology Polynomial SignBudget SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

lemma gauge_point (m : ℕ) (n : NormalizedSource m) (s : ScaleSource m) :
    ((rawNormalizationHomeo m).symm (n,s)).val = gaugeRaw m s.val n.val := rfl

lemma chart_point (m : ℕ) (z : {z : RawWeights m // z ∈ fullDegree m}) :
    (rawChartHomeo m z).val =
      ((normalizedFreeEquiv m (rawNormalizationHomeo m z).1).val,
      (finiteScaleEquiv m (rawNormalizationHomeo m z).2).val) := rfl

lemma fillFree_normalized (m : ℕ) (n : NormalizedSource m) :
    fillFree m (normalizedFreeEquiv m n).val = n.val := by
  rw [fillFree_eq]
  exact congrArg Subtype.val ((normalizedFreeEquiv m).left_inv n)

lemma chart_sign_pair (m : ℕ) (lsign : Bool) (sg esg : ℕ→Bool)
    (n : NormalizedSource m) (s : ScaleSource m) :
    ((normalizedFreeEquiv m n).val,(finiteScaleEquiv m s).val) ∈ ambientSheet m lsign sg esg ↔
      signPositive lsign (rawMap m n.val) ∧
      (∀ k<2*m, strictSign (sg k) (s.val k)) ∧
      (∀ j, 3≤j → j<m → strictSign (esg j) (eRaw m n.val j)) := by
  unfold ambientSheet
  simp only [mem_ofPred_eq,fillFree_normalized]
  unfold signPositive
  rw [normalized_readout_top,readout_slot]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨h₁,fun k hk => h₂ ⟨k,hk⟩,fun j hj hjm => h₃ ⟨j,hjm⟩ hj⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨h₁,fun k => h₂ k k.isLt,fun j hj => h₃ j hj j.isLt⟩

theorem rawSignSheet_subset_fullDegree (m : ℕ) (lsign : Bool) (sg esg : ℕ→Bool) :
    rawSignSheet m lsign sg esg ⊆ fullDegree m := by
  rintro w ⟨n,s,rfl,_,_,_⟩
  exact ((rawNormalizationHomeo m).symm (n,s)).property

theorem rawSignSheet_iff_chart (m : ℕ) (lsign : Bool) (sg esg : ℕ→Bool)
    (z : {z : RawWeights m // z ∈ fullDegree m}) :
    z.val ∈ rawSignSheet m lsign sg esg ↔ (rawChartHomeo m z).val ∈ ambientSheet m lsign sg esg := by
  rw [chart_point,chart_sign_pair]
  constructor
  · rintro ⟨n,s,heq,h⟩
    have hh : z = (rawNormalizationHomeo m).symm (n,s) := Subtype.ext heq
    rw [hh,(rawNormalizationHomeo m).apply_symm_apply]
    exact h
  · intro h
    refine ⟨(rawNormalizationHomeo m z).1,(rawNormalizationHomeo m z).2,?_,h⟩
    exact (congrArg Subtype.val ((rawNormalizationHomeo m).symm_apply_apply z)).symm

theorem rawSignSheet_chart_image (m : ℕ) (lsign : Bool) (sg esg : ℕ→Bool) :
    rawSignSheet m lsign sg esg =
      Subtype.val '' ((rawChartHomeo m) ⁻¹' (Subtype.val ⁻¹' ambientSheet m lsign sg esg)) := by
  ext w
  constructor
  · intro h
    exact ⟨⟨w,rawSignSheet_subset_fullDegree m lsign sg esg h⟩,
      (rawSignSheet_iff_chart m lsign sg esg _).mp h,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact (rawSignSheet_iff_chart m lsign sg esg z).mpr hz

theorem rawSignSheet_open (m : ℕ) (lsign : Bool) (sg esg : ℕ→Bool) :
    IsOpen (rawSignSheet m lsign sg esg) := by
  rw [rawSignSheet_chart_image]
  exact (fullDegree_open m).isOpenMap_subtypeVal _ ((ambientSheet_open m lsign sg esg).preimage
    continuous_subtypeVal |>.preimage (rawChartHomeo m).continuous)

theorem rawSignSheet_pathConnected (m : ℕ) (lsign : Bool) (sg esg : ℕ→Bool)
    (hne : (rawSignSheet m lsign sg esg).Nonempty) :
    IsPathConnected (rawSignSheet m lsign sg esg) := by
  obtain ⟨w,hw⟩ := hne
  have hx := (rawSignSheet_iff_chart m lsign sg esg
    ⟨w,rawSignSheet_subset_fullDegree m lsign sg esg hw⟩).mp hw
  have ha := (ambientSheet_convex m lsign sg esg).isPathConnected ⟨_,hx⟩
  rw [rawSignSheet_chart_image]
  have hp : IsPathConnected (Subtype.val ⁻¹' ambientSheet m lsign sg esg : Set (chartDomain m)) :=
    ha.preimage_coe (ambientSheet_subset_domain m lsign sg esg)
  exact ((rawChartHomeo m).isPathConnected_preimage.mpr hp).image continuous_subtypeVal

end
end MF01.General
