module

public import AResultantGenericBase.Principal
public import AResultantGenericBase.NonzeroBox
public import AQuadricParam.Pencil
public import AQuadricResultant.SampleMain

/-! The principal open in the actual finite A label space.  An extra polynomial
can subsequently exclude the two coordinate axes via their elimination tests. -/
@[expose] public section
namespace MultiplicationBudget.AResultant.Generic
open Polynomial AQuadric AQuadricParam AQuadricResultant
noncomputable section
attribute [local simp] map_ofNat

abbrev ParamLoc := Localization.Away universalPencil.c.leadingCoeff

local instance : IsDomain ParamLoc := Localization.Away.isDomain (by
  rw [←coeff_natDegree,universal_bounds.c]
  exact universal_c_coeff_ne_zero)

/-- axisP already includes the factor κ, kept separately as well. -/
def generalProduct : Parameters := kP*TP*pP*qP*(pP*qP-2*TP)*axisP*discP

def actualOpen (extra : Parameters) : Parameters :=
  principalOpenNumerator (S:=ParamLoc) universalPencil (generalProduct*extra)

variable {K : Type*} [Field K] [CharZero K]

theorem actual_sample_leading_ne : specialize (sampleInput K) universalPencil.c.leadingCoeff ≠ 0 := by
  norm_num [universal_c_leadingCoeff,SampleInput.T]

theorem actual_sample_generalProduct_ne : specialize (sampleInput K) generalProduct ≠ 0 := by
  simp only [generalProduct,map_mul,map_sub,map_ofNat,specialize_kP,specialize_TP,specialize_pP,specialize_qP,specialize_axisP,specialize_discP]
  rw [SampleInput.T,SampleInput.p,SampleInput.q,SampleInput.axis,SampleInput.disc]
  norm_num [sampleInput]

theorem actual_sample_open (extra : Parameters) (h : specialize (sampleInput K) extra ≠ 0) :
    specialize (sampleInput K) (actualOpen extra) ≠ 0 := by
  apply principal_sample_nonzero (S:=ParamLoc) universalPencil
  · exact actual_sample_leading_ne
  · exact (map_mul (specialize (sampleInput K)) generalProduct extra).symm ▸
      mul_ne_zero actual_sample_generalProduct_ne h
  · exact (mapPencil_specialize _).trans (SampleInput.sample_pencil_actual_eq K)

theorem actual_open_polynomial_ne (extra : Parameters) (h : specialize (sampleInput ℚ) extra ≠ 0) :
    actualOpen extra ≠ 0 := by
  intro hz
  exact actual_sample_open extra h (by rw [hz,map_zero])

theorem actual_open_extra (d : Input K) (extra : Parameters)
    (hop : specialize d (actualOpen extra) ≠ 0) : specialize d generalProduct ≠ 0 ∧ specialize d extra ≠ 0 := by
  obtain ⟨ψ,hψ,hv⟩ := specialization_of_openNumerator universalPencil.c.leadingCoeff (specialize d)
    (localGood (S:=ParamLoc) universalPencil (generalProduct*extra)) hop
  unfold localGood at hv
  rw [map_mul,mul_ne_zero_iff] at hv
  have he := congrArg (fun f : Parameters →+* K => f (generalProduct*extra)) hψ
  change ψ (algebraMap Parameters ParamLoc (generalProduct*extra)) = specialize d (generalProduct*extra) at he
  rw [he,map_mul,mul_ne_zero_iff] at hv
  exact hv.1

theorem general_of_product (d : Input K) (h : specialize d generalProduct ≠ 0) : d.General := by
  simp only [generalProduct,map_mul,map_sub,map_ofNat,specialize_kP,specialize_TP,specialize_pP,specialize_qP,specialize_axisP,specialize_discP,
    mul_ne_zero_iff,sub_ne_zero] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hk,ht⟩,hp⟩,hq⟩,hsep⟩,ha⟩,hd⟩
  refine ⟨hk,ht,hp,hq,hsep,?_,hd⟩
  intro hz
  exact ha (by simp [Input.axis,hz])

theorem actual_principal_conditions (d : Input K) (extra : Parameters)
    (hop : specialize d (actualOpen extra) ≠ 0) :
    d.General ∧ specialize d extra ≠ 0 ∧ d.resultantPencil.Q.natDegree=22 ∧
      IsCoprime d.resultantPencil.Q d.resultantPencil.c ∧ d.resultantPencil.Q.Separable := by
  obtain ⟨hgen,he⟩ := actual_open_extra d extra hop
  have hG := general_of_product d hgen
  have hb : (mapPencil (specialize d) universalPencil).Bounds := by
    rw [mapPencil_specialize]
    exact d.pencil_bounds hG.t
  have hp := principal_conditions (S:=ParamLoc) universalPencil (specialize d) (generalProduct*extra) hb hop
  rw [mapPencil_specialize] at hp
  exact ⟨hG,he,hp.2.1,hp.2.2.1,hp.2.2.2.1⟩

theorem actual_open22 [IsAlgClosed K] (d : Input K) (extra : Parameters)
    (hop : specialize d (actualOpen extra) ≠ 0) : Nat.card d.openSystemSolutions = 22 := by
  obtain ⟨hG,_,hdeg,hQc,hsep⟩ := actual_principal_conditions d extra hop
  have ha : d.axis ≠ 0 := mul_ne_zero hG.k hG.axis
  exact d.card_openSystemSolutions hG.k hG.t ha hG.smooth hQc hsep hdeg

/-- Every finite assignment of relevant labels yields an actual Input. -/
def inputOfValue (z : Label → K) : Input K where
  κ := z (.inl 0)
  a := z (.inl 1)
  b := z (.inl 2)
  S i := if h : i < 15 then z (.inr (.inl ⟨i,h⟩)) else 0
  R i := if h : i < 16 then z (.inr (.inr ⟨i,h⟩)) else 0

omit [CharZero K] in
theorem value_inputOfValue (z : Label → K) : value (inputOfValue z) = z := by
  funext i
  rcases i with i | (i | i)
  · fin_cases i <;> rfl
  · simp [value,inputOfValue]
  · simp [value,inputOfValue]

theorem actual_principal_meets_box (extra : Parameters) (h : specialize (sampleInput ℚ) extra ≠ 0)
    (s : Label → Set K) (hs : ∀ i, (s i).Infinite) :
    ∃ d : Input K, value d ∈ Set.pi Set.univ s ∧ specialize d (actualOpen extra) ≠ 0 := by
  obtain ⟨z,hz,hop⟩ := rational_nonzero_on_box _ (actual_open_polynomial_ne extra h) s hs
  refine ⟨inputOfValue z,?_,?_⟩
  · rwa [value_inputOfValue]
  · simpa [specialize,value_inputOfValue] using hop

end
end MultiplicationBudget.AResultant.Generic
