module

public import AQuadricParam.Labels
public import AQuadricResultant.SampleInput
public import AResultantGenericBase.Specialize

/-! A single universal Pencil and its exact specialization to every actual Input. -/
@[expose] public section
namespace MultiplicationBudget.AQuadricParam
open Polynomial AResultant.Generic
open scoped Classical
noncomputable section

attribute [local simp] map_ofNat

def universalPencil : AResultant.Pencil Parameters where
  c := ofFn 3 ![offsetP*invP 2,-middleP*invP 2,TP*invP 2]
  a₀ := ofFn 5 ![0,rLP,cLLP*invP 2,cLLLP*invP 3,-pP*qP*invP 2]
  a₁ := ofFn 4 ![rUP,cULP,cULLP,qP]
  a₂ := ofFn 2 ![cUUP*invP 2,kP*TP]
  b := ofFn 4 ![rWP,cWLP,cWLLP,pP]
  J := ofFn 3 ![cUWP,cULWP,-2]
  κ := kP
  axis := axisP
  mixed := mixedP

theorem map_ofFn_param {R S : Type*} [CommRing R] [CommRing S] [DecidableEq R] [DecidableEq S] (φ : R →+* S)
    {n : ℕ} (a : Fin n → R) : (ofFn n a).map φ = ofFn n (fun i => φ (a i)) := by
  classical
  ext i
  rw [coeff_map]
  by_cases hi : i < n
  · rw [ofFn_coeff_eq_val_of_lt _ hi, ofFn_coeff_eq_val_of_lt _ hi]
  · rw [ofFn_coeff_eq_zero_of_ge _ (by omega),map_zero,ofFn_coeff_eq_zero_of_ge _ (by omega)]

variable {K : Type*} [Field K] [CharZero K]

theorem mapPencil_specialize (d : AQuadric.Input K) :
    mapPencil (specialize d) universalPencil = d.resultantPencil := by
  unfold mapPencil universalPencil AQuadric.Input.resultantPencil
  congr 1
  all_goals dsimp only
  all_goals
    first
    | solve | simp
    | rw [map_ofFn_param]
      congr 1
      funext i
      fin_cases i <;> simp [div_eq_mul_inv]

theorem universal_c_coeff_two :
    universalPencil.c.coeff 2 = TP*invP 2 := by
  unfold universalPencil
  rw [ofFn_coeff_eq_val_of_lt _ (by decide : 2 < 3)]
  rfl

theorem universal_c_coeff_ne_zero : universalPencil.c.coeff 2 ≠ 0 := by
  intro hz
  rw [universal_c_coeff_two] at hz
  have he := congrArg (specialize (AQuadricResultant.sampleInput ℚ)) hz
  norm_num [AQuadricResultant.SampleInput.T] at he

theorem universal_bounds : universalPencil.Bounds := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) _)
    · exact universal_c_coeff_ne_zero
  all_goals exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) _)

theorem universal_c_leadingCoeff : universalPencil.c.leadingCoeff = TP*invP 2 := by
  rw [←coeff_natDegree,universal_bounds.c,universal_c_coeff_two]

theorem specialize_sample :
    mapPencil (specialize (AQuadricResultant.sampleInput K)) universalPencil =
      AQuadricResultant.expectedSample K :=
  (mapPencil_specialize _).trans (AQuadricResultant.SampleInput.pencil_eq K)

end
end MultiplicationBudget.AQuadricParam
