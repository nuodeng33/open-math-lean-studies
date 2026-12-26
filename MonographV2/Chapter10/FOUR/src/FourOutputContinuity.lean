import FourOutputAffine
open Polynomial SignBudget MF01.General
namespace MF01.FourBoundary
noncomputable section
set_option maxHeartbeats 1500000

theorem expansion_cont (i : ℕ) : Continuous fun d => expansion d i := by
  by_cases h : i<17
  · interval_cases i <;> simp [expansion] <;> fun_prop
  · obtain ⟨k,rfl⟩ : ∃ k : ℕ, i=k+17 := ⟨i-17,by omega⟩
    change Continuous fun _ : OutData => (0:ℝ)
    exact continuous_const

theorem outputDecode_cont : Continuous outputDecode := by
  unfold outputDecode
  repeat' apply Continuous.prodMk
  all_goals first | (apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop) | fun_prop

theorem centeredCoeff_cont (i : ℕ) : Continuous fun d => (centeredPoly d).coeff i := by
  by_cases hi : i<17
  · have h := expansion_cont i
    convert h using 1
    funext d
    exact centeredPoly_coeff _ ⟨i,hi⟩
  · convert (continuous_const : Continuous fun _ : OutData => (0:ℝ)) using 1
    funext d
    exact coeff_eq_zero_of_natDegree_lt ((centeredPoly_degree d).trans_lt (by omega))

theorem polyVecCoeff_cont (i : ℕ) : Continuous fun v : Fin 17→ℝ => (polyVec v).coeff i := by
  by_cases hi : i<17
  · have he (v : Fin 17→ℝ) : (polyVec v).coeff i = v ⟨i,hi⟩ := coeff_polyVec v ⟨i,hi⟩
    simp_rw [he]
    exact continuous_apply _
  · have he (v : Fin 17→ℝ) : (polyVec v).coeff i=0 := by
      apply coeff_eq_zero_of_natDegree_lt
      have hd : (polyVec v).natDegree ≤ 16 := by
        unfold polyVec
        apply natDegree_sum_le_of_forall_le
        intro j _
        exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ j.isLt)
      omega
    simp_rw [he]
    exact continuous_const

theorem continuous_taylorCoeff {T : Type*} [TopologicalSpace T]
    (p : T→Poly) (a : T→ℝ) (d i : ℕ)
    (hd : ∀ x,(p x).natDegree≤d) (hp : ∀ i,Continuous (fun x => (p x).coeff i))
    (ha : Continuous a) :
    Continuous (fun x => (taylor (a x) (p x)).coeff i) := by
  have he (x : T) : (taylor (a x) (p x)).coeff i =
      ∑ j ∈ Finset.range (d+1), (p x).coeff (j+i)*((j+i).choose i:ℝ)*(a x)^j := by
    rw [taylor_coeff,eval_eq_sum_range' (show (hasseDeriv i (p x)).natDegree<d+1 from
      (natDegree_hasseDeriv_le _ _).trans_lt (by have := hd x; omega))]
    apply Finset.sum_congr rfl
    intro j _
    rw [hasseDeriv_coeff]
    ring
  simp_rw [he]
  exact continuous_finsetSum _ fun j _ => ((hp _).mul continuous_const).mul (ha.pow _)

theorem outputEncode_cont : Continuous outputEncode := by
  apply continuous_pi
  intro i
  unfold outputEncode coeffVec
  simp only [coeff_C_mul]
  have hl : Continuous fun x : OutChart => x.1.val := continuous_subtypeVal.comp continuous_fst
  have hp (i : ℕ) : Continuous (fun x : OutChart => (centeredPoly x.2.2).coeff i) :=
    (centeredCoeff_cont i).comp continuous_snd.snd
  have ha : Continuous fun x : OutChart => x.2.1 := continuous_snd.fst
  have ht := continuous_taylorCoeff (fun x : OutChart => centeredPoly x.2.2)
    (fun x => x.2.1) 16 i.val (fun x => centeredPoly_degree x.2.2) hp ha
  exact hl.mul ht

abbrev LeadVec := {v : Fin 17→ℝ // v 16≠0}
theorem recoverA_cont : Continuous fun x : LeadVec => recoverA x.val := by
  unfold recoverA
  have hf (i : Fin 17) : Continuous (fun x : LeadVec => x.val i) := (continuous_apply i).comp continuous_subtypeVal
  exact (hf 15).div (continuous_const.mul (hf 16)) (fun x => mul_ne_zero (by norm_num) x.property)

theorem recoverCentered_cont : Continuous fun x : LeadVec => recoverCentered x.val := by
  apply continuous_pi
  intro i
  unfold recoverCentered
  simp only [coeff_C_mul]
  have hv : Continuous (fun x : LeadVec => (x.val 16)⁻¹) :=
    ((continuous_apply 16).comp continuous_subtypeVal).inv₀ (fun x : LeadVec => x.property)
  have hp (i : ℕ) : Continuous (fun x : LeadVec => (polyVec x.val).coeff i) :=
    (polyVecCoeff_cont i).comp continuous_subtypeVal
  have ha := recoverA_cont.neg
  have hd (x : LeadVec) : (polyVec x.val).natDegree ≤ 16 := by
    unfold polyVec
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ j.isLt)
  have ht := continuous_taylorCoeff (fun x : LeadVec => polyVec x.val)
    (fun x => -recoverA x.val) 16 i hd hp ha
  exact hv.mul ht

theorem outputDecodeFull_cont : Continuous outputDecodeFull :=
  (((continuous_apply 16).comp continuous_subtypeVal).subtype_mk _).prodMk
    (recoverA_cont.prodMk (outputDecode_cont.comp recoverCentered_cont))

#print axioms outputEncode_cont
#print axioms outputDecodeFull_cont
end
end MF01.FourBoundary
