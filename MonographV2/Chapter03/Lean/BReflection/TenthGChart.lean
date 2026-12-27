import BReflection.TenthGTermsData
import BReflection.NinthChartResidue
open Polynomial
namespace MultiplicationBudget.BReflection.TenthG
noncomputable section
set_option maxHeartbeats 3000000
open MultiplicationBudget.BReflection.Ninth (Term termEval evalTerms oddDegree termEval_explicit termEval_map)
structure Mode where
  oddDir : Bool
  cp : Bool
def Mode.toNinth (m : Mode) : Ninth.Mode := ⟨m.oddDir,false,m.cp⟩
def rowP (m : Mode) (j : Fin 9) : ℕ := if m.oddDir then rowWt j % 2 else 0
def deltaExp (m : Mode) (j : Fin 9) (t : Term) : ℕ := if m.oddDir then oddDegree t.e-rowP m j else 0
def cExp (m : Mode) (j : Fin 9) (t : Term) : ℕ := if m.cp && cUse j then 1-t.e 7 else 0
def resetTerm (m : Mode) (t : Term) : Term := Ninth.resetTerm m.toNinth t
def keepTerm (m : Mode) (j : Fin 9) (t : Term) : Bool := decide (deltaExp m j t=0) && decide (cExp m j t=0)
def chartTerms (m : Mode) (j : Fin 9) : List Term := ((terms j).filter (keepTerm m j)).map (resetTerm m)
def oddScale {K : Type*} [CommRing K] (m : Mode) (δ : K) := if m.oddDir then δ else 1
def chartLift {K : Type*} [Field K] (m : Mode) (δ C : K) (z : Fin 10→K) : Fin 10→K := Ninth.chartLift m.toNinth δ 1 C z
def cFactor {R : Type*} [CommRing R] (m : Mode) (j : Fin 9) (C : R) := if m.cp && cUse j then C else 1
def transformedTerm {R : Type*} [CommRing R] (m : Mode) (j : Fin 9) (δ C : R) (z : Fin 10→R) (t : Term) : R := δ^(deltaExp m j t)*C^(cExp m j t)*termEval z (resetTerm m t)

theorem chart_odd_factor {K : Type*} [CommRing K] (m : Mode) (j : Fin 9) (t : Term)
    (ht : t∈terms j) (δ : K) : (oddScale m δ)^(oddDegree t.e)=δ^(rowP m j)*δ^(deltaExp m j t) := by
  have hp : rowWt j % 2≤oddDegree t.e := by rw [←(terms_valid j t ht).2.1]; exact Nat.mod_le _ _
  cases ho : m.oddDir
  · simp [oddScale,rowP,deltaExp,ho]
  · simp only [oddScale,rowP,deltaExp,ho,ite_true]
    rw [←pow_add,Nat.add_sub_of_le hp]

theorem chart_term_factor {K : Type*} [Field K] (m : Mode) (j : Fin 9) (δ C : K)
    (hC : C≠0) (z : Fin 10→K) (t : Term) (ht : t∈terms j) :
    cFactor m j C*termEval (chartLift m δ C z) t=δ^(rowP m j)*transformedTerm m j δ C z t := by
  have hc:=Ninth.chart_pole_factor m.cp (cUse j) (t.e 7) (terms_valid j t ht).2.2.2.2 C (z 7) hC
  have hd:=chart_odd_factor m j t ht δ
  have hc' : cFactor m j C*(if m.cp then C⁻¹ else z 7)^(t.e 7)=C^(cExp m j t)*z 7^((resetTerm m t).e 7) := by
    simpa [cFactor,cExp,resetTerm,Ninth.resetTerm,Mode.toNinth] using hc
  calc
    _=(oddScale m δ)^(oddDegree t.e)*(cFactor m j C*(if m.cp then C⁻¹ else z 7)^(t.e 7))*((t.c:K)*z 0^(t.e 0)*z 1^(t.e 1)*z 2^(t.e 2)*z 3^(t.e 3)*z 4^(t.e 4)*z 5^(t.e 5)*z 6^(t.e 6)*z 8^(t.e 8)*z 9^(t.e 9)) := by
      rw [termEval_explicit]
      change cFactor m j C*((t.c:K)*(oddScale m δ*z 0)^(t.e 0)*z 1^(t.e 1)*(oddScale m δ*z 2)^(t.e 2)*z 3^(t.e 3)*z 4^(t.e 4)*z 5^(t.e 5)*z 6^(t.e 6)*(if m.cp then C⁻¹ else z 7)^(t.e 7)*(oddScale m δ*z 8)^(t.e 8)*z 9^(t.e 9))=_
      simp only [mul_pow,oddDegree,pow_add]
      ring
    _=_ := by
      rw [hd,hc']
      unfold transformedTerm
      rw [termEval_explicit]
      have hr (i : Fin 10) (h7 : i≠7) : (resetTerm m t).e i=t.e i := by simp [resetTerm,Ninth.resetTerm,Mode.toNinth,h7]
      rw [hr 0 (by decide),hr 1 (by decide),hr 2 (by decide),hr 3 (by decide),hr 4 (by decide),hr 5 (by decide),hr 6 (by decide),hr 8 (by decide),hr 9 (by decide)]
      rw [show (resetTerm m t).c=t.c from rfl]
      ring
#print axioms chart_term_factor
def transformedSum {R : Type*} [CommRing R] (m : Mode) (j : Fin 9) (δ C : R) (z : Fin 10→R) : R := ((terms j).map (transformedTerm m j δ C z)).sum
theorem chart_row_factor {K : Type*} [Field K] (m : Mode) (j : Fin 9) (δ C : K) (hC : C≠0) (z : Fin 10→K) :
    cFactor m j C*evalTerms (terms j) (chartLift m δ C z)=δ^(rowP m j)*transformedSum m j δ C z := by
  unfold evalTerms transformedSum
  rw [←List.sum_map_mul_left,←List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t ht
  exact chart_term_factor m j δ C hC z t ht
theorem transformedTerm_map {R A : Type*} [CommRing R] [CommRing A] (r : R→+*A) (m : Mode) (j : Fin 9) (δ C : R) (z : Fin 10→R) (t : Term) :
    r (transformedTerm m j δ C z t)=transformedTerm m j (r δ) (r C) (r ∘ z) t := by
  simp only [transformedTerm,map_mul,map_pow,termEval_map]
theorem chart_transformed_zero {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) (m : Mode) (δ C : V.valuationSubring)
    (hδ : (δ:K)≠0) (hC : (C:K)≠0) (z : Fin 10→V.valuationSubring)
    (h : ∀ j,evalTerms (terms j) (chartLift m (δ:K) (C:K) (fun i=>(z i:K)))=0) :
    ∀ j,transformedSum m j δ C z=0 := by
  intro j
  have he:=chart_row_factor m j (δ:K) (C:K) hC (fun i=>(z i:K))
  rw [h j,mul_zero] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hδ)
  apply V.valuationSubring.subtype_injective
  unfold transformedSum
  rw [map_list_sum,List.map_map,map_zero]
  simp only [Function.comp_def,transformedTerm_map,ValuationSubring.subtype_apply]
  exact hz
theorem chart_term_residue {R A : Type*} [CommRing R] [CommRing A] (r : R→+*A) (m : Mode) (j : Fin 9) (δ C : R) (z : Fin 10→R) (t : Term)
    (hδ : m.oddDir=true → r δ=0) (hC : m.cp=true → r C=0) :
    r (transformedTerm m j δ C z t) = if keepTerm m j t then termEval (r ∘ z) (resetTerm m t) else 0 := by
  rw [transformedTerm_map]
  unfold transformedTerm
  by_cases hd : deltaExp m j t=0
  · by_cases hc : cExp m j t=0
    · simp [keepTerm,hd,hc]
    · have hm : m.cp=true := by cases hh : m.cp <;> simp_all [cExp]
      simp [keepTerm,hd,hc,hC hm,zero_pow hc]
  · have hm : m.oddDir=true := by cases hh : m.oddDir <;> simp_all [deltaExp]
    simp [keepTerm,hd,hδ hm,zero_pow hd]
theorem chart_residue_zero {R A : Type*} [CommRing R] [CommRing A] (r : R→+*A) (m : Mode) (δ C : R) (z : Fin 10→R)
    (hδ : m.oddDir=true → r δ=0) (hC : m.cp=true → r C=0)
    (h : ∀ j,transformedSum m j δ C z=0) : ∀ j,evalTerms (chartTerms m j) (r ∘ z)=0 := by
  intro j
  have he:=congrArg r (h j)
  unfold transformedSum at he
  rw [map_list_sum,List.map_map,map_zero] at he
  change ((terms j).map (fun t=>r (transformedTerm m j δ C z t))).sum=0 at he
  have hm : (terms j).map (fun t=>r (transformedTerm m j δ C z t))=
      (terms j).map (fun t=>if keepTerm m j t then termEval (r ∘ z) (resetTerm m t) else 0) :=
    List.map_congr_left (fun t _=>chart_term_residue r m j δ C z t hδ hC)
  rw [hm] at he
  unfold evalTerms chartTerms
  rw [List.map_map,Ninth.chart_filter_sum]
  exact he
#print axioms chart_transformed_zero
#print axioms chart_residue_zero
end
end MultiplicationBudget.BReflection.TenthG
