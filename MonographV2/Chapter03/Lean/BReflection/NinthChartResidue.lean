import BReflection.NinthChartTerms
open Polynomial
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxHeartbeats 3000000

def transformedSum {R : Type*} [CommRing R] (m : Mode) (j : Fin 11) (δ U C : R) (z : Fin 10→R) : R :=
  ((terms j).map (transformedTerm m j δ U C z)).sum

theorem chart_row_factor {K : Type*} [Field K] (m : Mode) (j : Fin 11) (δ U C : K) (hU : U≠0) (hC : C≠0) (z : Fin 10→K) :
    (uFactor m j U*cFactor m j C)*evalTerms (terms j) (chartLift m δ U C z)=δ^(rowP m j)*transformedSum m j δ U C z := by
  unfold evalTerms transformedSum
  rw [←List.sum_map_mul_left,←List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t ht
  exact chart_term_factor m j δ U C hU hC z t ht

theorem transformedTerm_map {R A : Type*} [CommRing R] [CommRing A] (r : R→+*A) (m : Mode) (j : Fin 11) (δ U C : R) (z : Fin 10→R) (t : Term) :
    r (transformedTerm m j δ U C z t)=transformedTerm m j (r δ) (r U) (r C) (r ∘ z) t := by
  simp only [transformedTerm,map_mul,map_pow,termEval_map]

theorem chart_transformed_zero {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) (m : Mode) (δ U C : V.valuationSubring)
    (hδ : (δ:K)≠0) (hU : (U:K)≠0) (hC : (C:K)≠0) (z : Fin 10→V.valuationSubring)
    (h : ∀ j,evalTerms (terms j) (chartLift m (δ:K) (U:K) (C:K) (fun i=>(z i:K)))=0) :
    ∀ j,transformedSum m j δ U C z=0 := by
  intro j
  have he:=chart_row_factor m j (δ:K) (U:K) (C:K) hU hC (fun i=>(z i:K))
  rw [h j,mul_zero] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hδ)
  apply V.valuationSubring.subtype_injective
  unfold transformedSum
  rw [map_list_sum,List.map_map,map_zero]
  simp only [Function.comp_def,transformedTerm_map,ValuationSubring.subtype_apply]
  exact hz

theorem chart_term_residue {R A : Type*} [CommRing R] [CommRing A] (r : R→+*A) (m : Mode) (j : Fin 11) (δ U C : R) (z : Fin 10→R) (t : Term)
    (hδ : m.oddDir=true → r δ=0) (hU : m.up=true → r U=0) (hC : m.cp=true → r C=0) :
    r (transformedTerm m j δ U C z t) = if keepTerm m j t then termEval (r ∘ z) (resetTerm m t) else 0 := by
  rw [transformedTerm_map]
  unfold transformedTerm
  by_cases hd : deltaExp m j t=0
  · by_cases hu : uExp m j t=0
    · by_cases hc : cExp m j t=0
      · simp [keepTerm,hd,hu,hc]
      · have hm : m.cp=true := by cases hh : m.cp <;> simp_all [cExp]
        simp [keepTerm,hd,hu,hc,hC hm,zero_pow hc]
    · have hm : m.up=true := by cases hh : m.up <;> simp_all [uExp]
      simp [keepTerm,hd,hu,hU hm,zero_pow hu]
  · have hm : m.oddDir=true := by cases hh : m.oddDir <;> simp_all [deltaExp]
    simp [keepTerm,hd,hδ hm,zero_pow hd]

theorem chart_filter_sum {A : Type*} [AddCommMonoid A] (l : List Term) (keep : Term→Bool) (f : Term→A) :
    ((l.filter keep).map f).sum=(l.map (fun t=>if keep t then f t else 0)).sum := by
  induction l with
  | nil => rfl
  | cons t l ih => cases h : keep t <;> simp [h,ih]

theorem chart_residue_zero {R A : Type*} [CommRing R] [CommRing A] (r : R→+*A) (m : Mode) (δ U C : R) (z : Fin 10→R)
    (hδ : m.oddDir=true → r δ=0) (hU : m.up=true → r U=0) (hC : m.cp=true → r C=0)
    (h : ∀ j,transformedSum m j δ U C z=0) : ∀ j,evalTerms (chartTerms m j) (r ∘ z)=0 := by
  intro j
  have he:=congrArg r (h j)
  unfold transformedSum at he
  rw [map_list_sum,List.map_map,map_zero] at he
  change ((terms j).map (fun t=>r (transformedTerm m j δ U C z t))).sum=0 at he
  have hm : (terms j).map (fun t=>r (transformedTerm m j δ U C z t))=
      (terms j).map (fun t=>if keepTerm m j t then termEval (r ∘ z) (resetTerm m t) else 0) :=
    List.map_congr_left (fun t _=>chart_term_residue r m j δ U C z t hδ hU hC)
  rw [hm] at he
  unfold evalTerms chartTerms
  rw [List.map_map,chart_filter_sum]
  exact he
#print axioms chart_transformed_zero
#print axioms chart_residue_zero
end
end MultiplicationBudget.BReflection.Ninth
