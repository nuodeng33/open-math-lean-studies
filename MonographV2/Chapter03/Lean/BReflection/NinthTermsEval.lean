import BReflection.NinthTermsData
open Polynomial
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 8000000

def Scaled.vec {K : Type} (w : Scaled K) : Fin 10 → K := ![w.h,w.d,w.f,w.v,w.x,w.t,w.u,w.c,w.s,w.r]
def Scaled.ofVec {K : Type} (x : Fin 10→K) : Scaled K := ⟨x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9⟩
@[simp] theorem Scaled.vec_ofVec {K : Type} (x : Fin 10→K) : (Scaled.ofVec x).vec=x := by funext i; fin_cases i <;> rfl

def termEval {R : Type*} [CommRing R] (x : Fin 10→R) (t : Term) : R := (t.c:R)*(∏ i, x i^(t.e i))
def evalTerms {R : Type*} [CommRing R] (ts : List Term) (x : Fin 10→R) : R := (ts.map (termEval x)).sum

theorem termEval_map {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (x : Fin 10→R) (t : Term) :
    f (termEval x t)=termEval (f ∘ x) t := by simp [termEval,map_prod,map_pow]

theorem evalTerms_map {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (ts : List Term) (x : Fin 10→R) :
    f (evalTerms ts x)=evalTerms ts (f ∘ x) := by
  induction ts with
  | nil => simp [evalTerms]
  | cons t ts ih => simp only [evalTerms,List.map_cons,List.sum_cons,map_add,termEval_map] at ih ⊢; rw [ih]

theorem ninthTerms_eval {K : Type} [Field K] [CharZero K] (w : Scaled K) (j : Fin 11) :
    evalTerms (terms j) w.vec=81*nrows w j := by
  fin_cases j <;> simp only [evalTerms,termEval,terms,terms0,terms1,terms2,terms3,terms4,terms5,terms6,terms7,terms8,terms9,terms10,
    Scaled.vec,nrows,nrow0,nrow1,nrow2,nrow3,nrow4,nrow5,nrow6,nrow7,nrow8,nrow9,nrow10,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',pow_zero,pow_one]
    <;> norm_num <;> ring

theorem ninthTerms_physical_scale {K : Type*} [CommRing K] (ρ : K) (x z : Fin 10→K) (h : ∀ i,x i=ρ^(wt i)*z i) (j : Fin 11) :
    evalTerms (terms j) x=ρ^(rowWt j)*evalTerms (terms j) z := by
  have ht (t : Term) (hm : t∈terms j) : termEval x t=ρ^(rowWt j)*termEval z t := by
    unfold termEval
    rw [weighted_monomial_scale ρ wt t.e x z h,(terms_valid j t hm).1]
    ring
  unfold evalTerms
  rw [List.map_congr_left ht,List.sum_map_mul_left]

theorem ninth_physical_normalize_zero {K : Type} [Field K] [CharZero K]
    (ρ : K) (hρ : ρ≠0) (x z : Fin 10→K) (h : ∀ i,x i=ρ^(wt i)*z i)
    (hx : ∀ j,nrows (Scaled.ofVec x) j=0) : ∀ j,nrows (Scaled.ofVec z) j=0 := by
  intro j
  have he := ninthTerms_eval (Scaled.ofVec x) j
  rw [Scaled.vec_ofVec,hx j,mul_zero,ninthTerms_physical_scale ρ x z h] at he
  have hf := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hρ)
  have hg := ninthTerms_eval (Scaled.ofVec z) j
  rw [Scaled.vec_ofVec,hf] at hg
  exact (mul_eq_zero.mp hg.symm).resolve_left (by norm_num)
#print axioms ninthTerms_eval
#print axioms ninth_physical_normalize_zero
end
end MultiplicationBudget.BReflection.Ninth
