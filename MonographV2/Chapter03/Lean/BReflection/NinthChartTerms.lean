import BReflection.NinthTermsEval
open Polynomial
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxHeartbeats 3000000
structure Mode where
  oddDir : Bool
  up : Bool
  cp : Bool

def rowP (m : Mode) (j : Fin 11) : ℕ := if m.oddDir then rowWt j % 2 else 0
def deltaExp (m : Mode) (j : Fin 11) (t : Term) : ℕ := if m.oddDir then oddDegree t.e-rowP m j else 0
def uExp (m : Mode) (j : Fin 11) (t : Term) : ℕ := if m.up && uUse j then 1-t.e 6 else 0
def cExp (m : Mode) (j : Fin 11) (t : Term) : ℕ := if m.cp && cUse j then 1-t.e 7 else 0
def resetTerm (m : Mode) (t : Term) : Term := ⟨t.c,fun i=>if (m.up && decide (i=6)) || (m.cp && decide (i=7)) then 0 else t.e i⟩
def keepTerm (m : Mode) (j : Fin 11) (t : Term) : Bool := decide (deltaExp m j t=0) && decide (uExp m j t=0) && decide (cExp m j t=0)
def chartTerms (m : Mode) (j : Fin 11) : List Term := ((terms j).filter (keepTerm m j)).map (resetTerm m)

def oddScale {K : Type*} [CommRing K] (m : Mode) (δ : K) := if m.oddDir then δ else 1

def chartLift {K : Type*} [Field K] (m : Mode) (δ U C : K) (z : Fin 10→K) : Fin 10→K :=
  ![oddScale m δ*z 0,z 1,oddScale m δ*z 2,z 3,z 4,z 5,
    (if m.up then U⁻¹ else z 6),(if m.cp then C⁻¹ else z 7),oddScale m δ*z 8,z 9]

def uFactor {R : Type*} [CommRing R] (m : Mode) (j : Fin 11) (U : R) := if m.up && uUse j then U else 1
def cFactor {R : Type*} [CommRing R] (m : Mode) (j : Fin 11) (C : R) := if m.cp && cUse j then C else 1
def transformedTerm {R : Type*} [CommRing R] (m : Mode) (j : Fin 11) (δ U C : R) (z : Fin 10→R) (t : Term) : R :=
  δ^(deltaExp m j t)*U^(uExp m j t)*C^(cExp m j t)*termEval z (resetTerm m t)

theorem termEval_explicit {R : Type*} [CommRing R] (x : Fin 10→R) (t : Term) :
    termEval x t=(t.c:R)*x 0^(t.e 0)*x 1^(t.e 1)*x 2^(t.e 2)*x 3^(t.e 3)*x 4^(t.e 4)*x 5^(t.e 5)*x 6^(t.e 6)*x 7^(t.e 7)*x 8^(t.e 8)*x 9^(t.e 9) := by
  simp only [termEval,Fin.prod_univ_succ,Fin.prod_univ_zero]
  norm_num [Fin.succ]
  ring

theorem chart_pole_factor {K : Type*} [Field K] (active use : Bool) (n : ℕ) (h : n≤(if use then 1 else 0)) (U z : K) (hU : U≠0) :
    (if active && use then U else 1)*(if active then U⁻¹ else z)^n=
      U^(if active && use then 1-n else 0)*z^(if active then 0 else n) := by
  cases active <;> cases use
  · simp
  · simp
  · have hn : n=0 := by simpa using h
    subst n; simp
  · have hn : n≤1 := by simpa using h
    interval_cases n <;> simp [hU]

theorem chart_odd_factor {K : Type*} [CommRing K] (m : Mode) (j : Fin 11) (t : Term)
    (ht : t∈terms j) (δ : K) : (oddScale m δ)^(oddDegree t.e)=δ^(rowP m j)*δ^(deltaExp m j t) := by
  have hp : rowWt j % 2 ≤ oddDegree t.e := by rw [←(terms_valid j t ht).2.1]; exact Nat.mod_le _ _
  cases ho : m.oddDir
  · simp [oddScale,rowP,deltaExp,ho]
  · simp only [oddScale,rowP,deltaExp,ho,ite_true]
    rw [←pow_add,Nat.add_sub_of_le hp]

theorem chart_term_factor {K : Type*} [Field K] (m : Mode) (j : Fin 11) (δ U C : K)
    (hU : U≠0) (hC : C≠0) (z : Fin 10→K) (t : Term) (ht : t∈terms j) :
    (uFactor m j U*cFactor m j C)*termEval (chartLift m δ U C z) t=
      δ^(rowP m j)*transformedTerm m j δ U C z t := by
  have hu:=chart_pole_factor m.up (uUse j) (t.e 6) (terms_valid j t ht).2.2.1 U (z 6) hU
  have hc:=chart_pole_factor m.cp (cUse j) (t.e 7) (terms_valid j t ht).2.2.2 C (z 7) hC
  have hd:=chart_odd_factor m j t ht δ
  have hu' : uFactor m j U*(if m.up then U⁻¹ else z 6)^(t.e 6)=U^(uExp m j t)*z 6^((resetTerm m t).e 6) := by
    simpa [uFactor,uExp,resetTerm] using hu
  have hc' : cFactor m j C*(if m.cp then C⁻¹ else z 7)^(t.e 7)=C^(cExp m j t)*z 7^((resetTerm m t).e 7) := by
    simpa [cFactor,cExp,resetTerm] using hc
  calc
    _=(oddScale m δ)^(oddDegree t.e)*(uFactor m j U*(if m.up then U⁻¹ else z 6)^(t.e 6))*(cFactor m j C*(if m.cp then C⁻¹ else z 7)^(t.e 7))*((t.c:K)*z 0^(t.e 0)*z 1^(t.e 1)*z 2^(t.e 2)*z 3^(t.e 3)*z 4^(t.e 4)*z 5^(t.e 5)*z 8^(t.e 8)*z 9^(t.e 9)) := by
      rw [termEval_explicit]
      change (uFactor m j U*cFactor m j C)*((t.c:K)*(oddScale m δ*z 0)^(t.e 0)*z 1^(t.e 1)*(oddScale m δ*z 2)^(t.e 2)*z 3^(t.e 3)*z 4^(t.e 4)*z 5^(t.e 5)*(if m.up then U⁻¹ else z 6)^(t.e 6)*(if m.cp then C⁻¹ else z 7)^(t.e 7)*(oddScale m δ*z 8)^(t.e 8)*z 9^(t.e 9))=_
      simp only [mul_pow,oddDegree,pow_add]
      ring
    _=_ := by
      rw [hd,hu',hc']
      unfold transformedTerm
      rw [termEval_explicit]
      have hr (i : Fin 10) (h6 : i≠6) (h7 : i≠7) : (resetTerm m t).e i=t.e i := by
        simp [resetTerm,h6,h7]
      rw [hr 0 (by decide) (by decide),hr 1 (by decide) (by decide),hr 2 (by decide) (by decide),hr 3 (by decide) (by decide),hr 4 (by decide) (by decide),hr 5 (by decide) (by decide),hr 8 (by decide) (by decide),hr 9 (by decide) (by decide)]
      rw [show (resetTerm m t).c=t.c from rfl]
      ring
#print axioms chart_term_factor
end
end MultiplicationBudget.BReflection.Ninth
