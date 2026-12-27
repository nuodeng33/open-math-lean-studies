import FirstPoleTiedTable

/-! Two independent odd components. The factorization is over the field before passing to a leading form. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000

theorem termEval_explicit {R : Type*} [CommRing R] (x : Fin 11→R) (t : Term) :
    termEval x t=(t.c:R)*x 0^(t.e 0)*x 1^(t.e 1)*x 2^(t.e 2)*x 3^(t.e 3)*x 4^(t.e 4)*x 5^(t.e 5)*x 6^(t.e 6)*x 7^(t.e 7)*x 8^(t.e 8)*x 9^(t.e 9)*x 10^(t.e 10) := by
  simp only [termEval,Fin.prod_univ_succ,Fin.prod_univ_zero]
  norm_num [Fin.succ]
  ring


def liftVec {K : Type*} [CommRing K] (γ δ : K) (z : Fin 11 → K) : Fin 11 → K :=
  ![δ*z 0,γ*z 1,z 2,δ*z 3,γ*z 4,z 5,z 6,z 7,z 8,δ*z 9,γ*z 10]

def liftTerm {K : Type*} [CommRing K] (R S : K) (z : Fin 11 → K) (t : Term) :=
  R^(powerH t.e)*S^(powerS t.e)*termEval z t

def liftRow {K : Type*} [CommRing K] (R S : K) (z : Fin 11 → K) (j : Fin 11) :=
  ((terms j).map (liftTerm R S z)).sum

variable {K : Type*} [CommRing K] {γ δ R S : K}

theorem lift_powers (j : Fin 11) (t : Term) (ht : t∈terms j)
    (g : γ^2=R*δ) (d : δ^2=S) :
    γ^(oddDegree t.e)*δ^(midDegree t.e)=γ^(ε j)*δ^(η j)*(R^(powerH t.e)*S^(powerS t.e)) := by
  obtain ⟨_,o,m,_,_⟩ := terms_valid j t ht
  rw [o,pow_add,pow_mul,g,mul_pow]
  calc
    _ = γ^(ε j)*R^(powerH t.e)*δ^(powerH t.e+midDegree t.e) := by rw [pow_add];ring
    _ = _ := by rw [m,pow_add,pow_mul,d];ring

theorem lift_monomial (z : Fin 11 → K) (t : Term) :
    termEval (liftVec γ δ z) t=γ^(oddDegree t.e)*δ^(midDegree t.e)*termEval z t := by
  rw [termEval_explicit,termEval_explicit]
  change (t.c:K)*(δ*z 0)^(t.e 0)*(γ*z 1)^(t.e 1)*z 2^(t.e 2)*
    (δ*z 3)^(t.e 3)*(γ*z 4)^(t.e 4)*z 5^(t.e 5)*z 6^(t.e 6)*z 7^(t.e 7)*
    z 8^(t.e 8)*(δ*z 9)^(t.e 9)*(γ*z 10)^(t.e 10)=_
  simp only [mul_pow,oddDegree,midDegree,pow_add]
  ring

theorem lift_identity (z : Fin 11 → K) (g : γ^2=R*δ) (d : δ^2=S) (j : Fin 11) :
    evalTerms (terms j) (liftVec γ δ z)=γ^(ε j)*δ^(η j)*liftRow R S z j := by
  unfold evalTerms liftRow
  rw [←List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [lift_monomial,lift_powers j t ht g d,liftTerm,mul_assoc (γ^(ε j)*δ^(η j))]

theorem liftTerm_map {L : Type*} [CommRing L] (φ : K →+* L) (z : Fin 11 → K) (t : Term) :
    φ (liftTerm R S z t)=liftTerm (φ R) (φ S) (φ ∘ z) t := by
  simp only [liftTerm,map_mul,map_pow,termEval_map]

theorem liftRow_map {L : Type*} [CommRing L] (φ : K →+* L) (z : Fin 11 → K) (j : Fin 11) :
    φ (liftRow R S z j)=liftRow (φ R) (φ S) (φ ∘ z) j := by
  simp only [liftRow,map_list_sum,List.map_map,Function.comp_def,liftTerm_map]

theorem lift_zero {F : Type*} [Field F] {b a r s : F} (z : Fin 11 → F)
    (nb : b≠0) (na : a≠0) (g : b^2=r*a) (d : a^2=s)
    (h : ∀ j,evalTerms (terms j) (liftVec b a z)=0) : ∀ j,liftRow r s z j=0 := by
  intro j
  have e := lift_identity z g d j
  rw [h j] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (mul_ne_zero (pow_ne_zero _ nb) (pow_ne_zero _ na))

#print axioms termEval_explicit
#print axioms lift_powers
#print axioms lift_monomial
#print axioms lift_identity
#print axioms liftTerm_map
#print axioms liftRow_map
#print axioms lift_zero
end
end MultiplicationBudget.BReflection.Balanced
