import SecondPoleLinkPeakDirectionHom
import FirstPoleTiedLayer

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

variable {K : Type} [Field K] {a A δ τ : K} {v z : Fin 11→K}

theorem lift_at (ha : a=δ*A) (nz : δ≠0)
    (h : ∀ i, δ^(lower i)*v i=δ^(upper i)*(τ^(weight i)*z i))
    (j : Fin 11) (t : Term) (ht : t∈polys j) :
    liftTerm a 1 v j t=δ^(wtRow j%2)*τ^(ε j)*liftTerm A (δ^2) z j t := by
  let f (i : Fin 11) := τ^(weight i)*z i
  have p : δ^(weightedNatDegree lower t.e)*(∏ i,v i^t.e i)=
      δ^(weightedNatDegree upper t.e)*(τ^(ε j)*(∏ i,z i^t.e i)) := by
    have lo := weighted_monomial_scale δ lower t.e (fun i=>δ^(lower i)*v i) v (fun _=>rfl)
    have up := weighted_monomial_scale δ upper t.e (fun i=>δ^(lower i)*v i) f h
    have w := weighted_monomial_scale τ weight t.e f z (fun _=>rfl)
    rw [direction_degree j t ht] at w
    rw [←lo,up,w]
  have e : δ^(powerA j t)*δ^(weightedNatDegree upper t.e)=
      δ^(weightedNatDegree lower t.e)*δ^(wtRow j%2)*(δ^2)^(powerL j t) := by
    rw [←pow_add,←pow_add,←pow_mul,←pow_add,(degrees j t ht).2.1]
  apply mul_left_cancel₀ (pow_ne_zero (weightedNatDegree lower t.e) nz)
  unfold liftTerm termEval
  rw [ha,mul_pow,one_pow]
  calc
    _ = A^(powerA j t)*(t.c:K)*δ^(powerA j t)*
        (δ^(weightedNatDegree lower t.e)*∏ i,v i^t.e i) := by ring
    _ = A^(powerA j t)*(t.c:K)*(δ^(powerA j t)*δ^(weightedNatDegree upper t.e))*
        (τ^(ε j)*∏ i,z i^t.e i) := by rw [p];ring
    _ = _ := by rw [e];ring

theorem lift_equal (ha : a=δ*A) (nz : δ≠0)
    (h : ∀ i, δ^(lower i)*v i=δ^(upper i)*(τ^(weight i)*z i))
    (j : Fin 11) :
    liftRow a 1 v j=δ^(wtRow j%2)*τ^(ε j)*liftRow A (δ^2) z j := by
  unfold liftRow
  rw [List.map_congr_left (lift_at ha nz h j),List.sum_map_mul_left]

def conjugate (δ : K) (v : Fin 11→K) : Fin 4→K :=
  ![δ^2*v 7,v 8,v 9,v 10]

def divide (δ τ : K) (v : Fin 11→K) : Fin 11→K :=
  ![v 0,v 1,v 2/δ,v 3,v 4,v 5/δ,v 6,δ^2*v 7/τ,v 8/τ,v 9/τ,v 10/τ]

theorem divide_identity (v : Fin 11→K) (nd : δ≠0) (nt : τ≠0) (i : Fin 11) :
    δ^(lower i)*v i=δ^(upper i)*(τ^(weight i)*divide δ τ v i) := by
  fin_cases i
  · exact (show δ^0*v 0=δ^0*(τ^0*v 0) by simp)
  · exact (show δ^0*v 1=δ^0*(τ^0*v 1) by simp)
  · change δ^0*v 2=δ^1*(τ^0*(v 2/δ))
    field_simp
  · exact (show δ^0*v 3=δ^0*(τ^0*v 3) by simp)
  · exact (show δ^0*v 4=δ^0*(τ^0*v 4) by simp)
  · change δ^0*v 5=δ^1*(τ^0*(v 5/δ))
    field_simp
  · exact (show δ^0*v 6=δ^0*(τ^0*v 6) by simp)
  · change δ^2*v 7=δ^0*(τ^1*(δ^2*v 7/τ))
    field_simp
  · change δ^0*v 8=δ^0*(τ^1*(v 8/τ))
    field_simp
  · change δ^0*v 9=δ^0*(τ^1*(v 9/τ))
    field_simp
  change δ^0*v 10=δ^0*(τ^1*(v 10/τ))
  field_simp

theorem divided (a : K) (nd : δ≠0) (nt : τ≠0)
    (eq : ∀ j,liftRow a 1 v j=0) (j : Fin 11) :
    liftRow (a/δ) (δ^2) (divide δ τ v) j=0 := by
  have e := lift_equal (show a=δ*(a/δ) by field_simp) nd (divide_identity v nd nt) j
  rw [eq] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (mul_ne_zero (pow_ne_zero _ nd) (pow_ne_zero _ nt))

#print axioms lift_at
#print axioms lift_equal
#print axioms conjugate
#print axioms divide
#print axioms divide_identity
#print axioms divided

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
