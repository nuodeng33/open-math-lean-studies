import Mathlib.RingTheory.EuclideanDomain
import FirstPoleEvenLabels

/-! Coprime cofactors of the even factor and its odd variation.
The common factor is one of the monic divisors of the variation. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E]


namespace Tangent
variable {T H G : E[X]}

theorem factorization (t : T.Monic) (h : H≠0) :
    ∃ G : E[X], G.Monic ∧ G ∣ T ∧ G ∣ H ∧
      IsCoprime (H/ₘG) (T/ₘG) := by
  classical
  let G := GCDMonoid.gcd H T
  have gn : G≠0 := gcd_ne_zero_of_left h
  have gm : G.Monic := (Polynomial.normalize_eq_self_iff_monic gn).mp (normalize_gcd _ _)
  refine ⟨G,gm,gcd_dvd_right _ _,gcd_dvd_left _ _,?_⟩
  rw [divByMonic_eq_div _ gm,divByMonic_eq_div _ gm]
  exact isCoprime_div_gcd_div_gcd t.ne_zero

theorem restore (g : G.Monic) (gt : G∣T) : G*(T/ₘG)=T := by
  obtain ⟨a,e⟩ := gt
  rw [e,mul_divByMonic_cancel_left _ g]

theorem divided_relation {P J : E[X]}
    (g : G.Monic) (gt : G∣T) (gh : G∣H)
    (rel : T∣H*P+J) :
    G∣J ∧ (T/ₘG)∣(H/ₘG)*P+J/ₘG := by
  have d := gt.trans rel
  have gj : G∣J := (dvd_add_right (dvd_mul_of_dvd_left gh P)).mp d
  refine ⟨gj,?_⟩
  apply (mul_dvd_mul_iff_left g.ne_zero).mp
  rw [restore g gt,mul_add,←mul_assoc,restore g gh,restore g gj]
  exact rel

theorem reduced_solution {P J B A : E[X]} (eq : A*H+B*T=1)
    (h : T∣H*P+J) (t : T.Monic) :
    P%ₘT=(0-A*J)%ₘT := by
  apply modByMonic_eq_of_dvd_sub t
  have d : T∣A*(H*P+J)+B*T*P := dvd_add (dvd_mul_of_dvd_right h _)
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  rw [show P-(0-A*J)=A*(H*P+J)+B*T*P by linear_combination -P*eq]
  exact d

#print axioms factorization
#print axioms divided_relation
#print axioms reduced_solution
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
