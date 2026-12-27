import FirstPoleWrittenEuclid
import FirstPoleFactored

/-! When the odd variation has a nonconstant common factor with T,
the unknown additive constant is itself determined. Coprime division
then determines the lower coefficients of P modulo T/G. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E] [CharZero E] {D : IntermediateField ℚ E}

namespace Tangent
variable {H T Y P G : E[X]} {ρ : E}

theorem recover_constant (g : G.Monic) (wg : written D G)
    (y : written D Y) (d : G∣Y+C ρ) (extra : G.natDegree=0 → ρ∈D) :
    ρ∈D := by
  by_cases h : G.natDegree=0
  · exact extra h
  have small : (C ρ)%ₘG=C ρ := by
    apply (modByMonic_eq_self_iff g).mpr
    rw [degree_eq_natDegree g.ne_zero]
    exact degree_C_le.trans_lt (by exact_mod_cast Nat.pos_of_ne_zero h)
  have e := (modByMonic_eq_zero_iff_dvd g).mpr d
  rw [add_modByMonic,small] at e
  have a := congrArg (fun F : E[X] => F.coeff 0) e
  change (Y%ₘG+C ρ).coeff 0=(0:E[X]).coeff 0 at a
  rw [coeff_add,coeff_C_zero,coeff_zero] at a
  rw [eq_neg_of_add_eq_zero_right a]
  exact D.neg_mem ((y.divide wg g).2 0)

theorem recover_remainder (t : T.Monic) (g : G.Monic)
    (gt : G∣T) (gh : G∣H)
    (cop : IsCoprime (H/ₘG) (T/ₘG))
    (wt : written D T) (wg : written D G) (wh : written D H)
    (y : written D Y) (rel : T∣H*P+(Y+C ρ))
    (extra : G.natDegree=0 → ρ∈D) :
    (T/ₘG).Monic ∧ written D (T/ₘG) ∧ written D (P%ₘ(T/ₘG)) := by
  obtain ⟨d,s⟩ := divided_relation g gt gh rel
  have k := recover_constant g wg y d extra
  have wj := ((y.add (written.const k)).divide wg g).1
  have wv := (wt.divide wg g).1
  have m : (T/ₘG).Monic := Monic.of_mul_monic_left g (by rw [restore g gt];exact t)
  obtain ⟨A,B,a,_,e⟩ := ((wh.divide wg g).1).bezout wv cop
  refine ⟨m,wv,?_⟩
  rw [reduced_solution e s m]
  have z : written D 0 := by intro i;rw [coeff_zero];exact D.zero_mem
  exact ((z.sub (a.mul wj)).divide wv m).2

#print axioms recover_constant
#print axioms recover_remainder
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
