import FirstPoleAxisMembership
import FirstPoleSlotsOfFactor

/-! Reading a quotient needs only the coefficients at and above the degree of the divisor. Constant errors disappear whenever that degree is positive. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E] [CharZero E]

namespace Tangent

namespace Axis
variable (z : Axis E)

variable {D : IntermediateField ℚ E}

theorem from_high_product {P H : E[X]} (hn : H≠0) (w : written D H)
    (upper : ∀ i, H.natDegree ≤ i → (H*P).coeff i∈D) :
    written D P := by
  let G := H*C H.leadingCoeff⁻¹
  have g : G.Monic := monic_mul_leadingCoeff_inv hn
  have l : H.leadingCoeff⁻¹∈D := D.inv_mem (w H.natDegree)
  have wg : written D G := w.mul (written.const l)
  have prod : written D (G*P) := by
    refine written.fill_multiple g wg (dvd_mul_right G P) ?_
    intro i hi
    have d : H.natDegree=G.natDegree := by
      unfold G
      rw [natDegree_mul hn (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hn))),
        natDegree_C,add_zero]
    rw [←d] at hi
    unfold G
    rw [mul_comm H, mul_assoc,coeff_C_mul]
    exact D.mul_mem l (upper i hi)
  have h := (prod.divide wg g).1
  rwa [mul_divByMonic_cancel_left _ g] at h

theorem read_product (data : z.Over D) (m : written D z.M)
    (upper : ∀ i, z.H.natDegree ≤ i → z.B.coeff i∈D) :
    written D z.P := by
  refine from_high_product z.nh data.dir ?_
  intro i hi
  have eq : z.H*z.P=0-z.B-z.T*z.M := by linear_combination -z.identity
  rw [eq,coeff_sub,coeff_sub,coeff_zero]
  exact D.sub_mem (D.sub_mem D.zero_mem (upper i hi)) ((data.t.mul m) i)

theorem odd_of_known (data : z.Over D) (m : written D z.M) (p : written D z.P) :
    written D z.B := by
  have eq : z.B=0-z.H*z.P-z.T*z.M := by linear_combination -z.identity
  rw [eq]
  exact ((written.zero_poly D).sub (data.dir.mul p)).sub (data.t.mul m)

namespace Quiet
variable {z} (u : Quiet z)

theorem back (data : z.Over D) (U : written D u.U) (y : u.u∈D)
    (n : written D u.n) (nd : 0<z.d.natDegree) (B : written D z.B) :
    written D u.q := by
  have nz : z.d≠0 := by
    intro e
    rw [e,natDegree_zero] at nd
    exact lt_irrefl _ nd
  refine from_high_product nz data.d ?_
  intro i hi
  have eq : z.d*u.q=(z.B+z.h*u.U+z.L*C u.u-z.V*u.n)-u.t := by linear_combination -u.odd
  rw [eq,coeff_sub,coeff_eq_zero_above u.dt (nd.trans_le hi),sub_zero]
  exact (((B.add (data.h.mul U)).add (data.l.mul (written.const y))).sub (data.v.mul n)) i

theorem forward (data : z.Over D) (U : written D u.U) (y : u.u∈D)
    (n : written D u.n) (i : ℕ) (hi : 0 < i) (h : (z.d*u.q).coeff i∈D) :
    z.B.coeff i∈D := by
  have eq : z.B=(u.t+z.d*u.q)+(z.V*u.n-z.h*u.U-z.L*C u.u) := by linear_combination u.odd
  rw [eq,coeff_add,coeff_add,coeff_eq_zero_above u.dt hi,zero_add]
  exact D.add_mem h ((((data.v.mul n).sub (data.h.mul U)).sub
    (data.l.mul (written.const y))) i)

#print axioms forward
#print axioms back
end Quiet

#print axioms from_high_product
#print axioms read_product
#print axioms odd_of_known
end Axis
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
