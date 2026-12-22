module

public import Mathlib.Tactic

@[expose] public section

/-!
Migrated from ebd7f53001554bc0566b20fc881f3adabeaf2797
MultiplicationBudget/degree32/synthesis/ReflectionRank.lean.
-/

namespace MF25.ReflectionRank

/-- Move the constant part of E-D-aC into V.  The map has an inverse
by reading that constant from E(0) in the original coordinate system. -/
theorem gauge {R : Type*} [CommRing R] (C D E V R₀ l : R) :
    C * D * E + V * D + R₀ = C * D * (E-l) + (V+l*C)*D + R₀ := by ring

/-- Exact odd part of the ordered polynomial.  Specializing z = X² and
U = l X gives both the differential and all the cubic terms. -/
theorem odd_identity {R : Type*} [CommRing R] (C D E V R₀ c d a x b o g ρ U : R) :
    let e := d+a*c+x
    let F := fun i : R => (C+i*c)*(D+i*d)*(E+i*e)+(V+i*(b*c+o))*(D+i*d)+
                            (R₀+i*(g*c+ρ))
    F U - F (-U) = 2*U*(c*D*E+C*d*E+C*D*e+(b*c+o)*D+V*d+g*c+ρ+U^2*c*d*e) := by
  dsimp
  ring

/-- No division by a shape coordinate in the head. -/
theorem head {F : Type*} [Field F] [CharZero F] (A K m h : F)
    (eq : -2*m*(2*K)+h+2*(A+K)*m+2*(h+(5*A-2*K)*m)=0) :
    h=(2*K-4*A)*m ∧ h+(5*A-2*K)*m=A*m := by
  constructor <;> linear_combination eq/3

/-- The last equation in the constant-direction stratum. -/
theorem constant_link {F : Type*} [Field F] (A B C₁ K M N p q b : F)
    (qeq : A*p+q-p*K = 0) (beq : B*p+A*q+b-p*M = 0) :
    C₁*p+B*q+A*b-p*N=0 ↔ p=0 ∨ N=A^3-A^2*K-2*A*B+A*M+B*K+C₁ := by
  have hid : C₁*p+B*q+A*b-p*N=p*(A^3-A^2*K-2*A*B+A*M+B*K+C₁-N) := by
    linear_combination (B-A^2)*qeq + A*beq
  rw [hid, mul_eq_zero, sub_eq_zero, eq_comm (a:=N)]

/-- The matrix computation gives injectivity of the evaluation-vector
test. This implication works over every extension of the base field. -/
theorem macaulay_obstruction {F : Type*} [Field F]
    (M : Matrix (Fin 619) (Fin 465) F)
    (hinj : Function.Injective M.mulVec)
    (A K u : F) (values : Fin 465 → F)
    (ha : values 464 = A^29) (hk : values 29 = K^29) (hu : values 0 = u^29)
    (eq : M.mulVec values = 0) : A=0 ∧ K=0 ∧ u=0 := by
  have h0 : values = 0 := hinj (by simpa using eq)
  rw [h0] at ha hk hu
  simp only [Pi.zero_apply] at ha hk hu
  exact ⟨Classical.byContradiction fun h => pow_ne_zero 29 h ha.symm,
         Classical.byContradiction fun h => pow_ne_zero 29 h hk.symm,
         Classical.byContradiction fun h => pow_ne_zero 29 h hu.symm⟩

/-- A finite direction cannot have a nonzero kernel leading coefficient.
Reduction in the residue field is supplied by the valuation argument. -/
theorem no_kernel {F : Type*} [Field F]
    (M : Matrix (Fin 15) (Fin 10) F) (h : Function.Injective M.mulVec)
    (w : Fin 10 → F) (hw : w ≠ 0) : M.mulVec w ≠ 0 := by
  intro hz
  exact hw (h (by simpa using hz))

#print axioms gauge
#print axioms odd_identity
#print axioms head
#print axioms constant_link
#print axioms macaulay_obstruction
#print axioms no_kernel
end MF25.ReflectionRank
