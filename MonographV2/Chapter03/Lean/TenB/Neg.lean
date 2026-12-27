module

public import TenB.Chart

/-! Reflection of the actual ordered slots acts by the corresponding sign
on every coefficient. -/
@[expose] public section
namespace MultiplicationBudget.TenB
open OrderedB Polynomial Rank32
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 48000
set_option Elab.async false

variable {R : Type} [CommRing R]

def flip (z : Slots R) : Slots R :=
  ![-z 0,z 1,-z 2,-z 3,-z 4,z 5,z 6,-z 7,z 8,-z 9,z 10,z 11,z 12,-z 13,z 14,z 15,
  -z 16,z 17,z 18,z 19,z 20,-z 21,z 22,z 23,z 24,z 25,-z 26,z 27,z 28,z 29,z 30,z 31,z 32]

def reflectY (y : Slots R) : Slots R := fun i => (-1)^i.val * y i

lemma coeff_neg (p : R[X]) (i : ℕ) : (p.comp (-X)).coeff i = (-1)^i*p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q h₁ h₂ => rw [add_comp,coeff_add,coeff_add,h₁,h₂,mul_add]
  | monomial j a =>
    have e : (-X : R[X])^j = C ((-1:R)^j)*X^j := by
      rw [map_pow,← mul_pow,map_neg,map_one,neg_one_mul]
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,e,
      coeff_C_mul,coeff_C_mul,coeff_C_mul]
    by_cases h : i = j
    · subst i;ring
    simp [coeff_X_pow,h]

lemma reflect_twice (y : Slots R) : reflectY (reflectY y) = y := by
  funext i
  rw [reflectY,reflectY,←mul_assoc,←mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

end
end MultiplicationBudget.TenB
