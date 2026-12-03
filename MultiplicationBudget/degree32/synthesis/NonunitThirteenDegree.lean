import GenericPencil

namespace MF25.NonunitThirteenDegree
open Polynomial
open scoped Polynomial.Bivariate

section FieldEquations
variable {K : Type*} [Field K] [CharZero K]

theorem seventh_forces_level (a b n s f : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (head : 3*n*s=2*a*b) (seventh : 3*s*f=10*a*b^2) : f=5*b*n := by
  have eq : (2*a*b)*(f-5*b*n)=0 := by linear_combination n*seventh-f*head
  have hn : 2*a*b ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha) hb
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left hn)

theorem head_cubic_guards (w : K) (hw : 16*w^3-20*w^2-5=0) :
    w ≠ 0 ∧ w ≠ 3 ∧ (48*w^2-40*w) ≠ 0 := by
  constructor
  · rintro rfl; norm_num at hw
  constructor
  · rintro rfl; norm_num at hw
  · intro hd
    have product : 8*w*(6*w-5)=0 := by linear_combination hd
    rcases mul_eq_zero.mp product with z | z
    · have : w=0 := (mul_eq_zero.mp z).resolve_left (by norm_num)
      rw [this] at hw; norm_num at hw
    · have : w=5/6 := by linear_combination (1/6:K)*z
      rw [this] at hw; norm_num at hw

end FieldEquations

/-- The normalized independent level is (a^3 T+f(a)), where the two ends
of the exact Laurent calculation give the degree and constant guards. -/
theorem seventh_level {K : Type*} [Field K] {f : K[X]}
    (h₀ : f.coeff 0 ≠ 0) (h₇ : f.natDegree=7) :
    Irreducible ((f.map (C : K →+* K[X]) + C X * Y^3).map
       (algebraMap K[X] (RatFunc K))) ∧
    (((f.map (C : K →+* K[X]) + C X * Y^3).map
       (algebraMap K[X] (RatFunc K))).natDegree = 7) := by
  refine ⟨MF25.GenericPencil.seven_level h₀ h₇, ?_⟩
  rw [natDegree_map_eq_of_injective (RatFunc.algebraMap_injective K)]
  have h : (f.map (C : K →+* K[X])).natDegree=7 := by
    rw [natDegree_map_eq_of_injective C_injective,h₇]
  have q : ((C X : K[X][Y])*Y^3).natDegree=3 := by
    rw [natDegree_C_mul (by exact X_ne_zero),natDegree_pow,natDegree_X,mul_one]
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega),h]

#print axioms seventh_forces_level
#print axioms head_cubic_guards
#print axioms seventh_level
end MF25.NonunitThirteenDegree
