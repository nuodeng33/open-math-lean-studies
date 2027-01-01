import TwinWeight

open Polynomial
namespace TwinShift
variable {R A : Type*} [CommRing R] [CommRing A]
variable {P Q : Matrix (Fin 2) (Fin 2) R[X]}
variable {m k l : ℕ} {z r : A} {φ : R[X] →+* A}

theorem compose (hu : z*r=1) (φ : R[X] →+* A) (m k l : ℕ)
    (P Q : Matrix (Fin 2) (Fin 2) R[X]) :
    stretch k m φ z r P * stretch l m φ z r Q = stretch (k+l) m φ z r (P*Q) := by
  apply Matrix.ext
  intro i j
  unfold stretch
  rw [Matrix.mul_apply,Matrix.of_apply,Matrix.mul_apply,
    map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro t _
  have u : z^(wt m t)*r^(wt m t)=1 := by rw [←mul_pow,hu,one_pow]
  rw [Matrix.of_apply,Matrix.of_apply,map_mul,pow_add,pow_add,pow_add,Nat.mul_add,
    pow_add]
  conv_rhs => rw [←one_mul (r^_),←u]
  ring

theorem composed (hu : z*r=1) (ht : (φ X)^m=0)
    (p : Pair m k l P Q) :
    stretch k m φ z r P * stretch l m φ z r Q =
       z^((2*m)*(k+l)) • (1:Matrix (Fin 2) (Fin 2) A) := by
  rw [compose hu,p.1.1]
  apply Matrix.ext
  intro i j
  rw [stretch,Matrix.of_apply,Matrix.smul_apply,Matrix.smul_apply,
      smul_eq_mul,smul_eq_mul,map_mul,map_sub,map_one,map_pow,ht,sub_zero,one_mul]
  by_cases h : i=j
  · subst j
    rw [Matrix.one_apply_eq,Matrix.one_apply_eq,map_one,mul_one,mul_one,pow_add]
    have u : z^(wt m i)*r^(wt m i)=1 := by rw [←mul_pow,hu,one_pow]
    rw [mul_comm (r^_),mul_assoc,u,mul_one]
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne h,map_zero,mul_zero,mul_zero]

end TwinShift
