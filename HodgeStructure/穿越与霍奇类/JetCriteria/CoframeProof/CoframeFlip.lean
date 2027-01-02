import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

noncomputable section
namespace Coframe

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def op (x y : V) (l : V →ₗ[R] R) : V →ₗ[R] V where
  toFun v := v - l v • (x - y)
  map_add' u v := by rw [map_add, add_smul]; abel
  map_smul' a v := by
    simp only [map_smul, RingHom.id_apply, smul_sub, smul_eq_mul, mul_smul]

theorem twice (x y : V) (l : V →ₗ[R] R) (hx : l x = 1) (hy : l y = -1) :
    Function.Involutive (op x y l) := by
  intro z
  change z - l z • (x - y) - l (z - l z • (x - y)) • (x-y) = z
  rw [map_sub, map_smul, map_sub, hx, hy, smul_eq_mul, mul_sub, mul_one,
    mul_neg, mul_one, sub_sub_cancel, neg_smul]
  abel

def reflect (x y : V) (l : V →ₗ[R] R) (hx : l x = 1) (hy : l y = -1) : V ≃ₗ[R] V :=
  { op x y l with
    invFun := op x y l
    left_inv := twice x y l hx hy
    right_inv := twice x y l hx hy }

theorem hit (x y : V) (l : V →ₗ[R] R) (hx : l x = 1) (hy : l y = -1) :
    reflect x y l hx hy x = y := by
  change x - l x • (x - y) = y
  rw [hx,one_smul,sub_sub_cancel]

theorem stay (x y : V) (l : V →ₗ[R] R) (hx : l x = 1) (hy : l y = -1)
    (z : V) (hz : l z = 0) : reflect x y l hx hy z = z := by
  change z - l z • (x - y) = z
  rw [hz,zero_smul,sub_zero]

end Coframe
