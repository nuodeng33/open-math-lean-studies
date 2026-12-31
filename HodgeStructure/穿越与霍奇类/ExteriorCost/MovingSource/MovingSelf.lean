import MovingBlock
import MovingCircle

noncomputable section

namespace MovingSource

open Module Filter Topology

variable {I N : Type*} [DecidableEq I]

def ray (i : I) (u v : N → ℂ) : Blocks I N :=
  fun j => if i=j then Matrix.vecMulVec u (star v) else 0

theorem ray_star (i : I) (u : N → ℂ) :
    star (ray i u u) = ray i u u := by
  funext j
  simp only [Pi.star_apply,ray]
  split <;> simp [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_vecMulVec]

variable [Fintype N]

def lengthSq (u : N → ℂ) := ∑ n, star (u n)*u n

theorem real_sq (u : N → ℂ) : star (lengthSq u)=lengthSq u := by
  simp [lengthSq,mul_comm]

theorem ray_sq (i : I) (u : N → ℂ) :
    ray i u u*ray i u u = lengthSq u • ray i u u := by
  funext j
  simp only [Pi.mul_apply,Pi.smul_apply,ray]
  split
  · rw [Matrix.vecMulVec_mul_vecMulVec]
    ext a b
    simp [lengthSq,dotProduct]
  · simp

variable [DecidableEq N]

theorem phase (i : I) (u : N → ℂ) (t : ℂ)
    (ht : star t+t+star t*t*lengthSq u=0) :
    star ((1:Blocks I N)+t • ray i u u) * (1+t • ray i u u)=1 := by
  rw [star_add,star_one,star_smul,ray_star,add_mul,one_mul,mul_add,mul_one,
    smul_mul_assoc,mul_smul_comm,ray_sq,smul_smul,smul_smul,
    add_assoc,add_comm (t • _),add_right_comm (star t • _),←add_smul,
    ←add_smul,ht,zero_smul,add_zero]

theorem twist (g : Blocks I N) (hg : star g*g=1) (i : I) (u : N → ℂ) (t : ℂ)
    (ht : star t+t+star t*t*lengthSq u=0) :
    star (g+t • (ray i u u*g)) * (g+t • (ray i u u*g))=1 := by
  have eq : g+t • (ray i u u*g)=(1+t • ray i u u)*g := by
    rw [add_mul,one_mul,smul_mul_assoc]
  rw [eq,star_mul,mul_assoc,← mul_assoc (star (_+_)),phase i u t ht,one_mul,hg]

end MovingSource
