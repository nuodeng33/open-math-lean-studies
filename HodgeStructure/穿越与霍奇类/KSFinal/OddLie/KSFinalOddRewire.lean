import KSFinalOddGrade

namespace KSFinal
noncomputable section
namespace OddLie


variable {J : Type} [Fintype J] [DecidableEq J]
abbrev Mat (J : Type) := Matrix J J ℚ
abbrev Op (J : Type) := Module.End ℚ (Mat J)


def rankOne (g : Mat J) : Op J where
  toFun x := Matrix.trace (g*x) • g
  map_add' x y := by rw [mul_add,Matrix.trace_add,add_smul]
  map_smul' c x := by rw [mul_smul_comm,Matrix.trace_smul,smul_eq_mul,smul_smul,RingHom.id_apply]

theorem rankOne_val (g x : Mat J) : rankOne g x=Matrix.trace (g*x) • g := rfl

theorem rankOne_neg (g : Mat J) : rankOne (-g) = rankOne g := by
  apply LinearMap.ext
  intro x
  rw [rankOne_val,rankOne_val,neg_mul,Matrix.trace_neg,neg_smul,smul_neg,neg_neg]

theorem rankOne_self (g x y : Mat J) :
    Matrix.trace (rankOne g x*y) = Matrix.trace (x*rankOne g y) := by
  rw [rankOne_val,rankOne_val,smul_mul_assoc,mul_smul_comm,
    Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_mul_comm x g,smul_eq_mul,
    smul_eq_mul,mul_comm]

/-- Interchange a contracted input and output index. This is a place
    permutation of a tensor in W ⊗ W* ⊗ W ⊗ W*. -/
def shuffle (M : Op J) : Op J where
  toFun x := Matrix.of fun i j => ∑ k, ∑ l, (M (Matrix.single j l 1)) i k * x k l
  map_add' x y := by
    ext i j
    simp only [Matrix.of_apply,Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    ext i j
    simp only [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem shuffle_rankOne (g x : Mat J) : shuffle (rankOne g) x=g*x*g := by
  ext i j
  change (∑ k, ∑ l, (rankOne g (Matrix.single j l 1)) i k * x k l)=_
  have he (l : J) : Matrix.trace (g*Matrix.single j l 1)=g l j := by
    rw [Matrix.trace_mul_comm,Matrix.trace_single_mul,one_smul]
  simp only [rankOne_val,he,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

def shuffleMap : Module.End ℚ (Op J) where
  toFun := shuffle
  map_add' M N := by
    apply LinearMap.ext
    intro x
    ext i j
    simp only [shuffle,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,LinearMap.add_apply,
      Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c M := by
    apply LinearMap.ext
    intro x
    ext i j
    simp only [shuffle,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,LinearMap.smul_apply,
      Matrix.smul_apply,smul_eq_mul,mul_assoc,RingHom.id_apply,Finset.mul_sum]

theorem shuffle_map (M : Op J) : shuffleMap M=shuffle M := rfl

end OddLie
end
end KSFinal
