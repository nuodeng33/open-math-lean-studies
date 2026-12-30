import KSFinalCrForward

namespace KSFinal
noncomputable section
namespace Criterion
open Forms

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
    (F : FamilyData K d)



def joint : Subalgebra ℚ QMat where
  carrier := {z | ∀ i, intertwines ℝ d (F.x i) (F.y i) z.transpose}
  zero_mem' := by
    intro i
    rw [intertwines,Matrix.transpose_zero,map_zero,mul_zero,zero_mul]
  one_mem' := by
    intro i
    rw [intertwines,Matrix.transpose_one,map_one,mul_one,one_mul]
  add_mem' := by
    intro z w hz hw i
    have h₁ := hz i
    have h₂ := hw i
    unfold intertwines at h₁ h₂ ⊢
    rw [Matrix.transpose_add,map_add,mul_add,add_mul,h₁,h₂]
  mul_mem' := by
    intro z w hz hw i
    have h₁ := hz i
    have h₂ := hw i
    unfold intertwines at h₁ h₂ ⊢
    rw [Matrix.transpose_mul,map_mul,← mul_assoc,h₂,mul_assoc,h₁,mul_assoc]
  algebraMap_mem' := by
    intro c i
    rw [intertwines,Algebra.algebraMap_eq_smul_one,Matrix.transpose_smul,Matrix.transpose_one,
      change_smul,map_one,mul_smul_comm,smul_mul_assoc,one_mul,mul_one]

def horizontal (A : QMat) := ∀ i, KSClifford.System.D₂
    (periodV ℝ d (F.x i) (F.y i)) (base ℝ A) = 0

theorem joint_iff (z : QMat) : z∈joint F ↔ horizontal F (z.transpose * actual.χ) := by
  constructor
  · intro h i
    exact (tensor_two_iff _ _).mp ((pair_intertwines (F.orthogonal i) _).mpr (h i))
  · intro h i
    exact (pair_intertwines (F.orthogonal i) _).mp ((tensor_two_iff _ _).mpr (h i))

theorem horizontal_rev {A : QMat} (h : horizontal F A) : horizontal F (-A.transpose) := by
  intro i
  have hm := congrArg Matrix.transpose (h i)
  rw [KSClifford.System.D₂,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.transpose_zero] at hm
  rw [KSClifford.System.D₂,map_neg,change_transpose,mul_neg,neg_mul,← neg_add,
    add_comm,hm,neg_zero]

theorem adj_product (z : QMat) :
    ((adjoint Actual.χ Actual.skew).ρ z).transpose * actual.χ =
      -(z.transpose*actual.χ).transpose := by
  rw [adjoint_val,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
    inv_skew Actual.χ Actual.skew,Actual.skew,neg_mul,mul_neg,mul_neg,neg_neg]
  change actual.χ * (z * actual.dual) * actual.χ = _
  rw [mul_assoc,mul_assoc,actual.inverse',mul_one,Matrix.transpose_mul,
    Matrix.transpose_transpose,actual.skew,neg_mul,neg_neg]

theorem joint_invariant : invariant Actual.χ Actual.skew (joint F) := by
  intro z hz
  rw [joint_iff,adj_product]
  exact horizontal_rev F ((joint_iff F _).mp hz)

theorem allowed_iff [Nonempty I] (P : QMat) :
    allowed Actual.χ Actual.skew (joint F) P ↔
      ∀ i, typeTwo d (F.x i) (F.y i) P := by
  constructor
  · rintro ⟨z,hz,he,rfl⟩ i
    have hp := (adjoint_fixed _ _ _).mp he
    refine ⟨skew_axis _ _ _ he,?_⟩
    rw [← hp]
    exact (joint_iff F z).mp hz i
  · intro h
    obtain ⟨j⟩ := ‹Nonempty I›
    obtain ⟨z,_,ha,hb⟩ := split_two (F.orthogonal j) _ (h j)
    refine ⟨z,?_,(adjoint_fixed _ _ _).mpr ha,hb⟩
    rw [joint_iff,ha]
    exact fun i => hb ▸ (h i).2

theorem products_eq [Nonempty I] :
    products Actual.χ Actual.skew (joint F) = F.products := by
  unfold products FamilyData.products
  simp only [allowed_iff F]
  rfl

theorem maps_eq : free Actual.χ Actual.skew (joint F) = F.maps := rfl

theorem arbitrary [Nonempty I] {p : Packet} (hp : Alt p) :
    read p ∈ F.maps ↔ p∈F.products := by
  rw [← maps_eq F,← products_eq F]
  exact (split_law _ _ _ (joint_invariant F) p hp).2.1

end Criterion
end
end KSFinal
