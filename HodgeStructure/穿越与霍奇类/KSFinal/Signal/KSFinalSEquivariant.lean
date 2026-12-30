import KSFinalSLaw

namespace KSFinal
noncomputable section
namespace Signal
open Forms


variable {I N : Type} [Fintype N] [DecidableEq N]
   (F : Family ℚ I (Square ℚ N)) (C : (Square ℚ N)ˣ)
   (hc : C.val.transpose = -C.val)
   (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

/-- Intertwining all infinitesimal rotations on the eight unmarked axes. -/
def equivariant (j : I) : Subalgebra ℚ (Module.End ℚ (Square ℚ N)) where
  carrier := {M | ∀ i, i≠j → ∀ k, k≠j → i≠k → ∀ x,
    M (F.E i*F.E k*x-x*(F.E i*F.E k))=F.E i*F.E k*M x-M x*(F.E i*F.E k)}
  add_mem' := by
    intro P Q hp hq i hi k hk h x
    rw [LinearMap.add_apply,LinearMap.add_apply,hp i hi k hk h,hq i hi k hk h,mul_add,add_mul]
    abel
  mul_mem' := by
    intro P Q hp hq i hi k hk h x
    exact (congrArg P (hq i hi k hk h x)).trans (hp i hi k hk h (Q x))
  one_mem' := by intros i hi k hk h x; rfl
  zero_mem' := by intros i hi k hk h x; simp
  algebraMap_mem' := by
    intro c i hi k hk h x
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [LinearMap.smul_apply,one_apply_eq_self,mul_smul_comm,smul_mul_assoc,smul_sub]

include hf in
theorem background_equivariant (j : I) : F.zeroReads C hc j ≤ equivariant F j := by
  apply Algebra.adjoin_le
  intro P hP i hi k hk h x
  rcases hP with rfl|rfl|⟨z,hz,rfl|rfl⟩
  · let J := adjoint C hc
    have hj : J.ρ (F.E i*F.E k) = -(F.E i*F.E k) := by
      rw [J.reverse,hf,hf,F.anti k i h.symm]
    rw [map_sub,J.reverse _ x,J.reverse x _,hj,mul_neg,neg_mul]
    abel
  · rw [LinearMap.smulRight_apply,LinearMap.smulRight_apply,map_sub,
      show tr ℚ N (F.E i * F.E k*x) = tr ℚ N (x*(F.E i*F.E k)) from Matrix.trace_mul_comm _ _,
      sub_self,zero_smul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,sub_self]
  · have he := (F.product_criterion i k z).mpr (hz _ hi _ hk)
    change z*(F.E i*F.E k*x-x*(F.E i*F.E k))=F.E i*F.E k*(z*x)-z*x*(F.E i*F.E k)
    rw [mul_sub,← mul_assoc z (F.E i*F.E k),← he,mul_assoc _ z x,mul_assoc z x]
  · have he := (F.product_criterion i k z).mpr (hz _ hi _ hk)
    change (F.E i*F.E k*x-x*(F.E i*F.E k))*z=F.E i*F.E k*(x*z)-x*z*(F.E i*F.E k)
    rw [sub_mul,mul_assoc _ x z,mul_assoc x _ z,he,mul_assoc x z]

theorem generator_square (i k : I) (h : i≠k) :
    F.E i*F.E k*(F.E i*F.E k) = (-(F.ν i*F.ν k)) • (1:Square ℚ N) := by
  rw [← mul_assoc,mul_assoc (F.E i) (F.E k),F.anti k i h.symm,mul_neg,neg_mul,
    ← mul_assoc,F.sq,smul_mul_assoc,one_mul,smul_mul_assoc,F.sq,smul_smul,neg_smul]

theorem double_ad (i k : I) (h : i≠k) (x : Square ℚ N) :
    let g := F.E i*F.E k
    g*(g*x-x*g)-(g*x-x*g)*g =
      (2 * -(F.ν i*F.ν k)) • (x - F.τ i (F.τ k x)) := by
  let g := F.E i*F.E k
  let c := -(F.ν i*F.ν k)
  have he : g*g=c • (1:Square ℚ N) := generator_square F i k h
  have ha : F.τ i (F.τ k x)*g=g*x := by
    unfold g
    rw [← mul_assoc,F.shift,mul_assoc,F.shift,mul_assoc]
  change g*(g*x-x*g)-(g*x-x*g)*g=(2*c) • (x-F.τ i (F.τ k x))
  rw [mul_sub,sub_mul,← mul_assoc g g,he,smul_mul_assoc,one_mul,mul_assoc x g g,
    he,mul_smul_comm,mul_one,← mul_assoc g x g,← ha,mul_assoc _ g g,he,mul_smul_comm,mul_one,
    mul_smul,two_smul,smul_sub]
  abel

theorem pair_conjugation (j : I) {M : Module.End ℚ (Square ℚ N)}
    (hm : M∈equivariant F j) (i : I) (hi : i≠j) (k : I) (hk : k≠j) (x : Square ℚ N) :
    F.τ i (F.τ k (M x))=M (F.τ i (F.τ k x)) := by
  by_cases h : i=k
  · subst k;rw [F.τ_involution,F.τ_involution]
  have he := congrArg M (double_ad F i k h x)
  rw [hm i hi k hk h,hm i hi k hk h,double_ad F i k h (M x),map_smul,map_sub] at he
  have hc : 2 * -(F.ν i*F.ν k) ≠ 0 :=
    mul_ne_zero (by norm_num) (neg_ne_zero.mpr (mul_ne_zero (F.nz i) (F.nz k)))
  have hh := smul_right_injective _ hc he
  rw [sub_eq_add_neg,sub_eq_add_neg] at hh
  exact neg_inj.mp (add_left_cancel hh)

end Signal
end
end KSFinal
