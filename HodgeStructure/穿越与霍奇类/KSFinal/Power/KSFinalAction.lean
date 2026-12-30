import KSFinalThirtyTwo
import KSFinalTransfer

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}

variable [Invertible (2:K)]

def act (Q : QuadraticForm K M) (u : M) : M →ₗ[K] Module.End K (even Q) :=
  (observe Q u 1).comp (exteriorPower.oneEquiv K M).symm.toLinearMap

theorem act_val (Q : QuadraticForm K M) (u v : M) (x : even Q) :
    (act Q u v x).val = ι Q v * x.val * ι Q u := by
  have h : (exteriorPower.oneEquiv K M).symm v =
      exteriorPower.ιMulti K 1 (fun _ => v) := by
    apply (exteriorPower.oneEquiv K M).injective
    rw [LinearEquiv.apply_symm_apply,exteriorPower.oneEquiv_ιMulti]
  change (observe Q u 1 ((exteriorPower.oneEquiv K M).symm v) x).val = _
  rw [h,degree_one]

theorem act_product (Q : QuadraticForm K M) (u v w : M) (x : even Q) :
    ((act Q u v * act Q u w) x).val = Q u • ((ι Q v * ι Q w) * x.val) := by
  change (act Q u v (act Q u w x)).val = _
  rw [act_val,act_val]
  simp only [mul_assoc,ι_sq_scalar]
  rw [← Algebra.commutes (Q u) x.val, ← Algebra.smul_def,mul_smul_comm,mul_smul_comm]

theorem act_square (Q : QuadraticForm K M) (u v : M) :
    act Q u v * act Q u v = (Q u * Q v) • (1 : Module.End K (even Q)) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [act_product,ι_sq_scalar,← Algebra.smul_def, ← smul_smul]
  rfl

theorem act_anti (u v w : M) (h : Q.IsOrtho v w) :
    act Q u v * act Q u w = -(act Q u w * act Q u v) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ((act Q u v * act Q u w) x).val = -((act Q u w * act Q u v) x).val
  rw [act_product,act_product,ι_mul_ι_comm_of_isOrtho h,neg_mul,smul_neg]

def Frame.family {n : ℕ} (B : Frame Q n) (u : M) (hu : Q u ≠ 0) :
    Family K (Fin (n+1)) (Module.End K (even Q)) where
  E i := act Q u (B.b i)
  ν i := Q u * Q (B.b i)
  nz i := mul_ne_zero hu (B.norm i)
  sq _ := act_square _ _ _
  anti _ _ h := act_anti _ _ _ (B.orth h)

theorem act_word (Q : QuadraticForm K M) (u : M) (l : List M) (x : even Q) :
    ((l.map (act Q u)).prod x).val = (l.map (ι Q)).prod * x.val * (ι Q u)^l.length := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    change (act Q u v ((l.map (act Q u)).prod x)).val = _
    rw [act_val,ih]
    simp only [mul_assoc]

omit [Invertible (2:K)] in
theorem right_power (Q : QuadraticForm K M) (u : M) (j : ℕ) :
    (ι Q u)^j = Q u ^ (j/2) • rightLetter Q u j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [rightLetter]
  | one =>
    rw [pow_one,show 1/2 = (0:ℕ) from rfl, pow_zero,one_smul,rightLetter,
      ite_eq_right (by decide : ((1:ℕ):ZMod 2) ≠ 0)]
  | more j h _ =>
    have hq : rightLetter Q u (j+2) = rightLetter Q u j := by
      rw [rightLetter,rightLetter,Nat.cast_add,
        show ((2:ℕ) : ZMod 2) = 0 by decide,add_zero]
    rw [pow_add, pow_two,ι_sq_scalar,← Algebra.commutes,← Algebra.smul_def,h,hq,
      show (j+2)/2 = j/2+1 by omega,pow_succ',smul_smul]

end
end KSFinal
