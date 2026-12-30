import KSFinalLFrame

namespace KSFinal
noncomputable section
namespace Low
open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget Forms KSClifford KSClifford.System

variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


namespace Adapted
variable {F : FamilyData K d} (Q : Adapted F)


def assemble : (Pair8 → ℚ) →ₗ[ℚ] Vec8 where
  toFun u := ∑ i, u i • Q.vec i
  map_add' u v := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' t u := by
    simp only [Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,RingHom.id_apply]

def scan (v : Vec8) := fun i => B d v (Q.vec i) / Q.w i

theorem scan_assemble (u : Pair8 → ℚ) : Q.scan (Q.assemble u) = u := by
  funext i
  change B d (∑ j, u j • Q.vec j) (Q.vec i) / Q.w i = _
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Q.orthogonal,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact mul_div_cancel_right₀ _ (Q.w_ne i)

theorem resolve (v : Vec8) : ∑ i, Q.scan v i • Q.vec i = v := by
  have hf : Module.finrank ℚ (Pair8 → ℚ) = Module.finrank ℚ Vec8 := by
    simp [Pair8,V4,Vec8]
  have hi : Function.Injective Q.assemble := Function.LeftInverse.injective Q.scan_assemble
  obtain ⟨u,rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).mp hi v
  rw [Q.scan_assemble]
  rfl

theorem coefficients (k : Fin 8) (i : Pair8) :
    Q.scan (axis ℚ k) i = nuV d k * Q.vec i k / Q.w i := by
  rw [scan,B_axis]

theorem diagonal (hd : d ≠ 0) (k l : Fin 8) :
    ∑ i, (Q.w i)⁻¹ * (Q.vec i k * Q.vec i l) =
      if k=l then (nuV d k)⁻¹ else 0 := by
  apply mul_left_cancel₀ (nuV_ne hd k)
  have ht := congrFun (Q.resolve (axis ℚ k)) l
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Q.coefficients] at ht
  rw [Finset.mul_sum]
  conv_rhs =>
    rw [mul_ite,mul_inv_cancel₀ (nuV_ne hd k),mul_zero]
  have he : axis ℚ k l = if k=l then 1 else 0 := by simp [axis,Pi.single_apply,eq_comm]
  rw [← he,← ht]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem real_axis (k : Fin 8) :
    ∑ i, ((nuV d k:ℝ) * (Q.vec i k:ℝ) / (Q.w i:ℝ)) • cast8 (Q.vec i) = axis ℝ k := by
  funext l
  have ht := congrFun (Q.resolve (axis ℚ k)) l
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Q.coefficients] at ht
  have hh := congrArg (fun q : ℚ => (q:ℝ)) ht
  simp only [Rat.cast_sum,Rat.cast_mul,Rat.cast_div] at hh
  rw [show axis ℝ k l = (axis ℚ k l:ℝ) by by_cases h : l=k <;> simp [axis,h]]
  exact hh

theorem real_resolution (x : Real8) :
    ∑ i, (vDot ℝ d x (cast8 (Q.vec i)) / (Q.w i:ℝ)) • cast8 (Q.vec i) = x := by
  simp only [← dot_actual,Finset.sum_div,Finset.sum_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [← decompose8 x]
  apply Finset.sum_congr rfl
  intro k _
  conv_rhs => rw [← Q.real_axis k,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul]
  congr 1
  unfold cast8
  ring

theorem actual_X (i : I) :
    ∑ j, (vDot ℝ d (F.x i) (cast8 (Q.moving.x j)) / (Q.moving.w j:ℝ)) •
      cast8 (Q.moving.x j) = F.x i := by
  have h := Q.real_resolution (F.x i)
  rw [Fintype.sum_sum_type] at h
  have hp (k : V4) : vDot ℝ d (F.x i) (cast8 (Q.vec (.inl k)))=0 :=
    (ker_perp F (Q.kernel k) i).1
  simp only [hp,zero_div,zero_smul,Finset.sum_const_zero,zero_add] at h
  exact h

theorem actual_Y (i : I) :
    ∑ j, (vDot ℝ d (F.y i) (cast8 (Q.moving.x j)) / (Q.moving.w j:ℝ)) •
      cast8 (Q.moving.x j) = F.y i := by
  have h := Q.real_resolution (F.y i)
  rw [Fintype.sum_sum_type] at h
  have hp (k : V4) : vDot ℝ d (F.y i) (cast8 (Q.vec (.inl k)))=0 :=
    (ker_perp F (Q.kernel k) i).2
  simp only [hp,zero_div,zero_smul,Finset.sum_const_zero,zero_add] at h
  exact h

end Adapted

end Low
end
end KSFinal
