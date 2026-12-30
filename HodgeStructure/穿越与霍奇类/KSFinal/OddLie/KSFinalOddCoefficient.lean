import KSFinalOddRewire

namespace KSFinal
noncomputable section
namespace OddLie


variable {J I : Type} [Fintype J] [DecidableEq J] [DecidableEq I]
    (F : Family ℚ I (Mat J))

def component (i k : I) : Op J :=
  if i=k then 0 else
    (-(F.ν i * F.ν k) * (Fintype.card J:ℚ))⁻¹ • rankOne (F.E i * F.E k)

theorem component_flip (i k : I) : component F i k=component F k i := by
  by_cases h : i=k
  · rw [h]
  rw [component,component,ite_eq_right h,ite_eq_right (Ne.symm h),mul_comm (F.ν i),
    F.anti i k h,rankOne_neg]

theorem component_self [Nonempty J] (i k : I) (hi : i≠k) :
    component F i k (F.E i*F.E k)=F.E i*F.E k := by
  have hx : -(F.ν i * F.ν k) * (Fintype.card J:ℚ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (F.nz _) (F.nz _)))
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [component,ite_eq_right hi,LinearMap.smul_apply,rankOne_val,generator_square F i k hi,
    Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,inv_smul_smul₀ hx]

theorem component_mem (i k : I) (x : Mat J) : component F i k x∈two F := by
  rw [component]
  split
  · exact (two F).zero_mem
  next hi =>
    rw [LinearMap.smul_apply,rankOne_val]
    exact (two F).smul_mem _ ((two F).smul_mem _ ((rotations_in F _).mp le_rfl i k hi))

theorem component_trace (i k : I) (x y : Mat J) :
    Matrix.trace (component F i k x*y)=Matrix.trace (x*component F i k y) := by
  rw [component]
  split
  · simp
  rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_mul_assoc,mul_smul_comm,
    Matrix.trace_smul,Matrix.trace_smul,rankOne_self]

omit [DecidableEq I] in
theorem conjugate_double (i k : I) (hi : i≠k) (x : Mat J) :
    F.E i*F.E k*x*(F.E i*F.E k)=(-(F.ν i*F.ν k)) • F.τ i (F.τ k x) := by
  let g := F.E i*F.E k
  have hg : F.τ i (F.τ k x)*g=g*x := by
    rw [show g=F.E i*F.E k from rfl,← mul_assoc,F.shift,mul_assoc,F.shift,mul_assoc]
  change g*x*g=_
  rw [← hg,mul_assoc]
  unfold g
  rw [generator_square F i k hi,mul_smul_comm,mul_one]

theorem component_shuffle [Nonempty J] (i k : I) (x : Mat J) :
    (Fintype.card J:ℚ) • shuffleMap (component F i k) x =
      if i=k then 0 else F.τ i (F.τ k x) := by
  rw [component]
  split
  · rw [map_zero,LinearMap.zero_apply,smul_zero]
  next h =>
    have hn : (Fintype.card J:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hm := neg_ne_zero.mpr (mul_ne_zero (F.nz i) (F.nz k))
    rw [map_smul,LinearMap.smul_apply,shuffle_map,shuffle_rankOne,conjugate_double F i k h,
      smul_smul,smul_smul]
    have he : (Fintype.card J:ℚ)*((-(F.ν i*F.ν k)*(Fintype.card J:ℚ))⁻¹ *
      -(F.ν i*F.ν k))=1 := by
      calc
        _ = (-(F.ν i*F.ν k)*(Fintype.card J:ℚ))⁻¹ * (-(F.ν i*F.ν k)*(Fintype.card J:ℚ)) := by ring
        _ = 1 := inv_mul_cancel₀ (mul_ne_zero hm hn)
    rw [mul_assoc,he,one_smul]

end OddLie
end
end KSFinal
