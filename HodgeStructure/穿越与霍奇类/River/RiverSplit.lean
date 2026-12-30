import RiverTrace

namespace FieldShape
open Matrix
noncomputable section
variable {ι : Type} [Fintype ι]

theorem moved_skew (c : Box ι) {f d : Box ι} (hf : fᵀ = f) (hd : dᵀ = -d) (hc : f*d=d*f) :
    (cᵀ*f*d*c)ᵀ = -(cᵀ*f*d*c) := by
  rw [transpose_mul,transpose_mul,transpose_mul,hf,hd,transpose_transpose]
  simp only [neg_mul,mul_neg,mul_assoc]
  rw [←mul_assoc d f,←hc,mul_assoc]

theorem cross_left (c : Box ι) {f d g : Box ι}
    (hf : fᵀ = f) (hd : dᵀ = -d) (hc : f*d=d*f) (hg : gᵀ = g) :
    trace ((f*c)ᵀ * (d*(c*g))) = 0 := by
  rw [transpose_mul,hf,←mul_assoc,←mul_assoc,trace_mul_comm]
  exact pair_trace hg (moved_skew c hf hd hc)

theorem cross_right (c : Box ι) {f d g : Box ι}
    (hf : fᵀ = f) (hd : dᵀ = -d) (hc : f*d=d*f) (hg : gᵀ = g) :
    trace ((c*f)ᵀ * (g*c*d)) = 0 := by
  rw [transpose_mul,hf,mul_assoc,trace_mul_comm f,←mul_assoc,←mul_assoc,mul_assoc _ d,
    ←hc]
  apply pair_trace
  · simp [hg,mul_assoc]
  · rw [transpose_mul,hf,hd,neg_mul,hc]

theorem invariant_split (c : Box ι) {f d g e : Box ι}
    (hf : fᵀ = f) (hd : dᵀ = -d) (hc : f*d=d*f)
    (hg : gᵀ = g) (he : eᵀ = -e) (hj : g*e=e*g)
    (p : ℚ) (hp : p ≠ 0)
    (h : p • (f*c - c*g) + f*c*e + d*(c*g) = 0) :
    f*c = c*g ∧ f*c*e = -(d*(c*g)) := by
  have hh := congrArg (fun x => trace ((f*c-c*g)ᵀ*x)) h
  simp only [mul_add,Matrix.trace_add,mul_smul_comm,Matrix.trace_smul,mul_zero,
    Matrix.trace_zero] at hh
  have h1 : trace ((f*c-c*g)ᵀ*(f*c*e)) = 0 := by
    rw [transpose_sub,sub_mul,trace_sub,self_right _ he,cross_right c hg he hj hf,sub_zero]
  have h2 : trace ((f*c-c*g)ᵀ*(d*(c*g))) = 0 := by
    rw [transpose_sub,sub_mul,trace_sub,cross_left c hf hd hc hg,self_left _ hd,sub_zero]
  rw [h1,h2,add_zero,add_zero,smul_eq_mul] at hh
  have ham := square_zero ((mul_eq_zero.mp hh).resolve_left hp)
  have haw := sub_eq_zero.mp ham
  rw [ham,smul_zero,zero_add] at h
  exact ⟨haw,eq_neg_of_add_eq_zero_left h⟩

end
end FieldShape
