import ShProjection

noncomputable section
open Finset Classical
namespace Sheet

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℚ V] (s : Family I V)

def price (c : I → ℚ) : ℚ :=
  2 * s.d * s.e * (∑ i, c i ^ 2) - 2 * s.e * (∑ i, c i)^2 -
    s.d * (∑ i, ∑ l, c i * c l * gram s i l)

theorem loss_pair (c : I → ℚ) (i : I) :
    s.pair (err s i) (loss s c) =
    s.d*s.e*(2*s.d*s.e*c i - 2*s.e*(∑ l, c l) -
      s.d*(∑ l, c l * gram s i l)) := by
  unfold loss
  rw [map_sum]
  have aux : ∀ l, s.pair (err s i) (c l • err s l) =
      s.d*s.e*((if i=l then 2*s.d*s.e*c i else 0) -
        2*s.e*c l - s.d*(c l * gram s i l)) := by
    intro l
    rw [map_smul,smul_eq_mul,err_err]
    by_cases h : i = l <;> simp only [h,ite_true,ite_false] <;> ring
  simp only [aux,← mul_sum,sum_sub_distrib]
  simp

theorem price_eq (c : I → ℚ) :
    s.pair (loss s c) (loss s c) = s.d*s.e*price s c := by
  conv_lhs => lhs; arg 2; unfold loss
  rw [map_sum, LinearMap.sum_apply]
  have aux : ∀ i, s.pair (c i • err s i) (loss s c) =
      s.d*s.e*(2*s.d*s.e*c i^2 - (2*s.e*(∑ l, c l))*c i -
        s.d*(∑ l, c i * c l * gram s i l)) := by
    intro i
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,loss_pair]
    simp only [mul_assoc (c i) (c _),← mul_sum]
    ring
  simp only [price,aux,← mul_sum,sum_sub_distrib]
  ring

theorem sharp_matrix (c : I → ℚ) (hc : roots s c ∈ s.hod) :
    0 ≤ price s c ∧ (price s c = 0 ↔ loss s c = 0) := by
  obtain ⟨pos,hz⟩ := loss_sign s c hc
  have d : 0 < s.d := lt_trans zero_lt_one s.dpos
  have de := mul_pos d s.epos
  rw [price_eq] at pos hz
  refine ⟨(mul_nonneg_iff_of_pos_left de).mp pos,?_,?_⟩
  · intro h
    exact hz (by rw [h,mul_zero])
  · intro h
    have eq := price_eq s c
    rw [h,map_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (ne_of_gt de)

end Sheet
