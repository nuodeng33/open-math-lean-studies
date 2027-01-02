module

public import LogRank.IrisGapPacket

/-! An absolute upper bound for a first derivative, including the zero-particle term. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {I : Type} [Fintype I] {d n : ℕ}
    {A B S : Matrix I I ℝ} {c b ε : ℝ}

open Mica

theorem marked_en (v : I → ℝ) (x : Tape I (n+1) → ℝ) :
    en (marked v x) ≤ en v * en x := by
  rw [en_sum, en_sum x, Match.sum_cons, sum_comm (f := fun i y => x (Match.cons i y)^2),
    Finset.mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← en_sum]
  exact Angle.cs v (fun i => x (Match.cons i y))

private theorem marked_term (hc : 1 ≤ c) (hn : n+1 ≤ d)
    (p : Packet I) (v : I → ℝ) :
    energy (c • (1 : Matrix I I ℝ)) (marked v (p.form n)) / (n.factorial:ℝ) ≤
      (d * c^d * en v) * (2^(n+1) * en (p.form n) / ((n+1).factorial:ℝ)) := by
  have hz : 0 ≤ c := zero_le_one.trans hc
  have h := energy_cap ((PosSemidef.one (n := I) (R := ℝ)).smul hz) hz
    (by rw [sub_self]; exact PosSemidef.zero) (marked v (p.form n))
  rw [← mul_div_assoc,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_right h (by positivity)).trans
  calc
    _ ≤ c^d * (en v * en (p.form n)) * (d:ℝ) := by
      exact mul_le_mul
        (mul_le_mul (pow_le_pow_right₀ hc (by omega)) (marked_en v (p.form n))
          (en_nn _) (by positivity)) (by exact_mod_cast hn) (by positivity)
        (mul_nonneg (by positivity) (mul_nonneg (en_nn v) (en_nn (p.form n))))
    _ = d * c^d * en v * (1 * en (p.form n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (en_nn _))
      (mul_nonneg (by positivity) (en_nn _))

theorem response_upper (hc : 1 ≤ c) (p : Packet I) (d : ℕ) (v : I → ℝ) :
    response d p (c • (1 : Matrix I I ℝ)) v ≤
      d * c^d * en v * upper d 0 p := by
  rw [response,upper,zero_add,Finset.mul_sum]
  exact sum_le_sum fun _ hi => marked_term hc (mem_range.mp hi) p v

end LogRank.Iris
