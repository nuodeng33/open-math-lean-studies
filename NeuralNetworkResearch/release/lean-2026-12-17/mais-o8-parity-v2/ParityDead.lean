import ParityReversal

/-! Two consecutive reversals cannot occur if the hidden gates are all
    small on both steps. This avoids assuming an endpoint curvature bound. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

theorem scalar_error (x : ℝ) : |1/(1+exp x) - 1/2| ≤ |x| := by
  have hp : 0 < 1+exp x := by positivity
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hp]
    rcases le_total x 0 with hx|hx
    · rw [abs_of_nonpos hx]
      linarith [exp_le_one_iff.mpr hx,mul_nonpos_of_nonpos_of_nonneg hx (exp_pos x).le]
    · rw [abs_of_nonneg hx]
      have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
      rw [exp_neg,inv_mul_cancel₀ (exp_pos x).ne'] at h
      linarith [one_le_exp hx]
  · rw [sub_le_iff_le_add,div_le_iff₀ hp]
    rcases le_total x 0 with hx|hx
    · rw [abs_of_nonpos hx]
      linarith [add_one_le_exp x,mul_nonpos_of_nonpos_of_nonneg hx (exp_pos x).le]
    · rw [abs_of_nonneg hx]
      linarith [one_le_exp hx,mul_nonneg hx (exp_pos x).le]

def xread (S : State) (i : Site) := Mixed.residual eps S i * label i * max (g (u S) i) 0
def xlinear (S : State) (i : Site) := weight eps i / 2 * label i * max (g (u S) i) 0

theorem abs_label (i : Site) : |label i| = 1 := by unfold label; split <;> norm_num

theorem xread_error {S : State} {i : Site} (h : g (u S) i ≤ 1) :
    |xread S i - xlinear S i| ≤ weight eps i * |a S| := by
  have hw := weight_pos input.2.2.1 input.2.2.2.1.le i
  let z := label i * f S (x i)
  let b := max (g (u S) i) 0
  have hb : 0 ≤ b := le_max_right _ _
  have hb' : b ≤ 1 := max_le h zero_le_one
  have hz : |z| ≤ |a S| := by
    rw [show z = label i * (a S * b) by unfold z; rw [f,Fin.sum_univ_one];rfl,
      abs_mul,abs_label,one_mul,abs_mul,abs_of_nonneg hb]
    exact mul_le_of_le_one_right (abs_nonneg _) hb'
  have he : xread S i - xlinear S i =
      weight eps i * (1/(1+exp z)-1/2) * label i * b := by
    unfold xread xlinear Mixed.residual z b
    ring
  rw [he,abs_mul,abs_mul,abs_mul,abs_label,abs_of_pos hw,abs_of_nonneg hb,mul_one]
  exact (mul_le_of_le_one_right (mul_nonneg hw.le (abs_nonneg _)) hb').trans
    (mul_le_mul_of_nonneg_left ((scalar_error _).trans hz) hw.le)

theorem ip_cap (i j : Site) : |ip (x i) (x j)| ≤ 2000000 := by
  rw [abs_of_pos (x_ip_pos i j)]
  have hp (i : Site) : (p i:ℝ) ≤ 827 := by exact_mod_cast (encoded i).1
  have hc (i : Site) : (c i:ℝ) ≤ 827 := by exact_mod_cast (encoded i).2.2.1
  simp only [ip,x]
  linarith [mul_le_mul (hp i) (hp j) (Nat.cast_nonneg _) (by norm_num),
    mul_le_mul (hc i) (hc j) (Nat.cast_nonneg _) (by norm_num)]

theorem step_cap {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) (S : State) (i : Site) :
    |g (u (update L eps η S)) i - g (u S) i| ≤ |a S| := by
  have hs : |∑ j ∈ live L (u S), flow S j * ip (x j) (x i)| ≤ 2000000 := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans (b:=∑ j ∈ live L (u S), Mixed.residual eps S j * 2000000)
    · apply sum_le_sum
      intro j _
      rw [abs_mul,abs_flow]
      exact mul_le_mul_of_nonneg_left (ip_cap j i)
        (res_pos input.2.2.1 input.2.2.2.1.le S j).le
    · rw [← sum_mul]
      exact mul_le_of_le_one_left (by norm_num)
        (res_mass (by decide : 0 < L) input.2.2.1 input.2.2.2.1.le S (u S))
  unfold g u
  rw [full_gate,add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos he]
  apply le_trans (mul_le_mul_of_nonneg_left hs (mul_nonneg he.le (abs_nonneg (a S))))
  have h : η * 2000000 ≤ 1 := by unfold ηA at he';linarith
  rw [mul_right_comm η]
  exact mul_le_of_le_one_left (abs_nonneg _) h

end MAIS.CoinLine.Parity
