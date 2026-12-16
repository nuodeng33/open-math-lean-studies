import ParityLive

/-! Coercivity of the physical imbalance at a reversal. Only small step
    and a strict crossing are used; no bound on the initial orbit. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

def size (U : Hidden) := U.1^2 + U.2.1^2 + U.2.2^2

theorem size_ge (U : Hidden) : ‖U‖^2 ≤ size U := by
  simp only [Prod.norm_def,Real.norm_eq_abs,size]
  rcases le_total |U.2.1| |U.2.2| with h|h
  · rw [max_eq_right h]
    rcases le_total |U.1| |U.2.2| with h'|h'
    · rw [max_eq_right h',sq_abs]; nlinarith [sq_nonneg U.1,sq_nonneg U.2.1]
    · rw [max_eq_left h',sq_abs]; nlinarith [sq_nonneg U.2.1,sq_nonneg U.2.2]
  · rw [max_eq_left h]
    rcases le_total |U.1| |U.2.1| with h'|h'
    · rw [max_eq_right h',sq_abs]; nlinarith [sq_nonneg U.1,sq_nonneg U.2.2]
    · rw [max_eq_left h',sq_abs]; nlinarith [sq_nonneg U.2.1,sq_nonneg U.2.2]

theorem gate_bound (U : Hidden) (i : Site) : |g U i| ≤ 1655 * ‖U‖ := by
  set C := ‖U‖
  have hc : 0 ≤ C := norm_nonneg _
  have h : ‖U‖ ≤ C := le_rfl
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at h
  have h1 := mul_le_mul h.2.1 (show (p i:ℝ) ≤ 827 by exact_mod_cast (encoded i).1)
    (Nat.cast_nonneg _) hc
  have h2 := mul_le_mul h.2.2 (show (c i:ℝ) ≤ 827 by exact_mod_cast (encoded i).2.2.1)
    (Nat.cast_nonneg _) hc
  simp only [g,gate,x]
  apply le_trans (abs_add_le _ _)
  apply le_trans (add_le_add_right (abs_add_le _ _) _)
  rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
  linarith [h.1]

theorem tiny (η : ℝ) (he : η ≤ ηA) : η*1655 ≤ 1/4 := by unfold ηA at he; linarith

theorem coercive {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) (S : State)
    (hr : 0 < a (update L eps η S) ↔ ¬ 0 < a S) :
    ‖u S‖^2/2 ≤ imbalance S := by
  have hi : |a S| ≤ ‖u S‖/4 := by
    apply (crossing_estimate hr).trans
    rcases (norm_nonneg (u S)).eq_or_lt with h|h
    · have hu := norm_eq_zero.mp h.symm
      have ha : a (update L eps η S) = a S := by
        rw [read_step]
        simp [hu,g,gate]
      rw [ha,sub_self,abs_zero,hu,norm_zero];norm_num
    · apply (read_increment he (by positivity : 0 < 1655*‖u S‖) (gate_bound (u S))).1.trans
      linarith [mul_le_mul_of_nonneg_right (tiny η he') h.le]
  have h := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at h
  change _ ≤ size (u S) - (a S)^2
  linarith [size_ge (u S),sq_nonneg ‖u S‖]

theorem axis_bound {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) (S : State)
    (f : Site → ℝ) (hf : ∀ i, |f i| ≤ 1655) :
    |η*a S*∑ i ∈ live L (u S), flow S i * f i| ≤ |a S|/4 := by
  have hi : |∑ i ∈ live L (u S), flow S i * f i| ≤ 1655 := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans (b:=∑ i ∈ live L (u S), Mixed.residual eps S i * 1655)
    · apply sum_le_sum
      intro i _
      rw [abs_mul,abs_flow]
      exact mul_le_mul_of_nonneg_left (hf i)
        (res_pos input.2.2.1 input.2.2.2.1.le S i).le
    · rw [← sum_mul]
      exact mul_le_of_le_one_left (by norm_num)
        (res_mass (by decide : 0 < L) input.2.2.1 input.2.2.2.1.le S (u S))
  rw [abs_mul,abs_mul,abs_of_pos he]
  apply le_trans (mul_le_mul_of_nonneg_left hi (mul_nonneg he.le (abs_nonneg _)))
  linarith [mul_le_mul_of_nonneg_right (tiny η he') (abs_nonneg (a S))]

theorem flip_loss {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) (S : State)
    (hr : 0 < a (update L eps η S) ↔ ¬ 0 < a S) :
    imbalance (update L eps η S) + (a S)^2/2 ≤ imbalance S := by
  let V := update L eps η S
  have hh (x y : ℝ) (h : |x-y| ≤ |a S|/4) :
      (x-y)^2 ≤ (a S)^2/16 := by
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,div_pow,sq_abs] at h'
    norm_num at h'
    exact h'
  have h0 : |(u V).1 - (u S).1| ≤ |a S|/4 := by
    have hg := axis_bound he he' S (fun _ => 1) (by intro _; norm_num)
    simp only [mul_one] at hg
    change |(u S).1+η*a S*(∑ i ∈ live L (u S), flow S i)-(u S).1| ≤ _
    rwa [add_sub_cancel_left]
  have h1 : |(u V).2.1 - (u S).2.1| ≤ |a S|/4 := by
    change |(u S).2.1+η*a S*(∑ i ∈ live L (u S), flow S i * (p i:ℝ))-(u S).2.1| ≤ _
    rw [add_sub_cancel_left]
    apply axis_bound he he' S
    intro i
    rw [Nat.abs_cast]
    exact_mod_cast (encoded i).1.trans (by decide : L ≤ 1655)
  have h2 : |(u V).2.2 - (u S).2.2| ≤ |a S|/4 := by
    change |(u S).2.2+η*a S*(∑ i ∈ live L (u S), flow S i * (c i:ℝ))-(u S).2.2| ≤ _
    rw [add_sub_cancel_left]
    apply axis_bound he he' S
    intro i
    rw [Nat.abs_cast]
    exact_mod_cast (encoded i).2.2.1.trans (by decide : L ≤ 1655)
  have ha := pow_le_pow_left₀ (abs_nonneg _) (crossing_estimate hr) 2
  rw [sq_abs,sq_abs] at ha
  have hc := cancellation η S
  change imbalance V + _ ≤ _
  change (a S)^2 ≤ (a V - a S)^2 at ha
  rw [show update L eps η S = V from rfl] at hc
  unfold imbalance
  linarith [hh _ _ h0, hh _ _ h1, hh _ _ h2,sq_nonneg (a S)]

end MAIS.CoinLine.Parity
