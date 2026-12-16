import ParitySecant

/-! A strict interior curvature window implies eventual alternation,
    independently of all mask changes, including motion over ties. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

theorem grad0_increment {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) (S : State) :
    |grad0 (update L eps η S) - grad0 S| ≤ |a S|/2 := by
  rw [grad0,grad0,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (b:=∑ i : Site, weight eps i * (|a S|/2))
  · apply sum_le_sum
    intro i _
    have hw := weight_pos input.2.2.1 input.2.2.2.1.le i
    unfold xlinear
    rw [←mul_sub,abs_mul,abs_mul,abs_label,mul_one,abs_of_pos (by positivity : 0 < weight eps i/2)]
    exact (mul_le_mul_of_nonneg_left ((clamp_close _ _).trans (step_cap he he' S i))
      (by positivity : 0 ≤ weight eps i/2)).trans (by linarith)
  · rw [←sum_mul,total_weight (by decide : 0 < L),one_mul]

theorem two_step {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) {Y : ℕ → State}
    (hy : motion η Y) (n : ℕ) :
    |a (Y (n+2)) - ((2-curvature η (Y (n+1))) * a (Y (n+1)) +
      (curvature η (Y n)-1) * a (Y n))| ≤ η * (|a (Y n)|/2) := by
  have eq (k : ℕ) : a (Y (k+1)) = (1-curvature η (Y k))*a (Y k) + η*grad0 (Y k) := by
    rw [hy k,secant_step]
  have hd := grad0_increment he he' (Y n)
  rw [←hy n] at hd
  rw [show a (Y (n+2)) - ((2-curvature η (Y (n+1))) * a (Y (n+1)) +
      (curvature η (Y n)-1) * a (Y n)) = η * (grad0 (Y (n+1)) - grad0 (Y n)) by
        linarith [eq (n+1),eq n], abs_mul,abs_of_pos he]
  exact mul_le_mul_of_nonneg_left hd he.le

private theorem persist {x y z p q η : ℝ} (h : |z - (p*y+q*x)| ≤ η * (|x|/2)) 
    (hp : 0 ≤ p) (hq : η/2 < q) (hx : x ≠ 0)
    (hy : 0 < y ↔ 0 < x) : 0 < z ↔ 0 < y := by
  rcases lt_or_gt_of_ne hx with hx|hx
  · have hn := mt hy.mp hx.not_gt
    rw [abs_le,abs_of_neg hx] at h
    exact iff_of_false (by linarith [mul_lt_mul_of_neg_right hq hx, mul_nonpos_of_nonneg_of_nonpos hp (le_of_not_gt hn)]) hn
  · have hn := hy.mpr hx
    rw [abs_le,abs_of_pos hx] at h
    exact iff_of_true (by linarith [mul_lt_mul_of_pos_right hq hx, mul_nonneg hp hn.le]) hn

theorem alternates_of_window {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) {Y : ℕ → State}
    (hy : motion η Y) (ha : ∀ n, a (Y n) ≠ 0) (hr : Reverses Y)
    (hw : ∀ᶠ n in atTop, 1+η/2 < curvature η (Y n) ∧ curvature η (Y n) ≤ 2) :
    Alternates Y := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp hw
  filter_upwards [eventually_ge_atTop k] with n hn
  by_contra h
  have h0 : 0 < a (Y (n+1)) ↔ 0 < a (Y n) := by tauto
  have hi (m : ℕ) (hm : n ≤ m) : 0 < a (Y (m+1)) ↔ 0 < a (Y m) := by
    induction m,hm using Nat.le_induction with
    | base => exact h0
    | succ m hm ih =>
      have hp := (hk (m+1) ((hn.trans hm).trans (Nat.le_succ _))).2
      have hq := (hk m (hn.trans hm)).1
      exact persist (two_step he he' hy m) (sub_nonneg.mpr hp) (by linarith) (ha m) ih
  obtain ⟨m,hm,hf⟩ := hr n
  have ht := hi m hm
  tauto

theorem alternates_of_limit {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) {Y : ℕ → State}
    (hy : motion η Y) (ha : ∀ n, a (Y n) ≠ 0) (hr : Reverses Y)
    (hz : Tendsto (fun n => a (Y n)) atTop (𝓝 0)) {U : Hidden}
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    (hl : 1+η/2 < limitQ η U) (hh : limitQ η U < 2) : Alternates Y := by
  have h := curvature_limit η hz hu
  exact alternates_of_window he he' hy ha hr
    ((h.eventually (lt_mem_nhds hl)).and (h.eventually (ge_mem_nhds hh)))

end MAIS.CoinLine.Parity
