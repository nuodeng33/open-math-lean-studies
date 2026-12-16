import ParityLarge

/-! A direct algebraic energy identity with no smoothness hypothesis. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

def imbalance (S : State) :=
  (u S).1^2 + (u S).2.1^2 + (u S).2.2^2 - (a S)^2

theorem cancellation (η : ℝ) (S : State) :
    (u S).1 * ((u (update L eps η S)).1 - (u S).1) +
    (u S).2.1 * ((u (update L eps η S)).2.1 - (u S).2.1) +
    (u S).2.2 * ((u (update L eps η S)).2.2 - (u S).2.2) =
    a S * (a (update L eps η S) - a S) := by
  let I := live L (u S)
  let D0 := ∑ i ∈ I, flow S i
  let D1 := ∑ i ∈ I, flow S i * (p i:ℝ)
  let D2 := ∑ i ∈ I, flow S i * (c i:ℝ)
  have he : (∑ i ∈ I, flow S i * g (u S) i) =
      (u S).1*D0 + (u S).2.1*D1 + (u S).2.2*D2 := by
    unfold D0 D1 D2
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [g,gate,x]
    ring
  change (u S).1 * ((u S).1 + η*a S*D0 - (u S).1) +
    (u S).2.1 * ((u S).2.1 + η*a S*D1 - (u S).2.1) +
    (u S).2.2 * ((u S).2.2 + η*a S*D2 - (u S).2.2) =
    a S * (a S + η*(∑ i ∈ I, flow S i * g (u S) i) - a S)
  rw [he]
  ring

private theorem sq_of_abs {x y : ℝ} (h : |x| ≤ y) : x^2 ≤ y^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2

theorem imbalance_step {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion η Y)
    (ha : ∀ n, 0 < a (Y n)) (n : ℕ) :
    imbalance (Y (n+1)) - imbalance (Y n) ≤
      1400000 * (ts Y (n+1) - ts Y n)^2 := by
  have hx := sq_of_abs (coord_control he hy ha n)
  have hp := sq_of_abs (price_control he hy ha n)
  have hc : ((u (Y (n+1))).2.2 - (u (Y n)).2.2)^2 ≤
      (828 * (ts Y (n+1) - ts Y n))^2 := by
    apply sq_of_abs
    have h := abs_le.mp (price_control he hy ha n)
    have ht := increasing_sep he hy ha (Nat.le_succ n)
    unfold ts sep at *
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hh := cancellation η (Y n)
  rw [← hy] at hh
  unfold imbalance
  linarith [sq_nonneg (a (Y (n+1)) - a (Y n)), sq_nonneg (ts Y (n+1) - ts Y n)]

theorem read_lower {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) {Y : ℕ → State}
    (hy : motion η Y) (ha : ∀ n, 0 < a (Y n)) (ht : Tendsto (ts Y) atTop atTop) :
    ∀ᶠ n in atTop, ts Y n / 2 ≤ a (Y n) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (small_sep_step he he' hy ha ht)
  have hI (n : ℕ) (hn : k ≤ n) :
      imbalance (Y n) ≤ imbalance (Y k) + (ts Y n)^2/8 := by
    induction n,hn using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ n hn ih =>
      have hpos := increasing_sep he hy ha (Nat.le_succ n)
      have hd := mul_le_mul_of_nonneg_right (hk n hn) (sub_nonneg.mpr hpos)
      linarith [imbalance_step he hy ha n,sq_nonneg (ts Y (n+1)-ts Y n)]
  filter_upwards [eventually_ge_atTop k,ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (8 * imbalance (Y k)))] with n hn h1 h2
  have hi : imbalance (Y n) ≤ (ts Y n)^2/4 := by nlinarith [hI n hn]
  have hs : (ts Y n)^2/2 ≤ imbalance (Y n) + (a (Y n))^2 := by
    unfold imbalance ts sep
    linarith [sq_nonneg (u (Y n)).1,sq_nonneg ((u (Y n)).2.1 + (u (Y n)).2.2)]
  by_contra! hh
  nlinarith [ha n]

end MAIS.CoinLine.Parity
