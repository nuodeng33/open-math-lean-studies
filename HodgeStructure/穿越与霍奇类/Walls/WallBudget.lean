import WallSeries

namespace FourTests

def ax : Wall → Wall → ℤ
  | .a, .a => 6
  | .b, .a => 5
  | .c, .a => 4
  | .d, .a => 6
  | .b, _ => -1
  | .c, _ => -2
  | .d, .b => -6
  | _, _ => 0

def ay : Wall → Wall → ℤ
  | .d, .c => 5
  | .d, _ => -1
  | _, .c => 6
  | .b, .b => -3
  | .c, .b => -6
  | _, _ => 0

theorem bounded (h i : Wall) :
    -6 ≤ ax h i ∧ ax h i ≤ 6 ∧ -6 ≤ ay h i ∧ ay h i ≤ 6 := by
  cases h <;> cases i <;> decide

def payoff (h : Wall) (u v : ℤ) (i : Wall) := ax h i*u + ay h i*v

def total {H : ℤ} (w : Row H) (f : Wall → ℤ) :=
  w.a * f .a + w.b * f .b + w.c * f .c + w.d * f .d

theorem total_le {H : ℤ} (w : Row H) {f g : Wall → ℤ} (h : ∀ i, f i ≤ g i) :
    total w f ≤ total w g := by
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h _) w.ha)
      (mul_le_mul_of_nonneg_left (h _) w.hb))
      (mul_le_mul_of_nonneg_left (h _) w.hc)) (mul_le_mul_of_nonneg_left (h _) w.hd)

def target (e : ℕ) (h : Wall) (u v : ℤ) (i : Wall) := 85*(e : ℤ) + payoff h u v i

theorem readout {H : ℤ} (w : Row H) (e : ℕ) (h : Wall) (u v : ℤ) :
    total w (target e h u v) = 85*e*H + cost w h u v := by
  cases h <;> simp only [total, target, payoff, cost, A, B, ax, ay] <;>
    linarith only [congrArg (fun z : ℤ => 85*e*z) w.total,
      congrArg (fun z : ℤ => u*z) w.total, congrArg (fun z : ℤ => v*z) w.total]

theorem coord (u k : ℤ) (hk : 0 ≤ k) :
    ∃ x : ℤ, |x| = min |u| k ∧ |u-x| = |u|-|x| := by
  refine ⟨max (-k) (min u k), ?_⟩
  simp only [abs_eq_max_neg]
  omega

theorem clipped (u v k : ℤ) (hk : 0 ≤ k) :
    ∃ x y : ℤ, |x|+|y| ≤ k ∧ |u-x|+|v-y| = max 0 (|u|+|v|-k) := by
  obtain ⟨x,hx,hx'⟩ := coord u k hk
  obtain ⟨y,hy,hy'⟩ := coord v (k-|x|) (by omega)
  have := abs_nonneg u
  have := abs_nonneg v
  exact ⟨x,y,by omega,by omega⟩

theorem single_bound (w : ℤ) {a : ℤ} (ha : -6 ≤ a) (hb : a ≤ 6) :
    a*w ≤ 6*|w| := by
  rcases le_total 0 w with h|h
  · rw [abs_of_nonneg h]
    exact mul_le_mul_of_nonneg_right hb h
  · rw [abs_of_nonpos h]
    linarith only [mul_le_mul_of_nonneg_right ha (neg_nonneg.mpr h)]

theorem pay_bound (h i : Wall) (u v : ℤ) : payoff h u v i ≤ 6*(|u|+|v|) := by
  obtain ⟨h1,h2,h3,h4⟩ := bounded h i
  rw [payoff, mul_add]
  exact add_le_add (single_bound u h1 h2) (single_bound v h3 h4)

theorem shift_bound (h i : Wall) (u v x y : ℤ) :
    payoff h u v i ≤ payoff h x y i + 6*(|u-x|+|v-y|) := by
  have h0 := pay_bound h i (u-x) (v-y)
  unfold payoff at h0 ⊢
  linarith only [h0]

theorem difference_bound (a b e : ℕ) :
    |(a : ℤ)-b| ≤ (a : ℤ)+b-2*min a e-2*min b e+2*e := by
  simp only [abs_eq_max_neg]
  omega

end FourTests
