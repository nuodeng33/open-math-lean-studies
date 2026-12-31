import CubicMetric

namespace CubicReturn

theorem pairedPowers {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1) (n : ℕ) :
    (1+x)^n*(1-x)^n ≤ 1 := by
  rw [← mul_pow]
  have h0 := mul_nonneg (show 0 ≤ 1+x by linarith) (sub_nonneg.mpr hh)
  simpa only [one_pow] using pow_le_pow_left₀ h0 (show (1+x)*(1-x) ≤ 1 by nlinarith) n

theorem deficit {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : 0 < n)
    (hk : (n:ℝ)*u ≤ 1/2) :
    2*((1+u)^n-1) ≤ 4*n*u := by
  have hs : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu1 : u ≤ 1 := by nlinarith
  have hm := one_add_mul_le_pow (show -2 ≤ -u by linarith) n
  rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at hm
  have h := (mul_le_mul_of_nonneg_left hm
    (pow_nonneg (show 0 ≤ 1+u by linarith) n)).trans (pairedPowers hu hu1 n)
  have hbig := one_add_mul_le_pow (show -2 ≤ u by linarith) n
  have hy : 0 ≤ (1+u)^n - 1 := by nlinarith
  nlinarith [mul_nonneg hy (sub_nonneg.mpr hk)]

theorem tail {b e L : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) (hh : b+e ≤ 1) (hL : 0 ≤ L)
    {n : ℕ} (hn : L ≤ (n:ℝ)*e) : b^n ≤ 1/(1+L) := by
  apply (le_div_iff₀ (by linarith : 0 < 1+L)).mpr
  have hp := (show 1 + L ≤ 1 + (n:ℝ)*e by linarith).trans
    (one_add_mul_le_pow (show -2 ≤ e by linarith) n)
  have hq := pow_le_pow_left₀ hb (show b ≤ 1-e by linarith) n
  rw [mul_comm]
  exact (mul_le_mul hp hq (pow_nonneg hb _) (pow_nonneg (by linarith) n)).trans
    (pairedPowers he (by linarith) n)

theorem budget {a e L η : ℝ} (he : 0 < e) (ha : e ≤ a) (hL : 1 ≤ L)
    (hη : 0 ≤ η) (hu : 4*(1+L)^2*η ≤ e) :
    ∃ n : ℕ, 0<n ∧ (n:ℝ)*e ≤ (L+1)*a ∧ L ≤ (n:ℝ)*(e/a) ∧
      (n:ℝ)*(η/a) ≤ 1/2 ∧ 4*(n:ℝ)*(η/a) ≤ 1/(1+L) := by
  have hp : 0 < a := he.trans_le ha
  have hpos : 0 < 1+L := by linarith
  have hq : 0 < L*a/e := div_pos (mul_pos (by linarith) hp) he
  let n := ⌈L*a/e⌉₊
  have hl := (div_le_iff₀ he).mp (Nat.le_ceil (L*a/e))
  have hn : (n:ℝ) * e ≤ (L+1)*a := by
    have h1 := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hq.le) he
    rw [add_mul,div_mul_cancel₀ _ he.ne'] at h1
    unfold n
    linarith
  have hh : 4*(n:ℝ)*(η/a)*(1+L) ≤ 1 := by
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    apply (div_le_iff₀ hp).mpr
    apply le_of_mul_le_mul_right _ he
    have h1 := mul_le_mul_of_nonneg_right hn (mul_nonneg hη hpos.le)
    have h2 := mul_le_mul_of_nonneg_left hu hp.le
    linarith
  have h0 : 0 ≤ (n:ℝ)*(η/a) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hη hp.le)
  refine ⟨n,Nat.ceil_pos.mpr hq,hn,?_,?_,(le_div_iff₀ hpos).mpr hh⟩
  · rw [← mul_div_assoc]
    exact (le_div_iff₀ hp).mpr hl
  · nlinarith [mul_nonneg h0 (show 0 ≤ L by linarith)]

end CubicReturn
