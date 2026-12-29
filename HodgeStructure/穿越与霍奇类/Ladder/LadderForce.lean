import LadderScalars

noncomputable section
namespace SlopeOrders
variable {r m c μ N k f e : ℚ}

theorem span (hm : m ≠ 0) (hx : f/m < 0 ∨ 256 < f/m) (j : ℕ)
    (hj : j ≤ 256) : (j:ℚ)*m - f ≠ 0 := by
  intro h
  have h0 : f / m = (j:ℚ) := (div_eq_iff hm).mpr (sub_eq_zero.mp h).symm
  have h1 : (j:ℚ) ≤ 256 := by exact_mod_cast hj
  have h2 : (0:ℚ) ≤ (j:ℚ) := by positivity
  rcases hx with h' | h' <;> linarith

theorem allEven (hr : 0 < r) (hm : m ≠ 0) (hk : k ≠ 0) (hc : 0 < c)
    (hu : 0 < μ) (hN : 0 < N) (he : e = -N+512*k*m) (hf : f = m-1064*c*k)
    (s : 2*m*r + e*(m+1064*c*k) + f*(e-4*k*m) = 0)
    (ht : 1064*r*k*μ = 2*m*r+e*m-f*N)
    (remove : e ≠ 0 → c < μ ∧ r < N) :
    e ≠ 0 ∧ (f/m < 0 ∨ 256 < f/m) ∧
    ∀ j : ℕ, j ≤ 256 → (j:ℚ)*m-f ≠ 0 := by
  have hb := balance hm hf s
  have hn := nonzeroEntry hr hN hu he hb ht
  have h := remove hn
  have hh := twoSides hr hm hc h.1 h.2 (eliminate hk hf he hb ht) (cost hf he hb)
  exact ⟨hn,hh,span hm hh⟩

theorem positiveScale (hr : 0 < r) (hm : m ≠ 0) (hc : 0 < c)
    (hx : f/m < 0 ∨ 256 < f/m) (hf : f = m-1064*c*k) : 0 < -f/(2*k*r) := by
  rcases lt_or_gt_of_ne hm with h | h
  · rw [div_lt_iff_of_neg h,lt_div_iff_of_neg h] at hx
    rcases hx with h'|h'
    · have h1 : 0 < f := by linarith
      have h2 : k < 0 := by by_contra! hn; nlinarith
      exact div_pos_of_neg_of_neg (neg_neg_of_pos h1) (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by norm_num) h2) hr)
    · have h1 : f < 0 := by linarith
      have h2 : 0 < k := by by_contra! hn; nlinarith
      exact div_pos (neg_pos.mpr h1) (by positivity)
  · rw [div_lt_iff₀ h,lt_div_iff₀ h] at hx
    rcases hx with h'|h'
    · have h1 : f < 0 := by linarith
      have h2 : 0 < k := by by_contra! hn; nlinarith
      exact div_pos (neg_pos.mpr h1) (by positivity)
    · have h1 : 0 < f := by linarith
      have h2 : k < 0 := by by_contra! hn; nlinarith
      exact div_pos_of_neg_of_neg (neg_neg_of_pos h1) (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by norm_num) h2) hr)

end SlopeOrders
