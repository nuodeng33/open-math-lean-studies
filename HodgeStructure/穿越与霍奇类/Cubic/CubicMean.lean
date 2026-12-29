import CubicTotal

namespace CubicBlocks

theorem triple {a b c : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27*a*b*c ≤ (a+b+c)^3 := by
  have h1 : 0 ≤ (a+b+c)*((a-b)^2+(a-c)^2+(b-c)^2) := by
    exact mul_nonneg (by omega) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  linarith [mul_nonneg ha (sq_nonneg (b-c)),mul_nonneg hb (sq_nonneg (a-c)),
    mul_nonneg hc (sq_nonneg (a-b))]

theorem sixMean {a b c d e f t : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (bound : (a+b)+(c+d)+(e+f) ≤ 6*t) :
    a*b*(c*d)*(e*f) ≤ t^6 := by
  have p1 : 4*(a*b) ≤ (a+b)^2 := by nlinarith [sq_nonneg (a-b)]
  have p2 : 4*(c*d) ≤ (c+d)^2 := by nlinarith [sq_nonneg (c-d)]
  have p3 : 4*(e*f) ≤ (e+f)^2 := by nlinarith [sq_nonneg (e-f)]
  have pp := mul_le_mul (mul_le_mul p1 p2
    (mul_nonneg (by decide) (mul_nonneg hc hd)) (sq_nonneg _))
    p3 (mul_nonneg (by decide) (mul_nonneg he hf))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have p := triple (add_nonneg ha hb) (add_nonneg hc hd) (add_nonneg he hf)
  have ps := pow_le_pow_left₀ (show 0 ≤ (a+b)+(c+d)+(e+f) by omega) bound 3
  have pt : (a+b)*(c+d)*(e+f) ≤ 8*t^3 := by linarith
  have pt2 := pow_le_pow_left₀
    (mul_nonneg (mul_nonneg (add_nonneg ha hb) (add_nonneg hc hd)) (add_nonneg he hf)) pt 2
  linarith

theorem sixProd {g : Place → ℤ} {t : ℤ} (hg : ∀ i, 0 ≤ g i)
    (h : ∑ i, g i ≤ 6*t) : ∏ i, g i ≤ t^6 := by
  simp [Place, Fin.sum_univ_succ, Fin.prod_univ_succ] at h ⊢
  have p := sixMean (hg 0) (hg 1) (hg 2) (hg 3) (hg 4) (hg 5) (t := t) (by linarith)
  linarith

end CubicBlocks
