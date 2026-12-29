import LadderMoments

noncomputable section
namespace SlopeOrders
variable {r m c μ N k f e : ℚ}

def rate (r f k : ℚ) := -f/(2*k*r)

theorem read (hr : r ≠ 0) (hf : f ≠ 0) (hk : k ≠ 0) (j : ℕ) :
    (2*k)^(j+1) * moment r (-r*m/f) (rate r f k) (j+1) =
      (-f/r)^j * (((j:ℚ)+1)*m - f) := by
  unfold moment rate
  rw [← mul_assoc,← mul_pow, show 2*k*(-f/(2*k*r)) = -f/r by field_simp,pow_succ]
  push_cast
  field_simp
  ring

theorem strictGap (hr : 0 < r) (hm : m ≠ 0) (hc : 0 < c)
    (hx : f/m < 0 ∨ 256 < f/m) (hf : f = m-1064*c*k) (j : ℕ) :
    let X := moment r (-r*m/f) (rate r f k)
    X j * X (j+2) < (X (j+1))^2 := by
  have h0 : f ≠ 0 := by simpa using span hm hx 0 (by decide)
  have hpos : 0 < rate r f k := positiveScale hr hm hc hx hf
  intro X
  rw [← sub_pos,minor]
  apply sq_pos_of_ne_zero
  exact mul_ne_zero (pow_ne_zero _ hpos.ne')
    (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hr.ne') hm) h0)

theorem observed {a b R : ℤ} (h : IsCoprime a b) (hb : b ≠ 0)
    (hr : (R:ℚ) ≠ 0) (hf : f ≠ 0) (hk : k ≠ 0)
    (ht : rate R f k = (a:ℚ)/b)
    (X : ℕ → ℤ) (h0 : X 0 = R)
    (positiveReadings : ∀ j : ℕ, j < 256 →
      (2*k)^(j+1) * (X (j+1):ℚ) =
      (-f/(R:ℚ))^j * (((j:ℚ)+1)*m - f)) :
    b^255 ∣ R ∧ a^255 ∣ X 256 := by
  apply bothEnds (v := -(R:ℚ)*m/f) h hb X
  intro j hj
  rw [← ht]
  cases j with
  | zero => simp [moment,h0]
  | succ n =>
    apply mul_left_cancel₀ (pow_ne_zero (n+1) (mul_ne_zero (by norm_num : (2:ℚ) ≠ 0) hk))
    rw [read hr hf hk]
    exact positiveReadings n hj

end SlopeOrders
