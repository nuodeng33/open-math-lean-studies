module

public import LogRank.WeakMoment

/-! The power penalizing the error rate controls the tail of the
relative error deficit, including when the floor is active. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

variable {K p : ℕ}

def exponent (K p : ℕ) := 2*K*(p*2)

theorem cut (m : ℕ) {w : ℝ} (hn : 0 ≤ w) (hw : w ≤ 1) :
    m*(1-w)*w^m ≤ 1 := by
  have h : m*(1-w) ≤ (1+(1-w))^m :=
    (le_add_of_nonneg_left zero_le_one).trans (one_add_mul_le_pow (by linarith) _)
  apply (mul_le_mul_of_nonneg_right h (pow_nonneg hn m)).trans
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by linarith) hn) (by nlinarith)

theorem cutoff (hp : 0 < p) {w s β a N : ℝ} (hb : 0 < β) (hβ : β ≤ 1)
    (hn : 0 ≤ N) (hi : 0 ≤ w) (hw : w ≤ 1)
    (hz : 0 ≤ s) (hs : s ≤ 2*K*β*(1-w))
    (hd : a*β ≤ N*w^exponent K p) :
    a*(s^p)^2 ≤ N := by
  have hg : w^(2*K)*s ≤ β := by
    apply (mul_le_mul_of_nonneg_left hs (pow_nonneg hi _)).trans
    have hc := mul_le_mul_of_nonneg_right (cut (2*K) hi hw) hb.le
    push_cast at hc
    linarith only [hc]
  apply le_of_mul_le_mul_right _ hb
  calc
    _ = a*β*s^(p*2) := by rw [pow_mul]; ring
    _ ≤ N*w^exponent K p*s^(p*2) := by gcongr
    _ = N*(w^(2*K)*s)^(p*2) := by rw [exponent,pow_mul w,mul_pow,mul_assoc]
    _ ≤ N*β^(p*2) := by gcongr
    _ ≤ N*β := by
      apply mul_le_mul_of_nonneg_left _ hn
      simpa using pow_le_pow_of_le_one hb.le hβ (show 1 ≤ p*2 by omega)

end LogRank.Correlation
