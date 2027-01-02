import ScaleReturnExact

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

variable {cost : ℝ → ℝ} {can : ℕ → Prop} {C : ℕ → ℝ} {H : ℕ → ℕ}

theorem rate_gap (hp : Quantitative cost can C H) {m : ℕ}
    (hn : ¬can m) (N : ℝ) (hN : 2 ≤ N) {R : ℝ} (hR : C m * N ^ (H m) ≤ R) :
    (m:ℝ) + 1 - cost R ≤ 1 / N := by
  have hpos : 0 < N := by linarith
  have hlt : 1 / N ≤ (1 : ℝ) / 2 := by
    rwa [div_le_div_iff₀ hpos (by norm_num), one_mul, one_mul]
  have he := hp m (1/N) (by positivity) hlt R (by simpa using hR)
  by_contra! hf
  exact hn (he (by linarith))

theorem critical (hp : Quantitative cost can C H) {m : ℕ}
    {R : ℝ} (hR : C m * 2 ^ H m ≤ R) (hl : cost R ≤ m) : can m := by
  by_contra hn
  have := rate_gap hp hn 2 le_rfl hR
  linarith

end ScaleReturn
