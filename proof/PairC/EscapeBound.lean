module

public import PairC.Compact

/-! PAIR-CHARTS. Estimates uniform in the second square parameter, including relative escape. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set
noncomputable section

lemma uniform_bound {x y z w : ℝ} (h : x*(1+y^2) = 2*y*z+w) :
    |x| ≤ |z| + |w| := by
  have hy : 0 < 1+y^2 := by nlinarith [sq_nonneg y]
  have hb : |2*y| ≤ 1+y^2 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (y+1)],by nlinarith [sq_nonneg (y-1)]⟩
  apply le_of_mul_le_mul_right _ hy
  calc
    _ = |2*y*z+w| := by rw [← h,abs_mul,abs_of_pos hy]
    _ ≤ |2*y*z| + |w| := abs_add_le _ _
    _ ≤ (1+y^2)*|z|+(1+y^2)*|w| := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
        (le_mul_of_one_le_left (abs_nonneg _) (by nlinarith [sq_nonneg y]))
    _ = _ := by ring

lemma squeeze_escape {x y z w : ℕ → ℝ} {a : ℝ}
    (hx : Tendsto x atTop (𝓝 a))
    (hz : Tendsto z atTop (𝓝 0))
    (hw : Tendsto w atTop (𝓝 0))
    (eq : ∀ᶠ i in atTop, x i*(1+y i^2) = 2*y i*z i+w i) : a = 0 := by
  have hh : |a| ≤ |(0:ℝ)| + |(0:ℝ)| := by
    apply le_of_tendsto_of_tendsto hx.abs (hz.abs.add hw.abs)
    filter_upwards [eq] with i hi
    exact uniform_bound hi
  simpa using hh

lemma shrink_pair {a c t d m : ℕ → ℝ} {k : ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 4))
    (hm : Tendsto m atTop (𝓝 k))
    (h₁ : ∀ᶠ i in atTop, (a i)^2 * t i = d i)
    (h₂ : ∀ᶠ i in atTop, a i*c i*t i = m i) :
    Tendsto (fun i => a i*t i) atTop (𝓝 0) ∧
    Tendsto (fun i => c i*t i) atTop (𝓝 0) := by
  constructor
  · apply signed_zero
    have ha := hd.mul ht
    rw [mul_zero] at ha
    refine ha.congr' ?_
    filter_upwards [h₁] with i hi
    rw [←hi];ring
  apply signed_zero
  have hn : (4:ℝ) ≠ 0 := by norm_num
  have hc := (ht.mul (hm.pow 2)).div hd hn
  rw [zero_mul,zero_div] at hc
  refine hc.congr' ?_
  filter_upwards [h₁,h₂,hd.eventually_ne hn] with i hi hj hk
  apply (div_eq_iff hk).mpr
  dsimp only
  rw [←hi,←hj];ring

end
end MultiplicationBudget.PairC
