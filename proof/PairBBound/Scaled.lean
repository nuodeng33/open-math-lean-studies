module

public import PairBBound.Change

/-! PAIR-CHARTS. The triangular correction costs the wedge error divided by the larger column norm. -/
@[expose] public section
namespace MultiplicationBudget.PairBBound
open Filter Topology Set Polynomial
noncomputable section

namespace Mixed
variable (P : Mixed)
variable {R X Z x y z t ℓ δ : ℝ}

variable {M : ℝ}

lemma scaled_div {r : ℝ} (hr : 0 ≤ R) (hw : 1/2 ≤ |P.w|) :
    R * |r/P.w| ≤ 2*(R*|r|) := by
  have hn : 0 < |P.w| := by linarith
  rw [abs_div,←mul_div_assoc,div_le_iff₀ hn]
  nlinarith only [mul_le_mul_of_nonneg_left hw (mul_nonneg hr (abs_nonneg r))]

lemma scaled_toX (hr : 0 < R) (hw : 1/2 ≤ |P.w|) (h : R*|P.first X-ℓ*x| ≤ δ^2) :
    R*|P.toX x ℓ-X| ≤ 2*δ^2 := by
  rw [P.offsetX (abs_pos.mp (by linarith))]
  refine (P.scaled_div hr.le hw).trans ?_
  rw [abs_neg]
  linarith only [h]

lemma scaled_toZ (hr : 0 < R) (hw : 1/2 ≤ |P.w|) (hh : |P.h| ≤ 1)
    (h : R*|P.first X-ℓ*x| ≤ δ^2) (g : R*|P.second X Z z-ℓ*y| ≤ δ^2) :
    R*|P.toZ x y z ℓ-Z| ≤ 6*δ^2 := by
  rw [P.offsetZ (abs_pos.mp (by linarith)) X]
  refine (P.scaled_div hr.le hw).trans ?_
  have ht := abs_sub (-(P.second X Z z-ℓ*y)) (P.h*(P.toX x ℓ-X))
  rw [abs_neg,abs_mul] at ht
  have ha := mul_le_mul_of_nonneg_right hh (abs_nonneg (P.toX x ℓ-X))
  rw [one_mul] at ha
  nlinarith only [P.scaled_toX hr hw h,g,mul_le_mul_of_nonneg_left
    (ht.trans (add_le_add le_rfl ha)) hr.le]

lemma unscale {c v : ℝ} (hd : 0 < δ) (h : δ ≤ R) (hc : 0 ≤ c) (hv : R*|v| ≤ c*δ^2) :
    |v| ≤ c*δ := by
  apply le_of_mul_le_mul_left _ (hd.trans_le h)
  exact hv.trans (by nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hc hd.le)])

lemma scaled_third (hd : 0 < δ) (hs : δ ≤ 1) (hr : δ ≤ R) (hw : 1/2 ≤ |P.w|)
    (hu : |P.w| ≤ 2) (hh : |P.h| ≤ 1) (h : R*|P.first X-ℓ*x| ≤ δ^2)
    (g : R*|P.second X Z z-ℓ*y| ≤ δ^2) (k : R*|P.third X Z z-ℓ*z| ≤ δ^2)
    (hm : |P.k+2*P.w*Z| ≤ M) (hn : |P.m+2*P.w*X| ≤ M) :
    |R*(P.third (P.toX x ℓ) (P.toZ x y z ℓ) z-ℓ*z)| ≤ (49+8*M)*δ^2 := by
  have hR := hd.trans_le hr
  have hX := P.scaled_toX hR hw h
  have hZ := P.scaled_toZ hR hw hh h g
  have hM := (abs_nonneg _).trans hn
  have hx : |P.toX x ℓ-X| ≤ 2 := (unscale hd hr (by norm_num) hX).trans (by linarith)
  have hn' : |P.m+2*P.w*P.toX x ℓ| ≤ M+8 := by
    rw [show P.m+2*P.w*P.toX x ℓ=P.m+2*P.w*X+2*P.w*(P.toX x ℓ-X) by ring]
    refine (abs_add_le ..).trans (add_le_add hn ?_)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [mul_le_mul hu hx (abs_nonneg _) (by norm_num)]
  have he := P.offsetThird X Z (P.toX x ℓ) (P.toZ x y z ℓ) z
  rw [sub_eq_iff_eq_add.mp he,add_sub_assoc,abs_mul,abs_of_pos hR]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) hR.le).trans ?_
  rw [mul_add]
  refine (add_le_add (mul_le_mul_of_nonneg_left (abs_add_le ..) hR.le) k).trans ?_
  rw [mul_add,abs_mul,abs_mul]
  nlinarith only [mul_le_mul hm hX (by positivity) hM,
    mul_le_mul hn' hZ (by positivity) (by positivity)]

end Mixed

end
end MultiplicationBudget.PairBBound
