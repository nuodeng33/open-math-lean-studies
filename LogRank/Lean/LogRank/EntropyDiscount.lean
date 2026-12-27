module

public import LogRank.ConditionedBox

/-! Convert the mixed information bound back into a statement on
all rectangles, suitable for an arbitrary positive decomposition. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {p : X → ℝ} {q : Y → ℝ} {f : X → Y → Bool} {b : Bool} {H : ℕ}

theorem Restrained.discount (h : Restrained f b p q H) (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) (hi : 0 < interaction (bad f b) p q) :
    let s := interaction (bad f b) p q
    Discount ((H:ℝ) • (pair p q * residual (bad f b) p q)) (s • pair p q) (s*area X Y) := by
  let s := interaction (bad f b) p q
  let W := residual (bad f b) p q
  have ht := area_pos X Y
  intro _ d hd A B
  have hz : 0 < d := by linarith
  by_cases ha : A.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp ha,box]; positivity
  by_cases hb : B.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hb,box]; positivity
  have hr := weight_pos hp ha
  have hc := weight_pos hq hb
  have hu := h _ _ (condition_law hp ha) (condition_law hq hb)
  rw [← residual_expect _ _ _ (condition_law hp ha) (condition_law hq hb),
    condition_relative hp ha,condition_relative hq hb,← neg_add,← Real.log_mul hr.ne' hc.ne'] at hu
  simp only [box,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,← mul_sum]
  change H * box (pair p q*W) A B - Real.log d * (s * box (pair p q) A B) ≤ _
  rw [conditioned_box hp hq ha hb,raw_box]
  change _ ≤ s*area X Y/d
  have hu' : H*expectation W (onSet p A) (onSet q B) ≤
      s*(-Real.log (weight p A * weight q B)) := hu
  have hv := mul_le_mul_of_nonneg_left (log_mass (mul_pos hr hc) hd) (mul_pos hi ht).le
  change s * area X Y * _ ≤ s * area X Y * _ at hv
  rw [mul_one_div] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left hu' (mul_pos ht (mul_pos hr hc)).le]

end LogRank.Signal
