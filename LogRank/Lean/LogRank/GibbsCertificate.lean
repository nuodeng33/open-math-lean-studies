module

public import LogRank.GibbsBudget

/-! At the adjusted priors there is no additive loss, even
for arbitrarily weak perturbations on both sides. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {K k a : ℕ} {e : ℝ} {p u : X → ℝ} {q v : Y → ℝ}

theorem cross (ho : Opt (gain f b e a) p q) (he : 0 < e) (hu : Law u) (hv : Law v) :
    a * (expectation (bad f b) u q + expectation (bad f b) p v
      - expectation (bad f b) p q - expectation (bad f b) u v) ≤
      8*e*(relative u p+relative v q) := by
  have hl := ho.line hu
  have hr := ho.swap.line hv
  rw [value_swap (gain f b e a) p v,value_swap (gain f b e a) p q] at hr
  have hh := ho.best _ _ hu hv
  unfold value at hl hr hh
  have ht : expectation (gain f b e a) u v - expectation (gain f b e a) u q -
      expectation (gain f b e a) p v + expectation (gain f b e a) p q ≤
      4*(relative u p+relative v q) := by linarith only [hl,hr,hh]
  rw [gain_expect hu hv,gain_expect hu ho.right,gain_expect ho.left hv,
    gain_expect ho.left ho.right] at ht
  field_simp at ht
  linarith only [ht]

theorem Opt.rates (h : Calibrated f b K k e)
    (ho : Opt (gain f b e (Correlation.exponent K k)) p q)
    (ha : 40 ≤ Correlation.exponent K k) :
    e ≤ 2*expectation (bad f b) p q ∧ expectation (bad f b) p q ≤ e := by
  obtain ⟨_,hl,hu⟩ := ho.budget h
  rw [gain_expect ho.left ho.right] at hl hu
  have he := h.pos
  have h₁ : (40:ℝ) ≤ Correlation.exponent K k := by exact_mod_cast ha
  have hz := nonneg_of_mul_nonneg_right hl
    (show 0 < (Correlation.exponent K k:ℝ)/2 by linarith)
  have hh := mul_le_mul_of_nonneg_right h₁ hz
  have hd : (1:ℝ)/2 ≤ expectation (bad f b) p q/e := by linarith only [hh,hu]
  exact ⟨by linarith only [(le_div_iff₀ he).mp hd],
    (div_le_one he).mp (sub_nonneg.mp hz)⟩

end LogRank.Signal
