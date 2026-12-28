module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SignCompetition.Four

/-- The discriminant at any point of the four-gate parametrization is a square. -/
theorem discriminant_eq_sq {a v w z y : ℝ} (hy : 0 < y)
    (he : z = a * y - v * w / (2 * y)) :
    z ^ 2 + 2 * a * (v * w) = (2 * a * y - z) ^ 2 := by
  rw [he]
  field_simp
  ring

theorem discriminant_nonneg {a v w z y : ℝ} (hy : 0 < y)
    (he : z = a * y - v * w / (2 * y)) :
    0 ≤ z ^ 2 + 2 * a * (v * w) := by
  rw [discriminant_eq_sq hy he]
  exact sq_nonneg _

/-- Choose one sign at the base point. The resulting function remains continuous
even where the discriminant becomes negative. -/
private theorem signed_root {X : Type*} [TopologicalSpace X] {D : X → ℝ} {p : X} {s : ℝ}
    (hD : ContinuousAt D p) (hs : D p = s ^ 2) :
    ∃ r : X → ℝ, ContinuousAt r p ∧ r p = s ∧ ∀ x, 0 ≤ D x → (r x) ^ 2 = D x := by
  rcases le_total 0 s with h | h
  · refine ⟨fun x => √(D x), hD.sqrt, ?_, fun _ h => Real.sq_sqrt h⟩
    simp only [hs, Real.sqrt_sq_eq_abs, abs_of_nonneg h]
  · refine ⟨fun x => -√(D x), hD.sqrt.neg, ?_, fun x hx => ?_⟩
    · simp only [hs, Real.sqrt_sq_eq_abs, abs_of_nonpos h, neg_neg]
    · rw [neg_sq, Real.sq_sqrt hx]

/-- A common quotient for two compatible linear equations. A sum of squares
keeps the denominator nonzero when either equation determines the unknown. -/
private theorem common_quotient {X : Type*} [TopologicalSpace X]
    {c d s b : X → ℝ} {p : X} {y : ℝ}
    (hc : ContinuousAt c p) (hd : ContinuousAt d p)
    (hs : ContinuousAt s p) (hb : ContinuousAt b p)
    (hne : c p ≠ 0 ∨ d p ≠ 0) (h₁ : c p * y = s p) (h₂ : d p * y = b p) :
    ∃ Y : X → ℝ, ContinuousAt Y p ∧ Y p = y ∧
      ∀ᶠ x in 𝓝 p, d x * s x = c x * b x → c x * Y x = s x ∧ d x * Y x = b x := by
  have hn : c p ^ 2 + d p ^ 2 ≠ 0 := by
    rcases hne with h | h <;> positivity
  have hden : ContinuousAt (fun x => c x ^ 2 + d x ^ 2) p :=
    (hc.pow 2).add (hd.pow 2)
  refine ⟨fun x => (c x * s x + d x * b x) / (c x ^ 2 + d x ^ 2),
    ((hc.mul hs).add (hd.mul hb)).div hden hn, ?_, ?_⟩
  · apply (div_eq_iff hn).mpr
    rw [← h₁, ← h₂]
    ring
  · filter_upwards [hden.eventually_ne hn] with x hx he
    constructor
    · rw [← mul_div_assoc, div_eq_iff hx]
      linear_combination -d x * he
    · rw [← mul_div_assoc, div_eq_iff hx]
      linear_combination c x * he

/-- Lift the nonnegative-discriminant locus through any positive base point
at which the quadratic and constant coefficients do not both vanish. -/
theorem fold_lift {X : Type*} [TopologicalSpace X] {a v w z : X → ℝ} {p : X} {y : ℝ}
    (ha : ContinuousAt a p) (hv : ContinuousAt v p) (hw : ContinuousAt w p)
    (hz : ContinuousAt z p) (hy : 0 < y) (hne : a p ≠ 0 ∨ v p * w p ≠ 0)
    (he : z p = a p * y - v p * w p / (2 * y)) :
    ∃ Y : X → ℝ, ContinuousAt Y p ∧ Y p = y ∧
      ∀ᶠ x in 𝓝 p, 0 < Y x ∧
        (0 ≤ (z x) ^ 2 + 2 * a x * (v x * w x) →
          z x = a x * Y x - v x * w x / (2 * Y x)) := by
  have h₂a : ContinuousAt (fun x => 2 * a x) p := continuousAt_const.mul ha
  have hb : ContinuousAt (fun x => v x * w x) p := hv.mul hw
  have hD : ContinuousAt (fun x => z x ^ 2 + 2 * a x * (v x * w x)) p :=
    (hz.pow 2).add (h₂a.mul hb)
  obtain ⟨r, hr, hrp, hrsq⟩ := signed_root hD (discriminant_eq_sq hy he)
  have h₁ : 2 * a p * y = r p + z p := by rw [hrp, sub_add_cancel]
  have h₂ : (r p - z p) * y = v p * w p := by
    rw [hrp, he]
    field_simp
    ring
  have hn : 2 * a p ≠ 0 ∨ r p - z p ≠ 0 := by
    rcases hne with h | h
    · exact Or.inl (mul_ne_zero two_ne_zero h)
    · exact Or.inr fun e => h (by rw [← h₂, e, zero_mul])
  obtain ⟨Y, hY, hYp, hev⟩ := common_quotient h₂a (hr.sub hz) (hr.add hz) hb hn h₁ h₂
  have hpos : ∀ᶠ x in 𝓝 p, 0 < Y x :=
    continuousAt_const.eventually_lt hY (hYp.symm ▸ hy)
  refine ⟨Y, hY, hYp, ?_⟩
  filter_upwards [hpos, hev] with x hx heq
  refine ⟨hx, fun h => ?_⟩
  obtain ⟨hl, hb'⟩ := heq (by
    change (r x - z x) * (r x + z x) = 2 * a x * (v x * w x)
    linear_combination hrsq x h)
  change 2 * a x * Y x = r x + z x at hl
  change (r x - z x) * Y x = v x * w x at hb'
  rw [← hb']
  field_simp
  linarith only [hl]

end SignCompetition.Four
