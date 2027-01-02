module

public import LogRank.FoldOpticBase

/-! The bounded directional rule formed by boosting the short moment kernel. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Matrix Jet Compression Grade Square Square.Fast
open Square.Fast.DoubleMark (boost boost_mass)
open scoped Classical

variable {Z : Type} [Fintype Z] {h d n : ℕ} {a : ℕ → ℝ} {c : ℝ}

theorem optic_small (p : h ≤ d) (hd : h ≤ n) (W : ℕ)
    (ha : ∀ i, 1 ≤ a i) (hc : 1 ≤ c) (w : Z → ℕ) (v : Key Z n → ℝ) :
    Angle.mass ((opticScale h)⁻¹ • boost c (paddedCap p hd w W (a ∘ w) v)) ≤ en v := by
  rw [adv_mass_smul,inv_pow]
  have hr : ∀ i, 1 ≤ (a ∘ w) i := fun i => ha (w i)
  have hm := (boost_mass hc (paddedCap_empty p hd w W (a ∘ w) v)).trans
    (paddedCap_mass p hd w W hr v)
  rw [← mul_assoc,← opticScale_sq] at hm
  have hp := opticScale_pos h
  exact (inv_mul_le_iff₀ (sq_pos_of_pos hp)).mpr hm

def optic (p : h ≤ d) (hd : h ≤ n) (W : ℕ) (ha : ∀ i, 1 ≤ a i) (hc : 1 ≤ c) :
    Guide n d h where
  act w v := (opticScale h)⁻¹ • boost c (paddedCap p hd w W (a ∘ w) v)
  small w v := optic_small p hd W ha hc w v
  close w v y := by
    rw [← smul_sub,← boost_sub,← paddedCap_sub]
    exact optic_small p hd W ha hc w (v-y)
  lift := by
    intro I J _ _ w u e hw v
    have he : ∀ i, (a ∘ u) (e i) = (a ∘ w) i := fun i => congrArg a (hw i)
    rw [paddedCap_inject p hd W e hw he,boost_inject,Matrix.mul_smul,Matrix.smul_mul]

theorem optic_act (p : h ≤ d) (hd : h ≤ n) (W : ℕ)
    (ha : ∀ i, 1 ≤ a i) (hc : 1 ≤ c) (w : Z → ℕ) (v : Key Z n → ℝ) :
    (optic p hd W ha hc).act w v =
      (opticScale h)⁻¹ • boost c (paddedCap p hd w W (a ∘ w) v) := rfl

end LogRank.Fold
