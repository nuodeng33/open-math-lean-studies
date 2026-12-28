module

public import LogRank.LongMaskEnergy

/-! Exact masks after a final dilation of the feature coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Jet Compression
variable {X Y Z V : Type} [Fintype Z] {k b : ℕ} {a : ℝ}
  {g : X → Y → Bool} {z : X → Z → ℝ}
set_option exponentiation.threshold 10000

private theorem long_price (hb : 2 ≤ b) :
    2 * (1 + ((b:ℝ)^10)^2) ≤ 1 + (↑(b^1201):ℝ) := by
  simpa only [Nat.factorial_zero,Nat.cast_one,one_mul] using
    fixed_price hb (k := 0) (by rw [Nat.factorial_zero]; omega)

theorem Represents.cheap_long [Fintype V] {x : X} {y : Y}
    (h : Represents g z b 10 k x y) (e : Z ≃ V) (hb : 2 ≤ b)
    (ha : 0 < a) (hf : (k:ℝ) ≤ a^2) :
    Angle.Cheap (b^1201) g (relabel e (a • z)) x y := by
  obtain ⟨f,_,he,hv⟩ := h
  let u := maskFor (Paths.signed g x y) f
  refine ⟨k+1,place (codeWord e k) (pay (damp Z k a *ᵥ u)),?_,?_,?_⟩
  · rw [← en,en_place]
    exact (pay_damp_cost ha hf u).trans (((mask_cost (sign_one g x y) f).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by norm_num))).trans (long_price hb))
  · unfold u
    rw [damp_exact_feature e ha.ne',mask_value (hv x),ite_eq_left rfl]
  intro i hi
  unfold u
  rw [damp_exact_feature e ha.ne',mask_value (hv i),ite_eq_right hi]

theorem long_radius (hs : a^2 ≤ (b:ℝ)^51) (v : Z → ℝ)
    (hv : en v ≤ (b:ℝ)^1150) :
    en (a • v) ≤ (↑(b^1201):ℝ) := by
  rw [Square.en_factor,Nat.cast_pow]
  apply (mul_le_mul hs hv (en_nn v) (by positivity)).trans_eq
  rw [← pow_add]

end LogRank.Rounds
