module

public import LogRank.FoldKernelCap

/-! The unscaled physical response cancels the left Sobolev weight. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Matrix Jet Compression Grade Square Square.Fast
open scoped Classical

variable {Z V : Type} [Fintype Z] [Fintype V] {d D j : ℕ}
    {w : Z → ℕ} {u : V → ℕ} {r : Z → ℝ} {s : V → ℝ}

abbrev paddedCap (p : d ≤ j) (h : d ≤ D) (w : Z → ℕ) (G : ℕ)
    (r : Z → ℝ) (v : Key Z D → ℝ) : Matrix (Key Z j) (Key Z d) ℝ :=
  keyPad Z p * Sobolev.down Z d * cap h w G r v

theorem down_kernel (v : Key Z d → ℝ) :
    Sobolev.down Z d * Sobolev.kernel v = hankel v * Sobolev.up Z d := by
  rw [Sobolev.kernel,← Matrix.mul_assoc,← Matrix.mul_assoc,Sobolev.right,Matrix.one_mul]

theorem paddedCap_inject (p : d ≤ j) (h : d ≤ D) (G : ℕ) (e : Z ↪ V)
    (hw : ∀ a, u (e a) = w a) (he : ∀ a, s (e a) = r a) (v : Key Z D → ℝ) :
    paddedCap p h u G s (inject D e *ᵥ v) =
      inject j e * paddedCap p h w G r v * (inject d e)ᵀ := by
  unfold paddedCap
  rw [cap_inject h G e hw he,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc (keyPad V p) (Sobolev.down V d),down_inject,
    ← Matrix.mul_assoc,← inject_pad]
  simp only [Matrix.mul_assoc]

theorem paddedCap_mass (p : d ≤ j) (h : d ≤ D) (w : Z → ℕ) (G : ℕ)
    (hr : ∀ i, 1 ≤ r i) (v : Key Z D → ℝ) :
    Angle.mass (paddedCap p h w G r v) ≤ ((4:ℝ)^d)^2 * (((d:ℝ)+1)*en v) := by
  unfold paddedCap cap
  rw [Matrix.mul_assoc,down_kernel]
  apply ((cost_one (keyPad_short Z p)).frobenius _).trans
  rw [one_mul]
  apply (Sobolev.up_cost.right_mul (by positivity) _).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (hankel_mass _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (truncate_en _ h).trans ((low_short _ _ _).trans (attenuate_en hr v))

theorem paddedCap_diff_mass (p : d ≤ j) (h : d ≤ D) (G : ℕ) (e : Z ↪ V)
    (hw : ∀ a, u (e a) = w a) (he : ∀ a, s (e a) = r a) (hs : ∀ i, 1 ≤ s i)
    (v : Key V D → ℝ) (y : Key Z D → ℝ) :
    Angle.mass (paddedCap p h u G s v -
      inject j e * paddedCap p h w G r y * (inject d e)ᵀ) ≤
      ((4:ℝ)^d)^2 * (((d:ℝ)+1)*en (v - inject D e *ᵥ y)) := by
  rw [← paddedCap_inject p h G e hw he]
  unfold paddedCap
  rw [← Matrix.mul_sub,← cap_sub]
  exact paddedCap_mass p h u G hs _

end LogRank.Fold
