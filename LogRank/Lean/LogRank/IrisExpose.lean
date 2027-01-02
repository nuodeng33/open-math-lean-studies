module

public import LogRank.IrisSelectionAxis
public import LogRank.IrisVisible

/-! Reconstruct the first mark from the selected residual and the visible derivative on the second copy. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {Z : Type} [Fintype Z] {d k : ℕ} {U V : Op Z d} {g : Coef Z d}
    {α r ε : ℝ}
variable {w v : Axis Z d → ℝ}

def visible {I : Type} [Fintype I] (M : Matrix I (I × I) ℝ) (d : ℕ) (r : ℝ) (w v : I → ℝ)
    (F : FieldOf I) (i : I) : FieldOf I :=
  (w i:ℂ) • liftSeries M d r v F i + ((1-w i:ℝ):ℂ) • start v⁻¹ F i

theorem visible_site (hd : 0 < d) (hr : r ≠ 0) (hv : ∀ i, v i ≠ 0)
    (g : Coef Z d) (U V : Op Z d) (w : Axis Z d → ℝ) (i : Axis Z d) :
    w i • (r • site g r U V w v i) =
      visible (product U V) d r w v (field g r U V w v) i :=
  visible_mark (letters_deep U V) hd (positive₁_pow Z d)
    hr hv (pair₁ g) (product U V) w i

theorem expose (hd : 0 < d) (hr : r ≠ 0) (hv : ∀ i, v i ≠ 0)
    {y z : Coef Z d} {A : Op Z d} (he : A = axes V y)
    (hy : ∀ i, y i = z i * w (Sum.inr i))
    (x : Coef Z d) (g : Coef Z d) (U : Op Z d) :
    r • slot g r U V w v x =
      r • slot g r U V w v (x - A *ᵥ x) +
        ∑ i, (z i * (Vᵀ *ᵥ x) i) • visible (product U V) d r w v (field g r U V w v)
          (.inr i) := by
  rw [resolved_axes he,smul_add,smul_sum]
  rw [add_right_inj]
  refine sum_congr rfl fun i _ => ?_
  rw [← visible_site hd hr hv,hy]
  simp only [smul_smul]
  congr 1
  ring

end LogRank.Iris
