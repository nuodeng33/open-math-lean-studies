module

public import LogRank.IrisDiagonal
public import LogRank.IrisPrefix

/-! The moving fields control the joint packet, allowing distinct clocks on the two alphabets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {Z : Type} [Fintype Z] {d k : ℕ} {U V : Op Z d} {g : Coef Z d}
    {α r ε : ℝ}
variable {w v : Axis Z d → ℝ}
variable {n : ℕ} {x : Axis Z d → ℝ} {c δ : ℝ}

theorem physical_prefix (hg : g (Jet.empty Z d) = 0)
    (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1)
    (hr : r^2 = d*α^2) (ha : 1 ≤ α)
    (hc : 1 ≤ c) (t : Axis Z d → ℕ)
    (W B : ℕ → Axis Z d → ℝ) (b : ℕ → ℝ)
    (ht : ∀ j, t j < n) (hx : ∀ j, 0 ≤ x j)
    (hw : ∀ i < n, ∀ j, t j ≤ i → x j ≤ c*(W i j)^2)
    (hb : ∀ j, x j ≤ b (t j)*(c*(W (t j) j)^2))
    (hp : ∀ i < n, 0 ≤ b i)
    (hW : ∀ i < n, ∀ j, 0 ≤ W i j ∧ W i j ≤ 1)
    (hB : ∀ i < n, ∀ j, 1/2 ≤ B i j ∧ B i j ≤ 1) (ε : ℝ) :
    Mica.score d ε (Mica.physicalPacket r g) (axes (fromCols U V) x) ≤
      ε + ∑ i ∈ range n, (d*b i)*(c^d*(2^(15*d) *
        sqMean d (field g r U V (W i) (B i)))) := by
  apply (score_prefix (fromCols U V) (Mica.physicalPacket r g)
    d ε hc t W b ht hx hw hb hp).trans
  apply add_le_add le_rfl
  refine sum_le_sum fun i hi => ?_
  have h := mem_range.mp hi
  refine mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_nonneg (Nat.cast_nonneg _) (hp i h))
  have hf := physical_score hg hu hv (hW i h) (hB i h) hr ha 0
  rw [zero_add] at hf
  exact hf

end LogRank.Iris
