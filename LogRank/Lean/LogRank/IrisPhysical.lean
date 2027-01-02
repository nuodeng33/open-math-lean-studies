module

public import LogRank.IrisPath

/-! Physical estimates using exactly the packet placed in the finite selection. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {Z : Type} [Fintype Z] {d k : ℕ} {U V : Op Z d} {g : Coef Z d}
    {α r ε : ℝ}
variable {w v : Axis Z d → ℝ}

def axisCov (U V : Op Z d) (w : Axis Z d → ℝ) := cov (fromCols U V) w

theorem moved_one (g : Coef Z d) (r : ℝ) (U V : Op Z d) (w v : Axis Z d → ℝ) :
    moved d (pair₁ g) r (letters U V) (product U V) w v 1 = field g r U V w v := by
  rw [moved_show]
  rfl

theorem physical_score (hg : g (Jet.empty Z d) = 0)
    (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hz : ∀ i, 1/2 ≤ v i ∧ v i ≤ 1)
    (hr : r^2 = d*α^2) (ha : 1 ≤ α) (ε : ℝ) :
    Mica.score d ε (Mica.physicalPacket r g) (axisCov U V w) ≤
      ε + 2^(15*d) * sqMean d (field g r U V w v) := by
  have h := old_le_moved (letterWord_deep (1 : Op Z d)) (positive₁_pow Z d)
    (product_cost hu hv) hw hz hr ha ((pair₁_one g).trans hg) (fromCols U V) ε
  rwa [packet_word,cols_letters,moved_one] at h

theorem physical_response (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hz : ∀ i, 1/2 ≤ v i ∧ v i ≤ 1)
    (hr : r^2 = d*α^2) (ha : 1 ≤ α) (g : Coef Z d) (u : Coef Z d) :
    r^2 * sqMean d (slot g r U V w v u) ≤
      2^(15*d) * Mica.response d (Mica.physicalPacket r g) (axisCov U V w) u := by
  have h := marked_le_raw (letterWord_deep (1 : Op Z d)) (positive₁_pow Z d)
    (product_cost hu hv) hw hz hr ha (pair₁ g) (fromCols U V) u
  rw [packet_word,cols_letters] at h
  exact h

theorem raw_read (g : Coef Z d) (U V : Op Z d) (w : Axis Z d → ℝ) (n : ℕ) :
    tensorRead (pair₁ g) (tint w (letters U V)) n =
      read (fromCols (letter U) (letter V) * diagonal w) g n := by
  apply tensorRead_pair₁
  intro i
  funext j
  rw [tint,map_smul,Pi.smul_apply,smul_eq_mul,col_apply,mul_diagonal,mul_comm]
  rcases i with i | i <;> rw [letters] <;> simp [coeff₁_letterWord]

theorem observed (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hz : ∀ i, 1/2 ≤ v i ∧ v i ≤ 1)
    (hr : r^2 = d*α^2) (ha : 1 ≤ α) {X : ℝ} (g : Coef Z d)
    (h : ∀ n ≤ d, α^(2*n) *
      en (read (fromCols (letter U) (letter V) * diagonal w) g n) ≤ X) :
    sqMean d (field g r U V w v) ≤ 2^(15*d) * ((4*1+1)^d * X) := by
  rw [← moved_one]
  apply (moved_le_raw (letters_deep U V) (positive₁_pow Z d)
    (product_cost hu hv) hw hz hr ha (pair₁ g) 1).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply showAt_tensor_upper zero_le_one (by simpa only [one_mul] using hr.le)
  intro n hn
  rw [raw_read]
  exact h n hn

end LogRank.Iris
