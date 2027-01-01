module

public import LogRank.PaneFlowSelect
public import LogRank.PaneFlowPair

/-! Bilinearity and mean-square bounds for a scalar witness. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneFlow

open Finset Real Matrix Jet Moment
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]


variable {Q : Matrix Z (H × L) ℝ} {x : H → ℝ} {y : L → ℝ} {z : Z → ℝ}
    {U : Finset Y} {k : ℝ}

theorem value_sq (hq : Contractive Q) (hz : z ⬝ᵥ z ≤ 1) (x : H → ℝ) (y : L → ℝ) :
    (value Q z x y)^2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  apply (Angle.cs z (Q *ᵥ tens x y)).trans
  apply (mul_le_of_le_one_left (Angle.nn _) hz).trans
  exact (hq _).trans_eq (tens_sq _ _)

theorem value_left (hq : Contractive Q) (hz : z ⬝ᵥ z ≤ 1)
    (x : H → ℝ) (hy : y ⬝ᵥ y ≤ 1) :
    (value Q z x y)^2 ≤ x ⬝ᵥ x :=
  (value_sq hq hz _ _).trans (mul_le_of_le_one_right (Angle.nn _) hy)

theorem value_right (hq : Contractive Q) (hz : z ⬝ᵥ z ≤ 1)
    (hx : x ⬝ᵥ x ≤ 1) (y : L → ℝ) :
    (value Q z x y)^2 ≤ y ⬝ᵥ y :=
  (value_sq hq hz _ _).trans (mul_le_of_le_one_left (Angle.nn _) hx)

theorem value_scale (Q : Matrix Z (H × L) ℝ) (z : Z → ℝ)
    (x : H → ℝ) (y : L → ℝ) (a b : ℝ) :
    value Q z (a • x) (b • y) = (a*b) * value Q z x y := by
  have he : tens (a • x) (b • y) = (a*b) • tens x y := by
    funext p
    simp only [tens,Pi.smul_apply,smul_eq_mul]
    ring
  rw [value,he,mulVec_smul,dotProduct_smul,smul_eq_mul]
  rfl

theorem value_sub (Q : Matrix Z (H × L) ℝ) (z : Z → ℝ)
    (x u : H → ℝ) (y w : L → ℝ) :
    value Q z x y =
      value Q z (x-u) (y-w) + value Q z u y + value Q z x w + -value Q z u w := by
  have he : tens (x-u) (y-w) = tens x y - tens u y - tens x w + tens u w := by
    funext p
    simp only [tens,Pi.sub_apply,Pi.add_apply]
    ring
  simp only [value,he,mulVec_add,mulVec_sub,dotProduct_add,dotProduct_sub]
  ring

theorem value_sum (Q : Matrix Z (H × L) ℝ) (z : Z → ℝ)
    (x : ℕ → H → ℝ) (y : ℕ → L → ℝ) (n : ℕ) :
    value Q z (∑ j ∈ range n,x j) (∑ j ∈ range n,y j) =
      ∑ j ∈ range n, ∑ r ∈ range n, value Q z (x j) (y r) := by
  have he : tens (∑ j ∈ range n, x j) (∑ j ∈ range n, y j) =
      ∑ j ∈ range n, ∑ r ∈ range n, tens (x j) (y r) := by
    funext p
    simp only [tens,Finset.sum_apply,Finset.sum_mul_sum]
  simp only [value,he,mulVec_sum,dotProduct_sum]

theorem mean_small (hk : 1024 ≤ k) (hu : U.Nonempty) (f : Y → ℝ)
    (h : avg U (fun i => (f i)^2) ≤ 1/k^10000) :
    avg U f ≤ 1/k^3000 := by
  have hp := pos hk
  let b := 1 / k^3000
  have hb : 0 < b := by unfold b; positivity
  have hq : 1 / k^10000 ≤ b^2 := by
    dsimp [b]
    rw [div_pow,one_pow,← pow_mul]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith only [hk]) (by decide))
  have hh (i : Y) (_ : i ∈ U) : (2*b) * f i ≤ (f i)^2 + b^2 := by
    linarith only [sq_nonneg (f i-b)]
  have hg := avg_mono hh
  rw [avg_mul,avg_add,avg_const hu] at hg
  apply le_of_mul_le_mul_left _ hb
  change b * avg U f ≤ b*b
  linarith only [hg,h,hq]

end LogRank.PaneFlow
