module

public import LogRank.JadeStretch

/-! Use the difference in the antipodal case. The proof also covers a zero objective. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Compression Square
open Fold (size size_nn size_sq ray ray_le ray_unit)
variable {I : Type} [Fintype I] {x y z v : I → ℝ} {M c : ℝ} {q : (I → ℝ) → ℝ}


theorem make_longer (z : I → ℝ) (hv : en v = 1) (he : |q v| = M)
    (hc : ∀ (a : ℝ) v, q (a • v) = a^2*q v) (h₀ : 0 ≤ c) (hl : c < 2) :
    ∃ w, en w ≤ 1 ∧ |q w| = M ∧ en (z + c • v) < en (z + w + w) := by
  rcases stretch z hv h₀ hl with h|h
  · exact ⟨v,hv.le,he,h⟩
  refine ⟨-v,?_,?_,h⟩
  · simp [en] at hv ⊢
    exact hv.le
  have hq := hc (-1) v
  norm_num at hq
  rwa [hq]

theorem coalesce (z : I → ℝ) (hxy : x ≠ y) (hx : en x ≤ 1) (hy : en y ≤ 1)
    (hm : 0 ≤ M) (hc : ∀ (a : ℝ) v, q (a • v) = a^2*q v)
    (hb : ∀ v, en v ≤ 1 → |q v| ≤ M) (he : 4*M ≤ |q (x+y)-q (x-y)|) :
    ∃ w, en w ≤ 1 ∧ |q w| = M ∧ en (z+x+y) < en (z+w+w) := by
  have hp : 0 < en (x-y) := lt_of_le_of_ne (en_nn _) fun h =>
    hxy (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h.symm))
  obtain ⟨h₁,h₂⟩ := tight hx hy hm hc hb he
  rw [add_assoc z x y]
  rcases (en_nn (x+y)).eq_or_lt with h|h
  · obtain ⟨hu,hv⟩ := recover_ray hc hb h₂ hp
    have ht := make_longer z hu hv hc (by norm_num : (0:ℝ) ≤ 0) (by norm_num)
    rw [dotProduct_self_eq_zero.mp h.symm]
    simpa only [zero_smul] using ht
  obtain ⟨hu,hv⟩ := recover_ray hc hb h₁ h
  have hl : size (x+y) < 2 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [size_sq]
    linarith only [parallel x y,hx,hy,hp]
  have ht := make_longer z hu hv hc (size_nn (x+y)) hl
  rwa [expand] at ht

end LogRank.Jade
