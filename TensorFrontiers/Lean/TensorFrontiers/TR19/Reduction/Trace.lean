module

public import TensorFrontiers.TR19.Reduction.Forms

/-! A sharp nonnegative quadratic form is the square of its full direction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {a k p q d : ℕ}

namespace Reduction

namespace Quadratic

variable {f : V a → ℝ}

theorem zero (h : Quadratic f) : f 0 = 0 := by
  have he := h 0 0 2
  simp only [smul_zero, zero_add] at he
  linarith

/-- If a nonnegative quadratic vanishes at x, its value is unchanged
when translating along x. -/
theorem translate (h : Quadratic f) (hn : ∀ y, 0 ≤ f y) {x : V a}
    (hx : f x = 0) (y : V a) (t : ℝ) : f (y + t • x) = f y := by
  let m := f (y + x) - f y - f x
  have he (u : ℝ) : f (y + u • x) = f y + u * m := by
    rw [h y x u, show u^2 * f x = 0 by rw [hx,mul_zero], add_zero]
  have hm : m = 0 := by
    by_contra hne
    have hb := hn (y + ((-1 - f y) / m) • x)
    rw [he, div_mul_cancel₀ _ hne] at hb
    linarith
  rw [he,hm,mul_zero,add_zero]

theorem zero_of_trace (h : Quadratic f) (hn : ∀ y, 0 ≤ f y)
    (ht : ∑ i, f (basis i) ≤ 0) (x : V a) : f x = 0 := by
  have hb (i : Fin a) : f (basis i) = 0 :=
    le_antisymm ((Finset.single_le_sum (f := fun j => f (basis j)) (fun _ _ => hn _)
      (Finset.mem_univ i)).trans ht) (hn _)
  have hs (s : Finset (Fin a)) : f (∑ i ∈ s, x i • basis i) = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using h.zero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,add_comm,h.translate hn (hb i),ih]
  have he : ∑ i, x i • basis i = x := by
    ext j
    simp [Finset.sum_apply, basis, Pi.single_apply]
  exact he ▸ hs Finset.univ

/-- The upper bound is saturated at z. The trace has only enough
mass for the single linear functional given by inner product with z. -/
theorem square_of_trace (h : Quadratic f) (z : V a)
    (hn : ∀ y, 0 ≤ f y) (hu : ∀ y, f y ≤ vecSq z * vecSq y)
    (hs : f z = vecSq z * vecSq z)
    (ht : ∑ i, f (basis i) ≤ vecSq z) (x : V a) :
    f x = (z ⬝ᵥ x)^2 := by
  let g := fun y => vecSq z * vecSq y - f y
  have hg : Quadratic g := (vs.mul _).sub h
  have hgn (y : V a) : 0 ≤ g y := sub_nonneg.mpr (hu y)
  have hg0 : g z = 0 := sub_eq_zero.mpr hs.symm
  let r := fun y => f y - (z ⬝ᵥ y)^2
  have hr : Quadratic r := h.sub (dot z)
  have hrn (y : V a) : 0 ≤ r y := by
    by_cases hz : z = 0
    · simp [r, hz, hn y]
    let t := -(z ⬝ᵥ y) / vecSq z
    have hx := hg.translate hgn hg0 y t
    have hshift : r (y + t • z) = r y := by
      unfold g at hx
      unfold r
      rw [vs_lin, dotProduct_comm y z] at hx
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dot_self]
      linarith only [hx]
    have ht₀ : z ⬝ᵥ (y + t • z) = 0 := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dot_self,
        show t * vecSq z = -(z ⬝ᵥ y) from div_mul_cancel₀ _ (vs_pos hz).ne', add_neg_cancel]
    rw [← hshift, show r (y + t • z) = f (y + t • z) by simp [r,ht₀]]
    exact hn _
  have hrt : ∑ i, r (basis i) ≤ 0 := by
    simp only [r, dot_basis, Finset.sum_sub_distrib]
    exact sub_nonpos.mpr ht
  exact sub_eq_zero.mp (hr.zero_of_trace hrn hrt x)

end Quadratic

end Reduction

end TensorFrontiers.TR19
