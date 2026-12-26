module

public import RA18.LinkLabels
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FunProp
import Mathlib.Algebra.BigOperators.Option

/-! A finite coding of the exceptional directions by oriented completions.
The sign uses a single chosen null vector of each incomplete selection. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

open Filter Topology
open scoped Classical
namespace Link

variable {b c x y : Fin r → ℝ} {T : Finset ι}

theorem signed_numeric {B C D E : ℝ} (hB : B ≠ 0)
    (hC : B^2 ≤ C^2) (hDE : 0 < D * E)
    (hgap : (D + (-E/C) * B)^2 < D^2) :
    B^2 ≤ B*C := by
  have hC' : 0 < C^2 := (sq_pos_of_ne_zero hB).trans_le hC
  have hc : C ≠ 0 := fun h => hC'.ne' (by rw [h];ring)
  have h : 0 < B*C := by
    have hne : D^2 * C^2 - (D + (-E/C)*B)^2 * C^2 =
        2 * (D*E)*(B*C) - (E*B)^2 := by field_simp;ring
    have ht := sub_pos.mpr (mul_lt_mul_of_pos_right hgap hC')
    rw [hne] at ht
    exact pos_of_mul_pos_right (lt_of_le_of_lt (sq_nonneg _) (sub_pos.mp ht))
      (mul_nonneg (by norm_num) hDE.le)
  have hh : (B^2)^2 ≤ (B*C)^2 := by
    rw [mul_pow,pow_two (B^2)]
    exact mul_le_mul_of_nonneg_left hC (sq_nonneg _)
  nlinarith only [hh,h,sq_nonneg B]

theorem same_cap (hp : ∀ z, 0 ≤ gap A w T z + (b ⬝ᵥ z)^2)
    (hq : ∀ z, 0 ≤ gap A w T z + (c ⬝ᵥ z)^2)
    (hx : gap A w T x + (b ⬝ᵥ x)^2 = 0)
    (hb : b ⬝ᵥ x ≠ 0) (hy : gap A w T y < 0)
    (hdir : 0 < (b ⬝ᵥ y)*(c ⬝ᵥ y)) :
    (b ⬝ᵥ x)^2 ≤ (b ⬝ᵥ x)*(c ⬝ᵥ x) := by
  have hs : (b ⬝ᵥ x)^2 ≤ (c ⬝ᵥ x)^2 := by linarith only [hx,hq x]
  have hc : c ⬝ᵥ x ≠ 0 := fun h => (sq_pos_of_ne_zero hb).not_ge (by simpa [h] using hs)
  let t := -(c ⬝ᵥ y)/(c ⬝ᵥ x)
  have he := gap_translate (S:=insertNone T) (A:=append A b) (w:=pay w 0 0)
    (fun z => by rw [gap_new]; exact hp z) (x:=x) (by rw [gap_new];exact hx) y t
  rw [gap_new,gap_new,dotProduct_add,dotProduct_smul,smul_eq_mul] at he
  have ht := hq (y+t • x)
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,show t = _ from rfl,
    div_mul_cancel₀ _ hc,add_neg_cancel] at ht
  apply signed_numeric hb hs hdir
  change (b ⬝ᵥ y + t * (b ⬝ᵥ x))^2 < _
  linarith only [hy,he,ht]

end Link
end RA18.Weight
