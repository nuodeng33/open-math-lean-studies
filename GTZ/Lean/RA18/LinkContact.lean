module

public import RA18.LinkRow
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FunProp
import Mathlib.Algebra.BigOperators.Option

/-! The boundary of the unit test. A successful nearby completion
forces a simple and detected kernel at a limiting contact. -/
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

variable {b c x : Fin r → ℝ} {T : Finset ι}

theorem gap_new (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ)
    (b : Fin r → ℝ) (T : Finset ι) (x : Fin r → ℝ) :
    gap (append A b) (pay w 0 0) (insertNone T) x = gap A w T x + (b ⬝ᵥ x)^2 := by
  rw [gap,sum_insertNone,pay_cost,gap]
  change (b ⬝ᵥ x)^2 + (∑ i ∈ T, ((A *ᵥ x) i)^2) - _ = _
  ring

theorem detected (hm : Minimum A w) (hc : T.card + 1 = r)
    (hp : ∀ y, 0 ≤ gap A w T y + (b ⬝ᵥ y)^2)
    (hx : x ≠ 0) (hz : gap A w T x + (b ⬝ᵥ x)^2 = 0)
    (hs : ∀ y, y ≠ 0 → 0 < gap A w T y + (c ⬝ᵥ y)^2) : b ⬝ᵥ x ≠ 0 := by
  intro h
  have hx' : gap A w T x = 0 := by simpa [h] using hz
  have hh : c ⬝ᵥ x ≠ 0 := by
    intro he
    exact (hs x hx).ne' (by simp [hx',he])
  obtain ⟨y,hy,hv⟩ := small_cut A (show T.card < r by omega)
  have hg : gap A w T y < 0 := by
    rw [gap,sum_eq_zero (fun i hi => by rw [hv _ hi];norm_num),zero_sub]
    exact neg_neg_of_pos (cost_pos hm.full hm.pos hy)
  let t := -(c ⬝ᵥ y)/(c ⬝ᵥ x)
  have ht : c ⬝ᵥ (y+t • x) = 0 := by
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul,show t = _ from rfl,div_mul_cancel₀ _ hh,add_neg_cancel]
  have he := gap_translate (S:=insertNone T) (A:=append A b) (w:=pay w 0 0)
    (fun z => by rw [gap_new]; exact hp z) (x:=x) (by rw [gap_new];exact hz) y t
  rw [gap_new,gap_new,dotProduct_add,dotProduct_smul,h,smul_zero,add_zero] at he
  have hl : gap A w T (y+t • x) < 0 := by linarith only [hg,he]
  have hw := hs (y+t • x) (fun h₁ => hl.ne (h₁ ▸ gap_zero _ _ _))
  rw [ht] at hw
  linarith only [hw,hl]

theorem outward (hb : sq b = 1) (hh : x ≠ 0) (ha : 0 ≤ b ⬝ᵥ x)
    {t : ℝ} (ht : 0 < t) : 1 < sq (b+t • x) := by
  have hi := (sq_nonnegative x).lt_of_ne (Ne.symm (mt (sq_zero_iff x).mp hh))
  rw [sq_dot] at hi hb
  rw [sq_dot,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_smul,smul_dotProduct,
    dotProduct_smul,dotProduct_comm x b,hb]
  simp only [smul_dotProduct,smul_eq_mul]
  linarith only [mul_pos (sq_pos_of_pos ht) hi,mul_nonneg ht.le ha]

end Link
end RA18.Weight
