module

public import RA18.SparsePositiveLeverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A tight nonnegative chart. Overlap of column supports on the
exterior side, together with absence of empty rows on the basis side,
forces strict positivity of an absolute-value null vector. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Positive
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {C : Matrix κ ι ℝ} {d : ι → ℝ} {e : κ → ℝ} {x : ι → ℝ}

omit [Fintype ι] [Fintype κ] in
structure Spread (C : Matrix κ ι ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ C j i
  cover : ∀ i, ∃ j, 0 < C j i
  meet : ∀ j k, ∃ i, 0 < C j i ∧ 0 < C k i

def energy (C : Matrix κ ι ℝ) (d : ι → ℝ) (e : κ → ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i, (1-d i)*(x i)^2) - ∑ j, e j * ((C *ᵥ x) j)^2

private def cross (C : Matrix κ ι ℝ) (d : ι → ℝ) (e : κ → ℝ)
    (x y : ι → ℝ) : ℝ :=
  (∑ i, (1-d i)*(x i*y i)) - ∑ j, e j * ((C *ᵥ x) j * (C *ᵥ y) j)

private theorem expand (C : Matrix κ ι ℝ) (d : ι → ℝ) (e : κ → ℝ)
    (x y : ι → ℝ) (t : ℝ) :
    energy C d e (y+t • x) = energy C d e y + 2*t*cross C d e x y + t^2*energy C d e x := by
  have h₁ (i) : (1-d i)*((y+t • x) i)^2 = (1-d i)*(y i)^2 +
      2*t*((1-d i)*(x i*y i)) + t^2*((1-d i)*(x i)^2) := by
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
  have h₂ (j) : e j * ((C *ᵥ (y+t • x)) j)^2 = e j * ((C *ᵥ y) j)^2 +
      2*t*(e j * ((C *ᵥ x) j * (C *ᵥ y) j)) + t^2*(e j * ((C *ᵥ x) j)^2) := by
    rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
  unfold energy cross
  simp_rw [h₁,h₂]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,← mul_sum,← mul_sum]
  ring

theorem stationary (hp : ∀ y, 0 ≤ energy C d e y) (hx : energy C d e x = 0)
    (i : ι) : (1-d i)*x i = ∑ j, e j * ((C *ᵥ x) j * C j i) := by
  classical
  let y : ι → ℝ := Pi.single i 1
  have he : cross C d e x y = 0 := by
    by_contra hn
    have hh := hp (y + (-(energy C d e y+1)/(2*cross C d e x y)) • x)
    rw [expand,hx,mul_zero,add_zero] at hh
    have hs : 2*(-(energy C d e y+1)/(2*cross C d e x y))*cross C d e x y =
        -(energy C d e y+1) := by field_simp
    linarith
  simpa [cross,y,mulVec_single_one,Pi.single_apply] using sub_eq_zero.mp he

private theorem abs_null (hc : Spread C) (he : ∀ j, 0 < e j)
    (hp : ∀ y, 0 ≤ energy C d e y) (hx : energy C d e x = 0) :
    let y := fun i => |x i|
    energy C d e y = 0 ∧ ∀ j, ((C *ᵥ y) j)^2 = ((C *ᵥ x) j)^2 := by
  let y := fun i => |x i|
  have hs (j) : |(C *ᵥ x) j| ≤ (C *ᵥ y) j := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact le_of_eq <| sum_congr rfl fun i _ => by rw [abs_mul,abs_of_nonneg (hc.nonneg j i)]
  have hall (j) : 0 ≤ e j * ((C *ᵥ y) j)^2 - e j * ((C *ᵥ x) j)^2 :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (sq_le_sq.mpr
      ((hs j).trans (le_abs_self _))) (he j).le)
  have hsum := sum_nonneg (s := univ) (fun j _ => hall j)
  have hz := hp y
  have hi : (∑ j, (e j * ((C *ᵥ y) j)^2 - e j * ((C *ᵥ x) j)^2)) =
      energy C d e x - energy C d e y := by
    unfold energy
    simp only [y,sq_abs,sum_sub_distrib]
    ring
  have ht := le_antisymm (hi.trans_le (by linarith only [hx,hz])) hsum
  refine ⟨by change energy C d e y = 0; linarith only [hi,ht,hx],fun j => ?_⟩
  exact mul_left_cancel₀ (he j).ne' (sub_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun j _ => hall j)).mp ht j (mem_univ _)))

omit [Fintype κ] in
theorem Spread.row_pos (hc : Spread C) {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i)
    {j : κ} {i : ι} (hji : 0 < C j i) (hi : 0 < y i) : 0 < (C *ᵥ y) j :=
  (mul_pos hji hi).trans_le (single_le_sum (f := fun a => C j a * y a)
    (fun a _ => mul_nonneg (hc.nonneg _ _) (hy a)) (mem_univ i))

theorem positive_null (hc : Spread C) (he : ∀ j, 0 < e j)
    (hp : ∀ y, 0 ≤ energy C d e y) (hn : x ≠ 0) (hx : energy C d e x = 0) :
    (∀ j, (C *ᵥ x) j ≠ 0) ∧
      ∃ y, energy C d e y = 0 ∧ (∀ i, 0 < y i) ∧ ∀ j, 0 < (C *ᵥ y) j := by
  let y := fun i => |x i|
  obtain ⟨hz,hs⟩ := abs_null hc he hp hx
  change energy C d e y = 0 at hz
  change ∀ j, ((C *ᵥ y) j)^2 = ((C *ᵥ x) j)^2 at hs
  have h0 (i) : 0 ≤ y i := abs_nonneg _
  have pos (j : κ) (hj : 0 < (C *ᵥ y) j) (i) (hi : 0 < C j i) : 0 < y i := by
    have hu (k : κ) : 0 ≤ (C *ᵥ y) k := sum_nonneg fun a _ => mul_nonneg (hc.nonneg k a) (h0 a)
    have hl := (mul_pos (he j) (mul_pos hj hi)).trans_le
      (single_le_sum (f := fun k => e k * ((C *ᵥ y) k * C k i))
        (fun k _ => mul_nonneg (he k).le (mul_nonneg (hu k) (hc.nonneg k i))) (mem_univ j))
    rw [← stationary hp hz] at hl
    exact (h0 i).lt_of_ne (fun h => by rw [← h,mul_zero] at hl;exact hl.false)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨j,hj⟩ := hc.cover i
  have hy := hc.row_pos h0 hj (abs_pos.mpr hi)
  have ht (k : κ) : 0 < (C *ᵥ y) k := by
    obtain ⟨a,ha,hb⟩ := hc.meet j k
    exact hc.row_pos h0 hb (pos j hy a ha)
  refine ⟨fun k hk => ?_,y,hz,fun a => ?_,ht⟩
  · exact (sq_pos_of_ne_zero (ht k).ne').ne' (by rw [hs k,hk];norm_num)
  obtain ⟨k,hk⟩ := hc.cover a
  exact pos k (ht k) a hk

end RA18.Weight.Positive
