module

public import TR03.Budget
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Selection of a common weighted set for two real decompositions of the
identity. We use a double barrier as in the deterministic sparsification
argument of Boutsidis, Drineas and Magdon-Ismail (2011). -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Dual
open Matrix Finset
variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] {A : Sq ι} {B : Sq κ}

omit [DecidableEq ι] in
theorem low_numbers [Nonempty ι] (l : ι → ℝ) (hl : Positive l)
    (ht : ∑ i, (l i)⁻¹ ≤ 3/4) :
    Positive (fun i => l i + (-1)) ∧
    0 < (∑ i, (l i + (-1))⁻¹) - ∑ i, (l i)⁻¹ ∧
    1/4 < (∑ i, (l i + (-1))⁻¹ * (l i + (-1))⁻¹) /
      ((∑ i, (l i + (-1))⁻¹) - ∑ i, (l i)⁻¹) - ∑ i, (l i + (-1))⁻¹ := by
  have hlo : Positive (fun i => l i + (-1)) := by
    intro i
    have hb := (single_le_sum (f := fun j => (l j)⁻¹)
      (fun j _ => (inv_pos.mpr (hl j)).le) (mem_univ i)).trans ht
    have he : (l i)⁻¹ < 1 := by linarith
    have h := (inv_lt_one₀ (hl i)).mp he
    dsimp
    linarith
  let g := fun i => (l i + (-1))⁻¹
  let q := fun i => (l i)⁻¹
  let z := (∑ i, g i) - ∑ i, q i
  have hg (i) : 0 < g i := inv_pos.mpr (hlo i)
  have hq (i) : 0 < q i := inv_pos.mpr (hl i)
  have hid (i) : g i - q i = g i * q i := by
    dsimp [g,q]
    have hr : 0 < l i + (-1) := hlo i
    have hs := hl i
    field_simp
    ring
  have hz : z = ∑ i, g i * q i := by
    unfold z
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => hid i
  have hzp : 0 < z := hz.symm ▸ sum_pos (fun i _ => mul_pos (hg i) (hq i)) univ_nonempty
  refine ⟨hlo,hzp,?_⟩
  change 1/4 < (∑ i, g i * g i)/z - ∑ i, g i
  rw [lt_sub_iff_add_lt,lt_div_iff₀ hzp]
  have main : 0 ≤ ∑ i, (g i*g i - g i*q i - 2*z*(g i*q i) + z^2*q i) := by
    refine sum_nonneg fun i _ => ?_
    have he := congrArg (fun x : ℝ => g i * x) (hid i)
    nlinarith only [he,mul_nonneg (sq_nonneg (g i - z)) (hq i).le]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← hz] at main
  change ∑ i, q i ≤ 3/4 at ht
  have hrel : ∑ i, g i = z + ∑ i, q i := (sub_add_cancel _ _).symm
  rw [hrel]
  nlinarith only [main,mul_le_mul_of_nonneg_left ht (sq_nonneg z),sq_pos_of_pos hzp,
    mul_le_mul_of_nonneg_right ht hzp.le]


omit [DecidableEq ι] in
theorem high_numbers [Nonempty ι] (l : ι → ℝ) (hl : Positive l)
    (ht : ∑ i, (l i)⁻¹ ≤ 1/8) :
    0 < (∑ i, (l i)⁻¹) - ∑ i, (l i + 8)⁻¹ ∧
    (∑ i, (l i + 8)⁻¹ * (l i + 8)⁻¹) /
      ((∑ i, (l i)⁻¹) - ∑ i, (l i + 8)⁻¹) + ∑ i, (l i + 8)⁻¹ ≤ 1/4 := by
  let g := fun i => (l i + 8)⁻¹
  let q := fun i => (l i)⁻¹
  let z := (∑ i, q i) - ∑ i, g i
  have hg (i) : 0 < g i := inv_pos.mpr (by linarith [hl i])
  have hq (i) : 0 < q i := inv_pos.mpr (hl i)
  have hid (i) : q i - g i = 8 * g i * q i := by
    dsimp [g,q]
    have hr : 0 < l i + 8 := by linarith [hl i]
    have hs := hl i
    field_simp
    ring
  have hgt (i) : g i < q i := sub_pos.mp ((hid i).symm ▸
    mul_pos (mul_pos (by norm_num : (0:ℝ)<8) (hg i)) (hq i))
  have hzp : 0 < z := sub_pos.mpr (sum_lt_sum_of_nonempty univ_nonempty fun i _ => hgt i)
  have hb : 8 * (∑ i, g i * g i) ≤ z := by
    unfold z
    rw [mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [hid,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hgt i).le (mul_pos (by norm_num) (hg i)).le
  have hc : (∑ i, g i * g i)/z ≤ 1/8 := (div_le_iff₀ hzp).mpr (by linarith)
  change ∑ i, q i ≤ 1/8 at ht
  refine ⟨hzp,?_⟩
  change (∑ i, g i * g i)/z + ∑ i, g i ≤ 1/4
  unfold z at hzp
  linarith

theorem low_shift [Nonempty ι] (h : A.PosDef) (ht : (A⁻¹).trace ≤ 3/4) :
    (A-1).PosDef ∧ 0 < ((A-1)⁻¹).trace - (A⁻¹).trace ∧
    1/4 < ((A-1)⁻¹ * (A-1)⁻¹).trace / (((A-1)⁻¹).trace - (A⁻¹).trace) - ((A-1)⁻¹).trace := by
  obtain ⟨V,hV⟩ := real_diag h.isHermitian
  let l := h.isHermitian.eigenvalues
  have hp : Positive l := h.eigenvalues_pos
  have hs : A - 1 = gram (fun i => l i + (-1)) V := by
    rw [gram_add,neg_one_smul]
    change _ = gram h.isHermitian.eigenvalues V + _
    rw [hV,sub_eq_add_neg]
  change gram l V = A at hV
  rw [← hV,gram_inv hp,gram_trace] at ht
  obtain ⟨hl,hi,hj⟩ := low_numbers l hp ht
  rw [hs,← hV,gram_inv hp,gram_inv hl,gram_product,gram_trace,gram_trace,gram_trace]
  exact ⟨gram_pos hl V,hi,hj⟩

theorem high_shift [Nonempty ι] (h : A.PosDef) (ht : (A⁻¹).trace ≤ 1/8) :
    (A+(8:ℝ) • (1:Sq ι)).PosDef ∧ 0 < (A⁻¹).trace - ((A+(8:ℝ) • (1:Sq ι))⁻¹).trace ∧
    ((A+(8:ℝ) • (1:Sq ι))⁻¹ * (A+(8:ℝ) • (1:Sq ι))⁻¹).trace /
      ((A⁻¹).trace - ((A+(8:ℝ) • (1:Sq ι))⁻¹).trace) + ((A+(8:ℝ) • (1:Sq ι))⁻¹).trace ≤ 1/4 := by
  obtain ⟨V,hV⟩ := real_diag h.isHermitian
  let l := h.isHermitian.eigenvalues
  have hp : Positive l := h.eigenvalues_pos
  have hp' : Positive (fun i => l i + 8) := fun i => by dsimp; linarith [hp i]
  change gram l V = A at hV
  rw [← hV,gram_inv hp,gram_trace] at ht
  rw [← hV,← gram_add,gram_inv hp,gram_inv hp',gram_product,gram_trace,gram_trace,gram_trace]
  exact ⟨gram_pos hp' V,high_numbers l hp ht⟩

end TR03.Dual
