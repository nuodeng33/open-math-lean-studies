module

public import TR03.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! One lower-barrier shift. A scalar sum-of-squares argument controls
the inverse-square trace after advancing the barrier. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Reverse
open Matrix Finset
variable {ι : Type*} [Fintype ι] {χ : ℝ}

theorem scalar_shift {g q : ι → ℝ} (hc : 0 < χ) (hg : ∀ i, 0 ≤ g i)
    (hq : ∀ i, 0 ≤ q i) (h : ∀ i, χ * (g i - q i) = g i * q i)
    (hb : ∑ i, q i ≤ χ) :
    let Δ := (∑ i, g i) - ∑ i, q i
    0 ≤ Δ ∧ Δ*(χ+Δ) ≤ ∑ i, g i * g i := by
  let Δ := (∑ i, g i) - ∑ i, q i
  have he : ∑ i, g i * q i = χ*Δ := by
    simp only [← h,← mul_sum,sum_sub_distrib,Δ]
  have hΔ : 0 ≤ Δ := nonneg_of_mul_nonneg_right
    (he ▸ sum_nonneg (s := univ) (fun i _ => mul_nonneg (hg i) (hq i))) hc
  refine ⟨hΔ,?_⟩
  have hs : 0 ≤ ∑ i, ((g i - Δ)^2 * q i) :=
    sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hq i)
  have hstep (i : ι) : (g i-Δ)^2 * q i =
      χ*(g i * g i) - (χ+2*Δ)*(g i * q i) + Δ^2*q i := by
    linarith only [congrArg (fun z : ℝ => z*g i) (h i)]
  simp only [hstep,sum_add_distrib,sum_sub_distrib,← mul_sum,he] at hs
  change Δ*(χ+Δ) ≤ _
  apply le_of_mul_le_mul_left _ hc
  linarith only [hs,mul_le_mul_of_nonneg_left hb (sq_nonneg Δ)]

theorem strict_gap {l : ι → ℝ} (hl : Positive l)
    (hN : 2 ≤ Fintype.card ι) (hb : ∑ i, (l i)⁻¹ ≤ χ) (i : ι) :
    (l i)⁻¹ < χ := by
  classical
  have he : (univ.erase i).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem (mem_univ i),card_univ]; omega)
  rw [← add_sum_erase _ _ (mem_univ i)] at hb
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (sum_pos (fun j _ => inv_pos.mpr (hl j)) he)) hb

theorem scalar_barrier {l : ι → ℝ} (hl : Positive l) (hc : 0 < χ)
    (hN : 2 ≤ Fintype.card ι) (hb : ∑ i, (l i)⁻¹ ≤ χ) :
    let g := fun i => (l i - χ⁻¹)⁻¹
    Positive (fun i => l i - χ⁻¹) ∧
      ((∑ i, g i) - χ) * (∑ i, g i) ≤ ∑ i, g i * g i := by
  have hp : Positive (fun i => l i-χ⁻¹) := by
    intro i
    have h := strict_gap hl hN hb i
    exact sub_pos.mpr (by simpa using (one_div_lt_one_div_of_lt (inv_pos.mpr (hl i)) h))
  let g := fun i => (l i-χ⁻¹)⁻¹
  let q := fun i => (l i)⁻¹
  have h (i : ι) : χ*(g i-q i)=g i*q i := by
    have h₁ : g i * (l i-χ⁻¹) = 1 := inv_mul_cancel₀ (hp i).ne'
    have h₂ : q i * l i = 1 := inv_mul_cancel₀ (hl i).ne'
    linarith only [congrArg (fun z : ℝ => z * (χ*q i)) h₁,
      congrArg (fun z : ℝ => z * (χ*g i)) h₂,
      congrArg (fun z : ℝ => z * (g i*q i)) (inv_mul_cancel₀ hc.ne')]
  obtain ⟨hn,hb'⟩ := scalar_shift hc (fun i => (inv_pos.mpr (hp i)).le)
    (fun i => (inv_pos.mpr (hl i)).le) h hb
  refine ⟨hp,?_⟩
  change ((∑ i, g i)-χ)*(∑ i, g i) ≤ _
  have hu : 0 ≤ ∑ i, g i := sum_nonneg fun i _ => (inv_pos.mpr (hp i)).le
  change ∑ i, q i ≤ χ at hb
  change ((∑ i, g i) - ∑ i, q i)*(χ+((∑ i, g i)-∑ i, q i)) ≤ _ at hb'
  exact (mul_le_mul (sub_le_sub_left hb _) (by linarith only [hb]) hu hn).trans hb'

variable [DecidableEq ι] {A : Sq ι}

theorem gram_shift (l : ι → ℝ) (V : Ortho ι) (c : ℝ) :
    gram (fun i => l i-c) V = gram l V - c • (1 : Sq ι) := by
  have hd : diagonal (fun i => l i-c) = diagonal l - c • (1 : Sq ι) := by
    rw [smul_one_eq_diagonal,← diagonal_sub]
  rw [gram,gram,hd,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,orth]

theorem trace_barrier (hA : A.PosDef) (hc : 0 < χ)
    (hN : 2 ≤ Fintype.card ι) (hb : (A⁻¹).trace ≤ χ) :
    let B := A - χ⁻¹ • (1 : Sq ι)
    B.PosDef ∧ ((B⁻¹).trace-χ)*(B⁻¹).trace ≤ (B⁻¹*B⁻¹).trace := by
  let l := hA.isHermitian.eigenvalues
  have hl : Positive l := hA.eigenvalues_pos
  obtain ⟨V,hV⟩ := real_diag hA.isHermitian
  change gram l V = A at hV
  rw [← hV,gram_inv hl,gram_trace] at hb
  obtain ⟨hp,hh⟩ := scalar_barrier hl hc hN hb
  rw [← hV,← gram_shift]
  refine ⟨gram_pos hp V,?_⟩
  rw [gram_inv hp,gram_product,gram_trace,gram_trace]
  exact hh

end TR03.Reverse
