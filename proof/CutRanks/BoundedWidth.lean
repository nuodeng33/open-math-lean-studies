module

public import CutRanks.Windows

@[expose] public section
namespace MultiplicationBudget.CutRanks
open Polynomial
noncomputable section

open MeasureTheory ReverseBounds

variable {A D : Finset ℕ} {m b r n c k l : ℕ} {u : ℝ}

theorem covered_energy (hm : 0 < m) (hr : r ≤ totalCost m) (led : Ledger b D n c)
    (close : ∀ x ∈ D, ∃ y ∈ A, x ≤ y+r ∧ y ≤ x+r) (hu : 0 ≤ u) :
    2*u*((n:ℝ)-2) ≤ (c:ℝ)+n+u^2*(level (roof m)+breadth m*A.card) := by
  obtain ⟨f,hf,hp,area_low⟩ := all_mass led
  have hb : (∫ t, (2*u)*total D f t) ≤ ∫ t, total D f t*total D f t +
      (u^2)*majorant m A t := by
    apply integral_mono (hf.integrable.const_mul _)
      (hf.product.add ((majorant_integrable ..).const_mul _))
    intro t
    change 2*u * total D f t ≤ total D f t * total D f t + u^2 * majorant m A t
    by_cases zero : total D f t = 0
    · rw [zero,mul_zero,mul_zero,zero_add]
      exact mul_nonneg (sq_nonneg _) (majorant_nonneg ..)
    have high := mul_le_mul_of_nonneg_left (majorant_one hm hr hf close zero) (sq_nonneg u)
    nlinarith only [high,sq_nonneg (total D f t-u)]
  rw [integral_const_mul,integral_add hf.product ((majorant_integrable ..).const_mul _),
    integral_const_mul,majorant_area hm] at hb
  unfold area at area_low
  unfold power at hp
  linarith only [hb,hp,mul_le_mul_of_nonneg_left area_low (by positivity : 0 ≤ 2*u)]

variable {K : Type} [Field K] {V U E : Space K}

theorem Cut.packed (h : Cut k l r c V U E) (piv : Pivots V D) (led : Ledger b D k c)
    (hm : 0 < m) (hr : r ≤ totalCost m) (hu : 0 ≤ u)
    (small : 2*u^2*breadth m ≤ 2*(l:ℝ)+1) :
    2*u*((k:ℝ)-2)+r ≤ totalCost (k+l)+(k:ℝ)+(2*l+1)/2+u^2*level (roof m) := by
  obtain ⟨A,sub,apart,close⟩ := net D r
  have he := covered_energy hm hr led close hu
  have hi : (2*(l:ℝ)+1)*A.card + 2*(r+c:ℝ) ≤
      2*(totalCost (k+l):ℝ)+(2*l+1) := by exact_mod_cast h.apart piv sub apart
  have coeff := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) A.card)
  linarith only [he,hi,coeff]

theorem history_packed [CharZero K] {p : K[X]} (h : History b (k+l) V) (hit : p ∈ V)
    (hd : p.natDegree = r)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val))
    (hm : 0 < m) (hr : r ≤ totalCost m) (hu : 0 ≤ u)
    (small : 2*u^2*breadth m ≤ 2*(l:ℝ)+1) :
    2*u*((k:ℝ)-2)+r ≤ totalCost (k+l)+(k:ℝ)+(2*l+1)/2+u^2*level (roof m) := by
  obtain ⟨_,_,_,_,_,_,piv,led,hc⟩ := history_cut h hit hd hi
  exact hc.packed piv led hm hr hu small

end
end MultiplicationBudget.CutRanks
