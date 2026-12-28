module

public import PairBBound.Charts

/-! PAIR-CHARTS. The true independent data vary by no more than the five corrected coordinates in the reciprocal chart. -/
@[expose] public section
namespace MultiplicationBudget.PairBBound
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open PairB

variable {z : Data} {t u v c f x u' v' c' f' x' δ : ℝ}

lemma make_close (z : Data) (ht : |t| ≤ 1) (hu : |u'-u| ≤ δ) (hv : |v'-v| ≤ δ)
    (hc : |c'-c| ≤ δ) (hf : |f'-f| ≤ δ) (hx : |x'-x| ≤ δ) :
    dist (make z t u' v' c' f' x') (make z t u v c f x) ≤ δ := by
  have hδ := (abs_nonneg _).trans hx
  have he : |-(x'+z.2.1 3*t)*t - -(x+z.2.1 3*t)*t| ≤ δ := by
    rw [show -(x'+z.2.1 3*t)*t - -(x+z.2.1 3*t)*t = -(x'-x)*t by ring,abs_mul,abs_neg]
    exact (mul_le_mul hx ht (abs_nonneg _) hδ).trans_eq (mul_one _)
  refine controls hδ ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [make,trial,hu,hv,hδ]
    simpa using he
  · intro i
    fin_cases i <;> simp [make,trial,hc,hf,hx,hδ]
  intro i;simp [make,trial,hδ]

lemma zero_column (h : cond z 1 t) (ht : |t| ≤ 1) :
    ∃ y, criterion y ∧ dist y z ≤ ‖PairB.x z‖ := by
  let y := make z t (z.1 2) (z.1 3) (-z.1 5) (-z.1 6) 0
  have hi : PairB.x y = 0 := by
    rw [show y = _ from rfl,make_x]
    funext i;fin_cases i <;> simp
  refine ⟨y,pass_reciprocal (make_cond ..) ?_,?_⟩
  · intro i j
    rw [hi];simp
  have hb (i : Fin 3) : |PairB.x z i| ≤ ‖PairB.x z‖ := by
    rw [←Real.norm_eq_abs];exact norm_le_pi_norm _ _
  have hn : |(0:ℝ)-PairB.x z 2| ≤ ‖PairB.x z‖ := by simpa using hb 2
  have hh : |-z.1 5-z.2.1 0| ≤ ‖PairB.x z‖ := by
    rw [show -z.1 5-z.2.1 0 = -(PairB.x z 0) by simp [PairB.x];ring,abs_neg]
    exact hb 0
  have hj : |-z.1 6-z.2.1 1| ≤ ‖PairB.x z‖ := by
    rw [show -z.1 6-z.2.1 1 = -(PairB.x z 1) by simp [PairB.x];ring,abs_neg]
    exact hb 1
  conv_lhs => arg 2;rw [cond_make h]
  exact make_close z ht (by simp) (by simp) hh hj hn

end
end MultiplicationBudget.PairBBound
