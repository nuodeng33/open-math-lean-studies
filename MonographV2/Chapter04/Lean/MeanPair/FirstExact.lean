module

public import MeanPair.Recipe

/-! MEAN-PAIR. The fifth-gate correction of rows ten, nine and seven, with a rational recipe. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

variable {a b d e u v w z μ : ℝ} {H Y r f g P Q : ℝ[X]}

variable {x : Recipe}

lemma Recipe.Fits.row7 (h : x.Fits D r a b) :
    r.coeff 7 = x.z*(x.w+x.u*b+x.v*a-D.coeff 7) := by
  linear_combination h.rseven+x.u*h.rnine+x.v*h.rten+
    x.z*(h.seven-x.u*h.nine-x.v*h.ten)

lemma Recipe.Fits.lift (h : x.Fits D r a b) (hd : Centered 12 D)
    (hr : r.natDegree ≤ 10) (hl : residue x.oct x.d x.e ≠ 0)
    (ha : residue x.oct a b ≠ 0) (μ : ℝ) :
    via 12 4 x.oct (firstTarget D r a b μ) D := by
  have hh : Centered 8 x.oct := stem_center _ _ _
  have hc : Fourth x.oct D := stem_fourth hd hl h.ten h.nine h.seven
  have hc₁ := high_diff (mul_high hh a b) hd
  have hd₁ := (natDegree_sub_le ..).trans
    (max_le hr ((natDegree_C_mul_le x.z _).trans hc₁))
  obtain ⟨i,j,k⟩ := stem_rows x.u x.v x.w a b
  have hy := three_high hd₁
    (by rw [coeff_sub,coeff_C_mul,coeff_sub,Recipe.oct,i,←h.rten,sub_self])
    (by rw [coeff_sub,coeff_C_mul,coeff_sub,Recipe.oct,j,←h.rnine,sub_self])
    (by rw [coeff_sub,coeff_C_mul,coeff_sub,Recipe.oct,k,←h.row7,sub_self])
  exact first_lift hd hh hc ha hy.1 hy.2 μ

theorem first_exact (h : Guard D r a b) (hd : Centered 12 D)
    (hr : r.natDegree ≤ 10) (μ : ℝ) :
    via 12 4 (recover D r a b).oct (firstTarget D r a b μ) D :=
  (recover_fits h.1).lift hd hr h.2.1 h.2.2 μ

end
end MultiplicationBudget.MeanPair
