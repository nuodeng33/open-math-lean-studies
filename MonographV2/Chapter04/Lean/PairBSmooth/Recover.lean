module

public import PairBSmooth.Matrix
public import PairBReal.Main

/-! PAIR-CHARTS. The complete inverse is smooth at all real coefficients, without the nonzero-residue guard. -/
@[expose] public section
namespace MultiplicationBudget.PairBSmooth
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open MeanPair (Smooth)
open PairBReal

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {z : Y}
  {F G : Y → ℝ[X]} {w x y : Y → ℝ}

lemma smooth_quartD (hf : Smooth z F) (hg : Smooth z G) :
    ContDiffAt ℝ 1 (fun i => quartD (F i) (G i)) z :=
  (contDiffAt_const.mul (hg 10)).sub (hf 18)

lemma smooth_quartE (hf : Smooth z F) (hg : Smooth z G) :
    ContDiffAt ℝ 1 (fun i => quartE (F i) (G i)) z :=
  (contDiffAt_const.mul (hg 9)).sub (hf 17)

lemma smooth_drop5 (hf : Smooth z F) (n : ℕ) : ContDiffAt ℝ 1 (fun i => drop5 (F i) n) z :=
  (hf _).sub ((hf _).mul (hf _))

lemma smooth_pivot (hf : Smooth z F) (hg : Smooth z G) (hw : ContDiffAt ℝ 1 w z)
    (hx : ContDiffAt ℝ 1 x z) (hy : ContDiffAt ℝ 1 y z) :
    ContDiffAt ℝ 1 (fun i => pivot (F i) (G i) (w i) (x i) (y i)) z := by
  have h₁ := smooth_quartD hf hg
  have h₂ := smooth_quartE hf hg
  have h₆ : ContDiffAt ℝ 1 (fun i => oct6 (F i) (G i)) z := (hf 18).sub (hg 10)
  have h₅ : ContDiffAt ℝ 1 (fun i => oct5 (F i) (G i)) z := (hf 17).sub (hg 9)
  have h₃ : ContDiffAt ℝ 1 (fun i => oct3 (F i) (G i)) z :=
    ((smooth_drop5 hf 20).sub (smooth_drop5 hg 12)).add (h₆.mul h₅)
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [pivot,enter] <;> fun_prop

lemma smooth_slot (hf : Smooth z F) (hg : Smooth z G) (n : ℕ) :
    ContDiffAt ℝ 1 (fun i => slot (F i) (G i) n) z := by
  have hp : ContDiffAt ℝ 1 (fun i => pivot (F i) (G i) 0 0 0) z :=
    smooth_pivot hf hg contDiffAt_const contDiffAt_const contDiffAt_const
  have hh := smooth_H hp
  have hs := hg.sub (hh.mul (smooth_L hp))
  exact ((hs 8).mul (hh n)).sub (hs n)

lemma smooth_solveBase (hf : Smooth z F) (hg : Smooth z G) :
    ContDiffAt ℝ 1 (fun i => solveBase (F i) (G i)) z := by
  have hu := smooth_slot hf hg 6
  have hv := smooth_slot hf hg 5
  exact smooth_pivot hf hg hu hv (((smooth_slot hf hg 3).sub
    ((smooth_quartE hf hg).mul hu)).sub ((smooth_quartD hf hg).mul hv))

theorem smooth_recover (hf : Smooth z F) (hg : Smooth z G) :
    ContDiffAt ℝ 1 (fun i => recover (F i) (G i)) z := by
  have hs := smooth_solveBase hf hg
  exact hs.prodMk (smooth_restore hs (hf.sub ((smooth_T hs).mul (smooth_H hs))))

end
end MultiplicationBudget.PairBSmooth
