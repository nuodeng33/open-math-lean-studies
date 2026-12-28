module

public import PairBSmooth.Recover
public import PairBBound.Residual
public import PairLaurent.Main

/-! PAIR-CHARTS. A smooth vector of polynomial obstructions with all moving angles kept as independent variables. -/
@[expose] public section
namespace MultiplicationBudget.PairBSmooth
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open PairB PairBReal PairPrefix MeanPair PairBBound PairLaurent

abbrev TestVec := ℝ × ℝ × ℝ × (Fin 3 → Fin 3 → ℝ)

def compute (u : Ordinary) := normal 20 (fromVec 20 u.1)
def partner (u : Ordinary) := normal 12 (fromVec 12 u.2)

def rawError (u : Ordinary) := errorB (compute u) (partner u)
def dataB (u : Ordinary) := PairBReal.recover (corrected (compute u) (partner u)) (partner u)
def eta (u : Ordinary) := |rawError u| + minimum (dataB u)
def regular (u : Ordinary) := (fromVec 20 u.1).coeff 20 ≠ 0 ∧ (fromVec 12 u.2).coeff 12 ≠ 0

def obstruction (u : Ordinary × ℝ × ℝ) : TestVec :=
  let z := dataB u.1
  let p := u.2.1
  let q := u.2.2
  (rawError u.1,q*z.2.1 2+p*z.1 4,q*z.2.1 3+p*z.1 7,minor (x z) (hom z p q))

lemma error_nonneg (u : Ordinary) : 0 ≤ eta u := by
  obtain ⟨v,hv⟩ := minimum_attained (dataB u)
  exact add_nonneg (abs_nonneg _) ((cost_nonneg _ v).trans_eq hv.symm)

lemma obstruction_formula (u : Ordinary) (v : Angle) :
    eta u ≤ 4*‖obstruction (u,v.1)‖ := by
  set w := obstruction (u,v.1)
  have ha : |w.1| ≤ ‖w‖ := by rw [←Real.norm_eq_abs];exact norm_fst_le w
  have hb : |w.2.1| ≤ ‖w‖ := by
    rw [←Real.norm_eq_abs];exact (norm_fst_le w.2).trans (norm_snd_le w)
  have hc : |w.2.2.1| ≤ ‖w‖ := by
    rw [←Real.norm_eq_abs];exact ((norm_fst_le w.2.2).trans
      (norm_snd_le w.2)).trans (norm_snd_le w)
  have hd : ‖w.2.2.2‖ ≤ ‖w‖ :=
    ((norm_snd_le w.2.2).trans (norm_snd_le w.2)).trans (norm_snd_le w)
  refine (add_le_add le_rfl (minimum_le (dataB u) v)).trans ?_
  change |w.1|+(|w.2.1|+|w.2.2.1|+‖w.2.2.2‖) ≤ 4*‖w‖
  linarith

lemma obstruction_zero (u : Ordinary) (v : Angle) :
    obstruction (u,v.1) = 0 ↔ rawError u = 0 ∧ test (dataB u) v.1.1 v.1.2 := by
  simp only [obstruction,Prod.mk_eq_zero,test,parallel]
  rw [← wedge_zero, wedge, norm_eq_zero]

lemma regular_open : IsOpen {z | regular z} :=
  (isOpen_ne_fun ((cont_read 20 20).comp continuous_fst) continuous_const).inter
    (isOpen_ne_fun ((cont_read 12 12).comp continuous_snd) continuous_const)

end
end MultiplicationBudget.PairBSmooth
