module

public import PairBSmooth.Rows

/-! PAIR-CHARTS. Global smoothness of the ten visible coordinates, using the determinant-one recovery matrix. -/
@[expose] public section
namespace MultiplicationBudget.PairBSmooth
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open MeanPair

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : Y}
    {f g : Y → ℝ[X]} {p : Y → Base} {b c d e : Y → ℝ} {n : ℕ}

lemma smooth_col (hp : ContDiffAt ℝ 1 p x) (j : Fin 16) :
    Smooth x (fun i => col (p i) j) := by
  fin_cases j
  · exact smooth_fixed 1
  · exact smooth_fixed X
  · exact smooth_fixed (X^2)
  · exact smooth_fixed (X^3)
  · exact smooth_fixed (X^4)
  · exact (smooth_L hp).mul (smooth_fixed X)
  · exact (smooth_L hp).mul (smooth_fixed (X^2))
  · exact smooth_fixed (X^7)
  · exact smooth_H hp
  · exact (smooth_H hp).mul (smooth_fixed X)
  · exact (smooth_H hp).mul (smooth_fixed (X^2))
  · exact (smooth_H hp).mul (smooth_fixed (X^3))
  · exact smooth_T hp
  · exact (smooth_T hp).mul (smooth_fixed X)
  · exact (smooth_T hp).mul (smooth_fixed (X^2))
  exact (smooth_H hp).sq

lemma adj_smooth {ι : Type} [Fintype ι] [DecidableEq ι] {A : Y → Matrix ι ι ℝ}
    (h : ∀ i j, ContDiffAt ℝ 1 (fun z => A z i j) x) (i j : ι) :
    ContDiffAt ℝ 1 (fun z => (A z).adjugate i j) x := by
  simp only [Matrix.adjugate_apply,Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  apply ContDiffAt.mul contDiffAt_const
  apply contDiffAt_prod
  intro k _
  by_cases hk : σ k = j
  · simp only [hk,Matrix.updateRow_self];exact contDiffAt_const
  simp only [Matrix.updateRow_ne hk]
  exact h _ _

lemma inverse_mulVec_smooth {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Y → Matrix ι ι ℝ) (v : Y → ι → ℝ)
    (hadj : ∀ z, (A z)⁻¹ = (A z).adjugate)
    (h : ∀ i j, ContDiffAt ℝ 1 (fun z => A z i j) x)
    (hv : ∀ j, ContDiffAt ℝ 1 (fun z => v z j) x) :
    ContDiffAt ℝ 1 (fun z => Matrix.mulVec (A z)⁻¹ (v z)) x := by
  apply contDiffAt_pi.mpr
  intro i
  simp only [hadj,Matrix.mulVec,dotProduct]
  exact ContDiffAt.sum (fun j _ => (adj_smooth h i j).mul (hv j))

lemma smooth_readAll (hp : ContDiffAt ℝ 1 p x) (hf : Smooth x f) :
    ContDiffAt ℝ 1 (fun i => readAll (p i) (f i)) x :=
  inverse_mulVec_smooth (fun z => matrix (p z)) (fun z => observe (f z))
    (fun z => inv_adjugate (p z)) (fun i j => smooth_col hp j (exponent i))
    (fun j => hf (exponent j))

lemma smooth_principal {v : Y → Full} (h : ContDiffAt ℝ 1 v x) :
    ContDiffAt ℝ 1 (fun i => ABCCommon.principal (v i)) x := by
  unfold ABCCommon.principal
  apply ContDiffAt.prodMk
  all_goals
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> simp <;> exact contDiffAt_pi.mp h _

lemma smooth_oldPart {v : Y → Full} (h : ContDiffAt ℝ 1 v x) :
    ContDiffAt ℝ 1 (fun i => oldPart (v i)) x := by
  unfold oldPart
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp <;> exact contDiffAt_pi.mp h _

lemma smooth_restore (hp : ContDiffAt ℝ 1 p x) (hf : Smooth x f) :
    ContDiffAt ℝ 1 (fun i => restoreRows (p i) (f i)) x :=
  smooth_principal (smooth_readAll hp hf)

end
end MultiplicationBudget.PairBSmooth
