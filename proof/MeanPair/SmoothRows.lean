module

public import MeanPair.Smooth

/-! MEAN-PAIR. The three normalized residuals are locally continuously differentiable whenever both endpoint rows survive. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Set
noncomputable section

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {x : Y} {f g a : Y → ℝ[X]} {u : Y → ℝ}

lemma smooth_rebuild {n : ℕ} (s : Y → Row n) (h : ∀ i, ContDiffAt ℝ 1 (fun y => s y i) x) :
    Smooth x (fun y => rebuild n (s y)) := by
  intro j
  by_cases hj : j < n+1
  · simp only [show ∀ y, (rebuild n (s y)).coeff j = s y ⟨j,hj⟩ from
      fun y => rebuild_co n (s y) ⟨j,hj⟩]
    exact h _
  simp only [fun z => rebuild_zero n z (by omega : n < j)]
  exact contDiffAt_const

lemma smooth_unitize {n : ℕ} (s : Y → Row n) (h : ∀ i, ContDiffAt ℝ 1 (fun y => s y i) x)
    (hn : s x (Fin.last n) ≠ 0) : Smooth x (fun y => unitize n (s y)) :=
  (smooth_rebuild s h).cmul ((h _).inv hn)

lemma regular_open : IsOpen {z | Regular z} := by
  have h₁ : Continuous (fun z : Grid => z.1 (Fin.last 16)) := by fun_prop
  have h₂ : Continuous (fun z : Grid => z.2 (Fin.last 12)) := by fun_prop
  exact (isOpen_ne_fun h₁ continuous_const).inter (isOpen_ne_fun h₂ continuous_const)

lemma regular_rows {z : Grid} (hz : Regular z) :
    ContDiffAt ℝ 1 rRow z ∧ ContDiffAt ℝ 1 bRow z ∧ ContDiffAt ℝ 1 cRow z := by
  have hm : Smooth z monicM := smooth_unitize (n:=16) Prod.fst (by intro i;fun_prop) hz.1
  have hd : Smooth z monicD := smooth_unitize (n:=12) Prod.snd (by intro i;fun_prop) hz.2
  exact ⟨(hm.sub (hd.mul (hm.division hd 12))) 11,
    ((hm.sub hm.octic.sq) 7).div_const _,
    (hd.sub (hm.octic.mul (hd.division hm.octic 8))) 7⟩

lemma regular_continuous {z : Grid} (hz : Regular z) : ContinuousAt cost z := by
  obtain ⟨r,b,c⟩ := regular_rows hz
  exact r.continuousAt.abs.min (b.continuousAt.abs.max c.continuousAt.abs)

end
end MultiplicationBudget.MeanPair
