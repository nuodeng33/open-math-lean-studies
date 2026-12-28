module

public import PairRows.Adjugate

/-! Put the sixteen coordinates in the order of equation (5), followed by T, H, X⁴, X², X and 1. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

abbrev MainRows := (Fin 4 → ℝ) × (Fin 6 → ℝ)
abbrev Auxiliary := Fin 6 → ℝ

def principal (w : Full) : MainRows :=
  (![w 14,w 13,w 11,w 7],![w 15,w 10,w 9,w 6,w 5,w 3])

def oldPart (w : Full) : Auxiliary := ![w 12,w 8,w 4,w 2,w 1,w 0]

def arrange (x : MainRows) (u : Auxiliary) : Full :=
  ![u 5,u 4,u 3,x.2 5,u 2,x.2 4,x.2 3,x.1 3,u 1,x.2 2,x.2 1,x.1 2,u 0,x.1 1,x.1 0,x.2 0]

lemma arrange_left (x : MainRows) (u : Auxiliary) :
    principal (arrange x u) = x ∧ oldPart (arrange x u) = u := by
  refine ⟨Prod.ext ?_ ?_,?_⟩
  all_goals funext i;fin_cases i <;> rfl

lemma arrange_right (w : Full) : arrange (principal w) (oldPart w) = w := by
  funext i;fin_cases i <;> rfl

def restoreRows (p : Base) (Y : ℝ[X]) := principal (readAll p Y)
def residualAux (p : Base) (Y : ℝ[X]) := oldPart (readAll p Y)

def writeRows (p : Base) (x : MainRows) :=
  remainderRows p (x.1 0) (x.1 1) (x.1 2) (x.1 3) x.2

def writeAux (p : Base) (u : Auxiliary) :=
  C (u 0)*T p + C (u 1)*H p + C (u 2)*X^4 + C (u 3)*X^2 + C (u 4)*X + C (u 5)

private lemma cont_push {α : Type*} [TopologicalSpace α] {n : ℕ}
    {x : α → ℝ} {xs : α → Fin n → ℝ} (hx : Continuous x) (hs : Continuous xs) :
    Continuous (fun z => Matrix.vecCons (x z) (xs z)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact hx
  | succ i =>
    simp only [Matrix.cons_val_succ]
    exact (continuous_apply i).comp hs

theorem cont_restore {α : Type*} [TopologicalSpace α] {p : α → Base} {Y : α → ℝ[X]}
    (hp : Continuous p) (hY : ContRows Y) : Continuous (fun z => restoreRows (p z) (Y z)) := by
  have h := cont_readAll hp hY
  unfold restoreRows principal
  apply Continuous.prodMk
  · exact cont_push ((continuous_apply 14).comp h) (cont_push ((continuous_apply 13).comp h)
      (cont_push ((continuous_apply 11).comp h) (cont_push ((continuous_apply 7).comp h)
      continuous_const)))
  exact cont_push ((continuous_apply 15).comp h) (cont_push ((continuous_apply 10).comp h)
    (cont_push ((continuous_apply 9).comp h) (cont_push ((continuous_apply 6).comp h)
    (cont_push ((continuous_apply 5).comp h) (cont_push ((continuous_apply 3).comp h)
    continuous_const)))))

theorem cont_aux {α : Type*} [TopologicalSpace α] {p : α → Base} {Y : α → ℝ[X]}
    (hp : Continuous p) (hY : ContRows Y) : Continuous (fun z => residualAux (p z) (Y z)) := by
  have h := cont_readAll hp hY
  unfold residualAux
  exact cont_push ((continuous_apply 12).comp h) (cont_push ((continuous_apply 8).comp h)
    (cont_push ((continuous_apply 4).comp h) (cont_push ((continuous_apply 2).comp h)
    (cont_push ((continuous_apply 1).comp h) (cont_push ((continuous_apply 0).comp h)
    continuous_const)))))

end
end MultiplicationBudget.ABCCommon
