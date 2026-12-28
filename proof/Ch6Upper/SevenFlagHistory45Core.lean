module
public import Ch6Upper.Ch6SevenFlagTrailData
public import Mathlib.Data.List.Basic
public import Ch6Upper.SevenFlagHistoryHelper

@[expose] public section

/-! Exact history decomposition primitives for the original seven-product
normal form. They preserve the actual spaces and monic factors. -/
namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section
variable {K : Type} [Field K]

/-- A chronological last step is recovered with equality of the terminal
register, not merely membership in an unrelated space. -/
theorem ActualTrail.peel_last {V : Space K} {s : State} (h : ActualTrail V s)
    {pr : List Edge} {a b z : ℕ} (he : s.path=pr++[(a,b,z)]) :
    ∃ (W : Space K) (t : State) (f g v u : K[X]),
      ActualTrail W t ∧ t.path=pr ∧ NormalizedStep W t.old f g v u ∧
      f.natDegree=a ∧ g.natDegree=b ∧ (f*g-v).natDegree=z ∧ V=adjoin W (f*g) := by
  cases h with
  | start =>
    change ([] : List Edge) = pr ++ [(a,b,z)] at he
    simp at he
  | @step W t f g v u old data =>
    change t.path++[(f.natDegree,g.natDegree,(f*g-v).natDegree)]=_ at he
    obtain ⟨hp,hl⟩ := List.append_inj' he (by rfl)
    have heq : (f.natDegree,g.natDegree,(f*g-v).natDegree)=(a,b,z) := by simpa using hl
    exact ⟨W,t,f,g,v,u,old,hp,data,congrArg Prod.fst heq,
      congrArg (fun e : Edge=>e.2.1) heq,congrArg (fun e : Edge=>e.2.2) heq,rfl⟩


#print axioms ActualTrail.peel_last
end
end MF25.SevenFlag
