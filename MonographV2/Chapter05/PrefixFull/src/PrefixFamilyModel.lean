import BudgetAsymptotics.Gates
import Mathlib.LinearAlgebra.Matrix.ToLin
open Polynomial Matrix Set MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
namespace MF25.PrefixFreedom
noncomputable section
abbrev CutMat:=Matrix (Fin 17) (Fin 17) ℝ
def coords17 (p:ℝ[X]) : Fin 17→ℝ := fun i=>p.coeff i.val
def CutRep (V:Space ℝ) (P:CutMat) : Prop := ∀ p:ℝ[X],p∈V ↔ p.natDegree≤16 ∧ coords17 p∈LinearMap.range P.mulVecLin

inductive FamilyHistory (A:Set CutMat) (b:ℕ) : ℕ→Space ℝ→Prop where
  | start : FamilyHistory A b 0 (inputs ℝ)
  | step {n:ℕ} {V:Space ℝ} {f g:ℝ[X]} (old:FamilyHistory A b n V)
      (left:f∈V) (right:g∈V) (bound:(f*g).natDegree≤b)
      (cut:n=4→∃ P∈A,CutRep V P) : FamilyHistory A b (n+1) (adjoin V (f*g))

 def familyOutputs (A:Set CutMat) (m r:ℕ) : Set (Fin (r+1)→ℝ) :=
  {y | ∃ n≤m, ∃ b:ℕ,∃ V:Space ℝ,∃ p:ℝ[X], FamilyHistory A b n V ∧ p∈V ∧ p.natDegree=r ∧ y=(fun j=>p.coeff j.val)}
end
end MF25.PrefixFreedom
