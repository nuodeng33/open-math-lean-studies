module

public import ABCCommon.Data
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Real.Sqrt

/-! PAIR-CHARTS. The four square conditions of §3, in the fixed row order of (2). -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

abbrev Four := Fin 4 → ℝ
abbrev Six := Fin 6 → ℝ

def Square (p : Base) (K : Six) : Prop := ∃ x, q p x = K

def Axis (K : Six) : Prop :=
  K 0 = 0 ∧ ((K 2 = 0 ∧ K 4 = 0) ∨ (K 1 = 0 ∧ K 3 = 0))

def Parallel (p : Base) (K : Six) : Prop :=
  p 4 = p 2 * p 3 / 2 ∧ (p 2 ≠ 0 ∨ p 3 ≠ 0) ∧ K 0 = 0 ∧
  ∃ l : ℝ, K 1 = l*p 2 ∧ K 2 = l*p 3

def Singular (p : Base) (K : Six) : Prop :=
  p 4 = 0 ∧ p 2 = 0 ∧ p 3 = 0 ∧ 0 ≤ K 0

def Test (p : Base) (K : Six) : Prop :=
  Square p K ∨ Axis K ∨ Parallel p K ∨ Singular p K

variable {p p₀ : Base} {K N M : Six} {x : Four} {a B c f u v h w j b r s t : ℝ}

lemma square_rows (p : Base) (K : Six) :
    Square p K ↔ ∃ a B c f : ℝ, a^2 = K 0 ∧ 2*a*c = K 1 ∧ 2*a*f = K 2 ∧
      2*B*c-p 2*B^2+2*a*B*p 5 = K 3 ∧
      2*B*f-p 3*B^2+2*a*B*p 6 = K 4 ∧
      2*c*f-p 4*B^2+2*a*B*p 7 = K 5 := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x 0,x 1,x 2,x 3,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rintro ⟨a,B,c,f,h₁,h₂,h₃,h₄,h₅,h₆⟩
  refine ⟨![a,B,c,f],?_⟩
  funext i
  fin_cases i
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  exact h₆

lemma parallel_of_cross (hs : p 4 = p 2*p 3/2) (hn : p 2 ≠ 0 ∨ p 3 ≠ 0)
    (hz : K 0 = 0) (hcross : K 1*p 3 = K 2*p 2) : Parallel p K := by
  refine ⟨hs,hn,hz,?_⟩
  rcases hn with hn|hn
  · exact ⟨K 1/p 2, (div_mul_cancel₀ _ hn).symm,
      by rw [div_mul_eq_mul_div,hcross,mul_div_cancel_right₀ _ hn]⟩
  exact ⟨K 2/p 3,by rw [div_mul_eq_mul_div,← hcross,mul_div_cancel_right₀ _ hn],
    (div_mul_cancel₀ _ hn).symm⟩

end
end MultiplicationBudget.PairC
