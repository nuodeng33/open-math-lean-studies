module

public import PairC.Incidence
public import PairC.Limits

/-! PAIR-CHARTS. The chart at infinity for the second square parameter. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

variable {p : Base} {K : Six} {a B t : ℝ}

def W₁ (p : Base) (K : Six) (a t : ℝ) := t^2*K 3 + p 2 - 2*a*t*p 5
def W₂ (p : Base) (K : Six) (a t : ℝ) := t^2*K 4 + p 3 - 2*a*t*p 6
def W₃ (p : Base) (K : Six) (a t : ℝ) := t^2*K 5 + p 4 - 2*a*t*p 7

def Reciprocal (p : Base) (K : Six) (a t : ℝ) : Prop :=
  a^2 = K 0 ∧ a*W₁ p K a t = t*K 1 ∧ a*W₂ p K a t = t*K 2 ∧
  W₁ p K a t * W₂ p K a t = 2*W₃ p K a t ∧
  K 1*W₂ p K a t = K 2*W₁ p K a t

lemma Incidence.inverse (h : Incidence p K a B) (hb : B ≠ 0) : Reciprocal p K a B⁻¹ := by
  have h₁ : W₁ p K a B⁻¹ = lift₁ p K a B / B^2 := by
    rw [W₁,lift₁];field_simp
  have h₂ : W₂ p K a B⁻¹ = lift₂ p K a B / B^2 := by
    rw [W₂,lift₂];field_simp
  have h₃ : W₃ p K a B⁻¹ = lift₃ p K a B / B^2 := by
    rw [W₃,lift₃];field_simp
  rw [Reciprocal,h₁,h₂,h₃]
  refine ⟨h.square,?_,?_,?_,?_⟩
  · field_simp;linear_combination h.first
  · field_simp;linear_combination h.second
  · field_simp;linear_combination h.BB
  field_simp;linear_combination h.aB - h.Ba

lemma Reciprocal.test (h : Reciprocal p K a 0) : Test p K := by
  obtain ⟨ha,h₁,h₂,h₃,h₄⟩ := h
  simp [W₁,W₂,W₃] at h₁ h₂ h₃ h₄
  have he : p 4 = p 2*p 3/2 := by linarith
  by_cases hn : p 2 ≠ 0 ∨ p 3 ≠ 0
  · have hz : a = 0 := by tauto
    exact Or.inr (.inr (.inl (parallel_of_cross he hn (by rw [←ha,hz];ring) h₄)))
  push Not at hn
  exact Or.inr (.inr (.inr ⟨by rw [he,hn.1];ring,hn.1,hn.2,ha ▸ sq_nonneg a⟩))

end
end MultiplicationBudget.PairC
