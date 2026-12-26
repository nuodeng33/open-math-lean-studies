import Ch4.Quadratic
import PairCReal.Main

/-! Eliminate all additional real unknowns from the finite C test,
including the rank-drop cases. Only b still has to be sampled. -/
namespace MultiplicationBudget.PairDecision
open ABCCommon PairC
noncomputable section

def equations (p : Base) (K : Six) : Fin 3 → Quad :=
  ![⟨-p 2*K 0,K 1+2*K 0*p 5,-K 3⟩,
    ⟨-p 3*K 0,K 2+2*K 0*p 6,-K 4⟩,
    ⟨2*p 4*K 0^2,-4*K 0^2*p 7,2*K 0*K 5-K 1*K 2⟩]

def degenerate (p : Base) (K : Six) : Quad :=
  ⟨p 2*p 3-2*p 4,p 3*K 3+p 2*K 4-2*K 5,K 3*K 4⟩

def finiteSquare (p : Base) (K : Six) : Prop :=
  (0 < K 0 ∧ commonTest (equations p K)) ∨
  (K 0 = 0 ∧ K 1 = 0 ∧ K 2 = 0 ∧
    ((K 3 = 0 ∧ K 4 = 0) ∨ (degenerate p K).positiveTest))

def finiteMoving (p : Base) (K : Six) : Prop :=
  finiteSquare p K ∨ Axis K ∨
    (p 4 = p 2*p 3/2 ∧ (p 2 ≠ 0 ∨ p 3 ≠ 0) ∧ K 0 = 0 ∧ K 1*p 3 = K 2*p 2) ∨
    Singular p K

def cTrial (d : Data) (b : ℝ) :=
  Cross d b ∧ finiteMoving d.1 (trial d.1 d.2.1 d.2.2 b)

theorem equations_iff (p : Base) (K : Six) (z : ℝ) :
    (∀ i, (equations p K i).value z = 0) ↔ PositiveRoot p K z := by
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    simp [equations,Quad.value] at h₀ h₁ h₂
    refine ⟨?_,?_,?_⟩
    · linear_combination h₀
    · linear_combination h₁
    linear_combination -h₂
  rintro ⟨h₀,h₁,h₂⟩ i
  fin_cases i <;> simp [equations,Quad.value]
  · linear_combination h₀
  · linear_combination h₁
  linear_combination -h₂

theorem finiteSquare_iff (p : Base) (K : Six) : finiteSquare p K ↔ Square p K := by
  rw [square_iff,finiteSquare,commonTest_iff,positiveTest_iff]
  simp only [equations_iff,ZeroRoot]
  rfl

theorem finiteMoving_iff (p : Base) (K : Six) : finiteMoving p K ↔ Test p K := by
  rw [finiteMoving,Test,finiteSquare_iff]
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  apply or_congr _ Iff.rfl
  constructor
  · rintro ⟨h,h',h₀,hc⟩
    exact parallel_of_cross h h' h₀ hc
  rintro ⟨h,h',h₀,t,ha,hb⟩
  exact ⟨h,h',h₀,by rw [ha,hb]; ring⟩

theorem cTrial_iff (d : Data) (b : ℝ) : cTrial d b ↔ finiteTrial d b := by
  rw [cTrial,finiteTrial,finiteMoving_iff]

theorem criterion_no_auxiliary (d : Data) :
    criterion d ↔ (∃ b, cTrial d b) ∨ atInfinity d := by
  simp only [criterion,cTrial_iff]

#print axioms equations
#print axioms degenerate
#print axioms finiteSquare
#print axioms finiteMoving
#print axioms cTrial
#print axioms equations_iff
#print axioms finiteSquare_iff
#print axioms finiteMoving_iff
#print axioms cTrial_iff
#print axioms criterion_no_auxiliary
end
end MultiplicationBudget.PairDecision
