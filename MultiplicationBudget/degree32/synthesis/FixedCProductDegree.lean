import Mathlib.Tactic

namespace MF25.FixedCProductDegree

variable {K : Type*} [Field K]

/-- Eliminating the last cross term of the projected square. -/
theorem recover (A B C D E F α β γ : K) (hB : B ≠ 0) (hγ : γ ≠ 0) :
    (∃ r : K, γ*r^2=B*C-A*D ∧ B*r-α*r^2=A*E ∧ C*r-β*r^2=A*F) ↔
    C*(γ*A*E+α*(B*C-A*D))=B*(γ*A*F+β*(B*C-A*D)) ∧
      (γ*A*E+α*(B*C-A*D))^2=γ*B^2*(B*C-A*D) := by
  constructor
  · rintro ⟨r,h₁,h₂,h₃⟩
    rw [mul_assoc γ A E, mul_assoc γ A F, ←h₁, ←h₂, ←h₃]
    constructor <;> ring
  · rintro ⟨hp,hq⟩
    let r := (γ*A*E+α*(B*C-A*D))/(γ*B)
    have h₁ : γ*r^2=B*C-A*D := by
      dsimp [r]
      field_simp
      linear_combination hq
    have h₂ : γ*(B*r)=γ*A*E+α*(B*C-A*D) := by dsimp [r]; field_simp
    have h₃ : γ*(C*r)=γ*A*F+β*(B*C-A*D) := by
      dsimp [r]
      field_simp
      linear_combination hp
    refine ⟨r,h₁,?_,?_⟩
    · apply mul_left_cancel₀ hγ
      linear_combination h₂-α*h₁
    · apply mul_left_cancel₀ hγ
      linear_combination h₃-β*h₁

theorem two_sheets (α β p q t s : K) :
    (α+p*t)*(β+q*s)-(α+p*s)*(β+q*t)=(α*q-β*p)*(s-t) := by ring

theorem corrected_degree : (4*6-(6*2-(3+4-2))-1 : ℤ)=16 := by decide

end MF25.FixedCProductDegree
#print axioms MF25.FixedCProductDegree.recover
#print axioms MF25.FixedCProductDegree.two_sheets
#print axioms MF25.FixedCProductDegree.corrected_degree
