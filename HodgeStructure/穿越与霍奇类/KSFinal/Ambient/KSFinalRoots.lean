import KSFinalCriterion

namespace KSFinal
noncomputable section
open Polynomial
namespace Forms

variable {K : Type*} [Field K] [CharZero K]

/-- Four residual values with the marked direction commuting. -/
def evenRoots (a : K) : List K := [-16-2*a,-8-2*a,-(2*a),8-2*a]

/-- All residual values, with repetitions deliberately retained. -/
def rootsFor (a : K) : List K :=
  evenRoots a ++ [-12+2*a,-4+2*a,4+2*a,16+30*a]

omit [CharZero K] in
theorem interpolation (a : K) (p : Polynomial K) :
    (∀ k b, present k b → p.eval (weightEigenvalue a k b) = demand K k b) ↔
      p.eval (44+2*a) = 1 ∧ ∀ t ∈ rootsFor a, p.eval t = 0 := by
  let H := fun k b => p.eval (weightEigenvalue a k b) = demand K k b
  have h : (∀ k b, present k b → H k b) ↔ H 8 true ∧
      H 0 false ∧ H 2 false ∧ H 4 false ∧ H 6 false ∧ H 2 true ∧
      H 4 true ∧ H 6 true ∧ H 8 false := by
    constructor
    · intro he
      exact ⟨he 8 true (by simp [present]),he 0 false (by simp [present]),
        he 2 false (by simp [present]),he 4 false (by simp [present]),
        he 6 false (by simp [present]),he 2 true (by simp [present]),
        he 4 true (by simp [present]),he 6 true (by simp [present]),
        he 8 false (by simp [present])⟩
    · rintro ⟨h8,h0,h2,h4,h6,h2',h4',h6',h8'⟩ k b ⟨h1,hp,hb⟩
      cases b
      · have : k=0 ∨ k=2 ∨ k=4 ∨ k=6 ∨ k=8 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl <;> assumption
      · have := hb rfl
        have : k=2 ∨ k=4 ∨ k=6 ∨ k=8 := by omega
        rcases this with rfl|rfl|rfl|rfl <;> assumption
  change (∀ k b, present k b → H k b) ↔ _
  rw [h]
  norm_num [rootsFor,evenRoots,H,demand,weightEigenvalue]

end Forms
end
end KSFinal
