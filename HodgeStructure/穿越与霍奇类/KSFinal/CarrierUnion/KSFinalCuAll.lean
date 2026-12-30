import KSFinalCuNet

namespace KSFinal
namespace CarrierUnion

open Finset

variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]

def Allow (S : I → Set ℤ) (i : I) (x : ℤ) : Prop := x ∈ S i ∨ -x ∈ S i

/-- The output consists only of finite sets of positive integers,
each divisible by four. One family works for every query and budget. -/
theorem all (U : T → (I → ℕ) → Prop)
    (up : ∀ t a b, U t a → a ≤ b → U t b)
    (z : ∀ t, ¬ U t 0) :
    ∃ (S : I → Set ℤ) (m : T → ℤ),
      (∀ i, (S i).Finite) ∧ (∀ i x, x ∈ S i → 4 ≤ x ∧ 4 ∣ x) ∧
      (∀ t, 4 ≤ m t ∧ 4 ∣ m t) ∧ Function.Injective m ∧
      ∀ t b, Use (Allow S) b (m t) ↔ U t b := by
  classical
  obtain ⟨d,m,a,c,e,h⟩ := simultaneous U up z
  let S : I → Set ℤ := fun i => {x | ∃ j s, paint (need U) j s = i ∧ x = d j s}
  have eq : Allow S = offers (paint (need U)) d := by
    funext i x
    apply propext
    constructor
    · rintro (⟨j,s,p,y⟩|⟨j,s,p,y⟩)
      · exact ⟨j,s,p,.inl y⟩
      exact ⟨j,s,p,.inr (by omega)⟩
    rintro ⟨j,s,p,y|y⟩
    · exact .inl ⟨j,s,p,y⟩
    exact .inr ⟨j,s,p,by omega⟩
  refine ⟨S,m,?_,?_,c,e,?_⟩
  · intro i
    let f := fun p : Σ j, Slots (need U) j => d p.1 p.2
    refine (Set.finite_range f).subset ?_
    rintro _ ⟨j,s,_,rfl⟩
    exact ⟨⟨j,s⟩,rfl⟩
  · rintro _ _ ⟨j,s,_,rfl⟩
    exact a _ _
  intro t b
  rw [eq,use_iff,h]

end CarrierUnion
end KSFinal
