import BettiPowerField

noncomputable section
namespace BettiPower
open Real

variable {I K L : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq I]

/-- The available moves need not commute. Each one fixes the other
coordinates and adds a fixed field element to the selected coordinate. -/
def Along (K : Type*) [Field K] [Algebra K L] (x b : I → L) : Prop :=
  ∀ i : I, ∀ a : ℤ, ∃ g : L →ₐ[K] L, (∀ j, g (b j) = b j) ∧
     ∀ j, g (x j) = x j + if j=i then b j * a else 0

theorem simultaneous {x b : I → L} (h : Along K x b) (z : I → ℤ) (s : Finset I) :
    ∃ g : L →ₐ[K] L, ∀ j, g (x j) = x j + if j ∈ s then b j * z j else 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨AlgHom.id K L,fun j => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨f,hb,hf⟩ := h i (z i)
    obtain ⟨g,hg⟩ := ih
    refine ⟨f.comp g,?_⟩
    intro j
    by_cases hji : j = i
    · subst j
      simp [hg,hf,hi]
    · have hx : f (x j) = x j := by simpa [hji] using hf j
      rw [AlgHom.comp_apply,hg,map_add,hx]
      by_cases hj : j ∈ s <;> simp [hji,hj,hb]

theorem all_axes [CharZero L] [Fintype I] {x b : I → L}
    (hb : ∀ i, b i ≠ 0) (h : Along K x b) : AlgebraicIndependent K x := by
  apply independent x b hb
  intro z
  obtain ⟨g,hg⟩ := simultaneous h z Finset.univ
  exact ⟨g,fun i => by simpa using hg i⟩

end BettiPower
