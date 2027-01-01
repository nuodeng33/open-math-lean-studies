import QCoverCut

open Finset
namespace QCover
variable {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]

/-- Different target dimensions in a single stratum are allowed. -/
theorem incidence (w : ∀ i, J i → ℕ) (d : I → ℕ)
    (occupied : ∀ i, 0 < Fintype.card (J i))
    (pos : ∀ i j, 0 < w i j)
    (le : ∀ i j, d i ≤ w i j)
    (base : ℕ)
    (bm : 2*base+(∑ i, ∑ j, w i j) ≤ 2*(base+∑ i, d i)) :
    (∃ i, Fintype.card (J i) = 1) ∨
    ((∀ i, Fintype.card (J i) = 2 ∧ ∀ j, w i j = d i) ∧
       ∑ i, Fintype.card (J i) = 2*Fintype.card I) := by
  by_cases h : ∃ i, Fintype.card (J i) = 1
  · exact .inl h
  refine .inr (pairs w d ?_ pos le base bm)
  intro i
  have h0 := occupied i
  have h1 : Fintype.card (J i) ≠ 1 := fun e => h ⟨i,e⟩
  omega

theorem oddSlot (w : ∀ i, J i → ℕ) (d : I → ℕ)
    (occupied : ∀ i, 0 < Fintype.card (J i))
    (pos : ∀ i j, 0 < w i j)
    (le : ∀ i j, d i ≤ w i j)
    (base : ℕ)
    (bm : 2*base+(∑ i, ∑ j, w i j) ≤ 2*(base+∑ i, d i))
    (odd : (∑ i, Fintype.card (J i)) % 2 = 1) :
    ∃ i, Fintype.card (J i) = 1 := by
  rcases incidence w d occupied pos le base bm with h|⟨_,h⟩
  · exact h
  rw [h] at odd
  omega

end QCover
