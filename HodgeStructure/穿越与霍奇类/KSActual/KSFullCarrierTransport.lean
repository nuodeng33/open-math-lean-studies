import KSFullCarrierRequirements

namespace KSCarrier
open CategoryTheory CategoryTheory.Limits
open scoped Matrix Manifold ContDiff
noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [HasShift C ℤ]

variable [Preadditive C] [∀ m : ℤ, (shiftFunctor C m).Additive]
    {U U' : Objects C} (r : Relabel U U') (x : Arrows U)

theorem individual (q : productsLive x) : allArrows x := by
  obtain ⟨a,_,c⟩ := q
  unfold opening at a
  unfold closing at c
  exact ⟨fun i e => (a false i) (by rw [e,ShiftedHom.zero_comp]),
    fun p i e => (a p i) (by rw [e,ShiftedHom.comp_zero]),
    fun p j e => (c p j) (by rw [e,ShiftedHom.zero_comp]),
    fun j e => (c false j) (by rw [e,ShiftedHom.comp_zero])⟩

theorem cancel (q : paired x) (flip : Bool) : signed x flip := by
  obtain ⟨l,m,r⟩ := q
  unfold opening at l
  unfold crossing at m
  unfold closing at r
  refine ⟨?_,?_,?_⟩
  · intro p
    cases flip <;> cases p <;> simp [ShiftedHom.neg_comp,ShiftedHom.comp_neg,l]
  · intro i j
    cases flip <;> simp [ShiftedHom.neg_comp,ShiftedHom.comp_neg,m]
  intro p
  cases flip <;> cases p <;> simp [ShiftedHom.neg_comp,ShiftedHom.comp_neg,r]

omit [∀ (m : ℤ), (shiftFunctor C m).Additive] in
omit [Preadditive C] in
theorem liftPair (q : paired x) : paired (carry r x) := by
  refine ⟨?_,?_,?_⟩
  · intro p
    rw [first,first,q.1]
  · intro i j
    rw [middle,middle,q.2.1]
  intro p
  rw [last,last,q.2.2]

omit [∀ (m : ℤ), (shiftFunctor C m).Additive] in
theorem liftLive (q : productsLive x) : productsLive (carry r x) := by
  refine ⟨?_,?_,?_⟩
  · intro p i
    rw [first]
    exact nonzero _ _ _ (q.1 p i)
  · intro i j p
    rw [middle]
    exact nonzero _ _ _ (q.2.1 i j p)
  intro p j
  rw [last]
  exact nonzero _ _ _ (q.2.2 p j)

theorem transfer (q : verified x) : verified (carry r x) := by
  have p := liftPair r x q.1
  have y := liftLive r x q.2.1
  exact ⟨p,y,individual _ y,cancel _ p⟩

end
end KSCarrier