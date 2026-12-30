import KSFullPairLift

namespace KSLocal.Cover
open KSKoszul

variable {C : Cover} {T I : Type*} [AddCommGroup T] [Fintype I] [DecidableEq I]

theorem mixedWitnesses (D : Descent (C.mix I)) (W : C.Frames T I) (i j : Bool)
    (v : ∀ a, (W a).v.meets (Reflection.which i j))
    {F G : ∀ a : C.index 0, Module.End (C.patch 0 a).R (PairBox I (C.patch 0 a).R)}
    (fx : ∀ a, (W a).L.mixedLift (W a).v (W a).cap i j false (F a))
    (fy : ∀ a, (W a).L.mixedLift (W a).v (W a).cap i j true (G a))
    (k : I) (a : C.index 0) [Nontrivial (W a).S] (hc : D.compatible ((C.mix I).initial F)) :
    ∃ x y, D.Cycle x ∧ D.Cycle y ∧ x 0 = (C.mix I).initial F ∧ y 0 = (C.mix I).initial G ∧
      D.EqualNonzero x y ∧ D.compatible ((C.mix I).initial G) := by
  apply D.initialPair _ _ hc
  · intro b
    exact (W b).L.mixedEqual _ _ i j (v b) (fx b) (fy b)
  · exact ⟨a,(W a).L.mixedNonzero _ _ i j (v a) k (fx a)⟩

theorem sourceWitnesses (D : Descent (C.out I)) (W : C.Frames T I) (p : Bool)
    (v : ∀ a, (W a).v.meets 4)
    {F G : ∀ a : C.index 0, FourBox I (C.patch 0 a).R}
    (fx : ∀ a, (W a).L.sourceLift (W a).v (W a).cap p false (F a))
    (fy : ∀ a, (W a).L.sourceLift (W a).v (W a).cap p true (G a))
    (k : I) (a : C.index 0) [Nontrivial (W a).S] (hc : D.compatible ((C.out I).initial F)) :
    ∃ x y, D.Cycle x ∧ D.Cycle y ∧ x 0 = (C.out I).initial F ∧ y 0 = (C.out I).initial G ∧
      D.EqualNonzero x y ∧ D.compatible ((C.out I).initial G) := by
  apply D.initialPair _ _ hc
  · intro b
    exact (W b).L.sourceEqual _ _ p (v b) (fx b) (fy b)
  · exact ⟨a,(W a).L.sourceNonzero _ _ p k (fx a)⟩

theorem targetWitnesses (D : Descent (C.inn I)) (W : C.Frames T I) (p : Bool)
    (v : ∀ a, (W a).v.meets 5)
    {F G : ∀ a : C.index 0, FourBox I (C.patch 0 a).R →ₗ[(C.patch 0 a).R] (C.patch 0 a).R}
    (fx : ∀ a, (W a).L.targetLift (W a).v (W a).cap p false (F a))
    (fy : ∀ a, (W a).L.targetLift (W a).v (W a).cap p true (G a))
    (k : I) (a : C.index 0) [Nontrivial (W a).S] (hc : D.compatible ((C.inn I).initial F)) :
    ∃ x y, D.Cycle x ∧ D.Cycle y ∧ x 0 = (C.inn I).initial F ∧ y 0 = (C.inn I).initial G ∧
      D.EqualNonzero x y ∧ D.compatible ((C.inn I).initial G) := by
  apply D.initialPair _ _ hc
  · intro b
    exact (W b).L.targetEqual _ _ p (v b) (fx b) (fy b)
  · exact ⟨a,(W a).L.targetNonzero _ _ p k (fx a)⟩

end KSLocal.Cover
