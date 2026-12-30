import KSFullCover

namespace KSLocal.Cover
open KSKoszul

variable {C : Cover} {T I : Type*} [AddCommGroup T] [Fintype I] [DecidableEq I]

abbrev Frames (C : Cover) (T I : Type*) [AddCommGroup T] [Fintype I] [DecidableEq I] :=
  ∀ a : C.index 0, Frame (C.patch 0 a) T I

theorem mixed (D : Descent (C.mix I)) {x y : (C.mix I).Total} (hx : D.Cycle x) (hy : D.Cycle y)
    (W : C.Frames T I) (i j : Bool) (v : ∀ a, (W a).v.meets (Reflection.which i j))
    (fx : ∀ a, (W a).L.mixedLift (W a).v (W a).cap i j false (x 0 a 3 3))
    (fy : ∀ a, (W a).L.mixedLift (W a).v (W a).cap i j true (y 0 a 3 3))
    (k : I) (a : C.index 0) [Nontrivial (W a).S] : D.EqualNonzero x y := by
  apply D.nonzeroClasses hx hy
  · intro b
    exact (W b).L.mixedEqual _ _ i j (v b) (fx b) (fy b)
  · intro z
    exact (W a).L.mixedNonzero _ _ i j (v a) k (fx a) (z a)

theorem source (D : Descent (C.out I)) {x y : (C.out I).Total} (hx : D.Cycle x) (hy : D.Cycle y)
    (W : C.Frames T I) (p : Bool) (v : ∀ a, (W a).v.meets 4)
    (fx : ∀ a, (W a).L.sourceLift (W a).v (W a).cap p false (x 0 a 3 3))
    (fy : ∀ a, (W a).L.sourceLift (W a).v (W a).cap p true (y 0 a 3 3))
    (k : I) (a : C.index 0) [Nontrivial (W a).S] : D.EqualNonzero x y := by
  apply D.nonzeroClasses hx hy
  · intro b
    exact (W b).L.sourceEqual _ _ p (v b) (fx b) (fy b)
  · intro z
    exact (W a).L.sourceNonzero _ _ p k (fx a) (z a)

theorem target (D : Descent (C.inn I)) {x y : (C.inn I).Total} (hx : D.Cycle x) (hy : D.Cycle y)
    (W : C.Frames T I) (p : Bool) (v : ∀ a, (W a).v.meets 5)
    (fx : ∀ a, (W a).L.targetLift (W a).v (W a).cap p false (x 0 a 3 3))
    (fy : ∀ a, (W a).L.targetLift (W a).v (W a).cap p true (y 0 a 3 3))
    (k : I) (a : C.index 0) [Nontrivial (W a).S] : D.EqualNonzero x y := by
  apply D.nonzeroClasses hx hy
  · intro b
    exact (W b).L.targetEqual _ _ p (v b) (fx b) (fy b)
  · intro z
    exact (W a).L.targetNonzero _ _ p k (fx a) (z a)

end KSLocal.Cover
