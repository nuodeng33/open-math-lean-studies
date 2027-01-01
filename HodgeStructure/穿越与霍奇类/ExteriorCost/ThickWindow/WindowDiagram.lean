import WindowDiagonal
import Mathlib.Algebra.Group.Hom.Defs

namespace ThickWindow

variable {A B C P Q U V W T Z : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup P] [AddCommGroup Q] [AddCommGroup U] [AddCommGroup V]
  [AddCommGroup W] [AddCommGroup T] [AddCommGroup Z]

/-- Two rows of cohomology and the two vertical boundary maps.
All twists are combined by direct sum. -/
structure Diagram (A B C P Q U V W T Z : Type*) [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup C] [AddCommGroup P] [AddCommGroup Q]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup T]
    [AddCommGroup Z] where
  f : A →+ B
  r : C →+ B
  b : B →+ P
  c : C →+ Q
  p : Q →+ P
  h : V →+ U
  d : P →+ U
  e : Q →+ V
  s : Q →+ Q
  t : V →+ V
  i : A →+ W
  j : W →+ T
  o : B →+ T
  w : Z →+ W
  image : V → Prop
  onto : Function.Surjective p
  square : ∀ x, b (r x) = p (c x)
  delta : ∀ y, h (e y) = d (p y)
  zero : ∀ x, d (b x) = 0
  exactTop : ∀ x, e x = 0 → ∃ y, c y = x
  exactBottom : ∀ x, b x = 0 → ∃ y, f y = x
  exactRight : ∀ z, j (w z) = 0
  reduce : ∀ y, p (s y) = 0
  equiv : ∀ y, e (s y) = t (e y)
  inside : ∀ y, image (e y)
  hit : ∀ z, image z → ∃ y, e y = z
  first : ∀ z, image z → h z = 0 → ∃ v, image v ∧ t v = z
  natural : ∀ x, o (f x) = j (i x)
  finalLift : ∀ x, o x = 0 → ∃ y, r y = x

variable (D : Diagram A B C P Q U V W T Z)

theorem first_lift (x : B) : ∃ z, D.b (D.r z) = D.b x := by
  obtain ⟨y,hy⟩ := D.onto (D.b x)
  have hy0 : D.h (D.e y) = 0 := by rw [D.delta, hy, D.zero]
  obtain ⟨v,hv,hv'⟩ := D.first _ (D.inside y) hy0
  obtain ⟨u,hu⟩ := D.hit _ hv
  have hc : D.e (y-D.s u) = 0 := by rw [map_sub, D.equiv, hu, hv', sub_self]
  obtain ⟨z,hz⟩ := D.exactTop _ hc
  exact ⟨z,by rw [D.square, hz, map_sub, D.reduce, sub_zero, hy]⟩

theorem repair (covered : ∀ x, ∃ z, D.w z = D.i x) :
    Function.Surjective D.r := by
  intro x
  obtain ⟨z,hz⟩ := first_lift D x
  have hx : D.b (x-D.r z) = 0 := by rw [map_sub, hz, sub_self]
  obtain ⟨a,ha⟩ := D.exactBottom _ hx
  obtain ⟨w,hw⟩ := covered a
  have ho : D.o (D.f a) = 0 := by rw [D.natural, ← hw, D.exactRight]
  obtain ⟨y,hy⟩ := D.finalLift _ ho
  exact ⟨y+z,by rw [map_add, hy, ha, sub_add_cancel]⟩

theorem missing {R : Type*} [CommRing R] [IsDomain R] {ι : Type*}
    (h : ι → ℕ) {s : R} (hs : s ≠ 0) {u n m : ℕ} (hm : u+n ≤ m)
    (gap : ∀ i, h i ≤ u ∨ u+n ≤ h i)
    (vectors : A → ι → R)
    (cycles : ∀ x, closed h s m (fun i => s * vectors x i))
    (contains : ∀ x z, closed h s (u+n) z →
       agree s (n-1) (vectors x) z → ∃ v, D.w v = D.i x) :
    Function.Surjective D.r := by
  apply repair
  intro x
  obtain ⟨z,hz,hz'⟩ := boundary_long h hs hm gap _ (cycles x)
  exact contains x z hz hz'

end ThickWindow
