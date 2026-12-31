import PolarJetPole

namespace PolarJet

/-- I is the layer of Hodge forms, J the corresponding symmetric
conormal group. Only one end of either exact row is needed. -/
structure Link {A B C D : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] (g : A →+ B) (f : C →+ D)
    (I J : Type*) [AddCommGroup I] [AddCommGroup J] where
  restrictA : C →+ A
  restrictB : D →+ B
  into : I →+ C
  inc : J →+ D
  move : I →+ J
  square : ∀ x, restrictB (f x) = g (restrictA x)
  side : ∀ x, f (into x) = inc (move x)
  lift : Function.Surjective restrictA
  edge : Function.Surjective move
  zero : ∀ x, restrictB x = 0 → ∃ y, inc y = x

theorem link_onto {A B C D I J : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [AddCommGroup I] [AddCommGroup J]
    {g : A →+ B} {f : C →+ D} (L : Link g f I J) (h : Function.Surjective g) :
    Function.Surjective f := by
  intro b
  obtain ⟨x,hx⟩ := h (L.restrictB b)
  obtain ⟨y,hy⟩ := L.lift x
  obtain ⟨z,hz⟩ := L.zero (b-f y) (by rw [map_sub,L.square,hy,hx,sub_self])
  obtain ⟨w,hw⟩ := L.edge z
  exact ⟨L.into w + y,by rw [map_add,L.side,hw,hz,sub_add_cancel]⟩

structure Tower where
  A : ℕ → Type
  B : ℕ → Type
  I : ℕ → Type
  J : ℕ → Type
  [a : ∀ i, AddCommGroup (A i)]
  [b : ∀ i, AddCommGroup (B i)]
  [i : ∀ j, AddCommGroup (I j)]
  [j : ∀ i, AddCommGroup (J i)]
  val : ∀ i, A i →+ B i
  base : Function.Surjective (val 0)
  link : ∀ i, Link (val i) (val (i+1)) (I i) (J i)

attribute [instance] Tower.a Tower.b Tower.i Tower.j

theorem tower_onto (T : Tower) (n : ℕ) : Function.Surjective (T.val n) := by
  induction n with
  | zero => exact T.base
  | succ i ih => exact link_onto (T.link i) ih

theorem thick_onto (T : Tower) (n : ℕ) :
    Function.Surjective (T.link n).restrictB := by
  intro b
  obtain ⟨a,h⟩ := tower_onto T n b
  obtain ⟨x,hx⟩ := (T.link n).lift a
  exact ⟨T.val (n+1) x, by rw [(T.link n).square,hx,h]⟩

theorem no_edge (T : Tower) (n : ℕ) {C : Type*} [AddCommGroup C]
    (b : T.B n →+ C) (h : ∀ z, b ((T.link n).restrictB z) = 0) (x : T.B n) :
    b x = 0 := by
  obtain ⟨z,rfl⟩ := thick_onto T n x
  exact h z

end PolarJet
