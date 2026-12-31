import CurveSigned

/-! Survivors are products indexed by vertex-disjoint pairs. -/
namespace CurveTensor
variable {I V B : Type*} [AddCommGroup V] [AddCommGroup B] [DecidableEq I]

def enlarge (S : I → Prop) (e : Edge I V) : I → Prop :=
  fun i => i = e.i ∨ i = e.j ∨ S i

def indices (S : I → Prop) : List (Edge I V) → (I → Prop)
  | [] => S
  | e :: es => indices (enlarge S e) es

def Matches (S : I → Prop) : List (Edge I V) → Prop
  | [] => True
  | e :: es =>
    (e.i ≠ e.j ∧ ¬ S e.i ∧ ¬ S e.j) ∧ Matches (enlarge S e) es

def Residual (S : I → Prop) (F : Forms I V B) : Prop :=
  Separate F ∧ (∀ i, S i → Absent F i) ∧ (∀ i, ¬ S i → Vanishes F i)

theorem Residual.multi (F : MultilinearMap (RingHom.id ℤ) (fun _ : I => V) B) :
    Residual (fun _ => False) (F : Forms I V B) :=
  ⟨separate_multi F, fun _ h => h.elim, fun i _ _ h => F.map_coord_zero i h⟩

theorem Residual.combo {S : I → Prop} {F G H : Forms I V B}
    (h : Residual S F) (g : Residual S G) (r : Residual S H) :
    Residual S (F+G-H) := by
  refine ⟨?_,?_,?_⟩
  · intro i a b
    simp only [map_sub, map_add, h.1 i a b, g.1 i a b, r.1 i a b, add_zero, sub_zero]
  · intro i hi a
    simp only [map_sub, map_add, h.2.1 i hi a, g.2.1 i hi a, r.2.1 i hi a,
      add_zero, sub_zero]
  intro i hi x hx
  simp only [Pi.add_apply, Pi.sub_apply, h.2.2 i hi x hx, g.2.2 i hi x hx,
    r.2.2 i hi x hx, add_zero, sub_zero]

theorem Residual.two {S : I → Prop} {F : Forms I V B}
    (h : Residual S F) (e : Edge I V) (a b : V) :
    Residual (enlarge S e) (e.two a b F) := by
  refine ⟨e.two_sep h.1 a b,?_,?_⟩
  · intro i hi
    rcases hi with rfl | rfl | ho
    · exact e.two_left h.1 a b
    · exact e.two_right h.1 a b
    · exact e.two_old (h.2.1 _ ho) a b
  intro i hi
  exact e.two_unused (fun h1 => hi (.inl h1)) (fun h1 => hi (.inr (.inl h1)))
    (h.2.2 i (fun h1 => hi (.inr (.inr h1)))) a b

theorem Residual.next {S : I → Prop} {F : Forms I V B}
    (h : Residual S F) (e : Edge I V) :
    Residual (enlarge S e) (e.paired F) :=
  (h.two e _ _).combo (h.two e _ _) (h.two e _ _)

theorem Residual.invalid {S : I → Prop} {F : Forms I V B}
    (h : Residual S F) (e : Edge I V)
    (hbad : ¬(e.i ≠ e.j ∧ ¬ S e.i ∧ ¬ S e.j)) :
    e.paired F = 0 := by
  have hz (a b : V) : e.two a b F = 0 := by
    by_cases he : e.i = e.j
    · change jump e.i a (jump e.j b F) = 0
      rw [he]
      exact h.1 _ _ _
    by_cases ha : S e.i
    · exact e.two_drop (.inl (h.2.1 _ ha)) _ _
    by_cases hb : S e.j
    · exact e.two_drop (.inr (h.2.1 _ hb)) _ _
    exact (hbad ⟨he,ha,hb⟩).elim
  simp only [Edge.paired, AddMonoidHom.add_apply, AddMonoidHom.sub_apply,
    hz, add_zero, sub_zero]

theorem Residual.all {S : I → Prop} {F : Forms I V B}
    (h : Residual S F) (es : List (Edge I V)) :
    Residual (indices S es) (steps Edge.paired es F) := by
  induction es generalizing S F with
  | nil => exact h
  | cons e es ih => exact ih (h.next e)

theorem Residual.overlap {S : I → Prop} {F : Forms I V B}
    (h : Residual S F) (es : List (Edge I V)) (hbad : ¬ Matches S es) :
    steps Edge.paired es F = 0 := by
  induction es generalizing S F with
  | nil => exact (hbad trivial).elim
  | cons e es ih =>
    by_cases h1 : e.i ≠ e.j ∧ ¬ S e.i ∧ ¬ S e.j
    · exact ih (h.next e) (fun h2 => hbad ⟨h1,h2⟩)
    · rw [steps, AddMonoidHom.comp_apply, h.invalid e h1, map_zero]

end CurveTensor
