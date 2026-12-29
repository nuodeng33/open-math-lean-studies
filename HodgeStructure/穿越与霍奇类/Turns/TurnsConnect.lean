import TurnsReach

namespace GridTurns

variable {k : ℕ}


def TwoClosed (P : Vertex k → Prop) : Prop :=
  ∀ x a b w t, P x → P (step (step x a w) b t)

variable {P Q : Vertex k → Prop}

theorem change_tilt (h : TwoClosed P) (e : Word k) (z : Bool) (r r' : Word k)
    (h0 : P ⟨e,z,r⟩) : P ⟨e,z,r'⟩ := by
  have hb (x : Vertex k) (a : Cut k) (he : P x) : P (bounce x a) :=
    h x a a false (!x.mark) he
  refine bool_access (fun y => P ⟨e,z,y⟩) ?_ h0 r'
  intro y i hy
  rw [← flip_tilt]
  exact hb _ _ (hb _ _ hy)

theorem same_row (h : TwoClosed P) (x y : Vertex k) (he : x.row = y.row)
    (h0 : P x) : P y := by
  obtain ⟨e,z,r⟩ := x
  obtain ⟨f,w,s⟩ := y
  change e = f at he
  subst f
  by_cases hw : z = w
  · subst w
    exact change_tilt h e z r s h0
  have hu : ∀ u v : Bool, u ≠ v → (!u) = v := by decide
  have hb : P (bounce ⟨e,z,r⟩ 0) := h _ 0 0 false (!z) h0
  rw [bounce_eq,hu z w hw] at hb
  exact change_tilt h e w _ s hb

theorem fill (h : TwoClosed P) {x : Vertex k} (h0 : P x) (y : Vertex k) : P y := by
  have hi (u : Word k) : ∃ z : Vertex k, P z ∧ z.row = u := by
    refine bool_access (fun v => ∃ z : Vertex k, P z ∧ z.row = v) ?_ ⟨x,h0,rfl⟩ u
    rintro v i ⟨z,hz,rfl⟩
    exact ⟨_,h z i.castSucc i.succ false false hz,flip_row z i⟩
  obtain ⟨w,hw,e⟩ := hi y.row
  exact same_row h w y e hw

theorem edge (x : Vertex k) (a : Cut k) (w : Bool) :
    Adjacent x (step x a w) := (adjacent_iff x _).mpr ⟨a,rfl⟩

theorem two_steps (h : ∀ x y, Adjacent x y → (P x ↔ Q y)) : TwoClosed P := by
  intro x a b w t hx
  exact (h _ _ (adjacent_symm (edge _ b t))).mpr ((h _ _ (edge x a w)).mp hx)

theorem connected (h : ∀ x y, Adjacent x y → (P x ↔ Q y)) :
    ((∀ x, ¬ P x) ∧ (∀ y, ¬ Q y)) ∨ ((∀ x, P x) ∧ (∀ y, Q y)) := by
  have hq (y : Vertex k) : P (step y 0 false) ↔ Q y :=
    h _ _ (adjacent_symm (edge y 0 false))
  by_cases hp : ∃ x, P x
  · obtain ⟨x,hx⟩ := hp
    have hall := fill (two_steps h) hx
    exact Or.inr ⟨hall,fun y => (hq y).mp (hall _)⟩
  · exact Or.inl ⟨fun x hx => hp ⟨x,hx⟩,fun y hy => hp ⟨_,(hq y).mpr hy⟩⟩

end GridTurns
