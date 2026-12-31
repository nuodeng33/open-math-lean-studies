import CurveHandle

namespace CurveTensor.Handle

variable {I V : Type*} [LinearOrder I] [Fintype I] [AddCommGroup V]

def edge (p : Pair I) : Edge I (Ambient I V) where
  i := p.val.1
  j := p.val.2
  x := put p (1,0,0,0)
  y := put p (0,1,0,0)
  z := put p (0,0,1,0)
  w := put p (0,0,0,1)

noncomputable def graph : List (Edge I (Ambient I V)) :=
  (Finset.univ : Finset (Pair I)).toList.map edge

omit [Fintype I] in
theorem edge_inj : Function.Injective (edge (I := I) (V := V)) := by
  intro e f h
  exact Subtype.ext (Prod.ext (congrArg Edge.i h) (congrArg Edge.j h))

theorem graph_has (p : Pair I) :
    edge (V := V) p ∈ graph := by
  apply List.mem_map.mpr
  exact ⟨p,by simp,rfl⟩

theorem graph_get {e : Edge I (Ambient I V)} (he : e ∈ graph) :
    ∃ p, edge p = e := by
  obtain ⟨p,_,hp⟩ := List.mem_map.mp he
  exact ⟨p,hp⟩

omit [Fintype I] in
theorem atom_put (p : Pair I) {x : Ambient I V} (h : Atom (edge p) x) :
    ∃ b, x = put p b := by
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨(1,0,0,0),rfl⟩
  · exact ⟨(0,1,0,0),rfl⟩
  · exact ⟨(0,0,1,0),rfl⟩
  · exact ⟨(0,0,0,1),rfl⟩

theorem supplied {Q : V →+ V →+ ℤ} (hq : ∀ a, Q a a = 0) :
    Frame (form (I := I) Q) liftWords graph := by
  refine ⟨form_alt hq, form_skew hq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.Nodup.map edge_inj (Finset.nodup_toList _)
  · intro e he
    obtain ⟨p,rfl⟩ := graph_get he
    exact ne_of_lt p.property
  · intro e he f hf h1 h2
    obtain ⟨p,rfl⟩ := graph_get he
    obtain ⟨q,rfl⟩ := graph_get hf
    exact congrArg edge (Subtype.ext (Prod.ext h1 h2))
  · intro e he f hf h1 h2
    obtain ⟨p,rfl⟩ := graph_get he
    obtain ⟨q,rfl⟩ := graph_get hf
    change p.val.1 = q.val.2 at h1
    change p.val.2 = q.val.1 at h2
    have hp := p.property
    rw [h1,h2] at hp
    exact (not_lt_of_gt q.property) hp
  · intro i j hn
    rcases lt_or_gt_of_ne hn with hij | hji
    · let p : Pair I := ⟨(i,j),hij⟩
      exact ⟨_,graph_has p,.inl ⟨rfl,rfl⟩⟩
    · let p : Pair I := ⟨(j,i),hji⟩
      exact ⟨_,graph_has p,.inr ⟨rfl,rfl⟩⟩
  · intro x e he i z hz
    obtain ⟨p,rfl⟩ := graph_get he
    obtain ⟨b,rfl⟩ := atom_put p hz
    exact base_orth _ _ _ _
  · intro e he f hf hne a b ha hb
    obtain ⟨p,rfl⟩ := graph_get he
    obtain ⟨q,rfl⟩ := graph_get hf
    obtain ⟨c,rfl⟩ := atom_put p ha
    obtain ⟨d,rfl⟩ := atom_put q hb
    have hp : p ≠ q := fun h => hne (congrArg edge h)
    simp [block_pair,hp]
  intro e he
  obtain ⟨p,rfl⟩ := graph_get he
  simp [edge,block_pair,bracket]

end CurveTensor.Handle
