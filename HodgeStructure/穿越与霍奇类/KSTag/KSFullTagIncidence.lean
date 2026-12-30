import KSFullTagRelations

namespace KSTag
open KSSeed KSOuter KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section

theorem shared {p q : KSGrid.Node} {u : KSGrid.Component p} {v : KSGrid.Component q}
    (i : inside p q) (x : Atlas.Base Atlas.Eight) (a : x ∈ sheet p u) (b : x ∈ sheet q v) :
    ∃ r, KSGrid.tag p r = u ∧ KSGrid.tag q r = v := by
  obtain ⟨r,rfl⟩ := KSGrid.onto p u
  exact ⟨r,rfl,unique _ _ _ _ (i r a) b⟩

theorem meeting {p q : KSGrid.Node} (h : KSGrid.Arrow p q) (r : KSGrid.Labels) :
    (sheet p (KSGrid.tag p r) ∩ sheet q (KSGrid.tag q r)).Nonempty := by
  rcases nesting h with i|i
  · exact ⟨_,contains p _,i r (contains p _)⟩
  exact ⟨_,i r (contains q _),contains q _⟩

theorem incident {p q : KSGrid.Node} (h : KSGrid.Arrow p q)
    (u : KSGrid.Component p) (v : KSGrid.Component q) :
    (sheet p u ∩ sheet q v).Nonempty ↔
      ∃ r, KSGrid.tag p r = u ∧ KSGrid.tag q r = v := by
  constructor
  · rintro ⟨x,a,b⟩
    rcases nesting h with i|i
    · exact shared i x a b
    obtain ⟨r,c,d⟩ := shared i x b a
    exact ⟨r,d,c⟩
  rintro ⟨r,rfl,rfl⟩
  exact meeting h r

theorem incidenceNesting {p q : KSGrid.Node} (h : KSGrid.Arrow p q)
    (u : KSGrid.Component p) (v : KSGrid.Component q)
    (e : (sheet p u ∩ sheet q v).Nonempty) :
    sheet p u ⊆ sheet q v ∨ sheet q v ⊆ sheet p u := by
  obtain ⟨r,rfl,rfl⟩ := (incident h u v).mp e
  exact (nesting h).imp (fun i => i r) (fun i => i r)

end
end KSTag