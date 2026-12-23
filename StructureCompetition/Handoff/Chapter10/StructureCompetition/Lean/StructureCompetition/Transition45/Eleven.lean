module

public import StructureCompetition.Transition45.Lists

/-! The same two normalized boxes serve every chosen central target, including the inner count zero. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {p : P} {r η L : ℝ} {f : P × Normal → Slots} {y : Slots}
    {v : P × Normal → Shape} {G : Set (P × Normal)} {m : ℕ} {x : Fin m → Normal}

variable {a b : ℝ} {target : Fin 11 → Slots} {n : Fin 11 → ℕ}
    {small : ∀ i : Fin 11, Fin i.val → Normal} {large : ∀ i : Fin 11, Fin (n i) → Normal}

theorem common_boxes
    (inner : ∀ i, Seed a f v G p (target i) (small i))
    (outer : ∀ i, Seed b f v G p (target i) (large i))
    (reserve : ∀ i, 3 ≤ n i) (hab : a < b) :
    ∃ η L : ℝ, 0 < η ∧ η < L ∧ box a η L ⊆ box b η L ∧
      ∀ i : Fin 11, ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ∀ᶠ z in 𝓝 (p,target i),
        Exact (box a η L) f v G i.val δ z.1 z.2 ∧
        Exact (box b η L) f v G (n i) ε z.1 z.2 ∧
        3 ≤ (shapes (box b η L) f z.2 v z.1).ncard := by
  let s := fun j : Σ i : Fin 11, Fin i.val => small j.1 j.2
  let t := fun j : Σ i : Fin 11, Fin (n i) => large j.1 j.2
  obtain ⟨η,L,pos,lt,hs,ht⟩ := shared_pair (x := s) (x' := t)
    (fun j => (inner j.1).positive j.2) (fun j => (outer j.1).positive j.2)
  refine ⟨η,L,pos,lt,(nesting hab _ _).2,?_⟩
  intro i
  obtain ⟨δ,hδ,first⟩ := (inner i).exact (L := L) pos (fun j => hs ⟨i,j⟩)
  obtain ⟨ε,hε,last⟩ := (outer i).exact (L := L) pos (fun j => ht ⟨i,j⟩)
  refine ⟨δ,ε,hδ,hε,?_⟩
  filter_upwards [first,last] with z u w
  exact ⟨u,w,w.shape_count.symm ▸ reserve i⟩

omit [CompleteSpace P] in
theorem Exact.empty {K : Set Normal} {δ : ℝ} (h : Exact K f v G 0 δ p y) :
    fiber K f y p = ∅ ∧ shapes K f y v p = ∅ := by
  exact ⟨(Set.ncard_eq_zero h.finite).mp h.count,
    (Set.ncard_eq_zero h.finite_shapes).mp h.shape_count⟩

end
end StructureCompetition.Transition45
