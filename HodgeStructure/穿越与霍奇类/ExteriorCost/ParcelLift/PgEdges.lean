import PgGen

namespace Crown
open Equiv Equiv.Perm

variable {A B : Type} [Fintype A] [DecidableEq A] {i : A}
  {G : Subgroup (Perm (A × B))} {f : A → Perm B}

theorem two_parts {K : Subgroup (Perm A)}
    (L : Finset A)
    (h : ∀ a ∈ L, ∀ b ∉ L, i ≠ a → i ≠ b → tri i a b ∈ K)
    (p : ∃ a ∈ L, i ≠ a) (q : ∃ b ∉ L, i ≠ b) :
    alternatingGroup A ≤ K := by
  have cross : ∀ a b, i ≠ a → i ≠ b → (a ∈ L ↔ b ∉ L) → tri i a b ∈ K := by
    intro a b ia ib hc
    by_cases ha : a ∈ L
    · exact h a ha b (hc.mp ha) ia ib
    have hb : b ∈ L := Classical.byContradiction (fun h' => ha (hc.mpr h'))
    have e : b ≠ a := fun v => ha (v ▸ hb)
    rw [← tri_inv ib ia e]
    exact K.inv_mem (h b hb a ha ib ia)
  apply tri_span (i := i)
  intro a b ia ib ab
  by_cases z : a ∈ L ↔ b ∉ L
  · exact cross a b ia ib z
  have hx : ∃ x, i ≠ x ∧ (a ∈ L ↔ x ∉ L) ∧ (x ∈ L ↔ b ∉ L) := by
    by_cases ha : a ∈ L
    · obtain ⟨x,hx,e⟩ := q
      exact ⟨x,e,by grind⟩
    obtain ⟨x,hx,e⟩ := p
    exact ⟨x,e,by grind⟩
  obtain ⟨x,ix,ax,xb⟩ := hx
  have xa : x ≠ a := by grind
  have xnb : x ≠ b := by grind
  rw [← tri_join ix ia ib xa xnb ab]
  exact K.mul_mem (cross _ _ ix ib xb) (cross _ _ ia ix ax)

theorem two_shifts {L : Finset A} (fi : f i = 1)
    (h : ∀ a ∈ L, i ≠ a → Shift G (insert i L) i a (f a))
    (k : ∀ b ∉ L, i ≠ b → Shift G (insert i Lᶜ) i b (f b))
    (p : ∃ a ∈ L, i ≠ a) (q : ∃ b ∉ L, i ≠ b) :
    alternatingGroup A ≤ level G f := by
  apply two_parts L _ p q
  intro a ha b hb ia ib
  apply bracket_triangle (h a ha ia) (k b hb ib) fi
    (Finset.mem_insert_of_mem ha)
    (Finset.mem_insert_of_mem <| Finset.mem_compl.mpr hb) ia ib
  intro j hu hw
  simp only [Finset.mem_insert, Finset.mem_compl] at hu hw
  grind

end Crown
