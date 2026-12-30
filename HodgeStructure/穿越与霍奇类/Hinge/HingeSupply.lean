import HingeData

namespace Hinge

variable {p t : ℕ}

def Realizes (p t : ℕ) (rev : Bool) :=
  ∃ s : Source, good p s = true ∧ north s 1 = true ∧
    ∀ i < d p - 1, (if rev then north s (i+2) else !(north s (i+2))) = t.testBit i

theorem unpack {xs : List Source} {r : Bool} (h : has p t xs r = true) :
    Realizes p t r := by
  obtain ⟨s,_,k⟩ := List.any_eq_true.mp h
  obtain ⟨g,b⟩ := Bool.and_eq_true_iff.mp k
  obtain ⟨good1,fst⟩ := Bool.and_eq_true_iff.mp g
  exact ⟨s,good1,fst,fun i hi => beq_iff_eq.mp (List.all_eq_true.mp b i (List.mem_range.mpr hi))⟩

theorem unlock (hp : prime p) :
    ∃ t ∈ options p, Realizes p t false ∧ Realizes p t true := by
  obtain ⟨s,u,h⟩ := List.any_eq_true.mp (checks p hp).1
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨s,u,unpack a,unpack b⟩

theorem one (hp : prime p) (ht : t ∈ options p) :
    Realizes p t false ∨ Realizes p t true := by
  have c := List.all_eq_true.mp (checks p hp).2 t ht
  rcases Bool.or_eq_true_iff.mp c with a | b
  · rcases Bool.or_eq_true_iff.mp a with l | r
    · exact Or.inl (unpack l)
    · exact Or.inr (unpack r)
  · exact Or.inl (unpack (Bool.and_eq_true_iff.mp b).1)

theorem fill (hp : prime p) (P : ℕ → Bool → Prop)
    (direct : ∀ t ∈ options p, ∀ r, Realizes p t r → P t r)
    (twist : ∀ t ∈ options p, P t false → P t true →
       ∀ u ∈ options p, P u false ↔ P u true) :
    ∀ t ∈ options p, P t false ∧ P t true := by
  obtain ⟨u,hu,l,r⟩ := unlock hp
  intro t ht
  have b := twist u hu (direct u hu false l) (direct u hu true r) t ht
  rcases one hp ht with left | right
  · exact ⟨direct _ ht _ left,b.mp (direct _ ht _ left)⟩
  · exact ⟨b.mpr (direct _ ht _ right),direct _ ht _ right⟩

end Hinge
