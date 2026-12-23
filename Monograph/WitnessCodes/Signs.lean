module

public import WitnessSampling.Main

@[expose] public section
namespace MultiplicationBudget.WitnessCodes
open WitnessRows WitnessSampling Finset Module
noncomputable section

variable {h r : ℕ} {p : Fin r → Edge h} {a b c : Fin h}
  {F E : Finset (Fin r)} {i : Fin r}

def value (p : Fin r → Edge h) (z : Fin h → ℤ) (i : Fin r) :=
  z (p i).2-z (p i).1

/-- A universal signed expression, using each chosen slot at most once. -/
def signed (p : Fin r → Edge h) (E : Finset (Fin r)) (a b : Fin h) : Prop :=
  ∃ U ⊆ E, ∃ V ⊆ E, Disjoint U V ∧ ∀ z : Fin h → ℤ,
    z b-z a = (∑ j ∈ U, value p z j)-(∑ j ∈ V, value p z j)

lemma signed.mono (h : signed p E a b) (sub : E ⊆ F) : signed p F a b := by
  obtain ⟨U,s,V,t,dis,eq⟩ := h
  exact ⟨U,s.trans sub,V,t.trans sub,dis,eq⟩

lemma signed.refl (p : Fin r → Edge h) (E : Finset (Fin r)) (a : Fin h) :
    signed p E a a := ⟨∅,empty_subset _,∅,empty_subset _,by simp,by simp⟩

lemma signed.reverse (h : signed p E a b) : signed p E b a := by
  obtain ⟨U,s,V,t,dis,eq⟩ := h
  exact ⟨V,t,U,s,dis.symm,fun z => by linarith only [eq z]⟩

lemma signed.append (h : signed p E a (p i).1) (fresh : i ∉ E) :
    signed p (insert i E) a (p i).2 := by
  obtain ⟨U,s,V,t,dis,eq⟩ := h
  have out : i ∉ U := fun h => fresh (s h)
  have missing : i ∉ V := fun h => fresh (t h)
  refine ⟨insert i U,insert_subset_insert i s,V,t.trans (subset_insert ..),
    disjoint_insert_left.mpr ⟨missing,dis⟩,?_⟩
  intro z
  rw [sum_insert out,value]
  linarith only [eq z]

lemma signed.back (h : signed p E a (p i).2) (fresh : i ∉ E) :
    signed p (insert i E) a (p i).1 := by
  obtain ⟨U,s,V,t,dis,eq⟩ := h
  have out : i ∉ U := fun h => fresh (s h)
  have missing : i ∉ V := fun h => fresh (t h)
  refine ⟨U,s.trans (subset_insert ..),insert i V,insert_subset_insert i t,
    disjoint_insert_right.mpr ⟨out,dis⟩,?_⟩
  intro z
  rw [sum_insert missing,value]
  linarith only [eq z]

end
end MultiplicationBudget.WitnessCodes
