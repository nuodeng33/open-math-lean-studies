import TangentBlocks

namespace TangentList
open TangentBlocks Orbit

def cost (l : List Orbit) := (l.map twice).sum

theorem zeroed (l : List Orbit) (h : cost l = 0) :
    ∀ o ∈ l, o=alt 0 0 := by
  induction l with
  | nil => simp
  | cons o l ih =>
    have e : o.twice + cost l = 0 := by simpa [cost] using h
    exact List.forall_mem_cons.mpr ⟨zero o (by omega), ih (by omega)⟩

def active (o : Orbit) :=
  o = alt 1 0 ∨ o = alt 0 1 ∨ o = sym 0 0 ∨ o = pair 0 0 0

theorem oneNew (l : List Orbit) (h : cost l=2) :
    ∃ (a b : List Orbit) (o : Orbit), l=a ++ o::b ∧ active o ∧
    (∀ i ∈ a, i=alt 0 0) ∧ (∀ i ∈ b, i=alt 0 0) := by
  induction l with
  | nil => simp [cost] at h
  | cons o l ih =>
    have e : o.twice + cost l = 2 := by simpa [cost] using h
    rcases small o (by omega) with rfl|hc
    · obtain ⟨a,b,p,e',ha,hl,hr⟩ := ih (by simpa [twice] using e)
      exact ⟨alt 0 0 :: a,b,p,by simp [e'],ha,List.forall_mem_cons.mpr ⟨rfl,hl⟩,hr⟩
    · have ht : o.twice=2 := by
        rcases hc with rfl|rfl|rfl|rfl <;> rfl
      exact ⟨[],l,o,rfl,hc,by simp,zeroed l (by omega)⟩

theorem dichotomy (l : List Orbit) (h : cost l=2) :
    ((∀ i ∈ l, i.linear) ∨ (∀ i ∈ l, i.saturated)) := by
  obtain ⟨a,b,p,rfl,hp,hl,hr⟩ := oneNew l h
  have H : ∀ i ∈ a ++ p::b, i=alt 0 0 ∨ i=p := by
    intro i hi
    rcases List.mem_append.mp hi with ha|hb
    · exact Or.inl (hl _ ha)
    rcases List.mem_cons.mp hb with h|h
    · exact Or.inr h
    exact Or.inl (hr _ h)
  rcases hp with rfl|rfl|rfl|rfl
  · right; intro i hi; rcases H i hi with rfl|rfl <;> simp [saturated]
  all_goals left; intro i hi; rcases H i hi with rfl|rfl <;> simp [linear]

end TangentList