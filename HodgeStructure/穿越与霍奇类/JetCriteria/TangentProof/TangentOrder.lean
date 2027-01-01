import TangentList

namespace TangentOrder
open TangentBlocks Orbit TangentList

theorem size (a : Nat) (pos : 0<a) (d : a ∣ a+4)
    (noncyclic : a+4 ≠ 5) : a+4=6 ∨ a+4=8 := by
  have h := Nat.dvd_sub d (Nat.dvd_refl a)
  rw [show a+4-a=4 by omega] at h
  have le := Nat.le_of_dvd (by decide) h
  have : a ≠ 3 := by
    intro ht
    rw [ht] at h
    exact (by decide : ¬ 3 ∣ 4) h
  omega

theorem twoChars (a : Nat) (pos : 2<a) (d : (a-2) ∣ a) : a=3 ∨ a=4 := by
  have h := Nat.dvd_sub d (Nat.dvd_refl (a-2))
  rw [show a-(a-2)=2 by omega] at h
  have le := Nat.le_of_dvd (by decide) h
  omega

def contribution : Orbit → Nat
  | alt d _ | sym d _ => (d+1)*(d+1)
  | pair d _ _ => 2*((d+1)*(d+1))

theorem onlyUnits (l : List Orbit) (h : ∀ i ∈ l, i=alt 0 0) :
    (l.map contribution).sum=l.length := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    obtain ⟨rfl,hl⟩ := List.forall_mem_cons.mp h
    rw [List.map_cons,List.sum_cons,List.length_cons,ih hl]
    exact Nat.add_comm 1 _

theorem nonabelian (l : List Orbit) (h : cost l=2)
    (extra : ∃ i ∈ l, ¬ i.linear)
    (g : Nat) (decomp : g=1+(l.map contribution).sum)
    (noFive : g≠5) (divisor : l.length ∣ g) :
    (g=6 ∨ g=8) ∧ (∀ i ∈ l, i.saturated) := by
  have hl : ¬ (∀ i ∈ l, i.linear) := by
    obtain ⟨i,hi,r⟩ := extra
    exact fun h' => r (h' _ hi)
  have hsat := (dichotomy l h).resolve_left hl
  obtain ⟨a,b,o,rfl,ho,ha,hb⟩ := oneNew l h
  have hu : o=alt 1 0 := by
    obtain ⟨i,hi,r⟩ := extra
    rcases List.mem_append.mp hi with h1|h1
    · exact False.elim (r (Or.inl (ha _ h1)))
    rcases List.mem_cons.mp h1 with rfl|h1
    · rcases ho with h|h
      · exact h
      exact False.elim (r (Or.inr h))
    exact False.elim (r (Or.inl (hb _ h1)))
  refine ⟨?_,hsat⟩
  rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons,
    onlyUnits a ha,onlyUnits b hb,hu] at decomp
  rw [List.length_append,List.length_cons] at divisor
  have four : contribution (alt 1 0)=4 := rfl
  have hg : g=a.length + (b.length + 1) + 4 := by omega
  rw [hg] at noFive divisor ⊢
  exact size _ (by omega) divisor noFive

end TangentOrder