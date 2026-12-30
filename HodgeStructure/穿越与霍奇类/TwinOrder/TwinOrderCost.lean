import TwinOrderLift

namespace TwinOrder

def slice (g : Group) (a r k : ℕ) :=
  p g - (k+(k*a*r)%p g+(k*a*(p g+1-r))%p g)

def Best (g : Group) (a u : ℕ) :=
   (∀ r ∈ tangents g, ∀ k ∈ List.range (p g), 0<k → 6*slice g a r k ≤ k*u) ∧
   (∃ r ∈ tangents g, ∃ k ∈ List.range (p g), 0<k ∧ 6*slice g a r k = k*u)

instance (g : Group) (a u : ℕ) : Decidable (Best g a u) := by
  unfold Best
  infer_instance

def line (g : Group) (a : ℕ) :=
  if a = 1 then (match g with | .a => 39 | .b => 26)
  else if a = 2 then 39 else 6*(p g-1-a)

theorem first : Best .a 1 39 ∧ Best .b 1 26 ∧ Best .b 2 39 := by
  decide

theorem last : Best .a 15 6 ∧ Best .b 17 6 ∧ Best .b 15 18 ∧ Best .b 16 12 := by
  decide

theorem even_cost {g : Group} {j : ℕ} (h : 0 < j) (lt : j < start g) :
    Best g j (line g j) ∧ Best g (atInf g j) (line g (atInf g j)) ∧
    2*line g j + line g (atInf g j) ≤ 6*(p g-3) := by
  cases g
  · have hj : j = 1 := by simp [start] at lt; omega
    subst j
    exact ⟨first.1,last.1,by decide⟩
  · have hj : j = 1 ∨ j = 2 := by simp [start] at lt; omega
    rcases hj with rfl | rfl
    · exact ⟨first.2.1,last.2.1,by decide⟩
    · exact ⟨first.2.2,last.2.2.1,by decide⟩

theorem contrast {g : Group} {t : Tri g} {m : ℕ} (hm : 0 < m)
    (h : survives g t m) (e : t.a = t.b) :
    Best g t.a (line g t.a) ∧ Best g t.c (line g t.c) ∧
    2*line g t.a + line g t.c ≤ 6*(p g-3) ∧
    useful g t.a ∧ ∀ n, 0 < n → ¬ second g t.a n := by
  have u : t.a < start g := e.symm ▸ small hm h
  have k := t.sum
  have f : t.c = atInf g t.a := by unfold atInf; omega
  obtain ⟨a,b,c⟩ := even_cost t.ha u
  rw [f]
  exact ⟨a,b,c,lifted t.ha u,fun _ hn => second_forbidden t.ha u hn⟩

theorem lone : Best .b 1 26 ∧ Best .b 2 39 ∧ Best .b 16 12 ∧
    26+39+12 < 6*(p .b-3) :=
  ⟨first.2.1,first.2.2,last.2.2.2,by decide⟩

end TwinOrder
