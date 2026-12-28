module

public import WitnessSampling.Kept

@[expose] public section
namespace MultiplicationBudget.WitnessSampling
open WitnessRows Finset
noncomputable section

open scoped BigOperators Pointwise
variable {A D : Finset ℤ} {h R : ℕ} {w : Quad} {i j k : Fin h}

variable {f : Draw h D} {p q : Index h}

def shares (p q : Index h) := touches p.2.1 q.2.1

def Assigned (f : Draw h D) (p : Index h) :=
  ((f p.1.1).val = p.2.2.1 ∧ (f p.1.2).val = p.2.2.2) ∧
    p.2.1.1 + p.2.2.1 = p.2.1.2 + p.2.2.2

lemma assigned (hp : p ∈ kept A R f) : Assigned f p := by
  obtain ⟨mem,safe⟩ := mem_filter.mp hp
  exact ⟨safe.1,(quad_mem.mp (mem_filter.mp (pool_mem.mp mem).2).1).2.2.2.2⟩

lemma first_slot (hp : p ∈ kept A R f) (hq : q ∈ kept A R f) (share : shares p q) :
    q.1.1 = p.1.1 ∨ q.1.1 = p.1.2 := by
  obtain ⟨mem,safe⟩ := mem_filter.mp hq
  obtain ⟨ne,w⟩ := pool_mem.mp mem
  have seen := (forbidden w share).2
  rw [←safe.1.1,←safe.1.2] at seen
  by_contra! no
  exact (mem_filter.mp hp).2.2 q.1 ⟨no.1,no.2,ne⟩ seen

lemma second_slot (hp : p ∈ kept A R f) (hq : q ∈ kept A R f) (share : shares p q) :
    q.1.2 = p.1.1 ∨ q.1.2 = p.1.2 := by
  obtain ⟨mem,safe⟩ := mem_filter.mp hq
  obtain ⟨ne,w⟩ := pool_mem.mp mem
  have seen := (forbidden w share).1
  rw [←safe.1.1,←safe.1.2] at seen
  by_contra! no
  exact (mem_filter.mp hp).2.2 q.1.swap ⟨no.1,no.2,ne.symm⟩ seen

def flip (p : Index h) : Index h := (p.1.swap,p.2.1.swap,p.2.2.swap)

lemma orientation (hp : p ∈ kept A R f) (hq : q ∈ kept A R f) (share : shares p q) :
    q.1 = p.1 ∨ (flip q).1 = p.1 := by
  have x := first_slot hp hq share
  have y := second_slot hp hq share
  have ne := (pool_mem.mp (mem_filter.mp hq).1).1
  rcases x with a|a <;> rcases y with b|b
  · exact (ne (a.trans b.symm)).elim
  · exact .inl (Prod.ext a b)
  · exact .inr (Prod.ext b a)
  exact (ne (a.trans b.symm)).elim

lemma Assigned.flip (hp : Assigned f p) : Assigned f (flip p) := ⟨hp.1.symm,hp.2.symm⟩

lemma shares.flip (hp : shares p q) : shares p (flip q) := by
  unfold shares touches at *
  simp only [WitnessSampling.flip,Prod.fst_swap,Prod.snd_swap]
  tauto

end
end MultiplicationBudget.WitnessSampling
