module

public import WitnessSampling.Neighbors

@[expose] public section
namespace MultiplicationBudget.WitnessSampling
open WitnessRows Finset
noncomputable section

open scoped BigOperators Pointwise
variable {A D : Finset ℤ} {h R : ℕ} {w : Quad} {i j k : Fin h}

variable {f : Draw h D} {p q : Index h} {r : ℕ}

def take (p : Index h) (t : Bool) := if t then p.2.1.2 else p.2.1.1

def read (g : Fin r → Index h) (u : Fin r × Bool) := take (g u.1) u.2

lemma endpoints (hp : p ∈ kept A R f) : p.2.1.1 ≠ p.2.1.2 := by
  obtain ⟨mem,ne,_⟩ := mem_filter.mp (pool_mem.mp (mem_filter.mp hp).1).2
  have eq := (quad_mem.mp mem).2.2.2.2
  omega

lemma same_side (hp : p ∈ kept A R f) {x y : Bool} (eq : take p x = take p y) : x=y := by
  have distinct := endpoints hp
  cases x <;> cases y <;> simp [take,distinct,distinct.symm] at *

lemma detected (hp : p ∈ kept A R f) (hq : q ∈ kept A R f)
    {x y : Bool} (eq : take p x = take q y) : q ∈ neighbors p := by
  apply conflict hp hq
  cases x <;> cases y <;> simp [take,shares,touches] at * <;> tauto

lemma greedy (s : Finset (Index h)) (sub : s ⊆ kept A R f) (big : 6*r ≤ s.card) :
    ∃ g : Fin r → Index h, (∀ i, g i ∈ s) ∧ Function.Injective (read g) := by
  induction r generalizing s with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun p => Fin.elim0 p.1⟩
  | succ r ih =>
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < s.card by omega)
    have left : 6*r ≤ (s \ neighbors p).card := by
      have le := card_le_card_sdiff_add_card (s := s) (t := neighbors p)
      have := neighbors_card p
      omega
    obtain ⟨g,mem,inj⟩ := ih _ (sdiff_subset.trans sub) left
    have yes (i : Fin r) := (mem_sdiff.mp (mem i)).1
    have no (i : Fin r) := (mem_sdiff.mp (mem i)).2
    refine ⟨Fin.cons p g,?_,?_⟩
    · intro i
      exact Fin.cases (by simpa using hp) (fun j => by simpa using yes j) i
    rintro ⟨i,x⟩ ⟨j,y⟩
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp only [read,Fin.cons_zero,Prod.mk.injEq,true_and]
      exact fun he => same_side (sub hp) he
    · simp only [read,Fin.cons_zero,Fin.cons_succ]
      exact fun he => (no b (detected (sub hp) (sub (yes b)) he)).elim
    · simp only [read,Fin.cons_zero,Fin.cons_succ]
      exact fun he => (no a (detected (sub hp) (sub (yes a)) he.symm)).elim
    simp only [read,Fin.cons_succ]
    intro he
    have eq : (a,x) = (b,y) := inj he
    cases eq
    rfl

end
end MultiplicationBudget.WitnessSampling
