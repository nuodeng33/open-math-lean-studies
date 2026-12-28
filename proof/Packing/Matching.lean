module

public import Packing.Delete

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open Finset

variable {A : Finset ℕ} {x y a b h : ℕ}

def edge (a b : ℕ) (z : Bool) := if z then b else a

def pushEdge (a b : ℕ) (f : Fin h × Bool → ℕ) (p : Fin (h+1) × Bool) : ℕ :=
  Fin.cases (motive := fun _ => ℕ) (edge a b p.2) (fun i => f (i,p.2)) p.1

lemma prep_inj {f : Fin h × Bool → ℕ} (inj : Function.Injective f)
    (away : ∀ j, f j ∈ A \ {a,b}) (ne : a ≠ b) : Function.Injective (pushEdge a b f) := by
  rintro ⟨i,s⟩ ⟨j,t⟩
  refine Fin.cases ?_ (fun u => ?_) i <;> refine Fin.cases ?_ (fun v => ?_) j
  · cases s <;> cases t <;> simp [pushEdge,edge,ne,ne.symm]
  · have out := (Finset.mem_sdiff.mp (away (v,t))).2
    cases s <;> simp [pushEdge,edge] at out ⊢ <;> grind
  · have out := (Finset.mem_sdiff.mp (away (u,s))).2
    cases t <;> simp [pushEdge,edge] at out ⊢ <;> grind
  simp [pushEdge,inj.eq_iff]

theorem matching (ne : x ≠ y) (many : 3*h ≤ (pairs A x y).card) :
    ∃ f : Fin h × Bool → ℕ, Function.Injective f ∧ (∀ j, f j ∈ A) ∧
      ∀ i, f (i,false)+x=f (i,true)+y := by
  induction h generalizing A with
  | zero =>
    exact ⟨fun p => Fin.elim0 p.1,fun p => Fin.elim0 p.1,fun p => Fin.elim0 p.1,fun i => Fin.elim0 i⟩
  | succ h ih =>
    obtain ⟨⟨a,b⟩,hit⟩ := Finset.card_pos.mp (show 0 < (pairs A x y).card by omega)
    have le := deletion hit
    obtain ⟨f,inj,away,eq⟩ := ih (A := A \ {a,b}) (by omega)
    have sep : a ≠ b := by have : a+x=b+y := (pair_mem.mp hit).2.2;omega
    refine ⟨pushEdge a b f,prep_inj inj away sep,?_,?_⟩
    · rintro ⟨i,s⟩
      refine Fin.cases ?_ (fun u => ?_) i
      · cases s
        · exact (pair_mem.mp hit).1
        exact (pair_mem.mp hit).2.1
      exact (mem_sdiff.mp (away (u,s))).1
    intro i
    exact Fin.cases (motive := fun j => pushEdge a b f (j,false)+x =
      pushEdge a b f (j,true)+y) (pair_mem.mp hit).2.2 (fun j => eq j) i

def Repeated (A : Finset ℕ) (h : ℕ) :=
  ∃ f : Fin h × Bool → ℕ, Function.Injective f ∧ (∀ j, f j ∈ A) ∧
    ∀ i j, f (i,false)+f (j,true)=f (i,true)+f (j,false)

theorem controlled (clean : ¬Repeated A h) : Multiplicity A (3*h) := by
  intro x y ne
  by_contra! bad
  obtain ⟨f,inj,mem,eq⟩ := matching ne bad.le
  exact clean ⟨f,inj,mem,fun i j => by have := eq i;have := eq j;omega⟩

end
end MultiplicationBudget.Packing
