module

public import Pools.Collision

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {J T U Ω : Type}

def masked [DecidableEq J] (Y : Ω → ℕ) (B : Finset J) (g : J → ℕ)
    (x : J → Ω) (j : J) := if j ∈ B then g j else Y (x j)

def doubled (Y : Ω → ℕ) (q : Bool → Ω) := Y (q false) + Y (q true)

def together (p : J × Bool → T) (y : T → ℕ) (j : J) :=
  y (p (j,false)) + y (p (j,true))

variable [Fintype J] [DecidableEq J] [DecidableEq T] {p : J × Bool → T} {B : Finset T}

def marks (p : J × Bool → T) (B : Finset T) := (affected p B).image Prod.fst

def free (p : J × Bool → T) (B : Finset T) := univ.filter fun q : J × Bool => q.1 ∉ marks p B

lemma mark_count (p : J × Bool → T) (B : Finset T) :
    (marks p B).card ≤ B.card+2*loss p := Finset.card_image_le.trans (affected_count p B)

lemma clean {q : J × Bool} (good : q ∈ free p B) :
    p q ∉ B ∧ ∀ j, p j = p q → q = j := by
  have missed : q ∉ affected p B := fun hit =>
    (mem_filter.mp good).2 (mem_image_of_mem Prod.fst hit)
  have no := not_or.mp (mt affected_iff.mpr missed)
  exact ⟨no.1,fun j same => by_contra fun ne => no.2 ⟨j,same,ne⟩⟩

lemma free_inj (p : J × Bool → T) (B : Finset T) : Set.InjOn p (free p B : Set (J × Bool)) :=
  fun _ h _ _ e => (clean h).2 _ e.symm

lemma fixed_mark {q : J × Bool} (bad : q.1 ∈ marks p B) (x : T → Ω) (y : J × Bool → Ω) :
    refresh (free p B) p x y (p q) = x (p q) := by
  apply off_refresh
  intro j hj eq
  exact (mem_filter.mp hj).2 ((clean hj).2 _ eq.symm ▸ bad)

lemma refreshed (p : J × Bool → T) (B : Finset T) (Y : Ω → ℕ) (g : T → ℕ)
    (x : T → Ω) (y : J × Bool → Ω) :
    together p (masked Y B g (refresh (free p B) p x y)) =
      masked (doubled Y) (marks p B) (together p (masked Y B g x)) (Function.curry y) := by
  funext j
  rw [masked]
  split
  next bad =>
    have fixed (s : Bool) : refresh (free p B) p x y (p (j,s)) = x (p (j,s)) :=
      fixed_mark bad _ _
    simp only [together,masked,fixed]
  next good =>
    have eq (s : Bool) : masked Y B g (refresh (free p B) p x y) (p (j,s)) = Y (y (j,s)) := by
      have mem : (j,s) ∈ free p B := mem_filter.mpr ⟨mem_univ _,good⟩
      rw [masked,ite_eq_right (clean mem).1,on_refresh (free_inj p B) _ _ mem]
    rw [together,eq,eq]
    rfl

end
end MultiplicationBudget.Pools
