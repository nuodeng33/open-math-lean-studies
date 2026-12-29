module

public import LogRank.FibreCover

/-! Freeze the common coordinates and the one private exception. All remaining constancy statements hold on whole fibers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable {g : (Fin q → X) → B → Bool} {S : Finset B}
variable {P : Plan g a} {x₀ : X} {l : Z → X} {z : B} {i j : Fin q}

def Plan.still (P : Plan g a) (j : Fin q) := insert j P.frozen

def Plan.fill (P : Plan g a) (x₀ : X) (l : Z → X) (j : Fin q) (p : Fin q → Z)
    (i : Fin q) := if i ∈ P.still j then x₀ else l (p i)

def Plan.palette (P : Plan g a) (x₀ : X) (l : Z → X) (j : Fin q) :=
  P.color ∘ P.fill x₀ l j

def Plan.exclude (P : Plan g a) (x₀ : X) (l : Z → X) (z : B) :=
  P.still (P.extra z) ∪ blocked (P.palette x₀ l (P.extra z))

theorem Plan.bill [Nonempty Z] (P : Plan g a) (x₀ : X) (l : Z → X) (z : B) :
    (P.exclude x₀ l z).card ≤ 10*a+1 := by
  have hh := blocked_size (P.palette x₀ l (P.extra z)) (a := 4*a) (by simp [Bits])
  unfold exclude
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add ((card_insert_le _ _).trans (Nat.succ_le_succ P.size)) hh).trans
  omega

theorem Plan.read (P : Plan g a) (z : B) (hj : P.extra z = j) {u v : Fin q → Z}
    (hc : P.palette x₀ l j u = P.palette x₀ l j v) :
    g (P.fill x₀ l j u) z = g (P.fill x₀ l j v) z := by
  apply P.determines _ _ hc
  · intro i hi
    simp [fill,still,hi]
  simp [fill,still,hj]

theorem Plan.selected (hn : i ∉ P.exclude x₀ l z) (he : P.extra z = j) :
    i ∉ P.still j ∧ Good (P.palette x₀ l j) i := by
  subst j
  exact ⟨fun h => hn (mem_union_left _ h),is_good _ (fun h => hn (mem_union_right _ h))⟩

theorem Plan.entry (hx : i ∉ P.still j) {x : Z} {p : Fin q → Z} (he : p i = x) :
    P.fill x₀ l j p i = l x := by simp [fill,hx,he]

end LogRank.Fibre
