module

public import LogRank.SliceFamily

/-! Combining three partial protocols requires two labels of three possible values. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {R : Finset X} {S : Finset Y}

def Patch (f : X → Y → Bool) (R : Finset X) (S : Finset Y) (c : ℕ) :=
  ∃ P : Protocol X Y, P.depth ≤ c ∧ ∀ x ∈ R, ∀ y ∈ S, P.eval x y = f x y

def valid (A : Fin 3 → Finset X) (x : X) (j : Fin 3) := ∀ i, i ≠ j → x ∈ A i

def report (A : Fin 3 → Finset X) (x : X) : Fin 3 :=
  if h : ∃ j, valid A x j then h.choose else 0

def vote [Fintype X] (A : Fin 3 → Finset X) :=
  univ.filter fun x => ∃ j, valid A x j

theorem assured [Fintype X] {A : Fin 3 → Finset X} {x} (hx : x ∈ vote A) :
    valid A x (report A x) := by
  have hh := (mem_filter.mp hx).2
  rw [report,dite_eq_left_of_eq_true (eq_true hh)]
  exact hh.choose_spec

theorem majority [Fintype X] [Fintype Y] {A : Fin 3 → Finset X} {B : Fin 3 → Finset Y}
    (h : ∀ i, Patch f (A i) (B i) c) :
    Patch f (vote A) (vote B) (4+c) := by
  unfold Patch at h
  choose P hd he using h
  have hs : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j := by decide
  choose other ho using hs
  have ht : Fintype.card (Fin 3) ≤ 2^2 := by decide
  choose Q hq eq using fun i => sendRight ht (report B) (fun j => P (other i j))
    (fun j => hd _)
  obtain ⟨p,hp,hp'⟩ := sendLeft ht (report A) Q hq
  refine ⟨p,hp.trans_eq (by omega),?_⟩
  intro x hx y hy
  rw [hp',eq]
  exact he _ _ (assured hx _ (ho _ _).1) _ (assured hy _ (ho _ _).2)

end LogRank.Relay
