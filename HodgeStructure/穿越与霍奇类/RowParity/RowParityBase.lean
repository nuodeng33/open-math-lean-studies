import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace RowParity
open Finset
open scoped Classical

variable {ι κ B : Type*} {f : ι → κ → B} {u : Finset ι} {s : Finset κ}

def Agrees (f : ι → κ → B) (s : Finset κ) (x : ι) (a : κ → B) :=
  ∀ j ∈ s, f x j = a j

noncomputable def cell (f : ι → κ → B) (u : Finset ι) (s : Finset κ) (a : κ → B) :=
  u.filter (fun x => Agrees f s x a)

def Good (f : ι → κ → B) (u : Finset ι) (s : Finset κ) : Prop :=
  ∀ a, Even (cell f u s a).card

def Paired (f : ι → κ → B) (u : Finset ι) (s : Finset κ) : Prop :=
  ∃ p : ι → ι, ∀ x ∈ u, p x ∈ u ∧ p (p x) = x ∧ p x ≠ x ∧ Agrees f s (p x) (f x)

theorem cell_in {x : ι} {a : κ → B} :
    x ∈ cell f u s a ↔ x ∈ u ∧ Agrees f s x a := mem_filter

theorem self_cell {x : ι} (h : x ∈ u) : x ∈ cell f u s (f x) :=
  cell_in.mpr ⟨h,fun _ _ => rfl⟩

theorem agrees_swap {x y : ι} {a : κ → B} (h : Agrees f s y (f x)) :
    Agrees f s y a ↔ Agrees f s x a := by
  exact ⟨fun e j hj => (h j hj).symm.trans (e j hj),
    fun e j hj => (h j hj).trans (e j hj)⟩

end RowParity
