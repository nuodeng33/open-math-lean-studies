import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

namespace IncidenceSum
open Finset
open scoped Classical

variable {I M : Type*} [AddCommGroup M]

def loss (c : I → Bool) : List I → ℕ
  | [] => 0
  | i :: is => if c i then loss c is else loss c is + 1

noncomputable def hit (L : I → M →+ M) (B : Finset I → AddSubgroup M) (c : I → Bool) :
    List I → Finset I → AddSubgroup M
  | [], s => B s
  | i :: is, s =>
    if c i then hit L B c is (insert i s)
    else hit L B c is (insert i s) ⊔ (hit L B c is s).map (L i)

def Price (L : I → M →+ M) (B : Finset I → AddSubgroup M) : Prop :=
  ∀ (i : I) (s : Finset I) (x : M), x ∈ B s → (2 : ℕ) • L i x ∈ B (insert i s)

end IncidenceSum
