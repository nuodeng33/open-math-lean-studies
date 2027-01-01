import SkewTopExtend
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm

namespace SkewTop
open Equiv Equiv.Perm
variable {n : ℕ}

abbrev Sites (n : ℕ) := Fin n × Bool
abbrev Recipe (n : ℕ) := Perm (Fin n) × (Fin n → Bool)

def switch (b : Bool) : Perm Bool :=
  if b then Equiv.swap false true else 1

theorem off (b : Bool) : switch b false = b := by
  cases b <;> simp [switch]

theorem on (b : Bool) : switch b true = !b := by
  cases b <;> simp [switch]

def wire (r : Recipe n) : Perm (Sites n) :=
  prodCongrLeft (fun _ : Bool => r.1) * prodCongrRight (fun i => switch (r.2 i))

theorem route (r : Recipe n) (i : Fin n) (b : Bool) :
    wire r (i,b) = (r.1 i, switch (r.2 i) b) := rfl

theorem unique : Function.Injective (wire (n := n)) := by
  intro r s h
  have hw (i : Fin n) : (r.1 i, r.2 i) = (s.1 i, s.2 i) := by
    simpa only [route, off] using DFunLike.congr_fun h (i,false)
  exact Prod.ext (Equiv.ext fun i => (Prod.mk.inj (hw i)).1)
    (funext fun i => (Prod.mk.inj (hw i)).2)

end SkewTop
