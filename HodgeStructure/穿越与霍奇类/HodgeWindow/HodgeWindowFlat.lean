import HodgeWindowPage
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace HodgeWindow

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {I : Type*}

structure Operators (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V]
    (I : Type*) where
  pull : I → V →+ V
  scalar : I → K → K
  rule : ∀ i (c : K) x, pull i (c • x) = c • pull i x + scalar i c • x

variable (D : Operators K V I) (F : Submodule K V)

def cut : Submodule K V where
  carrier := {x | x ∈ F ∧ ∀ i, D.pull i x ∈ F}
  zero_mem' := ⟨F.zero_mem, fun _ => by rw [map_zero]; exact F.zero_mem⟩
  add_mem' h g := ⟨F.add_mem h.1 g.1, fun i => by
    rw [map_add]; exact F.add_mem (h.2 i) (g.2 i)⟩
  smul_mem' c x h := ⟨F.smul_mem _ h.1, fun i => by
    rw [D.rule]; exact F.add_mem (F.smul_mem _ (h.2 i)) (F.smul_mem _ h.1)⟩

def chain : ℕ → Submodule K V
  | 0 => F
  | j+1 => cut D (chain j)

theorem keep (j : ℕ) {x : V} :
    x ∈ chain D F (j+1) ↔ x ∈ chain D F j ∧ ∀ i, D.pull i x ∈ chain D F j :=
  Iff.rfl

theorem subchain (j : ℕ) : chain D F (j+1) ≤ chain D F j :=
  fun _ h => ((keep D F j).mp h).1

end HodgeWindow
