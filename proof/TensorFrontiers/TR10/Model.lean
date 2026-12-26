module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Algebra.BigOperators.Fin

/-! TR-10 over the complex numbers, with the original entrywise topology. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace TensorFrontiers.TR10


abbrev Word (d n : ℕ) := Fin d → Fin n
abbrev Tensor (d n : ℕ) := Word d n → ℂ
abbrev Factors (d n r : ℕ) := Fin r → Fin d → Fin n → ℂ
abbrev Powers (n r : ℕ) := (Fin r → ℂ) × (Fin r → Fin n → ℂ)

variable {d n r : ℕ}

def cp (A : Factors d n r) : Tensor d n :=
  fun a => ∑ j, ∏ i, A j i (a i)

def powers (d : ℕ) (B : Powers n r) : Tensor d n :=
  fun a => ∑ j, B.1 j * ∏ i, B.2 j (a i)

def Symmetric (T : Tensor d n) : Prop :=
  ∀ (π : Equiv.Perm (Fin d)) (a : Word d n), T (a ∘ π) = T a

def Border (T : Tensor d n) (r : ℕ) : Prop :=
  T ∈ closure (Set.range (cp (d := d) (n := n) (r := r)))

def SymBorder (T : Tensor d n) (r : ℕ) : Prop :=
  T ∈ closure (Set.range (powers d (n := n) (r := r)))

theorem seq_range {α β : Type*} [TopologicalSpace β] [FirstCountableTopology β]
    (f : α → β) (x : β) :
    x ∈ closure (Set.range f) ↔ ∃ u : ℕ → α, Tendsto (fun t => f (u t)) atTop (𝓝 x) := by
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨v, hv, h⟩
    choose u hu using hv
    exact ⟨u, by simp only [hu]; exact h⟩
  · rintro ⟨u, hu⟩
    exact ⟨_, fun t => ⟨u t,rfl⟩, hu⟩

theorem border_iff (T : Tensor d n) (r : ℕ) :
    Border T r ↔ ∃ A : ℕ → Factors d n r, Tendsto (fun t => cp (A t)) atTop (𝓝 T) :=
  seq_range _ _

theorem symBorder_iff (T : Tensor d n) (r : ℕ) :
    SymBorder T r ↔ ∃ B : ℕ → Powers n r, Tendsto (fun t => powers d (B t)) atTop (𝓝 T) :=
  seq_range _ _

end TensorFrontiers.TR10
