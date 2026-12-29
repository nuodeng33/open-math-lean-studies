module

public import LogRank.NestedChoice

/-! Prove distinctness on all restrictions using singleton probes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nested

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

variable {L : Z → Set (Fin p)}

theorem extra_injective (hr : p ≤ r) : Function.Injective (extra hr) := by
  exact (Fin.castLEEmb hr).injective.image_injective

theorem extra_single {S : Set (Fin p)} {i : Fin r} (hr : p ≤ r)
    (h : extra hr S = {i}) : ∃ j, S = {j} := by
  have hi : i ∈ extra hr S := h.symm ▸ Set.mem_singleton _
  obtain ⟨j,_,rfl⟩ := hi
  exact ⟨j,extra_injective hr (h.trans Set.image_singleton.symm)⟩

def mark (hr : p ≤ r) (L : Z → Set (Fin p)) (x : Fin m → Z) :=
  labels hr L ∘ inputs Sum.inl Sum.inr x

variable [Fintype Z] {P : Source Z p a} {w : Fin (2^a) → Z}

theorem Good.nosingle (h : Good P w) (hr : p ≤ r) (t : Bool)
    (i : Fin (2^a)) (j : Fin r) : extra hr (side P t (w i)) ≠ {j} := by
  intro he
  obtain ⟨k,hk⟩ := extra_single hr he
  exact h.distinct t i (.inr k) hk

theorem Good.read (h : Good P w) (hr : p ≤ r) (t : Bool)
    (e : Fin m ↪ Fin (2^a)) :
    Function.Injective (mark hr (side P t) (w ∘ e)) := by
  rintro (i|i) (j|j) he
  · exact congrArg Sum.inl (Set.singleton_eq_singleton_iff.mp he)
  · exact False.elim (h.nosingle hr t (e j) i he.symm)
  · exact False.elim (h.nosingle hr t (e i) j he)
  · apply congrArg Sum.inr
    apply e.injective
    by_contra hn
    exact h.distinct t (e i) (.inl (e j)) ⟨hn,extra_injective hr he⟩

theorem unambiguous (P : Source Z p a) (hr : p ≤ r) (v : Fin m → Z) :
    Unique (sample P hr v) (mark hr P.L v) (mark hr P.B v) :=
  ⟨fun _ _ => (unique P hr).accept _ _,fun _ _ => (unique P hr).atMost _ _⟩

theorem Good.distinct_inputs (h : Good P w) (hr : p ≤ r) (e : Fin m ↪ Fin (2^a)) :
    Function.Injective (sample P hr (w ∘ e)) ∧
      Function.Injective (Function.swap (sample P hr (w ∘ e))) :=
  separate (unambiguous P hr _) (h.read hr true e) (h.read hr false e)
    (fun i => ⟨.inl i,rfl⟩) (fun i => ⟨.inl i,rfl⟩)

end LogRank.Nested
