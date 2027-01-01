import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Tauto

namespace OpenMatch

open Finset

variable {ι : Type*}

structure Pairs (s : Finset ι) (p : ι → ι) : Prop where
  stable : ∀ {a}, a ∈ s → p a ∈ s
  back : ∀ {a}, a ∈ s → p (p a) = a
  move : ∀ {a}, a ∈ s → p a ≠ a

def Fixed (s : Finset ι) (p : ι → ι) (f : ι → Prop) :=
  ∀ a ∈ s, f (p a) ↔ f a

def Linked (s : Finset ι) (p q : ι → ι) :=
  ∀ f, Fixed s p f → Fixed s q f → ∀ i ∈ s, ∀ j ∈ s, f i ↔ f j

variable {s : Finset ι} {p : ι → ι} {x y : ι}

theorem Pairs.inject (hp : Pairs s p) (hx : x ∈ s) (hy : y ∈ s) :
    p x = p y ↔ x = y := by
  refine ⟨fun h => ?_, congrArg p⟩
  rw [← hp.back hx, ← hp.back hy,h]

theorem Pairs.exchange (hp : Pairs s p) (hx : x ∈ s) (hy : y ∈ s) :
    p x = y ↔ p y = x := by
  constructor
  · rintro rfl
    exact hp.back hx
  · rintro rfl
    exact hp.back hy

end OpenMatch
