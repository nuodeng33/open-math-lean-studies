module

public import LogRank.OrbitSensitivity

/-! A graph described by addresses and a Boolean gate on the
set of deviating inputs. Equal addresses are forced to agree with
the reference. Other inputs may be chosen adversarially. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Address

open Finset Orbit
variable {X I Q : Type} [Fintype I] [DecidableEq I] [DecidableEq Q]
    {a : X → I → Q} {f : Finset I → Bool} {g : X → X → Bool}
    {m n d r t : ℕ}

abbrev Lookup (I Q : Type) := I → Q → Bool

def active (a : X → I → Q) (x : X) (u : Lookup I Q) :=
  univ.filter fun i => u i (a x i)

def full (f : Finset I → Bool) (a : X → I → Q) : X → Lookup I Q → Bool :=
  fun x u => f (active a x u)

def Rule (g : X → X → Bool) (f : Finset I → Bool) (a : X → I → Q) : Prop :=
  f ∅ = true ∧ ∀ x y, g x y = false →
    ∃ H : Finset I, f H = false ∧ ∀ i ∈ H, a x i ≠ a y i

def Trigger (f : Finset I → Bool) (H : Finset I) : Prop :=
  f H = false ∧ ∀ S ⊆ H, f S = false → H ⊆ S

omit [Fintype I] [DecidableEq Q] [DecidableEq I] in
theorem has_trigger {S : Finset I} (h : f S = false) :
    ∃ H ⊆ S, Trigger f H := by
  let T := S.powerset.filter (fun H => f H = false)
  have ht : S ∈ T := mem_filter.mpr ⟨mem_powerset.mpr le_rfl,h⟩
  obtain ⟨H,hH,hmin⟩ := exists_min_image T card ⟨S,ht⟩
  obtain ⟨hh,hf⟩ := mem_filter.mp hH
  have hs := mem_powerset.mp hh
  refine ⟨H,hs,hf,fun U hu he => ?_⟩
  have hk := hmin U (mem_filter.mpr ⟨mem_powerset.mpr (hu.trans hs),he⟩)
  exact (eq_of_subset_of_card_le hu hk).symm.le

structure Cut (a : X → I → Q) (f : Finset I → Bool) where
  H : Finset I
  p : Bool → X
  trigger : Trigger f H
  apart : ∀ i ∈ H, a (p false) i ≠ a (p true) i

def InSide (c : Cut a f) (x : X) (b : Bool) := ∀ i ∈ c.H, a x i = a (c.p b) i

def select (c : Cut a f) (b : Bool) : Lookup I Q :=
  fun i z => decide (i ∈ c.H ∧ z = a (c.p b) i)

omit [DecidableEq I] [Fintype I] [DecidableEq Q] in
theorem cut_exists (e : Rule g f a) {x y : X} (h : g x y = false) :
    ∃ c : Cut a f, InSide c x false ∧ InSide c y true := by
  obtain ⟨S,hf,hs⟩ := e.2 x y h
  classical
  obtain ⟨H,hH,he⟩ := has_trigger hf
  exact ⟨⟨H,(fun b => if b then y else x),he,fun i hi => hs i (hH hi)⟩,
    fun _ _ => rfl,fun _ _ => rfl⟩

omit [DecidableEq I] [Fintype I] [DecidableEq Q] in
theorem disjoint_sides (hf : f ∅ = true) (c : Cut a f) (x : X)
    (h₀ : InSide c x false) (h₁ : InSide c x true) : False := by
  have he : c.H.Nonempty := by
    by_contra! h
    have ht := c.trigger.1
    rw [h,hf] at ht
    contradiction
  obtain ⟨i,hi⟩ := he
  exact c.apart i hi ((h₀ i hi).symm.trans (h₁ i hi))

theorem side_test (c : Cut a f) (x : X) (b : Bool) :
    flipBits (full f a) x (select c b) = true ↔ InSide c x b := by
  have he i : i ∈ active a x (select c b) ↔ i ∈ c.H ∧ a x i = a (c.p b) i := by
    simp [active,select]
  have hs : active a x (select c b) ⊆ c.H := fun i hi => ((he i).mp hi).1
  simp only [flipBits,full,Bool.not_eq_true']
  refine ⟨fun h i hi => ((he i).mp (c.trigger.2 _ hs h hi)).2,fun h => ?_⟩
  have ht : c.H ⊆ active a x (select c b) := fun i hi => (he i).mpr ⟨hi,h i hi⟩
  rw [Subset.antisymm hs ht,c.trigger.1]

end LogRank.Address
