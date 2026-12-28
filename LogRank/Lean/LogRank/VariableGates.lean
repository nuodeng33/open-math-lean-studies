module

public import LogRank.AddressCriterion

/-! The local gate can vary from vertex to vertex. Separate the
matrix recording its failures from the address matches. There
is no bound on the number of gates or the number of tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Contexts

open Finset Orbit Address Profile
variable {X I Q K : Type} [DecidableEq I] [DecidableEq Q]
    {a : X → I → Q} {H : K → Finset I} {F : X → Finset I → Bool} {g : X → X → Bool}
    {m n d r t s R : ℕ}

def Witness (a : X → I → Q) (F : X → Finset I → Bool) (H : K → Finset I)
    (x y : X) :=
  ∃ k, F x (H k) = false ∧ ∀ i ∈ H k, a x i ≠ a y i

def Describes (g : X → X → Bool) (a : X → I → Q) (F : X → Finset I → Bool)
    (H : K → Finset I) : Prop :=
  (∀ x, F x ∅ = true) ∧ ∀ x y, g x y = false →
    Witness a F H x y ∨ Witness a F H y x

def failures (F : X → Finset I → Bool) (H : K → Finset I) (x : X) (k : K) :=
  !(F x (H k))

def matchesAt (a : X → I → Q) (H : K → Finset I) (v : X) (p : K × X) :=
  decide (∀ i ∈ H p.1, a v i = a p.2 i)

structure Pair (a : X → I → Q) (H : K → Finset I) where
  key : K
  side : Bool → X
  apart : ∀ i ∈ H key, a (side false) i ≠ a (side true) i

instance pairs [Fintype X] [Fintype K] : Fintype (Pair a H) :=
  Fintype.ofInjective (fun c : Pair a H => (c.key,c.side)) (by
    rintro ⟨k,u,h⟩ ⟨l,v,g⟩ he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (k,u) = (l,v) from he)
    rfl)

def side (F : X → Finset I → Bool) (c : Pair a H) (x : X) (b : Bool) :=
  (∀ i ∈ H c.key, a x i = a (c.side b) i) ∧
    (b = false → F x (H c.key) = false)

omit [DecidableEq I] [DecidableEq Q] in
theorem sides_exclude (he : ∀ x, F x ∅ = true) (c : Pair a H) (x : X)
    (hu : side F c x false) (hv : side F c x true) : False := by
  have hn : (H c.key).Nonempty := by
    by_contra! h
    have ht := hu.2 rfl
    rw [h,he] at ht
    contradiction
  obtain ⟨i,hi⟩ := hn
  exact c.apart i hi ((hu.1 i hi).symm.trans (hv.1 i hi))

omit [DecidableEq I] [DecidableEq Q] in
theorem coherent (he : ∀ x, F x ∅ = true) (c : Fin m → Pair a H) :
    Consistent (fun x i b => side F (c i) x b) := by
  intro x i b e h₁ h₂
  cases b <;> cases e
  · rfl
  · exact False.elim (sides_exclude he _ _ h₁ h₂)
  · exact False.elim (sides_exclude he _ _ h₂ h₁)
  rfl

omit [DecidableEq I] [DecidableEq Q] in
theorem witnessed {x y : X} (h : Witness a F H x y) :
    ∃ c : Pair a H, side F c x false ∧ side F c y true := by
  obtain ⟨k,hk,ha⟩ := h
  exact ⟨⟨k,(fun b => if b then y else x),ha⟩,⟨fun _ _ => rfl,fun _ => hk⟩,
    fun _ _ => rfl,fun e => by contradiction⟩

end LogRank.Contexts
