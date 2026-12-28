module

public import LogRank.ContextDimension

/-! Each vertex may have its own reference word. One common
gate acts on the set of true bits after toggling from that word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Contexts

open Finset Orbit Address Profile
variable {X I Q K : Type} [DecidableEq I] [DecidableEq Q]
    {a : X → I → Q} {H : K → Finset I} {F : X → Finset I → Bool} {g : X → X → Bool}
    {m n d r t s R : ℕ}

variable {f : Finset I → Bool} {θ : X → I → Bool}

variable [Fintype I]

def shift (f : Finset I → Bool) (v : I → Bool) (S : Finset I) :=
  f (univ.filter fun i => v i != decide (i ∈ S))

def gates (f : Finset I → Bool) (θ : X → I → Bool) := fun x => shift f (θ x)

def toggleAt (v : I → Bool) (D : Lookup I Q) : Lookup I Q := fun i z => v i != D i z

omit [DecidableEq Q] in
theorem shift_eq (a : X → I → Q) (v : I → Bool) (D : Lookup I Q) (x : X) :
    full (shift f v) a x D = full f a x (toggleAt v D) := by
  unfold full shift active
  apply congrArg f
  ext i
  simp [toggleAt]

omit [DecidableEq Q] in
theorem shift_rank [Fintype X] [Fintype Q] (a : X → I → Q) (v : I → Bool) :
    (bitMatrix (full (shift f v) a)).rank ≤ (bitMatrix (full f a)).rank := by
  have he : full (shift f v) a = fun x D => full f a x (toggleAt v D) :=
    funext fun x => funext fun D => shift_eq _ _ _ _
  rw [he]
  exact rank_pullInputs _ id _

def Keys (F : X → Finset I → Bool) := {p : X × Finset I // Trigger (F p.1) p.2}

instance keys_finite [Fintype X] : Fintype (Keys F) :=
  Fintype.ofFinite {p : X × Finset I // Trigger (F p.1) p.2}

def key (F : X → Finset I → Bool) (k : Keys F) := k.val.2

def Changes (g : X → X → Bool) (a : X → I → Q) (F : X → Finset I → Bool) : Prop :=
  (∀ x, F x ∅ = true) ∧ ∀ x y, g x y = false →
    (∃ S, F x S = false ∧ ∀ i ∈ S, a x i ≠ a y i) ∨
    (∃ S, F y S = false ∧ ∀ i ∈ S, a y i ≠ a x i)

omit [Fintype I] [DecidableEq I] [DecidableEq Q] in
theorem minimal_witness {x y : X} (h : ∃ S, F x S = false ∧ ∀ i ∈ S, a x i ≠ a y i) :
    Witness a F (key F) x y := by
  obtain ⟨S,hf,ha⟩ := h
  obtain ⟨T,ht,he⟩ := has_trigger hf
  exact ⟨⟨(x,T),he⟩,he.1,fun _ hi => ha _ (ht hi)⟩

omit [Fintype I] [DecidableEq I] [DecidableEq Q] in
theorem Changes.list (h : Changes g a F) : Describes g a F (key F) :=
  ⟨h.1,fun x y hxy => (h.2 x y hxy).imp minimal_witness minimal_witness⟩

end LogRank.Contexts
