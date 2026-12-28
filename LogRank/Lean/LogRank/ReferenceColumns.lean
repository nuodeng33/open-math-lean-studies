module

public import LogRank.AddressShift

/-! All pattern indicators on trigger sets, across all the
different references, live in one column space. -/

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

def checkWord (a : X → I → Q) (S : Finset I) (z : X) : Lookup I Q :=
  fun i y => decide (i ∈ S ∧ y = a z i)

theorem match_trigger {S : Finset I} (h : Trigger f S) (a : X → I → Q) (x z : X) :
    flipBits (full f a) x (checkWord a S z) = true ↔ ∀ i ∈ S, a x i = a z i := by
  have he i : i ∈ active a x (checkWord a S z) ↔ i ∈ S ∧ a x i = a z i := by
    simp [active,checkWord]
  have hs : active a x (checkWord a S z) ⊆ S := fun i hi => ((he i).mp hi).1
  simp only [flipBits,full,Bool.not_eq_true']
  refine ⟨fun hp i hi => ((he i).mp (h.2 _ hs hp hi)).2,fun hp => ?_⟩
  have ht : S ⊆ active a x (checkWord a S z) := fun i hi => (he i).mpr ⟨hi,hp i hi⟩
  rw [Subset.antisymm hs ht,h.1]

def lookupKey (a : X → I → Q) (f : Finset I → Bool) (θ : X → I → Bool)
    (p : Keys (gates f θ) × X) :=
  toggleAt (θ p.1.val.1) (checkWord a p.1.val.2 p.2)

theorem key_match (a : X → I → Q) (f : Finset I → Bool) (θ : X → I → Bool)
    (x : X) (p : Keys (gates f θ) × X) :
    matchesAt a (key (gates f θ)) x p = flipBits (full f a) x (lookupKey a f θ p) := by
  have hh : Trigger (shift f (θ p.1.val.1)) p.1.val.2 := p.1.property
  have he := match_trigger hh a x p.2
  apply Bool.eq_iff_iff.mpr
  unfold matchesAt
  simp only [decide_eq_true_eq]
  unfold flipBits at he ⊢
  rw [shift_eq] at he
  exact he.symm

variable [Fintype X] [Fintype Q]

theorem match_rank (a : X → I → Q) (f : Finset I → Bool) (θ : X → I → Bool) :
    (bitMatrix (matchesAt a (key (gates f θ)))).rank ≤ (bitMatrix (full f a)).rank + 1 := by
  have he : matchesAt a (key (gates f θ)) =
      fun x p => flipBits (full f a) x (lookupKey a f θ p) :=
    funext fun x => funext fun p => key_match _ _ _ _ _
  rw [he]
  exact (rank_pullInputs _ id _).trans (flip_rank_le _)

def responses (f : Finset I → Bool) (θ : X → I → Bool) :=
  failures (gates f θ) (key (gates f θ))

theorem Changes.clusters (h : Changes g a (gates f θ))
    (hr : (bitMatrix (full f a)).rank ≤ r) (hd : (bitMatrix (responses f θ)).rank ≤ d) :
    Clusters g (2^codeBits (d*(r+1)^2) r) :=
  h.list.clusters (fun x => (shift_rank a (θ x)).trans hr) hd
    ((match_rank _ _ _).trans (Nat.add_le_add_right hr 1))

end LogRank.Contexts
