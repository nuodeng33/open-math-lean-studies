module

public import LogRank.RelayPair

/-! The column side can disclose the two occupancy bits and then use either the old protocol or one final bit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

open Spread
variable {f : X → Y → Bool} {z w t' : Word Y}

def status (t : Word Y) (p : Bool × Bool) (z : Word Y) :=
  (p.1 = true ↔ occupied z) ∧ (p.2 = true ↔ occupied (t+z))

theorem send (h : Computes f c) (t : Word Y) [Fintype Y] :
    Computes (change t f) (2+max 1 c) := by
  apply Fibre.by_message (status t)
    (fun z => ⟨(decide (occupied z),decide (occupied (t+z))),by simp [status]⟩)
    (by simp)
  rintro ⟨a,b⟩ S hS he
  cases a <;> cases b
  · simp only [status,Bool.false_eq_true,false_iff] at he
    refine ⟨.leaf false,?_,Nat.zero_le _⟩
    funext x z
    have hv := he _ z.property
    simp [change,Translates.change,outside _ _ hv.1,outside _ _ hv.2,Protocol.eval]
  · simp only [status,Bool.false_eq_true,false_iff,true_iff] at he
    choose q hq using fun z : S => (show ∃ y, unit y = t+z.val from (he _ z.property).2)
    have hv (z : S) := (he _ z.property).1
    have ee : (fun x (z : S) => change t f x z.val) = fun x z => f x (q z) := by
      funext x z
      rw [change,Translates.change,outside _ _ (hv z),← hq,inside]
      simp
    rw [ee]
    exact (h.pullInputs id q).weaken (le_max_right _ _)
  · simp only [status,Bool.false_eq_true,false_iff,true_iff] at he
    choose q hq using fun z : S => (show ∃ y, unit y = z.val from (he _ z.property).1)
    have hv (z : S) := (he _ z.property).2
    have ee : (fun x (z : S) => change t f x z.val) = fun x z => f x (q z) := by
      funext x z
      rw [change,Translates.change,outside _ _ (hv z),← hq,inside]
      simp
    rw [ee]
    exact (h.pullInputs id q).weaken (le_max_right _ _)
  simp only [status,true_iff] at he
  obtain ⟨u,hu⟩ := hS
  refine ⟨.sendLeft (fun x => change t f x u) .leaf,?_,le_max_left _ _⟩
  funext x z
  exact equal_change (he _ hu).1 (he _ hu).2
    (he _ z.property).1 (he _ z.property).2 f x

end LogRank.Relay
