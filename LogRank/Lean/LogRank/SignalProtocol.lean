module

public import LogRank.SignalExtract

/-! Exact deterministic communication from conditional average
accuracy and an information bound. There is no cardinality bound
on the set of public labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset SignTest
variable {L R : ℕ}

def Rule (R L : ℕ) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool), (bitMatrix f).rank ≤ R → Admits f L

def payment (R L : ℕ) := (2+height R)*expense L+4

theorem Rule.strips (h : Rule R L) {r : ℕ} (hr : 4 ≤ r) (hc : r ≤ R) :
    StripStep r ((r+1)/2) (2^payment R L) := by
  intro X Y _ _ f hf
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨A,hA⟩ := not_forall.mp hn
  have ha : A.Nonempty := by
    by_contra he
    exact hA (empty_side _ _ _ he)
  intro D
  by_cases hd : D.Nonempty
  · let _ := ha.to_subtype
    let _ := hd.to_subtype
    have hx : (bitMatrix (block f A D)).rank ≤ R :=
      (rank_pullInputs f (Subtype.val : ↥A → X) (Subtype.val : ↥D → Y)).trans (hf.trans hc)
    have hh : SignTest.Patch (block f A D) R ((2+height R)*expense L) := by
      apply extract (by omega)
      intro S T hs ht
      let _ := hs.to_subtype
      let _ := ht.to_subtype
      exact h _ _ _ ((rank_pullInputs (block f A D) (Subtype.val : ↥S → ↥A)
        (Subtype.val : ↥T → ↥D)).trans hx)
    obtain ⟨U,V,b,hu,hv⟩ := hh
    exact (split_sides (d := (2+height R)*expense L) hr hf A D ha hd
      ⟨U,V,b,hu,(Nat.mul_le_mul_right _ hc).trans hv⟩).resolve_left hA
  exact empty_side _ _ _ hd

theorem Rule.levels (h : Rule R L) (k : ℕ) :
    AllBelow (min R (2^k+1)) (k*(payment R L+height R)+4) := by
  induction k with
  | zero =>
    intro X Y _ _ f hf
    exact (computes_rank_succ _).weaken (by simp at hf ⊢; omega)
  | succ k ih =>
    let r := min R (2^(k+1)+1)
    by_cases hr : 4 ≤ r
    case neg =>
      intro X Y _ _ f hf
      change (bitMatrix f).rank ≤ r at hf
      exact (computes_rank_succ _).weaken (by omega)
    have hc : r ≤ R := min_le_left _ _
    have hn : AllBelow ((r+1)/2) (k*(payment R L+height R)+4) := by
      intro X Y _ _ f hf
      exact ih X Y f (hf.trans (by unfold r; rw [pow_succ]; omega))
    have he : 2^payment R L*(r+1) ≤ 2^(payment R L+height R) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ ((Nat.succ_le_succ hc).trans (lt_two_height R))
    rw [Nat.succ_mul,Nat.add_comm (k*_),Nat.add_assoc]
    exact (h.strips hr hc).compute (Nat.two_pow_pos _) he hn

theorem Rule.protocol (h : Rule R L) :
    AllBelow R (height R*(payment R L+height R)+4) := by
  simpa only [min_eq_left ((lt_two_height R).le.trans (Nat.le_succ _))] using h.levels (height R)

end LogRank.Signal
