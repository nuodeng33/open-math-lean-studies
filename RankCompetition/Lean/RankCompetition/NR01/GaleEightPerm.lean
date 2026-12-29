module

public import RankCompetition.NR01.GaleEightCodes
public import RankCompetition.NR01.GaleEightCross

/-! Relabel the sign word by rotating or reflecting the half-circle of slopes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

open RankCompetition.NR01.Odd Odd.Gon Transfer


open Classify

variable {r m d : ℕ} {s : Label r → Bool}

def placeLabel (d : ℕ) (i : Label r) : Label r :=
  ⟨route r d i.val,by unfold route;split <;> exact Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem place_inj (hr : r = 7 ∨ r = 8) (d : ℕ) :
    Function.Injective (placeLabel (r := r) d) := by
  intro a b he
  have h : route r d a.val = route r d b.val := congrArg Fin.val he
  apply Fin.ext
  rcases hr with rfl|rfl <;> unfold route at h <;> split at h <;> omega

def perm (hr : r = 7 ∨ r = 8) (d : ℕ) : Equiv.Perm (Label r) :=
  Equiv.ofBijective (placeLabel d) (Finite.injective_iff_bijective.mp (place_inj hr d))

theorem sent (hr : r = 7 ∨ r = 8) (d : ℕ) (i : Label r) :
    (perm hr d i).val = route r d i.val := rfl

def testOrder (r : ℕ) :=
  allBelow (fun u => allBelow (fun a => allBelow (fun b =>
      (a == b) || (decide (route r u a < route r u b) == Bool.xor (Bool.xor (decide (a < b))
        (Bool.xor (wrapped r u a) (wrapped r u b))) (decide (r ≤ u)))) r) r) (2*r)

theorem order_test (hr : r = 7 ∨ r = 8) (hd : d < 2*r) {i j : Label r} (h : i ≠ j) :
    decide (perm hr d i < perm hr d j) = Bool.xor (Bool.xor (decide (i < j))
      (Bool.xor (wrapped r d i.val) (wrapped r d j.val))) (decide (r ≤ d)) := by
  have ht : testOrder r = true := by rcases hr with rfl|rfl <;> decide +kernel
  unfold testOrder at ht
  have h₁ := allBelow_sound ht hd
  have h₂ := allBelow_sound h₁ i.isLt
  have h₃ := allBelow_sound h₂ j.isLt
  rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at h₃
  exact h₃.resolve_left (fun e => h (Fin.ext e))

theorem relation (hr : r = 7 ∨ r = 8) (hs : Colors s m) (hd : d < 2*r) {z : Roster}
    (ha : agree r m z.sign d = true) (i j : Label r) (hne : i ≠ j) :
    arrow s (perm hr d i) (perm hr d j) =
      Bool.xor (arrow (ink r z) i j) (decide (r ≤ d)) := by
  have hp := allBelow_sound ha i.isLt
  have hq := allBelow_sound ha j.isLt
  have he : phase r m z.sign d i = phase r m z.sign d j :=
    (beq_iff_eq.mp hp).trans (beq_iff_eq.mp hq).symm
  have he' : Bool.xor (s (perm hr d i)) (s (perm hr d j)) =
      Bool.xor (m.testBit (route r d i)) (m.testBit (route r d j)) := by
    rw [Bool.eq_iff_iff,Classify.xor_true,Classify.xor_true]
    exact not_congr (hs (perm hr d i) (perm hr d j))
  rw [arrow,arrow,order_test hr hd hne,he']
  exact Classify.cancel_parity _ _ _ _ _ _ _ _ he

end RankCompetition.NR01.Gale.Small
