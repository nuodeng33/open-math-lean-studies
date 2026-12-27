module

public import RankCompetition.NR01.CapRaw
public import RankCompetition.NR01.TransferTenCandidates

/-!
Check disjoint batches of witnesses in separate kernel reductions.
A block states which positions have at least one valid witness. The
final comparison is against the enabled positions in the input itself.
-/

@[expose] public section
set_option autoImplicit false

namespace RankCompetition.NR01.Odd.Ten.Verify

def Covered (f : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ t, m.testBit t → ∃ q, (f q).testBit t

variable {a b : ℕ} {f : ℕ → ℕ} {xs : List ℕ}

theorem from_bits (h : (anyBit xs f &&& a) = a) : Covered f a := by
  intro t ht
  have hb := congrArg (fun z : ℕ => z.testBit t) h
  change (anyBit xs f &&& a).testBit t = a.testBit t at hb
  rw [Nat.testBit_and,ht,Bool.and_true] at hb
  clear h
  induction xs with
  | nil => simp [anyBit] at hb
  | cons q qs ih =>
    change (f q ||| anyBit qs f).testBit t = true at hb
    rw [Nat.testBit_or,Bool.or_eq_true] at hb
    exact hb.elim (fun hq => ⟨q,hq⟩) ih

theorem Covered.join (ha : Covered f a) (hb : Covered f b) :
    Covered f (a ||| b) := by
  intro t ht
  rw [Nat.testBit_or,Bool.or_eq_true] at ht
  exact ht.elim (ha t) (hb t)

def target (p : ℕ) (odd : Bool) (m : ℕ) :=
  Covered (claim ((if odd then joint else conflict) p (blocks p 40))) m

def CompleteRow (p : ℕ) (odd : Bool) : Prop :=
  (blocks p 40).length ≤ 32 ∧ target p odd (full (blocks p 40))

theorem finish {p : ℕ} {odd : Bool} {a : ℕ}
    (hc : target p odd a) (he : (blocks p 40).length ≤ 32 ∧ full (blocks p 40) = a) :
    CompleteRow p odd :=
  ⟨he.1,he.2.symm ▸ hc⟩

end RankCompetition.NR01.Odd.Ten.Verify
