module

public import RankCompetition.NR01.GaleTenListed39
public import RankCompetition.NR01.GaleTenCellTest

/-!
# A witness against the single hidden neighbor condition
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.ThirtyNine

open Forty.Check Verify

def outside (x y z a : ℕ) : Bool := a != x && a != y && a != z

def isolated (x y z a : ℕ) : Bool := away a x && away a y && away a z

def loose (x y z a : ℕ) : Bool :=
  (away a x && away a y) || (away a x && away a z) || (away a y && away a z)

def contact (x y z a t : ℕ) : Bool :=
  (t == x || t == y || t == z) && !(away a t) &&
    (away a x || x == t) && (away a y || y == t) && (away a z || z == t)

def strike (G x y z t a b c p q : ℕ) : Bool :=
  let k := minus a p
  (G.testBit p && G.testBit q) &&
  (mass k == 1 && minus b q == k && (k &&& c) == k && (k &&& t) == k) &&
  (away p q && loose x y z p && loose x y z q)

def fails (G x y z a b c t p q r s : ℕ) : Bool :=
  simple G a b c &&
  (outside x y z a && outside x y z b && outside x y z c) &&
  (contact x y z a t && isolated x y z b && isolated x y z c) &&
  strike G x y z t a b c p q &&
  strike G x y z t a c b r s

def accepts (k v : ℕ) : Bool :=
  let d := k >>> 60
  let w := (k >>> 30) % (2^30)
  let x := (k >>> 20) % 1024
  let y := (k >>> 10) % 1024
  let z := k % 1024
  fails (cells d w) x y z (atSlot v 0) (atSlot v 1) (atSlot v 2) (atSlot v 3)
    (atSlot v 4) (atSlot v 5) (atSlot v 6) (atSlot v 7)

def Certified (a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → ∃ t, accepts (entry i) t

theorem join {a b c : ℕ} (x : Certified a b) (y : Certified b c) : Certified a c := by
  intro i hi hj
  by_cases h : i < b
  · exact x i hi h
  exact y i (by omega) hj

theorem certify_block {a b : ℕ} (f : ℕ → ℕ)
    (h : (List.range (b-a)).all fun k => accepts (entry (a+k)) (f k)) : Certified a b := by
  intro i hi hj
  refine ⟨f (i-a),?_⟩
  have t := List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le hi] at t

end RankCompetition.NR01.Odd.Ten.ThirtyNine
