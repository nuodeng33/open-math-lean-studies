module

public import RankCompetition.NR01.GaleTenWideListed
public import RankCompetition.NR01.GaleTenCellTest

/-!
# Overlapping triples in the enlarged list
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Forty.Wide

open Check

def overlap (G x y a b c d e : ℕ) : Bool :=
  simple G a b c && simple G a d e &&
  (a ||| b ||| c) != (a ||| d ||| e) &&
  (clear x y a && clear x y b && clear x y c && clear x y d && clear x y e)

def accepts (k v : ℕ) : Bool :=
  let p := k >>> 50
  let w := (k >>> 20) % (2^30)
  let x := (k >>> 10) % 1024
  let y := k % 1024
  if v = 0 then Listed p w x y else
    overlap (cells p w) x y (atSlot v 0) (atSlot v 1) (atSlot v 2) (atSlot v 3) (atSlot v 4)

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

end RankCompetition.NR01.Odd.Ten.Forty.Wide
