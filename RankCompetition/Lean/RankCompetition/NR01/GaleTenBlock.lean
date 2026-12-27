module

public import RankCompetition.NR01.GaleTenReplay

/-!
# Consecutive blocks of replayed implications
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Forty.Check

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

end RankCompetition.NR01.Odd.Ten.Forty.Check
