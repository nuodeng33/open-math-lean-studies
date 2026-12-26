module

public import RankCompetition.NR01.TransferThirtyAngles

/-! The three ratios across three successive gaps leave
only ten ordered triples. The transverse pivot directed
towards a gap lies inside that gap. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace RankCompetition.NR01.Odd.Thirty

def splitTest (a b : ℕ) : Bool :=
  decide (3 ≤ a ∧ 3 ≤ b-a ∧ 3 ≤ 30-b) && mate (31-a) b && mate (31-(b-a)) (30-a) && mate (31-(30-b)) (30-(b-a))

def triples : List (ℕ × ℕ) :=
  [(4,17),(7,14),(7,23),(8,19),(10,20),(11,19),(11,22),(13,17),(13,26),(16,23)]

theorem split_table {a b : ℕ} (ha : 2 ≤ a) (hb : a+2 ≤ b) (hc : b ≤ 28)
    (ht : splitTest a b = true) : (a,b) ∈ triples := by
  have hs : (List.range 29).all (fun u => (List.range 29).all fun v =>
      !decide (2 ≤ u ∧ u+2 ≤ v) || !splitTest u v || triples.contains (u,v)) = true := by
    decide +kernel
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hs _ (List.mem_range.mpr
    (by omega : a < 29))) _ (List.mem_range.mpr (by omega : b < 29))
  simpa [ha,hb,ht] using hh

theorem split_bounds {a b : ℕ} (ht : (a,b) ∈ triples) : 4 ≤ a ∧ a ≤ 16 ∧ 4 ≤ 30-b ∧ 30-b ≤ 16 := by
  have hs : triples.all (fun p => decide (4 ≤ p.1 ∧ p.1 ≤ 16 ∧ 4 ≤ 30-p.2 ∧ 30-p.2 ≤ 16)) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hs _ ht)

theorem inside {a b w : ℕ} (ht : (a,b) ∈ triples) (hw : w < 30) (hne : 30-a ≠ w)
    (he : alike (31-(b-a)) (30-a) w = true) : 0 < w ∧ w < b-a := by
  have hs : triples.all (fun p => (List.range 30).all fun j =>
      decide (30-p.1 = j) || !alike (31-(p.2-p.1)) (30-p.1) j ||
        decide (0 < j ∧ j < p.2-p.1)) = true := by decide +kernel
  have h := List.all_eq_true.mp (List.all_eq_true.mp hs _ ht) _ (List.mem_range.mpr hw)
  simpa [he,hne] using h

end RankCompetition.NR01.Odd.Thirty
