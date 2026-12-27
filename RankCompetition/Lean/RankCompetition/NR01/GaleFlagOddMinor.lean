module

public import RankCompetition.NR01.GaleFlagCriterion

/-!
# Nonvanishing with odd polygon order
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

namespace Minor

open Gon

variable {n : ℕ} [NeZero n] {a b i j : Fin n}

omit [NeZero n] in
theorem odd_root (ho : _root_.Odd n) (i j : Fin n) : root i + root j ≠ 0 := by
  intro h
  have hj : root j = -root i := eq_neg_of_add_eq_zero_right h
  have he := is_root j
  rw [hj,ho.neg_pow,is_root] at he
  norm_num at he

theorem odd_nonzero (hn : 3 ≤ n) (ho : _root_.Odd n) (hc : Nat.Coprime 3 n)
    (hab : a ≠ b) (hij : i ≠ j) (ha : G a i ≠ 0) (hb : G b j ≠ 0) :
    G a i * G b j ≠ G b i * G a j := by
  rw [← rev_entry] at ha hb
  rw [← rev_entry,← rev_entry,← rev_entry,← rev_entry]
  intro h
  have hh := necessary hn hc (Fin.rev_injective.ne hab) hij h ha hb
  exact hh.1.elim (odd_root ho _ _) (odd_root ho _ _)

theorem twenty_five {a b i j : Fin 25}
    (hab : a ≠ b) (hij : i ≠ j) (ha : G a i ≠ 0) (hb : G b j ≠ 0) :
    G a i * G b j ≠ G b i * G a j :=
  odd_nonzero (by decide) (by decide) (by decide) hab hij ha hb

end Minor


end RankCompetition.NR01.Gale.Flag
