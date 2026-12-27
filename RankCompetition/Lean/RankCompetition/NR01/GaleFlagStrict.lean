module

public import RankCompetition.NR01.GaleFlagCompare

/-!
# Strict comparison across an entire complementary arc
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

namespace Diagram

namespace Loop

variable {α β : Type*} {D : Diagram α β} {L : ℕ} [NeZero L] (T : D.Loop L)
  {i j a b c d : Fin L} {x : α} {y : β}

theorem cross_chain {a b c d e f : ℝ} (ha : 0 < a) (hc : 0 < c) (he : 0 ≤ e)
    (h : c*b < a*d) (h' : e*d < c*f) : e*b < a*f := by
  apply lt_of_mul_lt_mul_left _ hc.le
  calc
    c*(e*b) = e*(c*b) := by ring
    _ ≤ e*(a*d) := mul_le_mul_of_nonneg_left h.le he
    _ = a*(e*d) := by ring
    _ < a*(c*f) := mul_lt_mul_of_pos_left h' ha
    _ = c*(a*f) := by ring

theorem strict [Fintype β] (hl : 2 ≤ L) (hb : 0 < (b-a).val)
    (hbc : (b-a).val ≤ (c-a).val) (hcd : (c-a).val < (d-a).val) :
    D.S (T.X a) (T.Y d) * D.S (T.X b) (T.Y c) <
      D.S (T.X a) (T.Y c) * D.S (T.X b) (T.Y d) := by
  suffices aux : ∀ n, ∀ k : Fin L, (k-a).val = n → (c-a).val < n →
      D.S (T.X a) (T.Y k) * D.S (T.X b) (T.Y c) <
        D.S (T.X a) (T.Y c) * D.S (T.X b) (T.Y k) from aux _ d rfl hcd
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k he hlt
    have hp := back_dist (a := a) (c := k) hl (by omega)
    have hadj := T.adjacent (c := k-1) hl hb (by omega) (by omega)
    rw [sub_add_cancel] at hadj
    by_cases h : (c-a).val = (k-1-a).val
    · rw [equal_of_gap h]
      exact hadj
    have hi := ih _ (show (k-1-a).val < n by omega) (k-1) rfl (by omega)
    exact cross_chain (T.first_pos hl (by omega) (by omega)) (T.first_pos hl (by omega)
      (by omega)) (D.nn _ _) hi hadj


end Loop

end Diagram

end RankCompetition.NR01.Gale.Flag
