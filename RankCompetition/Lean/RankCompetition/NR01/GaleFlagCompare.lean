module

public import RankCompetition.NR01.GaleFlagConnected

/-!
# Strict comparison at every consecutive pair in a complementary arc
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

theorem advance_dist (hl : 2 ≤ L) (hc : (c-a).val+1 < L) :
    (c+1-a).val = (c-a).val+1 := by
  rw [show c+1-a=c-a+1 by abel,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt hl,
    Nat.mod_eq_of_lt hc]

theorem back_dist (hl : 2 ≤ L) (hc : 0 < (c-a).val) :
    (c-1-a).val+1 = (c-a).val := by
  rw [show c-1-a=c-a-1 by abel,Fin.val_sub,Fin.val_one',Nat.mod_eq_of_lt hl,
    show L-1+(c-a).val = L+((c-a).val-1) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  omega

theorem nonzero (h : 0 < (c-a).val) : a ≠ c := by
  intro e
  rw [e,sub_self,Fin.val_zero] at h
  omega

theorem equal_of_gap (h : (b-a).val = (c-a).val) : b = c := sub_left_inj.mp (Fin.ext h)

theorem first_pos (hl : 2 ≤ L) (hp : 0 < (c-a).val) (hc : (c-a).val+1 < L) :
    0 < D.S (T.X a) (T.Y c) := by
  apply T.pos (nonzero hp)
  apply nonzero
  rw [advance_dist hl hc]
  omega

variable [Fintype β]

theorem adjacent (hl : 2 ≤ L) (hb : 0 < (b-a).val)
    (hbc : (b-a).val ≤ (c-a).val) (hc : (c-a).val+1 < L) :
    D.S (T.X a) (T.Y (c+1)) * D.S (T.X b) (T.Y c) <
      D.S (T.X a) (T.Y c) * D.S (T.X b) (T.Y (c+1)) := by
  suffices aux : ∀ n, ∀ k : Fin L, (k-a).val = n → (b-a).val ≤ n → n+1 < L →
      D.S (T.X a) (T.Y (k+1)) * D.S (T.X b) (T.Y k) <
        D.S (T.X a) (T.Y k) * D.S (T.X b) (T.Y (k+1)) from aux _ c rfl hbc hc
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k he hle hlt
    have hpos := T.first_pos (a := a) (c := k) hl (by omega) (by omega)
    rcases hle.eq_or_lt with heq|heq
    · have eq : b = k := equal_of_gap (heq.trans he.symm)
      subst k
      have hne : b ≠ b+1+1 := by
        intro e
        have h2 := advance_dist (c := b) (a := a) hl (by omega)
        have h3 : (b+1+1-a).val = ((b+1-a).val+1) % L := by
          rw [show b+1+1-a = b+1-a+1 by abel,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt hl]
        rw [← e,h2] at h3
        by_cases h' : (b-a).val+1+1 < L
        · rw [Nat.mod_eq_of_lt h'] at h3;omega
        rw [show (b-a).val+1+1=L by omega,Nat.mod_self] at h3
        omega
      rw [T.here,mul_zero]
      exact mul_pos hpos (T.pos (T.step b) hne)
    have hp := back_dist (a := a) (c := k) hl (by omega)
    have hi := ih _ (show (k-1-a).val < n by omega) (k-1) rfl (by omega) (by omega)
    rw [sub_add_cancel] at hi
    have hne : T.X b ≠ T.X a := T.injX.ne (nonzero hb).symm
    rcases (T.local_at k).improves hne ⟨T.Y a,T.here a⟩ hpos with hh|hh
    · rw [mul_comm (D.S (T.X b) (T.Y k)),mul_comm (D.S (T.X b) (T.Y (k-1)))] at hh
      exact (hh.not_ge hi.le).elim
    rw [mul_comm (D.S (T.X b) (T.Y k)),mul_comm (D.S (T.X b) (T.Y (k+1)))] at hh
    exact hh


end Loop

end Diagram

end RankCompetition.NR01.Gale.Flag
