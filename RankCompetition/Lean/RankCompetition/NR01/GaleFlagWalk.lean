module

public import RankCompetition.NR01.GaleFlagFlip

/-!
# The orbit cannot visit both orientations of an incident edge
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

namespace Diagram

variable {α β : Type*} (D : Diagram α β)

def walk (e : D.Edge) : ℕ → D.Edge
  | 0 => e
  | n+1 => D.advance (walk e n)

theorem first_step (e : D.Edge) (n : ℕ) : D.walk e (n+1) = D.walk (D.advance e) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk,ih,← walk]

theorem after (e : D.Edge) (m n : ℕ) : D.walk e (m+n) = D.walk (D.walk e m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,walk,ih,← walk]

theorem walk_inj (n : ℕ) : Function.Injective (fun e => D.walk e n) := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih => exact D.advance_inj.comp ih

theorem no_reverse (e : D.Edge) (n : ℕ) : D.walk e n ≠ D.flipY e := by
  induction n using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    intro he
    rcases n with _|n
    · exact D.flipY_ne e (congrArg (fun z => z.val.2) he.symm)
    have hx := congrArg D.flipY he
    rw [walk,advance,D.flipY_twice,D.flipY_twice] at hx
    have hy := congrArg D.flipX hx
    rw [D.flipX_twice] at hy
    cases n with
    | zero => exact D.flipX_ne e (congrArg (fun z => z.val.1) hy.symm)
    | succ n =>
      apply ih n (by omega) (D.advance e)
      rw [← first_step,hy,advance,D.flipY_twice]

theorem no_other (e : D.Edge) (n : ℕ) : D.walk e n ≠ D.flipX e := by
  cases n with
  | zero => exact fun he => D.flipX_ne e (congrArg (fun z => z.val.1) he.symm)
  | succ n =>
    intro he
    apply D.no_reverse (D.advance e) n
    rw [← first_step,he,advance,D.flipY_twice]

theorem no_later (e : D.Edge) {i j : ℕ} (h : i < j) :
    D.walk e j ≠ D.flipY (D.walk e i) ∧ D.walk e j ≠ D.flipX (D.walk e i) := by
  rw [← Nat.add_sub_of_le h.le,after]
  exact ⟨D.no_reverse _ _,D.no_other _ _⟩


end Diagram

end RankCompetition.NR01.Gale.Flag
