module

public import RankCompetition.TR05.JetTwinMenu

/-!
Finite intervals of verified schedules, with no rank or identifiability assumptions on the intermediate formats.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Twin

open Circuit Circuit.EqualRows
variable {a b c p q s r m n t : ℕ}

namespace Check

/-- The small axis runs downwards. A list entry is consumed only when the
plain and shifted uniform schedules both fail the numerical check. -/
def scan (b : ℕ) : ℕ → List ℕ → Bool
  | 0, ws => ws.isEmpty
  | i+1, ws =>
    if test (i+2) b 0 then scan b i ws
    else match ws with
      | [] => false
      | w :: more => test (i+2) b w && scan b i more

theorem scan_ok {i : ℕ} {ws : List ℕ} (h : scan b i ws = true)
    (ha : 2 ≤ a) (hu : a<i+2) : Either a b (top a b) := by
  induction i generalizing ws with
  | zero => omega
  | succ i ih =>
    have hx : Either (i+2) b (top (i+2) b) ∧ ∃ z, scan b i z = true := by
      rw [scan.eq_def] at h
      dsimp only at h
      split at h
      · next hh => exact ⟨sound_test hh,ws,h⟩
      cases ws
      · contradiction
      next w more =>
        obtain ⟨ht,h⟩ := Bool.and_eq_true_iff.mp h
        exact ⟨sound_test ht,more,h⟩
    rcases lt_or_eq_of_le (show a ≤ i+2 by omega) with ht|ht
    · obtain ⟨z,hz⟩ := hx.2
      exact ih hz ht
    rw [ht];exact hx.1

def limit (b : ℕ) := if b<224 then b else 18

def rangeOK (i j : ℕ) : Prop :=
  ∀ b, i ≤ b → b < j → ∀ a, 2 ≤ a → a < limit b → Either a b (top a b)

def pages (lo : ℕ) : ℕ → List (List ℕ) → Bool
  | 0, rows => rows.isEmpty
  | _+1, [] => false
  | i+1, w::rows => scan (lo+i) (limit (lo+i)-2) w && pages lo i rows

theorem pages_ok {lo n : ℕ} {rows : List (List ℕ)}
    (h : pages lo n rows = true) : rangeOK lo (lo+n) := by
  induction n generalizing rows with
  | zero => intro b hl hb;omega
  | succ i ih =>
    cases rows
    · contradiction
    next w rows =>
      obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
      intro b hl hb a ha hu
      rcases lt_or_eq_of_le (show b ≤ lo+i by omega) with hh|hh
      · exact ih hy b hl hh a ha hu
      subst b
      exact scan_ok hx ha (by omega)

theorem simple {lo n : ℕ}
    (h : each (fun i => scan (lo+i) (limit (lo+i)-2) []) n = true) :
    rangeOK lo (lo+n) := by
  intro b hl hb a ha hu
  have he := all h (b-lo) (by omega)
  rw [Nat.add_sub_of_le hl] at he
  exact scan_ok he ha (by omega)

theorem join {l m n : ℕ} (hl : rangeOK l m) (hr : rangeOK m n) : rangeOK l n := by
  intro b h₁ h₂
  exact (lt_or_ge b m).elim (hl b h₁) (fun h => hr b h h₂)

end Check

end RankCompetition.TR05.Jet.Twin
