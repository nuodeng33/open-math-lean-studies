module

public import RankCompetition.NR01.TransferScaleBoolean
public import RankCompetition.NR01.TransferScaleFactors
public import RankCompetition.NR01.TransferScaleLevels
public import RankCompetition.NR01.TransferArcFresh

/-! Simultaneous tests in the original model. No assumption
of algebraic entries, unique factorization, generic lift, or
symmetry of the factors is made. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n r : ℕ} {U : Fin n → Fin r → ℝ} {V : Fin r → Fin n → ℝ}

def Angular (U : Fin n → Fin r → ℝ) (V : Fin r → Fin n → ℝ) :=
  ∀ k, Nat.Coprime k n → ∃ A B, Shadow k U V A B ∧
    ∀ i j, 0 < slack n i j →
      let z := fun l => (target k i j:ℂ)*A i l*B l j
      (∃ l, Aligned (z l)) ∨ ∃ l m, Bracket (z l) (z m)

theorem angular (hn : 3 ≤ n) (he : ∀ i j, slack n i j = ∑ l, U i l * V l j) :
    Angular U V := by
  intro k hk
  obtain ⟨A,B,h⟩ := shadow hn hk he
  refine ⟨A,B,h,fun i j hp => h.direction _ _ ?_⟩
  exact (entry (by omega) k i j).nonzero (by omega) hk
    (mul_ne_zero (mul_ne_zero (by norm_num) (Odd.Gon.cos_pos hn).ne') hp.ne')

def coefficientOrder (n : ℕ) := if Odd n then n else 2*n

def Alternative (U : Fin n → Fin r → ℝ) (V : Fin r → Fin n → ℝ) :=
  (FieldVersion (coefficientOrder n) U V ∧
    ∀ k, Nat.Coprime k n → Signable (mask U V) k) ∨
      4 ≤ (unfinished (mask U V)).card

theorem tests (hn : 3 ≤ n) (hm : Exact n r) (hr : 3 ≤ r)
    (hc : 2*Incidence.room (r-3) < n)
    (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ l j, 0 ≤ V l j)
    (he : ∀ i j, slack n i j = ∑ l, U i l * V l j) :
    Pass (mask U V) ∧ Angular U V ∧ Alternative U V := by
  refine ⟨pass hn hu hv he,angular hn he,?_⟩
  apply (original_cases hn hm hr hc hu hv he).imp_left
  intro h
  refine ⟨?_,fun _ => h.signable hu hv⟩
  unfold coefficientOrder
  split
  next ho => exact h.odd hn ho
  exact h.field hn

theorem small (hn : 3 ≤ n) (hr : 3 ≤ r) (hu' : r ≤ 12)
    (hb : Restriction.capacity r < n)
    (hc : 2*Incidence.room (r+1-3) < n)
    {U : Fin n → Fin (r+1) → ℝ} {V : Fin (r+1) → Fin n → ℝ}
    (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ l j, 0 ≤ V l j)
    (he : ∀ i j, slack n i j = ∑ l, U i l * V l j) :
    Pass (mask U V) ∧ Angular U V ∧ Alternative U V :=
  tests hn (Incidence.minimal hn hr hu' hb ⟨U,V,hu,hv,he⟩) (by omega) hc hu hv he

theorem first_tests (hn : 21 ≤ n)
    {U : Fin n → Fin 9 → ℝ} {V : Fin 9 → Fin n → ℝ}
    (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ l j, 0 ≤ V l j)
    (he : ∀ i j, slack n i j = ∑ l, U i l * V l j) :
    Pass (mask U V) ∧ Angular U V ∧ Alternative U V := by
  have ht : Incidence.room (8+1-3) ≤ 8 := Incidence.room_small (by decide) (by decide)
  exact small (r := 8) (by omega) (by decide) (by decide) (show 20 < n by omega)
    (by omega) hu hv he

theorem second_tests (hn : 31 ≤ n)
    {U : Fin n → Fin 10 → ℝ} {V : Fin 10 → Fin n → ℝ}
    (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ l j, 0 ≤ V l j)
    (he : ∀ i j, slack n i j = ∑ l, U i l * V l j) :
    Pass (mask U V) ∧ Angular U V ∧ Alternative U V := by
  have ht : Incidence.room (9+1-3) ≤ 14 := Incidence.room_small (by decide) (by decide)
  exact small (r := 9) (by omega) (by decide) (by decide) (show 30 < n by omega)
    (by omega) hu hv he

end RankCompetition.NR01.Transfer.Scale
