module

public import LogRank.BlockTapeMoment

/-! A single board works for every sufficiently large subset. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset Signal Grid
variable {n : ℕ}

def tapeCharge (w : TapeBoard n) (S : Finset (Fin n)) : ℝ :=
  if n ≤ 64*S.card then 4 ^ (∑ j, tapeDelay S (w j)) else 0

private theorem charge_bound (hn : 0 < n) (S : Finset (Fin n)) :
    avg (fun w : TapeBoard n => tapeCharge w S) ≤ (3/2)^n := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  by_cases hs : n ≤ 64*S.card
  · simp only [tapeCharge, ite_eq_left hs]
    exact board_moment hn S hs
  simp only [tapeCharge, ite_eq_right hs, avg_const]
  positivity

private theorem total_charge (hn : 0 < n) :
    avg (fun w : TapeBoard n => ∑ S, tapeCharge w S) < 4^n := by
  have he : avg (fun w : TapeBoard n => ∑ S, tapeCharge w S) =
      ∑ S : Finset (Fin n), avg (fun w => tapeCharge w S) := by
    unfold avg
    rw [sum_comm, sum_div]
  rw [he]
  apply lt_of_le_of_lt (sum_le_sum (fun S _ => charge_bound hn S))
  rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  exact pow_lt_pow_left₀ (by norm_num) (by positivity) hn.ne'

theorem common_tape (hn : 0 < n) :
    ∃ w : TapeBoard n, ∀ S : Finset (Fin n), n ≤ 64*S.card →
      (∑ j, tapeDelay S (w j)) < n := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hex : ∃ w : TapeBoard n, (∑ S, tapeCharge w S) < 4^n := by
    by_contra! h
    have hh := avg_le h
    rw [avg_const] at hh
    exact (total_charge hn).not_ge hh
  obtain ⟨w, hw⟩ := hex
  refine ⟨w, fun S hs => ?_⟩
  have h : tapeCharge w S < 4^n := lt_of_le_of_lt
    (single_le_sum (f := tapeCharge w)
      (fun _ _ => by unfold tapeCharge; split <;> positivity) (mem_univ S)) hw
  rw [tapeCharge, ite_eq_left hs] at h
  exact lt_of_not_ge (fun hx => h.not_ge (pow_le_pow_right₀ (by norm_num) hx))

end LogRank.BlockLift
