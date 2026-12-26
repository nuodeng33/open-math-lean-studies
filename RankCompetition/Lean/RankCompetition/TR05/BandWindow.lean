module

public import RankCompetition.TR05.BandSpread
public import RankCompetition.TR05.BandThreshold

/-!
Explicit intervals of mode sizes. One order and a lower mode size b
determine an upper cutoff for every mode, with no equality or
divisibility hypotheses on the individual dimensions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

open RankCompetition.TR05.Group.Block
namespace Envelope

variable {c h M b t d : ℕ} {S : Finset (Fin d)} {n a : Fin d → ℕ}

def Base (t b : ℕ) : Prop :=
  (3 ≤ t ∧ 70 ≤ b) ∨ (4 ≤ t ∧ 12 ≤ b) ∨
  (5 ≤ t ∧ 6 ≤ b) ∨ (6 ≤ t ∧ 5 ≤ b) ∨
  (7 ≤ t ∧ 4 ≤ b) ∨ (8 ≤ t ∧ 3 ≤ b)

theorem Base.room (e : Base t b) : Room b (t*(b-1)) := by
  have hb : 3 ≤ b := by unfold Base at e;omega
  have ht : 3 ≤ t := by unfold Base at e;omega
  by_cases hx : 11 ≤ b
  · exact .inr ⟨hx,by have := Nat.mul_le_mul_right (b-1) ht;omega⟩
  have hy : 5 ≤ t := by unfold Base at e;omega
  exact .inl (by have := Nat.mul_le_mul_right (b-1) hy;omega)

theorem Base.test (e : Base t b) : Enough b (t*(b-1)) (b^t) := by
  rcases e with h|h|h|h|h|h
  · exact four h.2 h.1
  · exact five h.2 h.1
  · exact six h.2 h.1
  · exact seven h.2 h.1
  · exact eight h.2 h.1
  exact nine h.2 h.1

set_option maxHeartbeats 600000 in
theorem two (ht : 12 ≤ t) : Enough 2 t (2^t) := by
  induction t,ht using Nat.le_induction with
  | base => constructor <;> decide
  | succ t ht ih =>
    have he : 2*(2+t)*t*(2*t+1) ≤ 3*2^t := by have := ih.base;omega
    obtain ⟨x,hx⟩ : ∃ x, t = x+12 := ⟨t-12,by omega⟩
    have hr := ih.rows
    rw [pow_succ]
    constructor
    · rw [hx] at hr ⊢;ring_nf at hr ⊢;omega
    rw [hx] at he ⊢;ring_nf at he ⊢;omega

set_option maxHeartbeats 1300000 in
theorem from_two (ht : 10 ≤ t) (hc : 4 ≤ c)
    (hr : 4*t*(c+t) ≤ 2^t) : Pack c 2 t (2^t) := by
  by_cases hy : 12 ≤ t
  · exact from_base (by decide : 1 ≤ 2) (by omega) (.inl (by omega)) (two hy) hr
  interval_cases t
  · norm_num at hr
    have hu : c ≤ 15 := by omega
    interval_cases c <;> constructor <;> decide
  norm_num at hr
  have hu : c ≤ 35 := by omega
  interval_cases c <;> constructor <;> decide

end Envelope

end RankCompetition.TR05.Confluence.Band
