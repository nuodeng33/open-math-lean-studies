module

public import RankCompetition.TR05.BandBudget

/-!
All-rank thresholds for equal dimensions. The estimates propagate
in the order of the tensor, starting with explicit polynomial inequalities.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

variable {c h M t u : ℕ}

theorem Enough.next (e : Enough c h M) (hc : 3 ≤ c) (hh : 3 * (c-1) ≤ h) :
    Enough c (h+(c-1)) (M*c) := by
  have ha : 4*(h+(c-1))*(c+(h+(c-1))) ≤ 3*(4*h*(c+h)) := by
    obtain ⟨x,hx⟩ : ∃ x, h = 3*(c-1)+x := ⟨h-3*(c-1),by omega⟩
    rw [hx]
    ring_nf
    omega
  have hb : 2*(c+(h+(c-1)))*(h+(c-1))*(2*(h+(c-1))+1) ≤ 3*(2*(c+h)*h*(2*h+1)) := by
    obtain ⟨x,hx⟩ : ∃ x, h = 3*(c-1)+x := ⟨h-3*(c-1),by omega⟩
    rw [hx]
    ring_nf
    omega
  constructor
  · exact ha.trans ((Nat.mul_le_mul hc e.rows).trans (Nat.mul_comm _ _).le)
  have ht := Nat.mul_le_mul hc (Nat.le_refl (2*(c+h)*h*(2*h+1)))
  have he := Nat.mul_le_mul_left c e.base
  nlinarith only [ht,hb,he]

theorem Enough.grow (hc : 3 ≤ c) (h₀ : 3 ≤ t) (ht : t ≤ u)
    (e : Enough c (t*(c-1)) (c^t)) :
    Enough c (u*(c-1)) (c^u) := by
  induction u, ht using Nat.le_induction with
  | base => exact e
  | succ u hu ih =>
    rw [Nat.succ_mul,pow_succ]
    exact ih.next hc (Nat.mul_le_mul_right _ (h₀.trans hu))

set_option maxHeartbeats 650000 in
theorem four (hc : 70 ≤ c) (ht : 3 ≤ t) :
    Enough c (t*(c-1)) (c^t) := by
  apply Enough.grow (by omega) (by decide : 3 ≤ 3) ht
  obtain ⟨x,hx⟩ : ∃ x, c = x+70 := ⟨c-70,by omega⟩
  rw [hx,show x+70-1 = x+69 by omega]
  constructor <;> ring_nf <;> omega

set_option maxHeartbeats 650000 in
theorem five (hc : 12 ≤ c) (ht : 4 ≤ t) :
    Enough c (t*(c-1)) (c^t) := by
  apply Enough.grow (by omega) (by decide : 3 ≤ 4) ht
  obtain ⟨x,hx⟩ : ∃ x, c = x+12 := ⟨c-12,by omega⟩
  rw [hx,show x+12-1 = x+11 by omega]
  constructor <;> ring_nf <;> omega

set_option maxHeartbeats 650000 in
theorem six (hc : 6 ≤ c) (ht : 5 ≤ t) :
    Enough c (t*(c-1)) (c^t) := by
  apply Enough.grow (by omega) (by decide : 3 ≤ 5) ht
  obtain ⟨x,hx⟩ : ∃ x, c = x+6 := ⟨c-6,by omega⟩
  rw [hx,show x+6-1 = x+5 by omega]
  constructor <;> ring_nf <;> omega

set_option maxHeartbeats 650000 in
theorem seven (hc : 5 ≤ c) (ht : 6 ≤ t) :
    Enough c (t*(c-1)) (c^t) := by
  apply Enough.grow (by omega) (by decide : 3 ≤ 6) ht
  obtain ⟨x,hx⟩ : ∃ x, c = x+5 := ⟨c-5,by omega⟩
  rw [hx,show x+5-1 = x+4 by omega]
  constructor <;> ring_nf <;> omega

set_option maxHeartbeats 650000 in
theorem eight (hc : 4 ≤ c) (ht : 7 ≤ t) :
    Enough c (t*(c-1)) (c^t) := by
  apply Enough.grow (by omega) (by decide : 3 ≤ 7) ht
  obtain ⟨x,hx⟩ : ∃ x, c = x+4 := ⟨c-4,by omega⟩
  rw [hx,show x+4-1 = x+3 by omega]
  constructor <;> ring_nf <;> omega

set_option maxHeartbeats 650000 in
theorem nine (hc : 3 ≤ c) (ht : 8 ≤ t) :
    Enough c (t*(c-1)) (c^t) := by
  apply Enough.grow (by omega) (by decide : 3 ≤ 8) ht
  obtain ⟨x,hx⟩ : ∃ x, c = x+3 := ⟨c-3,by omega⟩
  rw [hx,show x+3-1 = x+2 by omega]
  constructor <;> ring_nf <;> omega

end RankCompetition.TR05.Confluence.Band
