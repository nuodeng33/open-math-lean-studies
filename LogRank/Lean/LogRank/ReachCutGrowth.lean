module

public import LogRank.ReachCutFeasible

/-! Raising the base by a also allows both rank exponents to grow by a. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ReachCut

open Finset Real Matrix Jet Moment
open scoped Classical

variable {K e q r r₀ d p t g B a : ℕ}

private theorem span_growth (d e : ℕ) (ha : 0 < a) :
    PaneScale.span d (a*e) ≤ PaneScale.span d e * a := by
  have he : PaneScale.span d (a*e) + PaneScale.span d 0 * a =
      PaneScale.span d e * a + PaneScale.span d 0 := by
    unfold PaneScale.span MatchScale.height Pulse.index
    ring
  have hh := Nat.le_mul_of_pos_right (PaneScale.span d 0) ha
  exact le_of_add_le_add_right ((Nat.add_le_add_left hh _).trans_eq he)

private theorem eighth_growth (he : e^8 ≤ K) (hk : 2^256 ≤ K) (ha : 0 < a) :
    (a*e)^8 ≤ K^a := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hh : n+1 ≤ 2^n := Nat.lt_two_pow_self
  rw [mul_pow,pow_succ K n]
  apply Nat.mul_le_mul _ he
  refine (Nat.pow_le_pow_left hh _).trans ?_
  rw [← pow_mul,mul_comm n 8,pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide) (by decide : 8 ≤ 256)).trans hk) _

theorem Ready.grow (h : Ready d e g K p) (ha : 0 < a) :
    Ready d (a*e) (g^a) (K^a) (a*p) := by
  have hx := eighth_growth h.eighth h.large ha
  have hb := (h.raise ha).budget
  refine ⟨⟨hb.order,(Nat.le_self_pow (by decide : 8 ≠ 0) _).trans hx,hb.scale,
    ⟨hb.room.order,hb.room.base,?_⟩⟩,(h.raise ha).large,hx,?_⟩
  · refine (Nat.pow_le_pow_right (by decide) (span_growth d e ha)).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left h.budget.room.depth _
  refine le_trans ?_ (Nat.mul_le_mul_left a h.depth)
  unfold slots capacity
  rw [show 2*(2*(a*p+1)+12000)+2400 = 4*(a*p)+26404 by ring,
    show a*(2*(2*(p+1)+12000)+2400) = 4*(a*p)+26404*a by ring]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ ha) _

theorem Ready.square_room (h : Ready d e g B p) (ha : 0 < a)
    (hr : r₀ ≤ B^(p*a^2)) :
    PrismSweep.Room (B^a) (a*e) (capacity (a*p)) (budgetRank r₀ (B^a)) d
      (Pulse.index d (a*e)) (FacetFlow.base (g^a) d) := by
  apply (h.grow ha).room
  rwa [← pow_mul,show a*(a*p) = p*a^2 by ring]

theorem choose_power (hd : 1000000 ≤ d) (hg : floorBase d ≤ g^a)
    (hs : B = g^(step d)) (hr : log ((r₀:ℝ)+1) ≤ factor d * (log ((B^a:ℕ):ℝ))^2) :
    ∃ e p : ℕ, Ready d e (g^a) (B^a) p ∧ r₀ ≤ (B^a)^p := by
  apply choose hd hg _ hr
  rw [hs,← pow_mul,← pow_mul,mul_comm]

theorem choose_multiple (hd : 1000000 ≤ d) (hg : floorBase d ≤ B^a)
    (hr : log ((r₀:ℝ)+1) ≤ factor d * (log ((B^(a*step d):ℕ):ℝ))^2) :
    ∃ e p : ℕ, Ready d e (B^a) (B^(a*step d)) p ∧ r₀ ≤ (B^(a*step d))^p :=
  choose hd hg (pow_mul _ _ _) hr

end LogRank.ReachCut
