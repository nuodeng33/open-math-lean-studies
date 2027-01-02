module

public import LogRank.FacetFlowJoint

/-! One power schedule gives both a directed-test budget and the matching room. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ReachCut

open Finset Real Matrix Jet Moment
open scoped Classical

variable {K e q r r₀ d p t g B a : ℕ}

def capacity (p : ℕ) := 2*(p+1)+12000

def slots (p : ℕ) := 2*capacity p+2400

def budgetRank (r₀ K : ℕ) := (r₀+1)^2 * K^12000

def loss (K : ℕ) : ℝ := 1/(K:ℝ)^3000

structure Ready (d e g K p : ℕ) : Prop where
  budget : Pulse.Budget d e g K
  large : 2^256 ≤ K
  eighth : e^8 ≤ K
  depth : slots p ≤ e

theorem Ready.pos (h : Ready d e g K p) : 0 < K := h.budget.pos

theorem Ready.large16 (h : Ready d e g K p) : 16 ≤ K := h.budget.large

theorem Ready.raise (h : Ready d e g K p) (ha : 0 < a) : Ready d e (g^a) (K^a) p := by
  have hk := Nat.le_self_pow ha.ne' K
  refine ⟨⟨h.budget.order,h.budget.exponent.trans hk,?_,?_⟩,
    h.large.trans hk,h.eighth.trans hk,h.depth⟩
  · rw [h.budget.scale,← pow_mul,← pow_mul,mul_comm (8*d^2)]
  exact Frost.raise_base h.budget.room (Nat.le_self_pow ha.ne' g)

theorem Ready.rank_bound (h : Ready d e g K p) (hr : r₀ ≤ K^p) :
    budgetRank r₀ K ≤ K^(capacity p) := by
  have hk := h.large16
  have hp := h.pos
  have hh : r₀+1 ≤ K^(p+1) := by
    rw [pow_succ]
    have hm := Nat.mul_le_mul_left (K^p) hk
    have hz : 0 < K^p := pow_pos hp _
    omega
  rw [capacity,pow_add,mul_comm 2 (p+1),pow_mul,budgetRank]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh 2)

theorem Ready.room (h : Ready d e g K p) (hr : r₀ ≤ K^p) :
    PrismSweep.Room K e (capacity p) (budgetRank r₀ K) d (Pulse.index d e) (FacetFlow.base g d) :=
  FacetFlow.joint_room h.budget h.depth (h.rank_bound hr)

theorem Ready.power (h : Ready d e g K p) : (FacetFlow.base g d)^d = K^1000 :=
  h.budget.match_power 1000

theorem Ready.power_raise (h : Ready d e g K p) (ha : 0 < a) :
    (FacetFlow.base (g^a) d)^d = (K^a)^1000 := (h.raise ha).power

end LogRank.ReachCut
