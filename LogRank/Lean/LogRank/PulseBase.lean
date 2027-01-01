module

public import LogRank.AimTail

/-! Global costs for selecting a power of the matching scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pulse

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K g d e r t u m : ℕ}

def index (d e : ℕ) : ℕ := d * (e+3000)

structure Budget (d e g K : ℕ) : Prop where
  order : 1000000 ≤ d
  exponent : e ≤ K
  scale : K = g^(8*d^2)
  room : MatchScale.Room d (index d e*(8*d)+2*d*(8*d)) g

theorem Budget.large (h : Budget d e g K) : 16 ≤ K := by
  have hd := h.order
  have hd' : 0 < d := by omega
  rw [h.scale]
  exact h.room.large.trans (Nat.le_self_pow (by positivity) _)

theorem Budget.pos (h : Budget d e g K) : 0 < K := by have := h.large; omega

theorem Budget.real (h : Budget d e g K) : 16 ≤ (K:ℝ) := by exact_mod_cast h.large

theorem Budget.frost (h : Budget d e g K) (hu : 0 < u) :
    Frost.Scale d (index d e) (g^(u*8*d)) := by
  refine ⟨g^u,?_,Frost.raise_base h.room (Nat.le_self_pow hu.ne' _)⟩
  rw [← pow_mul,Nat.mul_assoc u 8 d]

theorem Budget.match_power (h : Budget d e g K) (u : ℕ) :
    (g^(u*8*d))^d = K^u := by
  rw [h.scale,← pow_mul,← pow_mul]
  congr 1
  ring

theorem Budget.match_rank (h : Budget d e g K) (hu : 0 < u) :
    K^(e+3000) ≤ (g^(u*8*d))^(index d e) := by
  rw [index,pow_mul,h.match_power]
  exact Nat.pow_le_pow_left (Nat.le_self_pow hu.ne' _) _

theorem Budget.match_thirty (h : Budget d e g K) (hu : u ≤ 3300) :
    (g^(u*8*d))^30 ≤ K := by
  have hg := h.room.large
  have hd := h.order
  rw [h.scale,← pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  calc
    _ = (u*30)*(8*d) := by ring
    _ ≤ d*(8*d) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end LogRank.Pulse
