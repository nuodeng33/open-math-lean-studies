module

public import LogRank.NacreBase
public import LogRank.FrostRankPrice

/-! Rank and slot limits measured at the two separate bases. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nacre

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression MatchScale
variable {d q t r e u b k j : ℕ}

theorem descent_room (h : Scale d q e t) (hu : 0 < u)
    (hh : 2^(MatchScale.height d k) ≤ t^q) :
    Room d k (t^(q*u)) := by
  have ht := h.room.pos
  have h₁ := h.lower
  have hb : t ≤ t^(q*u) := Nat.le_self_pow (by positivity) _
  exact ⟨h.room.order,h.room.base.trans hb,hh.trans
    (Nat.pow_le_pow_right ht (Nat.le_mul_of_pos_right _ hu))⟩

theorem rank_step (ht : 0 < t) (hq : 1 ≤ q) (hu : 0 < u) (hr : r ≤ t^e) :
    r ≤ (t^(q*u))^(e/(q*u)+1) := by
  rw [← pow_mul]
  apply hr.trans (Nat.pow_le_pow_right ht _)
  have hd := Nat.mod_add_div e (q*u)
  have hm := Nat.mod_lt e (show 0 < q*u by positivity)
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem sketch_price (h : Room d k b) (ht : t ≤ b) (hr : r ≤ b^k) :
    rankPrice r (t^d) ^ length d ≤ (b:ℝ)^(9*MatchScale.height d k) := by
  apply le_trans _ (MatchScale.rank_bound h hr)
  apply pow_le_pow_left₀ (by unfold rankPrice; positivity)
  unfold rankPrice
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.pow_le_pow_left ht d) 4)
    (by positivity)

theorem slots (h : Scale d q e t) (hh : 2^(MatchScale.height d k) ≤ t^q) :
    5*MatchScale.height d k + 3 ≤ d*(t^d)^2 := by
  have h₀ := (Nat.lt_two_pow_self (n := MatchScale.height d k)).le.trans hh
  have ht : t^q ≤ (t^d)^2 :=
    (Nat.pow_le_pow_right h.room.pos h.upper).trans (Nat.le_self_pow (by decide) _)
  have h₁ := Nat.mul_le_mul h.room.order ht
  have h₂ : 0 < t^q := Nat.pow_pos h.room.pos
  omega

theorem upper (ht : 0 < t) (hh : 2^(MatchScale.height d k) ≤ t^q)
    (hj : j < MatchScale.height d k) :
    (t^d)^2 * 2^j ≤ t^(2*(d+q)) := by
  have hb := (Nat.pow_le_pow_right (by decide : 0 < 2) hj.le).trans hh
  rw [Nat.mul_add,Nat.mul_comm 2 d,pow_add,pow_mul]
  exact Nat.mul_le_mul_left _ (hb.trans (Nat.pow_le_pow_right ht (by omega)))

end LogRank.Nacre
