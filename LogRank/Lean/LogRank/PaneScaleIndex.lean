module

public import LogRank.PulseBase

/-! A single logarithm transports the matching room and the band count. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneScale

open Real
open scoped Classical
variable {d g K r e a b m : ℕ} {N : ℝ}


def span (d e : ℕ) := MatchScale.height d (Pulse.index d e * (8*d) + 2*d*(8*d))

def width (d : ℕ) := 8 + span d 1

def power (d : ℕ) := 8*d^2*2000

def bottom (d : ℕ) :=
  2^(width d) + 2^256 + 2*power d + ((2*d+28)*d+16)

theorem width_large (d : ℕ) : 8 ≤ width d := Nat.le_add_right _ _

theorem span_le (d : ℕ) (he : 1 ≤ e) : span d e ≤ width d * e := by
  have ha : span d e = MatchScale.length d * (16*d^2) * e + span d 0 := by
    unfold span MatchScale.height Pulse.index
    ring
  have hb : span d 1 = MatchScale.length d * (16*d^2) + span d 0 := by
    unfold span MatchScale.height Pulse.index
    ring
  rw [ha,width,hb,add_mul,add_mul]
  exact le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right (span d 0) he) _)
    (Nat.le_add_left _ _)

theorem power_pos (hd : 1000000 ≤ d) : 0 < power d := by
  have h : 0 < d := by omega
  unfold power
  positivity

theorem bottom_power (d : ℕ) : 2 * power d ≤ bottom d := by
  exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

theorem base_two (d : ℕ) : 1 < 2^(width d) :=
  (show 1 < 2^8 by decide).trans_le (Nat.pow_le_pow_right (by decide) (width_large d))

theorem find_exponent (hd : 1000000 ≤ d) (hg : bottom d ≤ g) :
    ∃ e : ℕ, 1 ≤ e ∧ g < (2^(width d))^(e+1) ∧
      Pulse.Budget d e g (g^(8*d^2)) ∧ 2^256 ≤ g ∧ e^8 ≤ g := by
  have hd' : 0 < d := by omega
  have hbase : 2^(width d) ≤ g := (Nat.le_add_right _ _).trans
    ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hg))
  have hl : 2^256 ≤ g := (Nat.le_add_left _ _).trans
    ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hg))
  have hn : (2*d+28)*d+16 ≤ g := (Nat.le_add_left _ _).trans hg
  have hpos : 1 < g := (base_two d).trans_le hbase
  let e := Nat.log (2^(width d)) g
  have he : 1 ≤ e := by
    have h := Nat.log_mono_right (b := 2^(width d)) hbase
    have hi := Nat.log_pow (base_two d) 1
    rw [pow_one] at hi
    rw [hi] at h
    exact h
  have hs : 2^(width d*e) ≤ g := by
    rw [pow_mul]
    exact Nat.pow_log_le_self _ (by omega)
  have hb : e^8 ≤ g := by
    apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le : e ≤ 2^e) 8).trans
    rw [← pow_mul,Nat.mul_comm e]
    exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (width_large d))).trans hs
  refine ⟨e,he,Nat.lt_pow_succ_log_self (base_two d) g,?_,hl,hb⟩
  refine ⟨hd,?_,rfl,⟨by omega,hn,?_⟩⟩
  · exact ((Nat.le_self_pow (by decide : 8 ≠ 0) e).trans hb).trans
      (Nat.le_self_pow (by positivity) g)
  exact (Nat.pow_le_pow_right (by decide) (span_le d he)).trans hs

end LogRank.PaneScale
