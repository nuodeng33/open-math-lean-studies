module

public import LogRank.FrontierScale

/-! Use more of the last bits when rank nearly fills the entire sample. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


structure Window (n k t : ℕ) : Prop where
  big : n+1 ≤ t
  short : 256*t ≤ k
  lower : 64*k*width n ≤ slope n k*t
  upper : slope n k*t ≤ 128*k*width n
  near : k ≤ 2^(height n+10) * t

theorem window (hk : base n ≤ k) (hm : k ≤ 2^n) :
    ∃ b, 0 < b ∧ b ≤ n ∧ Window n k (2^b) := by
  have hw : 0 < width n := by have := width_lb n;omega
  have hq := room n k
  have hp : 1024*(n+1) ≤ k := by
    unfold base at hk
    rw [pow_two,← mul_assoc] at hk
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)).trans hk
  have hv : slope n k ≤ 64*k*width n :=
    hq.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨b,hb,hl,hu⟩ := dyadic (slope_lb n k) hv
  rw [← mul_assoc,← mul_assoc] at hu
  have hx : 256*2^b ≤ k := by
    have hh := Nat.mul_le_mul_right (2^b) (show 32768*width n ≤ slope n k by unfold slope;omega)
    apply Nat.le_of_mul_le_mul_right _ hw
    rw [mul_right_comm] at hh
    have h' := hh.trans hu
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 128)
    convert h' using 1 <;> ring
  have hy : k ≤ 1024*(n+1)*2^b := by
    have hh := hl.trans_le (Nat.mul_le_mul_right _ hq)
    apply Nat.le_of_mul_le_mul_right _ hw
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 64)
    convert hh.le using 1 <;> ring
  refine ⟨b,hb,exponent (by omega),?_,hx,hl.le,hu,hy.trans ?_⟩
  · unfold base at hk
    rw [pow_two,← mul_assoc] at hk
    exact Nat.le_of_mul_le_mul_left (hk.trans hy) (by positivity)
  apply Nat.mul_le_mul_right
  rw [pow_add,mul_comm (2^height n)]
  exact Nat.mul_le_mul_left 1024 (lt_two_height n)

end LogRank.Frontier
