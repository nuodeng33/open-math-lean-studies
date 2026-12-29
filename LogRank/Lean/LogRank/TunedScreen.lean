module

public import LogRank.TunedSeparate

/-! A screen based on four separate exponents for local readouts. The width is charged only through its logarithm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tuned

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Jet Rounds Compression
variable {s j a z N l p v : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 10000

open Angle
def orders (b : ℕ) := 40*b^1174
def cols (b : ℕ) := 2^(2*b^1029)
def depth (b : ℕ) := b^3240

theorem mono_exp (hb : 32 ≤ b) (h : n ≤ k) : b^n ≤ b^k :=
  Nat.pow_le_pow_right (by omega) h

theorem high (hb : 32 ≤ b) (n : ℕ) (h : 1 ≤ n) : 32 ≤ b^n :=
  hb.trans (Nat.le_self_pow (by omega) _)

theorem space (hb : 32 ≤ b) (ha : a ≤ 2^(b^3)) :
    dimension a (orders b) ≤ b^1179 := by
  have he : height (a+1) ≤ 2*b^3 := by have := high hb 3 (by decide);have := cap_height ha;omega
  have h := Nat.mul_le_mul_left (orders b) he
  rw [orders,show 40*b^1174*(2*b^3)=80*b^1177 by ring] at h
  have h₁ : 1024 ≤ b^2 := Nat.pow_le_pow_left hb 2
  unfold dimension orders
  apply le_trans _ (show 1024*b^1177 ≤ b^1179 from
    (Nat.mul_le_mul_right _ h₁).trans_eq (pow_add b 2 1177).symm)
  have := high hb 1177 (by decide)
  omega

theorem log_cols (hb : 32 ≤ b) : height (cols b+1) ≤ 3*b^1029 := by
  have h := high hb 1029 (by decide)
  exact (cap_height (a := cols b) (u := 2*b^1029) le_rfl).trans (by omega)

theorem exponent (hb : 32 ≤ b) (ha : a ≤ 2^(b^3)) :
    height (cols b+1)*dimension a (orders b)+1 ≤ b^2209 := by
  have h := Nat.mul_le_mul (log_cols hb) (space hb ha)
  rw [mul_assoc,← pow_add] at h
  have hh : 32*b^(1029+1179) ≤ b^2209 :=
    (Nat.mul_le_mul_right _ hb).trans_eq (pow_succ' b (1029+1179)).symm
  have := high hb (1029+1179) (by decide)
  omega

theorem screen (hb : 32 ≤ b) (ha : a ≤ 2^(b^3)) :
    Angle.budget a (orders b) (cols b)*cols b < 2^depth b := by
  have he : cols b+1 ≤ 2^(3*b^1029) := (lt_two_height _).le.trans
    (Nat.pow_le_pow_right (by decide) (log_cols hb))
  unfold Angle.budget priceWords
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he _))
  rw [← pow_mul,cols,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have h := Nat.mul_le_mul_left (3*b^1029) (exponent hb ha)
  rw [mul_assoc 3 _ (b^2209),← pow_add] at h
  have hh : 32*b^(1029+2209) ≤ depth b :=
    ((Nat.mul_le_mul_right _ hb).trans_eq (pow_succ' b (1029+2209)).symm).trans (mono_exp hb (by decide))
  have hl := mono_exp hb (by decide : 1029 ≤ 1029+2209)
  have hp := high hb 1029 (by decide)
  unfold cols at h
  omega

end LogRank.Tuned
