module

public import LogRank.ExceptionalSpace
import Mathlib.Tactic.Linarith

/-! Dimension bookkeeping for a single exceptional space. -/

@[expose] public section
set_option autoImplicit false
namespace LogRank.Exceptional

variable {r u t v j s d z b K H : ℕ}

theorem expand_transfer (h : u ≤ r) (hl : K*r ≤ K*u+r)
    (he : K*(u*t) < K*v + u*t) :
    K*r*t < K*v + 2*r*t := by
  have ht := Nat.mul_le_mul_right t hl
  have htt := Nat.mul_le_mul_right t h
  rw [Nat.add_mul] at ht
  rw [← Nat.mul_assoc K] at he
  rw [Nat.mul_assoc 2]
  omega

theorem exceptional_bound (hp : 0 < H) (hK : 64*H^2 ≤ K) (hr : K ≤ r)
    (hex : K*r*s < K*v + 2*r*s)
    (hc : 4*H*v + b*s ≤ 4*H*(s+r*s)) :
    H*b < r := by
  by_contra! hh
  have h1 : K*(b*s) < 4*H*(K*s+2*r*s) := by
    have hf := Nat.mul_lt_mul_of_pos_left hex (Nat.mul_pos (by decide : 0 < 4) hp)
    nlinarith only [hf, Nat.mul_le_mul_left K hc]
  have h2 : 4*H*(K*s+2*r*s) ≤ 4*H*(r*s+2*r*s) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right s hr) _)
  have h3 := Nat.mul_le_mul_right s (Nat.mul_le_mul_left (12*H) hh)
  have h4 := Nat.mul_le_mul_right (b*s) (show 12*H^2 ≤ K by omega)
  nlinarith only [h1,h2,h3,h4]

theorem block_bound (hp : 0 < H) (hK : 64*H^2 ≤ K) (hr : K ≤ r) (hd : 1 ≤ d)
    (hfast : 4*H*(s+d*s) < 4*H*t + d*s)
    (hex : K*r*t < K*v + 2*r*t)
    (hsize : v ≤ (r+1)*j + z*s) (hstep : K*j ≤ (K+1)*s) :
    H*(r*d) < H*z + r*d := by
  by_contra! hbad
  have hlarge : 20*H+2 ≤ K := by
    have h' : H ≤ H^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hp
    omega
  have hpos : 0 < (K-2)*r := Nat.mul_pos (by omega) (by omega)
  have hj : K*(r+1)*j ≤ (K+3)*r*s := by
    nlinarith only [Nat.mul_le_mul_left (r+1) hstep,Nat.mul_le_mul_right s
      (show K+1 ≤ 2*r by omega)]
  have hv : K*v ≤ (K+3)*r*s + K*z*s := by
    nlinarith only [Nat.mul_le_mul_left K hsize,hj]
  have hlow := Nat.mul_lt_mul_of_pos_left hfast hpos
  have hhigh := Nat.mul_lt_mul_of_pos_left hex (Nat.mul_pos (by decide : 0 < 4) hp)
  have ha : K-2+2 = K := by omega
  have hgap := Nat.mul_le_mul_right (r*d*s) hlarge
  have hx := Nat.mul_le_mul_left (20*H*r*s) hd
  have hz := Nat.mul_le_mul_left (4*K*s) hbad
  have hy := Nat.mul_le_mul_left (4*H) hv
  generalize K-2 = l at hlow ha
  rw [← ha] at hhigh hgap hz hy
  nlinarith only [hlow,hhigh,hgap,hx,hz,hy,Nat.zero_le (H*r*d*s),
    Nat.zero_le (l*r*d*s),Nat.zero_le (r*d*s)]

end LogRank.Exceptional
