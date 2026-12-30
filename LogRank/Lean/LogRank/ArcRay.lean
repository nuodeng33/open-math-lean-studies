module

public import LogRank.ArcPrice
public import LogRank.ArcFour
public import LogRank.ArcMark

/-! Slot scales for the individual terms of a Taylor expansion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s n m j N : ℕ}
    {f v : Coef Z d} {t r δ η X A ρ : ℝ} {G H J P : Op Z d} {B : Bi Z d}


variable {u : ℝ}

theorem weighted_mark (r : ℝ) (H : Op Z d) (f : Coef Z d)
    (hh : h ≤ k) (hk : k+k=d) (hu : u^2*h ≤ (d:ℝ))
    (hG : Gᵀ=G) (gG : G*G=G) (hJ : Jᵀ=J) (gJ : J*J=J) (hg : G*J=G) :
    ((d:ℝ)^2*r^4)^h * four d (strokes r (H * patch G J u) (H*G) f (k-h) h) ≤
      (4096:ℝ)^h * energy r (H*J) f k d := by
  have hb := marked_bound r H f hh hk hu hG gG hJ gJ hg
  rw [← four_jets] at hb
  rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm 2 h,Nat.mul_comm 4 h,pow_mul,pow_mul,
    mul_assoc]
  have ht := pow_le_pow_left₀ (by positivity) (price_desc hk hh) 2
  rw [mul_pow] at ht
  apply (mul_le_mul_of_nonneg_right ht
    (mul_nonneg (by positivity) (four_nn _ _))).trans
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq
  rw [← mul_assoc,← pow_mul,Nat.mul_comm h 2,pow_mul,← mul_pow]
  norm_num

def nextGain (d h n : ℕ) : ℝ := Real.sqrt ((d:ℝ)/(h+2*n:ℕ))

theorem gain_sq (hp : 1 ≤ h) (n d : ℕ) :
    nextGain d h n ^ 2 * ((h+2*n:ℕ):ℝ) = d := by
  have hm : 0 < ((h+2*n:ℕ):ℝ) := by exact_mod_cast (show 0 < h+2*n by omega)
  rw [nextGain,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hm.ne']

theorem gain_one (hp : 1 ≤ h) (hd : h+2*n ≤ d) : 1 ≤ nextGain d h n := by
  have hm : 0 < ((h+2*n:ℕ):ℝ) := by exact_mod_cast (show 0 < h+2*n by omega)
  rw [nextGain,Real.one_le_sqrt]
  exact (one_le_div hm).mpr (by exact_mod_cast hd)

theorem gain_ratio (hp : 1 ≤ h) (hd : h+2*n ≤ d)
    (_hu : 1 ≤ u) (hu' : u^2*h ≤ (d:ℝ)) :
    max 1 (u/nextGain d h n) ^ (4*h) ≤ (2:ℝ)^(8*n) := by
  have th : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hv : 0 < nextGain d h n := zero_lt_one.trans_le (gain_one hp hd)
  have hw : max 1 (u/nextGain d h n) ^ 2 ≤ Real.exp (2*n/h) := by
    have he := Real.add_one_le_exp (2*(n:ℝ)/h)
    apply le_trans _ he
    rcases le_total (u/nextGain d h n) 1 with hc|hc
    · rw [max_eq_left hc,one_pow]; exact le_add_of_nonneg_left (by positivity)
    rw [max_eq_right hc,div_pow,div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ th
    apply hu'.trans_eq
    nth_rw 1 [← gain_sq hp n d]
    push_cast
    field_simp
    ring
  rw [show (4:ℕ)*h=2*(2*h) by omega,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) hw _).trans
  rw [← Real.exp_natCast_mul,show (↑(2*h:ℕ):ℝ)*(2*n/h)=↑(4*n:ℕ) * (1:ℝ) by
    push_cast;field_simp;ring,Real.exp_natCast_mul]
  have hx : Real.exp 1 ≤ (2:ℝ)^2 := by linarith [Real.exp_one_lt_d9]
  apply (pow_le_pow_left₀ (Real.exp_pos _).le hx _).trans_eq
  rw [← pow_mul,show (2:ℕ)*(4*n)=8*n by omega]

end LogRank.Square.Fast.Arc
