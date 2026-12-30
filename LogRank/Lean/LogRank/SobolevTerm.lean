module

public import LogRank.SobolevPace
public import LogRank.FastInvCost

/-! Recover the exact original product and bound each change at quadratic speed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Sobolev

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b ξ ρ : ℝ} {G H P B : Op Z d}


variable {A : Mixer Z d h}
variable (f : Coef Z d)

def term (r : ℝ) (G H : Op Z d) (f : Coef Z d) (k h : ℕ) :=
  note r G H f k h (stack (blend H) h)

theorem term_base (r : ℝ) (H : Op Z d) (k h : ℕ) :
    term r (down Z d) H f k h = coupon r 1 H f k h := by
  have he : joined r (down Z d) H (blend H) f (k-h) h =
      joined r 1 H (shared H) f (k-h) h := by
    have ht := joined_move r (1 : Op Z d) H (down Z d) f (blend H) (k-h) h
    rw [Matrix.one_mul,down_symm,blend,Matrix.mul_assoc,Matrix.kronecker,← Matrix.mul_kronecker_mul,
      left,one_kronecker_one,Matrix.mul_one] at ht
    exact ht
  unfold term note coupon
  rw [← he]
  rfl

theorem term_diff (r : ℝ) (G H P : Op Z d) (k h : ℕ) :
    term r G H f k h - term r (G*P) H f k h =
      note r G H f k h (stack (blend H) h -
        stack (blend H * kronecker Pᵀ Pᵀ) h) := by
  rw [note_sub]
  have he := joined_move r G H P f (blend H) (k-h) h
  unfold term note
  unfold joined at he
  unfold fused
  rw [he]

theorem note_estimate (hp : 1 ≤ h) (hh : h ≤ k) (hk : k+k = d)
    (hb : 0 ≤ b) (he : G * B = H) (hu : Moment.Contractive B)
    (hc : PairCost A (32^(h+1)*b)) :
    (16777216:ℝ)^h * sqMean d (note (pace d) G H f k h A) ≤
      b * energy (pace d) G f k d := by
  apply (mul_le_mul_of_nonneg_left (note_cost f (pace d) G H hh hk.le hc)
    (by positivity : (0:ℝ) ≤ 16777216^h)).trans
  have hd := DoubleMark.doubled_bound (pace d) f he hu (Nat.sub_add_cancel hh) hk.le
  rw [← mul_assoc ((k.descFactorial h:ℝ)^2)] at hd
  apply le_trans _ (mul_le_mul_of_nonneg_left hd hb)
  have hm := mixed_price hp hh (by omega : k ≤ d)
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm
    (vsq_nn (doubled (pace d) G H f (k-h) h))) hb)
  exact le_of_eq (by ring)

theorem direct (hp : 1 ≤ h) (hh : h ≤ k) (hk : k+k = d) (j : ℕ) :
    (16777216:ℝ)^h * sqMean d (term (pace d) (probeAt v j) (probeAt v j) f k h) ≤
      energy (pace d) (probeAt v j) f k d := by
  have hi : Moment.Contractive (1 : Op Z d) := by intro x; simp [Moment.test]
  have ht : Cost (stack (blend (probeAt v j)) h) (32^(h+1)*1) := by
    rw [mul_one]
    have hh' : (8:ℝ)^h ≤ 32^(h+1) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (8:ℝ) ≤ 32) h).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    exact (stack_cost (by norm_num) (blend_bound (shrinks _ _).short) h).weaken hh'
  exact (note_estimate f hp hh hk zero_le_one (Matrix.mul_one _) hi ht.pairs).trans_eq
    (one_mul _)

theorem update (hp : 1 ≤ h) (hh : h ≤ k) (hk : k+k = d) {j : ℕ}
    (he : G * B = probeAt v j) (hu : Moment.Contractive B)
    (hv : central v) (hf : FilterStep (kernel v) t P) :
    (16777216:ℝ)^h * sqMean d (term (pace d) G (probeAt v j) f k h -
      term (pace d) (G*P) (probeAt v j) f k h) ≤
      (t*(amp j)^2) * energy (pace d) G f k d := by
  rw [term_diff]
  have ht := hf.pos
  exact note_estimate f hp hh hk (by positivity) he hu (stack_change hv hf j h)

end LogRank.Square.Fast.Sobolev
