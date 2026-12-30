module

public import LogRank.DoubleMarkStrongYoung

/-! The regularizer falls by a factor 256. Young's inequality allows
energy growth by any factor up to 128 per stage. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.DoubleMark.Strong

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b ξ ρ : ℝ} {G H P B : Op Z d}

def Caps (v f : Coef Z d) (k N : ℕ) (ρ X : ℝ) :=
  ∀ j ≤ N, energy (rate d) (stage v j) f k d ≤ ρ^j * X

theorem coupon_tail (hp : 1 ≤ h) (hh : h ≤ k) (hk : k+k = d)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 128) (hv : central v) (hx : Caps v f k N ρ X)
    (hX : 0 ≤ X) (hN : energy (rate d) (1 : Op Z d) f k d ≤ ρ^N * X) (j : ℕ) (hj : j ≤ N) :
    (4096:ℝ)^h * sqMean d (coupon (rate d) 1 (stage v j) f k h) ≤ 3074 * ρ^j * X := by
  let b := 128 * amp j ^ 2 * X
  let w := fun m => reg m * ρ^m
  let y := coupon (rate d) 1 (stage v j) f k h
  let z := fun m => coupon (rate d) (stage v m) (stage v j) f k h
  let A := fun m => (4096:ℝ)^h * sqMean d (y-z m)
  have hhj := stage_probe v j
  have hb : 0 ≤ b := by unfold b; positivity
  have hr : 0 < (4096:ℝ)^h := by positivity
  have ht : A N ≤ b * w N := by
    have hu := coupon_change f hp hh hk (Matrix.one_mul (stage v j)) hhj.short hhj hv
      (step_of_shrink (stage_shrink v N))
    rw [Matrix.one_mul] at hu
    have hg := reg_pos N
    apply hu.trans
    apply (mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ reg N * amp j ^ 2)).trans
    unfold b w
    exact (le_mul_of_one_le_left (by positivity)
      (by norm_num : (1:ℝ) ≤ 128)).trans_eq (by ring)
  have hs (m : ℕ) (hm : m < N) (hjm : j ≤ m) :
      2*A m ≤ 3*A (m+1)+6*(b*w m) := by
    obtain ⟨P,hP,hp'⟩ := stage_transition v m
    obtain ⟨B,hB,hB'⟩ := stage_factors v (Nat.le_succ_of_le hjm)
    have hu := coupon_change f hp hh hk hB hB' hhj hv hP
    rw [hp'] at hu
    have hq : (4096:ℝ)^h * sqMean d (z (m+1)-z m) ≤ b*w m := by
      have hg := reg_pos m
      apply hu.trans
      have hpow : ρ^(m+1) ≤ 128 * ρ^m := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right hρ' (by positivity)
      apply (mul_le_mul_of_nonneg_left ((hx _ hm).trans (mul_le_mul_of_nonneg_right hpow hX))
        (by positivity : 0 ≤ reg m * amp j ^ 2)).trans_eq
      unfold b w
      ring
    have ha := mul_le_mul_of_nonneg_left (young (N := d) (by norm_num : (0:ℝ) ≤ 2)
      (y-z (m+1)) (z (m+1)-z m)) hr.le
    rw [sub_add_sub_cancel] at ha
    unfold A
    linarith only [ha,hq]
  have he (m : ℕ) (hm : m ≤ N) (hjm : j ≤ m) : A m ≤ 12*b*w m := by
    induction hm using Nat.decreasingInduction with
    | self =>
      have hq : 0 < w N := mul_pos (reg_pos _) (pow_pos hρ _)
      exact ht.trans (by nlinarith [mul_nonneg hb hq.le])
    | of_succ i hi ih =>
      have hu : 2*w (i+1) ≤ w i := by
        unfold w
        rw [pow_succ',← reg_succ i]
        have hg := mul_nonneg (reg_pos (i+1)).le (pow_nonneg hρ.le i)
        linarith only [mul_le_mul_of_nonneg_right hρ' hg]
      have hd := mul_le_mul_of_nonneg_left hu hb
      linarith only [hs i hi hjm,ih (Nat.le_succ_of_le hjm),hd]
  have he' : (4096:ℝ)^h * sqMean d (y-z j) ≤ 1536 * ρ^j * X := by
    apply (he j hj le_rfl).trans_eq
    unfold b w
    calc
      _ = 1536 * ρ^j * X * (reg j * amp j^2) := by ring
      _ = _ := by rw [reg_amp,mul_one]
  have hz : (4096:ℝ)^h * sqMean d (z j) ≤ ρ^j * X :=
    (coupon_direct f hp hh hk hhj.short).trans (hx _ hj)
  have ha := mul_le_mul_of_nonneg_left (sqMean_unfold (N := d) y (z j)) hr.le
  change (4096:ℝ)^h * sqMean d y ≤ _
  linarith only [ha,he',hz]

end LogRank.Square.Fast.DoubleMark.Strong
