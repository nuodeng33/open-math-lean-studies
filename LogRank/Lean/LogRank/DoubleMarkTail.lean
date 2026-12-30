module

public import LogRank.DoubleMarkChange

/-! Pass from changes of the filter to the full shared term. The last
step pays only the actual energy of the unfiltered array. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.DoubleMark

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b : ℝ} {G H P B : Op Z d}

def Caps (v f : Coef Z d) (k N : ℕ) (X : ℝ) :=
  ∀ j ≤ N, energy (rate d) (stage v j) f k d ≤ amp j * X

theorem coupon_tail (hp : 1 ≤ h) (hh : h ≤ k) (hk : k+k = d)
    (hv : central v) (hx : Caps v f k N X)
    (hX : 0 ≤ X) (hN : energy (rate d) (1 : Op Z d) f k d ≤ amp N * X) (j : ℕ) (hj : j ≤ N) :
    (4096:ℝ)^h * sqMean d (coupon (rate d) 1 (stage v j) f k h) ≤ 130 * amp j * X := by
  let b := 16 * amp j ^ 2 * X
  let w := fun m => reg m * amp m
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
    exact (le_mul_of_one_le_left (by have := amp_pos N; positivity)
      (by norm_num : (1:ℝ) ≤ 16)).trans_eq (by ring)
  have hs (m : ℕ) (hm : m < N) (hjm : j ≤ m) :
      A m ≤ 2*(A (m+1)+b*w m) := by
    obtain ⟨P,hP,hp'⟩ := stage_transition v m
    obtain ⟨B,hB,hB'⟩ := stage_factors v (Nat.le_succ_of_le hjm)
    have hu := coupon_change f hp hh hk hB hB' hhj hv hP
    rw [hp'] at hu
    have hq : (4096:ℝ)^h * sqMean d (z (m+1)-z m) ≤ b*w m := by
      have hg := reg_pos m
      apply hu.trans
      exact (mul_le_mul_of_nonneg_left (hx _ hm) (by positivity :
        0 ≤ reg m * amp j ^ 2)).trans_eq (by unfold b w; rw [amp_succ]; ring)
    have ha := mul_le_mul_of_nonneg_left (sqMean_triangle (N := d) y (z (m+1)) (z m)) hr.le
    unfold A
    linarith only [ha,hq]
  have he (m : ℕ) (hm : m ≤ N) (hjm : j ≤ m) : A m ≤ 4*b*w m := by
    induction hm using Nat.decreasingInduction with
    | self =>
      have hq : 0 < w N := mul_pos (reg_pos _) (amp_pos _)
      exact ht.trans (by nlinarith [mul_nonneg hb hq.le])
    | of_succ i hi ih =>
      have hu : 4*w (i+1) ≤ w i := slow_decay i
      have hd := mul_le_mul_of_nonneg_left hu hb
      linarith only [hs i hi hjm,ih (Nat.le_succ_of_le hjm),hd]
  have he' : (4096:ℝ)^h * sqMean d (y-z j) ≤ 64 * amp j * X := by
    apply (he j hj le_rfl).trans_eq
    unfold b w
    calc
      _ = 64 * amp j * X * (reg j * amp j^2) := by ring
      _ = _ := by rw [reg_amp,mul_one]
  have hz : (4096:ℝ)^h * sqMean d (z j) ≤ amp j * X :=
    (coupon_direct f hp hh hk hhj.short).trans (hx _ hj)
  have ha := mul_le_mul_of_nonneg_left (sqMean_unfold (N := d) y (z j)) hr.le
  change (4096:ℝ)^h * sqMean d y ≤ _
  linarith only [ha,he',hz]

end LogRank.Square.Fast.DoubleMark
