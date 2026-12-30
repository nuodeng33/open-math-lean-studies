module

public import LogRank.SobolevTerm
public import LogRank.DoubleMarkStrongYoung

/-! Sum the filter increments with an energy envelope of ratio up to 252. -/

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


open DoubleMark.Strong (young)

def Caps (v f : Coef Z d) (k N : ℕ) (ρ X : ℝ) :=
  ∀ j ≤ N, energy (pace d) (probeAt v j) f k d ≤ ρ^j * X

theorem term_tail (hp : 1 ≤ h) (hh : h ≤ k) (hk : k+k = d)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 252) (hv : central v) (hx : Caps v f k N ρ X)
    (hX : 0 ≤ X) (hN : energy (pace d) (down Z d) f k d ≤ ρ^N * X) (j : ℕ) (hj : j ≤ N) :
    (16777216:ℝ)^h * sqMean d (term (pace d) (down Z d) (probeAt v j) f k h) ≤ 8568002 * ρ^j * X := by
  let b := 252 * amp j ^ 2 * X
  let w := fun m => reg m * ρ^m
  let y := term (pace d) (down Z d) (probeAt v j) f k h
  let z := fun m => term (pace d) (probeAt v m) (probeAt v j) f k h
  let A := fun m => (16777216:ℝ)^h * sqMean d (y-z m)
  have hb : 0 ≤ b := by unfold b; positivity
  have hr : 0 < (16777216:ℝ)^h := by positivity
  have ht : A N ≤ b * w N := by
    have hu := update f hp hh hk (G := down Z d) (B := filterAt v j) (j := j)
      rfl (shrinks v j).short hv (step_of_shrink (shrinks v N))
    have hg := reg_pos N
    apply hu.trans
    apply (mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ reg N * amp j ^ 2)).trans
    unfold b w
    exact (le_mul_of_one_le_left (by positivity)
      (by norm_num : (1:ℝ) ≤ 252)).trans_eq (by ring)
  have hs (m : ℕ) (hm : m < N) (hjm : j ≤ m) :
      128*A m ≤ 129*A (m+1)+16512*(b*w m) := by
    obtain ⟨P,hP,hp'⟩ := transition v m
    obtain ⟨B,hB,hB'⟩ := factors v (Nat.le_succ_of_le hjm)
    have hu := update f hp hh hk hB hB' hv hP
    rw [show probeAt v (m+1)*P = probeAt v m by
      rw [probeAt,Matrix.mul_assoc,hp'];rfl] at hu
    have hq : (16777216:ℝ)^h * sqMean d (z (m+1)-z m) ≤ b*w m := by
      have hg := reg_pos m
      apply hu.trans
      have hpow : ρ^(m+1) ≤ 252 * ρ^m := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right hρ' (by positivity)
      apply (mul_le_mul_of_nonneg_left ((hx _ hm).trans (mul_le_mul_of_nonneg_right hpow hX))
        (by positivity : 0 ≤ reg m * amp j ^ 2)).trans_eq
      unfold b w
      ring
    have ha := mul_le_mul_of_nonneg_left (young (N := d) (by norm_num : (0:ℝ) ≤ 128)
      (y-z (m+1)) (z (m+1)-z m)) hr.le
    rw [sub_add_sub_cancel] at ha
    unfold A
    linarith only [ha,hq]
  have he (m : ℕ) (hm : m ≤ N) (hjm : j ≤ m) : A m ≤ 17000*b*w m := by
    induction hm using Nat.decreasingInduction with
    | self =>
      have hq : 0 < w N := mul_pos (reg_pos _) (pow_pos hρ _)
      exact ht.trans (by nlinarith [mul_nonneg hb hq.le])
    | of_succ i hi ih =>
      have hu : 64*w (i+1) ≤ 63*w i := by
        unfold w
        rw [pow_succ',← reg_succ i]
        have hg := mul_nonneg (reg_pos (i+1)).le (pow_nonneg hρ.le i)
        linarith only [mul_le_mul_of_nonneg_right hρ' hg]
      have hd := mul_le_mul_of_nonneg_left hu hb
      linarith only [hs i hi hjm,ih (Nat.le_succ_of_le hjm),hd,
        mul_nonneg hb (mul_pos (reg_pos i) (pow_pos hρ i)).le]
  have he' : (16777216:ℝ)^h * sqMean d (y-z j) ≤ 4284000 * ρ^j * X := by
    apply (he j hj le_rfl).trans_eq
    unfold b w
    calc
      _ = 4284000 * ρ^j * X * (reg j * amp j^2) := by ring
      _ = _ := by rw [reg_amp,mul_one]
  have hz : (16777216:ℝ)^h * sqMean d (z j) ≤ ρ^j * X :=
    (direct f hp hh hk j).trans (hx _ hj)
  have ha := mul_le_mul_of_nonneg_left (sqMean_unfold (N := d) y (z j)) hr.le
  change (16777216:ℝ)^h * sqMean d y ≤ _
  linarith only [ha,he',hz]

end LogRank.Square.Fast.Sobolev
