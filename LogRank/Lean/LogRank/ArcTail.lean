module

public import LogRank.ArcTraces

/-! Sum the increments through the unprojected last level. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s n m j N : ℕ}
    {f v : Coef Z d} {t r δ η X A ρ : ℝ} {L u ξ : ℝ} {P : Op Z d}

open DoubleMark.Strong (young)

theorem full_term (hf : DegreeLE f k) (hr₀ : 0 < r) (hbig : Large d r)
    (hp : 1 ≤ h) (hh : h ≤ k) (hk : k+k = d)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 252) (hv : central v) (hx : Cap v f r k N ρ X)
    (hX : 0 ≤ X) (j : ℕ) (hj : j ≤ N) :
    (16777216:ℝ)^h * sqMean d (bridgeAt v f r k h N j (N+1)) ≤ 8568002 * ρ^j * X := by
  let b := 252 * amp j ^ 2 * X
  let w := fun m => reg m * ρ^m
  let y := bridgeAt v f r k h N j (N+1)
  let z := fun m => bridgeAt v f r k h N j m
  let A := fun m => (16777216:ℝ)^h * sqMean d (y-z m)
  have hb : 0 ≤ b := by unfold b; positivity
  have hr : 0 < (16777216:ℝ)^h := by positivity
  have ht : A (N+1) ≤ b * w (N+1) := by
    have hw : 0 < w (N+1) := mul_pos (reg_pos _) (pow_pos hρ _)
    suffices h : A (N+1) = 0 by rw [h]; exact mul_nonneg hb hw.le
    unfold A y z
    rw [sub_self]
    simp [sqMean]
  have hs (m : ℕ) (hm : m < N+1) (hjm : j ≤ m) :
      128*A m ≤ 129*A (m+1)+16512*(b*w m) := by
    have hu := update hp hh hk hr₀.le hbig
      (ready (by omega : j ≤ m+1) hf hk hr₀ hbig v N hp hh) hv hj hjm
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
  have he (m : ℕ) (hm : m ≤ N+1) (hjm : j ≤ m) : A m ≤ 17000*b*w m := by
    induction hm using Nat.decreasingInduction with
    | self =>
      have hq : 0 < w (N+1) := mul_pos (reg_pos _) (pow_pos hρ _)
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
    apply (he j (Nat.le_succ_of_le hj) le_rfl).trans_eq
    unfold b w
    calc
      _ = 4284000 * ρ^j * X * (reg j * amp j^2) := by ring
      _ = _ := by rw [reg_amp,mul_one]
  have hz : (16777216:ℝ)^h * sqMean d (z j) ≤ ρ^j * X :=
    (direct hp hh hk hr₀.le hbig (ready le_rfl hf hk hr₀ hbig v N hp hh)).trans
      (hx _ (Nat.le_succ_of_le hj))
  have ha := mul_le_mul_of_nonneg_left (sqMean_unfold (N := d) y (z j)) hr.le
  change (16777216:ℝ)^h * sqMean d y ≤ _
  linarith only [ha,he',hz]


theorem all_terms (hf : DegreeLE f k) (hr : 0 < r) (hbig : Large d r)
    (hk : k+k=d) (hρ : 0 < ρ) (hρ' : ρ ≤ 252) (hv : central v)
    (hx : Cap v f r k N ρ X) (hX : 0 ≤ X) (j : ℕ) (hj : j ≤ N) :
    5 * sqMean d (fun g =>
      ∑ h ∈ range k, coupon r 1 (viewAt v N j) f k (h+1) g) ≤ 4*(ρ^j * X) := by
  apply Sobolev.sum_shared (fun h => coupon r 1 (viewAt v N j) f k (h+1))
    (mul_nonneg (pow_nonneg hρ.le _) hX)
  intro h hh
  have ht := full_term hf hr hbig (by omega : 1 ≤ h+1) hh hk hρ hρ' hv hx hX j hj
  rwa [bridge_end hf hk (by omega : 1 ≤ h+1) hh hv hj,mul_assoc 8568002] at ht

end LogRank.Square.Fast.Arc
