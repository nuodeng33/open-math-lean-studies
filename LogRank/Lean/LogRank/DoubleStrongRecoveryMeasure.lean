module

public import LogRank.DoubleRecovery

/-! Keep the square root of the word count in the measurement tolerance.
The stronger inverse can then use a loss linear in the word count. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade.DoubleMark.Strong

open Equiv Finset Matrix Jet Compression Square Square.Fast.DoubleMark
open scoped Classical

variable {Z X : Type} [Fintype Z] {d k G : ℕ} {a L ε c δ : ℝ} {w : Z → ℕ}
    {z : X → Z → ℝ} {x : X} {f : Key Z d → ℝ}

def tolerance (d : ℕ) (ε : ℝ) := 8 * Real.sqrt ((d:ℝ)+1) * ε

private theorem root_ge (d : ℕ) : 1 ≤ Real.sqrt ((d:ℝ)+1) := by
  have hh := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) d] :
    (1:ℝ) ≤ (d:ℝ)+1)
  rwa [Real.sqrt_one] at hh

theorem tolerance_ge (d : ℕ) (he : 0 ≤ ε) : ε ≤ tolerance d ε :=
  le_mul_of_one_le_left he (by linarith only [root_ge d])

theorem tolerance_seven (d : ℕ) (hε : ε = δ^4) :
    (tolerance d ε)^7 ≤ (64*((d:ℝ)+1)*δ^7)^4 := by
  have hs : 1 ≤ 8 * Real.sqrt ((d:ℝ)+1) := by linarith only [root_ge d]
  have hh : (8 * Real.sqrt ((d:ℝ)+1))^2 = 64*((d:ℝ)+1) := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    norm_num
  rw [tolerance,mul_pow,hε]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs (by decide : 7 ≤ 8))
    (by positivity : 0 ≤ (δ^4)^7)).trans_eq
  rw [show 8 = 2*4 by decide,pow_mul,hh,← pow_mul,show 4*7 = 7*4 by decide,
    pow_mul,← mul_pow]

theorem read_budget (d : ℕ) (ε : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    2 * (ε^2*(1+b) + 10*((d:ℝ)+1)*ε^2) ≤ (tolerance d ε)^2*(1+b) := by
  rw [tolerance,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have ht := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sq_nonneg ε)
  linarith only [ht,mul_nonneg ht hb,sq_nonneg ε,mul_nonneg (sq_nonneg ε) hb]

theorem watched_measure (h : 2*k ≤ d) (hf : en f ≤ 1)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (ha : |a| ≤ ε)
    (hw : let g := damp Z d L *ᵥ f
          Watched w G z x (concat g g + a • g) k ε)
    (hc : 1 ≤ c)
    (s : ℕ) (hs : 1 ≤ s) (hsk : s ≤ 2*k) (H : Op Z (2*k)) (hh : Moment.Contractive H) :
    let g := lowBand k (damp Z d (c*L) *ᵥ f)
    c^(2*s) * en (read (squeeze h (F₀ w (2*k*G) (c • z) x) * H)
      (concat (truncate h g) (truncate h g)) s) ≤
      (tolerance d ε)^2*(1+Angle.mass H) := by
  intro g
  let p := damp Z d L *ᵥ f
  let q := concat p p + a • p
  let W := expandProbe h (F₀ w (2*k*G) (c • z) x) H
  have hp (i) : W.col i ∈ pos w G (c • z) x :=
    broad_probe h (by omega) w G _ x H i
  have h₀ (i) : W (empty Z d) i = 0 := (hp i).2
  have hu : Moment.Contractive (boost c W) :=
    boost_short hc (expandProbe_short h (F₀_short w _ _ x) hh) h₀
  have hb (i) : (boost c W).col i ∈ pos w G z x :=
    Submodule.smul_mem _ c (damp_pos w G z x (zero_lt_one.trans_le hc).ne' (hp i))
  have hm : en (read (boost c W) q s) ≤ ε^2*(1+Angle.mass H) :=
    (hw s hs hsk _ hu hb).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((boost_mass hc h₀).trans
        (expandProbe_mass h (F₀_short w _ _ x) H))) (sq_nonneg _))
  have hs' : (s:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast hsk
  have hk : 1 ≤ k := by omega
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hd : en (dilate (s:ℝ) p) ≤ 1 :=
    damp_grade hf (by positivity) (hs'.trans hl) hL
  let u := lowBand k p
  have he : en (read (boost c W) q s - read (boost c W) (concat u u) s) ≤
      10*((d:ℝ)+1)*ε^2 :=
    (deep_read_error hu _ _ _).trans
      (grade_residual hd (damp_tail hf (by positivity) hs' hl hL ht) ha)
  have hdif := (en_diff (read (boost c W) q s)
    (read (boost c W) q s-read (boost c W) (concat u u) s)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hm he) (by norm_num))
  have heu : damp Z d c *ᵥ u = g := lowBand_scale c L k f
  rw [sub_sub_cancel,boost_energy,Rounds.scale_concat,heu] at hdif
  rw [← truncate_concat]
  exact (mul_le_mul_of_nonneg_left
    (squeeze_read h (F₀ w _ _ x) H (lowBand_square k _) s)
    (pow_nonneg (zero_le_one.trans hc) _)).trans
      (hdif.trans (read_budget d ε (Angle.mass_nn H)))

end LogRank.Grade.DoubleMark.Strong
