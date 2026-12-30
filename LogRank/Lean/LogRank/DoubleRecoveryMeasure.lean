module

public import LogRank.GradeRecover
public import LogRank.GradeTranslate
public import LogRank.DoubleMarkScale

/-! Graded measurements at a larger physical scale. Positive probe
columns can be transported back to the original monitored points. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade.DoubleMark

open Equiv Finset Matrix Jet Compression Square Square.Fast.DoubleMark
open scoped Classical

variable {Z X : Type} [Fintype Z] {j d k G : ℕ} {a L ε c : ℝ} {w : Z → ℕ}
    {z : X → Z → ℝ} {x : X} {f : Key Z d → ℝ}

theorem squeeze_empty (h : j ≤ d) (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (x : X)
    (i : Key Z j) : squeeze h (F₀ w G z x) (empty Z j) i = 0 := by
  rw [squeeze,Matrix.mul_assoc,keyPad_left]
  exact (F₀_mem w G z x ((keyPad Z h).col i)).2

theorem lowBand_scale (c L : ℝ) (k : ℕ) (f : Key Z d → ℝ) :
    damp Z d c *ᵥ lowBand k (damp Z d L *ᵥ f) =
      lowBand k (damp Z d (c*L) *ᵥ f) := by
  funext u
  simp only [damp_apply,lowBand,Pi.sub_apply,above,mul_pow,mul_inv]
  split <;> simp [mul_assoc]

theorem scale_bounds (hk : 1 ≤ k) (hl : 2*(k:ℝ) ≤ L)
    (ht : (2*(k:ℝ)/L)^k ≤ ε) :
    1 ≤ (2*(k:ℝ))^2 ∧ 2*(k:ℝ) ≤ (2*(k:ℝ))^2*L ∧
      (2*(k:ℝ)/((2*(k:ℝ))^2*L))^k ≤ ε := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hc := one_le_pow₀ (n := 2) (show (1:ℝ) ≤ 2*k by linarith only [hk'])
  have hL : 0 < L := by linarith only [hk',hl]
  have hle := le_mul_of_one_le_left hL.le hc
  exact ⟨hc,hl.trans hle,(pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (by positivity) hL hle) k).trans ht⟩

theorem band_damping (h : 2*k ≤ d) (hk : 1 ≤ k) (hf : en f ≤ 1)
    (hl : 2*(k:ℝ) ≤ L) :
    let p := damp Z d ((2*(k:ℝ))^2 * L) *ᵥ f
    en (dilate (((2*k:ℕ):ℝ)^3) (truncate h (lowBand k p))) ≤ 1 := by
  intro p
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hL : 0 < L := by linarith only [hk',hl]
  have hh : ((2*k:ℕ):ℝ)^3 ≤ (2*(k:ℝ))^2*L := by
    rw [Nat.cast_mul,Nat.cast_ofNat,pow_succ]
    exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)
  exact (truncate_en (dilate (((2*k:ℕ):ℝ)^3) (lowBand k p)) h).trans
    ((lowBand_grade _ _ _).trans (damp_grade hf (by positivity) hh (by positivity)))

theorem watched_measure (h : 2*k ≤ d) (hf : en f ≤ 1)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (ha : |a| ≤ ε)
    (hw : let g := damp Z d L *ᵥ f
          Watched w G z x (concat g g + a • g) k ε)
    (hc : 1 ≤ c)
    (s : ℕ) (hs : 1 ≤ s) (hsk : s ≤ 2*k) (H : Op Z (2*k)) (hh : Moment.Contractive H) :
    let g := lowBand k (damp Z d (c*L) *ᵥ f)
    c^(2*s) * en (read (squeeze h (F₀ w (2*k*G) (c • z) x) * H)
      (concat (truncate h g) (truncate h g)) s) ≤
      (deepTolerance d ε)^2*(1+Angle.mass H) := by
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
      (hdif.trans (deep_budget d ε (Angle.mass_nn H)))

end LogRank.Grade.DoubleMark
