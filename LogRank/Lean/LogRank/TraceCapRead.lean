module

public import LogRank.TraceCapClose

/-! A probe may use any larger weight threshold than the observations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade.TraceCap

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square
variable {X Z : Type} [Fintype Z] {j d D k G W : ℕ} {w : Z → ℕ} {a ε L ξ c : ℝ}
    {z : X → Z → ℝ} {x : X} {f : Key Z d → ℝ} {v : Key Z D → ℝ}

open Square.Fast.DoubleMark
open DoubleMark (lowBand_scale)
open DoubleMark.Strong (tolerance read_budget)

theorem watched_measure (hW : G ≤ W) (h : 2*k ≤ d) (hf : en f ≤ 1)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (ha : |a| ≤ ε)
    (hw : let g := damp Z d L *ᵥ f
          Watched w G z x (concat g g + a • g) k ε)
    (hc : 1 ≤ c)
    (s : ℕ) (hs : 1 ≤ s) (hsk : s ≤ 2*k) (H : Op Z (2*k)) (hh : Moment.Contractive H) :
    let g := lowBand k (damp Z d (c*L) *ᵥ f)
    c^(2*s) * en (read (squeeze h (F₀ w W (c • z) x) * H)
      (concat (truncate h g) (truncate h g)) s) ≤
      (tolerance d ε)^2*(1+Angle.mass H) := by
  intro g
  let p := damp Z d L *ᵥ f
  let q := concat p p + a • p
  let Y := expandProbe h (F₀ w W (c • z) x) H
  have hp (i) : Y.col i ∈ pos w G (c • z) x := by
    apply pos_mono w _ _ _ hW
    unfold Y expandProbe
    rw [Matrix.mul_assoc,Matrix.mul_assoc]
    exact F₀_mem w _ _ _ _
  have h₀ (i) : Y (empty Z d) i = 0 := (hp i).2
  have hu : Moment.Contractive (boost c Y) :=
    boost_short hc (expandProbe_short h (F₀_short w _ _ x) hh) h₀
  have hb (i) : (boost c Y).col i ∈ pos w G z x :=
    Submodule.smul_mem _ c (damp_pos w G z x (zero_lt_one.trans_le hc).ne' (hp i))
  have hm : en (read (boost c Y) q s) ≤ ε^2*(1+Angle.mass H) :=
    (hw s hs hsk _ hu hb).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((boost_mass hc h₀).trans
        (expandProbe_mass h (F₀_short w _ _ x) H))) (sq_nonneg _))
  have hs' : (s:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast hsk
  have hk : 1 ≤ k := by omega
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hd : en (dilate (s:ℝ) p) ≤ 1 :=
    damp_grade hf (by positivity) (hs'.trans hl) hL
  let u := lowBand k p
  have he : en (read (boost c Y) q s - read (boost c Y) (concat u u) s) ≤
      10*((d:ℝ)+1)*ε^2 :=
    (deep_read_error hu _ _ _).trans
      (grade_residual hd (damp_tail hf (by positivity) hs' hl hL ht) ha)
  have hdif := (en_diff (read (boost c Y) q s)
    (read (boost c Y) q s-read (boost c Y) (concat u u) s)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hm he) (by norm_num))
  have heu : damp Z d c *ᵥ u = g := lowBand_scale c L k f
  rw [sub_sub_cancel,boost_energy,Rounds.scale_concat,heu] at hdif
  rw [← truncate_concat]
  exact (mul_le_mul_of_nonneg_left
    (squeeze_read h (F₀ w _ _ x) H (lowBand_square k _) s)
    (pow_nonneg (zero_le_one.trans hc) _)).trans
      (hdif.trans (read_budget d ε (Angle.mass_nn H)))

end LogRank.Grade.TraceCap
