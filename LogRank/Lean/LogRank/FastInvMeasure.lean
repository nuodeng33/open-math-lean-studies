module

public import LogRank.SquareDeep
public import LogRank.FastInvMonitor

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z X : Type} [Fintype Z] {d k : ℕ} {a L ε : ℝ}
    {z : X → Z → ℝ} {x : X} {f : Key Z d → ℝ}

theorem measure_all (h : 2*k ≤ d) (hf : en f ≤ 1)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (ha : |a| ≤ ε)
    (hw : let g := damp Z d L *ᵥ f
          MonitoredAll z x (concat g g + a • g) k ε)
    (s : ℕ) (hs : 1 ≤ s) (hsk : s ≤ 2*k) (H : Op Z (2*k)) (hh : Moment.Contractive H) :
    let g := lowBand k (damp Z d L *ᵥ f)
    en (read (squeeze h (F z x) * H)
      (concat (truncate h g) (truncate h g)) s) ≤
      (deepTolerance d ε)^2*(1+Angle.mass H) := by
  intro g
  let p := damp Z d L *ᵥ f
  let q := concat p p + a • p
  let W := expandProbe h (F z x) H
  have hu : Moment.Contractive W := expandProbe_short h (F_contractive z x) hh
  have hm : en (read W q s) ≤ ε^2*(1+Angle.mass H) :=
    (hw s hs hsk W hu (expandProbe_pos h z x H)).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (expandProbe_mass h (F_contractive z x) H)) (sq_nonneg _))
  have hs' : (s:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast hsk
  have hk : 1 ≤ k := by omega
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hd : en (dilate (s:ℝ) p) ≤ 1 :=
    damp_grade hf (by positivity) (hs'.trans hl) hL
  have he : en (read W q s - read W (concat g g) s) ≤ 10*((d:ℝ)+1)*ε^2 :=
    (deep_read_error hu _ _ _).trans
      (grade_residual hd (damp_tail hf (by positivity) hs' hl hL ht) ha)
  rw [← truncate_concat]
  apply (squeeze_read h (F z x) H (lowBand_square k p) s).trans
  have hb := (en_diff (read W q s)
    (read W q s-read W (concat g g) s)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hm he) (by norm_num))
  rw [sub_sub_cancel] at hb
  exact hb.trans (deep_budget d ε (Angle.mass_nn H))

end LogRank.Square.Fast
