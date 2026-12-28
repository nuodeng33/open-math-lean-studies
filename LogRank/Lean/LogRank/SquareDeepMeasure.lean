module

public import LogRank.SquareDeepDiff
public import LogRank.SquareDeepProject

/-! Transfer the measured quadratic to the shorter length. Charge the mass of the original short sensor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression
open scoped Classical

variable {Z X : Type} [Fintype Z] {d k : ℕ} {a L ε : ℝ}
    {z : X → Z → ℝ} {x : X} {f : Key Z d → ℝ}

def deepTolerance (d : ℕ) (ε : ℝ) := 8*((d:ℝ)+1)*ε

theorem deepTolerance_ge (d : ℕ) {ε : ℝ} (he : 0 ≤ ε) : ε ≤ deepTolerance d ε :=
  le_mul_of_one_le_left he (by linarith [Nat.cast_nonneg (α := ℝ) d])

theorem deep_budget (d : ℕ) (ε : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    2 * (ε^2*(1+w) + 10*((d:ℝ)+1)*ε^2) ≤ (deepTolerance d ε)^2*(1+w) := by
  have h : 2*(1+10*((d:ℝ)+1)) ≤ (8*((d:ℝ)+1))^2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hh := mul_le_mul_of_nonneg_right h
    (show 0 ≤ ε^2*(1+w) by positivity)
  have hu := mul_nonneg (show 0 ≤ ((d:ℝ)+1)*ε^2 by positivity) hw
  unfold deepTolerance
  linarith only [hh,hu]

theorem deep_measure (h : 2*k ≤ d) (hk : 1 ≤ k) (hf : en f ≤ 1)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (ha : |a| ≤ ε)
    (hw : let g := damp Z d L *ᵥ f
          Monitored z x (concat g g + a • g) k ε)
    (s : ℕ) (hs : 1 ≤ s) (hsk : s ≤ k) (H : Op Z (2*k)) (hh : Moment.Contractive H) :
    let g := lowBand k (damp Z d L *ᵥ f)
    en (read (squeeze h (F z x) * H)
      (concat (truncate h g) (truncate h g)) (s+s)) ≤
      (deepTolerance d ε)^2*(1+Angle.mass H) := by
  intro g
  let p := damp Z d L *ᵥ f
  let q := concat p p + a • p
  let W := expandProbe h (F z x) H
  have hu : Moment.Contractive W := expandProbe_short h (F_contractive z x) hh
  have hm : en (read W q (s+s)) ≤ ε^2*(1+Angle.mass H) :=
    (hw s hs hsk W hu (expandProbe_pos h z x H)).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (expandProbe_mass h (F_contractive z x) H)) (sq_nonneg _))
  have hs' : ((s+s:ℕ):ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (show s+s ≤ 2*k by omega)
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hd : en (dilate ((s+s:ℕ):ℝ) p) ≤ 1 :=
    damp_grade hf (by positivity) (hs'.trans hl) hL
  have he : en (read W q (s+s) - read W (concat g g) (s+s)) ≤ 10*((d:ℝ)+1)*ε^2 :=
    (deep_read_error hu _ _ _).trans
      (grade_residual hd (damp_tail hf (by positivity) hs' hl hL ht) ha)
  rw [← truncate_concat]
  apply (squeeze_read h (F z x) H (lowBand_square k p) (s+s)).trans
  have hb := (en_diff (read W q (s+s))
    (read W q (s+s)-read W (concat g g) (s+s))).trans
    (mul_le_mul_of_nonneg_left (add_le_add hm he) (by norm_num))
  rw [sub_sub_cancel] at hb
  exact hb.trans (deep_budget d ε (Angle.mass_nn H))

end LogRank.Square
