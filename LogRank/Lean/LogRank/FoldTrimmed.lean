module

public import LogRank.FoldDiscount

/-! Keep the measured price when the long polynomial is replaced by its low band. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}
    {x : X} {K m n h l W a N t : ℕ}


open Drift (coefficient regularizer)
open Square.Fast
open Square.Fast.DoubleMark (boost boost_short boost_mass boost_energy)
variable {ρ δ ε θ α R t₀ η : ℝ} {a₀ : ℕ → ℝ} {f : Key Z d → ℝ} {v : Key Z n → ℝ}
    {s : ℕ} {H₀ B₀ : Op Z h}

open Grade.DoubleMark (lowBand_scale squeeze_empty)
open Grade.TraceCap (Scaled missed central_low)
open Grade.BasinCap (band_damping)

theorem trim (hW : G ≤ W) (h : 2*k ≤ d) (hf : en f ≤ 1)
    (hl : 2*(k:ℝ) ≤ D) (ht : (2*(k:ℝ)/D)^k ≤ δ) (ha : |θ| ≤ δ)
    (hc : 1 ≤ α) (hs : 1 ≤ s) (hsk : s ≤ 2*k) (H : Op Z (2*k))
    (hh : Moment.Contractive H) {X₀ : ℝ}
    (hb : let p := damp Z d D *ᵥ f
          en (read (boost α (expandProbe h (F₀ w W (α • (D • z)) x) H))
            (concat p p + θ • p) s) ≤ X₀) :
    let g := lowBand k (damp Z d (α*D) *ᵥ f)
    α^(2*s) * en (read (squeeze h (F₀ w W (α • (D • z)) x) * H)
      (concat (truncate h g) (truncate h g)) s) ≤
      2 * (X₀ + 10*((d:ℝ)+1)*δ^2) := by
  intro g
  let p := damp Z d D *ᵥ f
  let q := concat p p + θ • p
  let Y := expandProbe h (F₀ w W (α • (D • z)) x) H
  have hp (i) : Y.col i ∈ pos w G (α • (D • z)) x := by
    apply pos_mono w _ _ _ hW
    unfold Y expandProbe
    rw [Matrix.mul_assoc,Matrix.mul_assoc]
    exact F₀_mem w _ _ _ _
  have h₀ (i) : Y (empty Z d) i = 0 := (hp i).2
  have hu : Moment.Contractive (boost α Y) :=
    boost_short hc (expandProbe_short h (F₀_short w _ _ x) hh) h₀
  have hm : en (read (boost α Y) q s) ≤ X₀ := hb
  have hs' : (s:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast hsk
  have hk : 1 ≤ k := by omega
  have hL : 0 < D := lt_of_lt_of_le (by positivity) hl
  have hd : en (dilate (s:ℝ) p) ≤ 1 :=
    damp_grade hf (by positivity) (hs'.trans hl) hL
  let u := lowBand k p
  have he : en (read (boost α Y) q s - read (boost α Y) (concat u u) s) ≤
      10*((d:ℝ)+1)*δ^2 :=
    (deep_read_error hu _ _ _).trans
      (grade_residual hd (damp_tail hf (by positivity) hs' hl hL ht) ha)
  have hdif := (en_diff (read (boost α Y) q s)
    (read (boost α Y) q s-read (boost α Y) (concat u u) s)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hm he) (by norm_num))
  have heu : damp Z d α *ᵥ u = g := lowBand_scale α D k f
  rw [sub_sub_cancel,boost_energy,Rounds.scale_concat,heu] at hdif
  rw [← truncate_concat]
  exact (mul_le_mul_of_nonneg_left
    (squeeze_read h (F₀ w _ _ x) H (lowBand_square k _) s)
    (pow_nonneg (zero_le_one.trans hc) _)).trans
      hdif

end LogRank.Fold
