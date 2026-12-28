module

public import LogRank.ConstantEnergy

/-! The gain is covered after adding a variance term. With
the second side fixed, twice that term is covered. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

variable {r : ℕ} {L : Set (Vec r)} {p p' q q' : Vec r}

variable [Fintype I] {w : I → ℝ} {P Q : I → Vec r} {G : I → Curve r} {s : ℝ}

theorem extra (hw : Mass w) (hp : ∀ i, Good L (P i))
    (hq : ∀ i, unit (Q i)) (hl : ∀ i, Q i ∈ L) (hs : |s| ≤ 1) :
    avg w (fun i => potential L s (P i) (center w Q)) + rate r*variance w P ≤
      avg w (fun i => potential L s (center w P) (Q i)) := by
  rw [← le_sub_iff_add_le]
  apply upper hw hp
  intro G ha
  rw [le_sub_iff_add_le]
  apply le_trans _ (avg_mono hw fun i => le_potential hs (hq i) (hl i) (mean_ok hw ha))
  simp only [value,avg_minus,avg_scale]
  rw [← dot_center,← dot_center_right,blend_coeff,avg_const hw]
  linarith only [mul_le_mul_of_nonneg_left (energy_lost hw ha) (rate_nn r)]

theorem strong (hw : Mass w) (hp : ∀ i, Good L (P i))
    (hq : ∀ i, unit (Q i)) (hl : ∀ i, Q i ∈ L) :
    max (|gain w P Q|+rate r*variance w P) (2*rate r*variance w P) ≤
      avg w (fun i => U L (P i) (center w Q)) - avg w (fun i => U L (center w P) (Q i)) := by
  rw [mean_U hw L P (fun _ => center w Q),mean_U hw L (fun _ => center w P) Q]
  have h₁ := extra hw hp hq hl (by norm_num : |(1:ℝ)| ≤ 1)
  have h₂ := extra hw hp hq hl (by norm_num : |(-1:ℝ)| ≤ 1)
  apply max_le
  · have h₃ := reward hw hp hq hl (by norm_num : |(1:ℝ)| ≤ 1)
    have h₄ := reward hw hp hq hl (by norm_num : |(-1:ℝ)| ≤ 1)
    rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith
  linarith only [h₁,h₂]

def separation (p p' : Vec r) := ∑ i, (p i-p' i)^2

theorem variance_chord (p p' : Vec r) (z : ℝ) :
    variance (weights z) (endsV (half p) (half p')) =
      z*(1-z)*separation p p'/4 := by
  rw [variance,weights_avg,center_ends]
  change (1-z)*size (half p)+z*size (half p')-size _ = _
  unfold size separation
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_div]
  exact sum_congr rfl fun _ _ => by unfold half bar;ring

theorem big_gap (hp : Good L p) (hp' : Good L p') (hq : q ∈ L) (hu : unit q)
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    2*rate r*z*(1-z)*separation p p' ≤
      (1-z)*(4*U L (half p) q)+z*(4*U L (half p') q)-
        4*U L (bar z (half p) (half p')) q := by
  have hh := (le_max_right _ _).trans (strong (weights_ok hz)
    (good_ends (half_good hp) (half_good hp')) (fun _ => hu) (fun _ => hq))
  rw [variance_chord,center_ends,center_fixed _ hz,avg_const (weights_ok hz),weights_avg] at hh
  simp only [endsV,Bool.false_eq_true,↓reduceIte] at hh
  linarith only [hh]

end LogRank.Corners
