module

public import StructureCompetition.CubicTransition.ProfilesMaximum

/-!
# The fixed-fold-height variational problem (§2)

The admissible fold heights include ζ=0. The endpoint shares x=0,1
are defined using the same supremum as the interior. Attainment on the
open splitting interval will only be asserted for 0<x<1.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set MeasureTheory Spacing

variable {t ζ x h s : ℝ}

noncomputable def fixedTerm (t ζ h s : ℝ) : ℝ := (ζ + (h/s) ^ (1/t)) ^ t

noncomputable def fixedObjective (t ζ x h s : ℝ) : ℝ :=
  x * fixedTerm t ζ h s + (1-x) * fixedTerm t ζ h (1-s)

def fixedFeasible (t ζ x : ℝ) : Set ℝ :=
  {h | 0 ≤ h ∧ ∃ s ∈ Ioo (0:ℝ) 1, fixedObjective t ζ x h s ≤ 1}

noncomputable def fixedH (t ζ x : ℝ) : ℝ := sSup (fixedFeasible t ζ x)

noncomputable def fixedCap (t ζ : ℝ) := (1-ζ) ^ t

lemma fixedCap_pos (t : ℝ) (hζ : ζ ∈ Ico (0:ℝ) 1) : 0 < fixedCap t ζ :=
  Real.rpow_pos_of_pos (sub_pos.mpr hζ.2) _

lemma fixedTerm_ge (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hh : 0 ≤ h) (hs : 0 < s) :
    h/s ≤ fixedTerm t ζ h s := by
  have hp : 0 < t := by linarith
  have hq := div_nonneg hh hs.le
  have h1 := Real.rpow_nonneg hq (1/t)
  have he := Real.rpow_le_rpow h1 (le_add_of_nonneg_left hζ) hp.le
  rw [← Real.rpow_mul hq, one_div_mul_cancel hp.ne', Real.rpow_one] at he
  exact he

lemma fixedTerm_le_one_iff (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hh : 0 ≤ h) (hs : 0 < s) :
    fixedTerm t ζ h s ≤ 1 ↔ h/s ≤ fixedCap t ζ := by
  have hp : 0 < t := by linarith
  have hq := div_nonneg hh hs.le
  have h₁ := Real.rpow_nonneg hq (1/t)
  calc
    fixedTerm t ζ h s ≤ 1 ↔ ζ+(h/s) ^ (1/t) ≤ 1 := by
      unfold fixedTerm
      simpa only [Real.one_rpow] using
        (Real.rpow_le_rpow_iff (add_nonneg hζ.1 h₁) zero_le_one hp)
    _ ↔ (h/s) ^ (1/t) ≤ 1-ζ := by constructor <;> intro a <;> linarith
    _ ↔ h/s ≤ fixedCap t ζ := by
      rw [← Real.rpow_le_rpow_iff h₁ (sub_nonneg.mpr hζ.2.le) hp,
        ← Real.rpow_mul hq, one_div_mul_cancel hp.ne', Real.rpow_one]
      rfl

lemma fixedTerm_strict (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hs : 0 < s) :
    StrictMonoOn (fun u => fixedTerm t ζ u s) (Ici 0) := by
  intro a ha b _ hab
  have hp : 0 < t := by linarith
  have hq := div_nonneg (show 0 ≤ a from ha) hs.le
  have hh := Real.rpow_lt_rpow hq ((div_lt_div_iff_of_pos_right hs).mpr hab) (one_div_pos.mpr hp)
  exact Real.rpow_lt_rpow (add_nonneg hζ (Real.rpow_nonneg hq _)) (add_lt_add_right hh _) hp

lemma fixedObjective_strict (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hx : x ∈ Icc (0:ℝ) 1)
    (hs : s ∈ Ioo (0:ℝ) 1) : StrictMonoOn (fun u => fixedObjective t ζ x u s) (Ici 0) := by
  intro a ha b hb hab
  have h₁ := fixedTerm_strict ht hζ hs.1 ha hb hab
  have h₂ := fixedTerm_strict ht hζ (sub_pos.mpr hs.2) ha hb hab
  change x * _ + (1-x) * _ < x * _ + (1-x) * _
  rcases hx.1.eq_or_lt with he|hp
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁.le hx.1)
      (mul_lt_mul_of_pos_left h₂ (by linarith))
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ hp)
      (mul_le_mul_of_nonneg_left h₂.le (sub_nonneg.mpr hx.2))

/-- Feasible splits of positive height stay away from the walls whenever
both weights are positive. The bounds persist under limits. -/
theorem fixed_split_bounds (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hx : x ∈ Icc (0:ℝ) 1)
    (hh : 0 ≤ h) (hs : s ∈ Ioo (0:ℝ) 1) (hf : fixedObjective t ζ x h s ≤ 1) :
    x*h ≤ s ∧ (1-x)*h ≤ 1-s := by
  have h₁ := fixedTerm_ge ht hζ hh hs.1
  have hs' := sub_pos.mpr hs.2
  have hx' := sub_nonneg.mpr hx.2
  have h₂ := fixedTerm_ge ht hζ hh hs'
  have h₃ := add_le_add (mul_le_mul_of_nonneg_left h₁ hx.1) (mul_le_mul_of_nonneg_left h₂ hx')
  have hsum := h₃.trans hf
  have ha := mul_nonneg hx.1 (div_nonneg hh hs.1.le)
  have hb := mul_nonneg hx' (div_nonneg hh hs'.le)
  rw [← div_le_one hs.1, ← div_le_one hs', mul_div_assoc, mul_div_assoc]
  constructor <;> linarith

/-- Joint continuity at every interior split, without excluding h=0. -/
theorem tendsto_fixedObjective {ι : Type*} {l : Filter ι}
    {Z X H S : ι → ℝ} (ht : 1 ≤ t) (hs : s ∈ Ioo (0:ℝ) 1)
    (hz : Tendsto Z l (𝓝 ζ)) (hx : Tendsto X l (𝓝 x))
    (hh : Tendsto H l (𝓝 h)) (hs' : Tendsto S l (𝓝 s)) :
    Tendsto (fun i => fixedObjective t (Z i) (X i) (H i) (S i)) l
      (𝓝 (fixedObjective t ζ x h s)) := by
  have hp : 0 < t := by linarith
  have h₁ := ((hz.add ((hh.div hs' hs.1.ne').rpow_const
    (Or.inr (one_div_pos.mpr hp).le))).rpow_const (Or.inr hp.le))
  have h₂ := ((hz.add ((hh.div (hs'.const_sub 1) (sub_pos.mpr hs.2).ne').rpow_const
    (Or.inr (one_div_pos.mpr hp).le))).rpow_const (Or.inr hp.le))
  exact (hx.mul h₁).add ((hx.const_sub 1).mul h₂)

end StructureCompetition.CubicTransition
