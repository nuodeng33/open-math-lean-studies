import SevenAnchorReadoutLaw
import SevenAnchorMomentOriginal
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1700000

/-- True original direction, with the original maximizing sign inserted
and the radial chart's swap reversed. -/
def originalSignedDirection (a:Fin 37) (σ:ℝ) (z:Fin 36→ℝ) : Fin 37→ℝ :=
  sevenAnchorPermutation a (originalJoin (σ,z))

theorem originalSignedDirection_measurable (a:Fin 37) (σ:ℝ) :
    Measurable (originalSignedDirection a σ) :=
  (sevenAnchorPermutation a).measurable.comp (originalJoin.measurable.comp (measurable_const.prodMk measurable_id))

private theorem originalJoin_zero (σ:ℝ) (z:Fin 36→ℝ) : originalJoin (σ,z) 0=σ := by
  change Fin.insertNth (α:=fun _ : Fin 37=>ℝ) (0:Fin 37) σ z 0=σ
  exact Fin.insertNth_apply_same _ _ _

private theorem originalJoin_succ (σ:ℝ) (z:Fin 36→ℝ) (i:Fin 36) : originalJoin (σ,z) i.succ=z i := by
  change Fin.insertNth (α:=fun _ : Fin 37=>ℝ) (0:Fin 37) σ z i.succ=z i
  simpa only [Fin.zero_succAbove] using Fin.insertNth_apply_succAbove (α:=fun _ : Fin 37=>ℝ) (0:Fin 37) σ z i

/-- The original reconstructed direction is exactly the physical coefficient
normalized by the actual maximizing radius and its own original weight.
This is not an abstract anchor law or a substitution of coordinates. -/
theorem originalSignedDirection_physical (a:Fin 37) (σ:ℝ) (y:Fin 37→ℝ)
    (hy:y∈originalAnchorRegion originalSevenWeight a σ) :
    ∀ i:Fin 37,
      originalSignedDirection a σ (normalizedTail (reindexedSevenWeight a) (sevenAnchorPermutation a y)) i =
       y i/(anchorRadius (reindexedSevenWeight a) (sevenAnchorPermutation a y))^originalSevenWeight i := by
  let w:=reindexedSevenWeight a
  let y':=sevenAnchorPermutation a y
  have hreg:y'∈anchorChartRegion w σ:=by
    rw [originalAnchorRegion_is_preimage] at hy
    exact hy
  have h0:=hreg.1
  have hpos : 0 < |y' 0| :=hreg.2.1
  have hr: (anchorRadius w y')^w 0=|y' 0| := by
    unfold anchorRadius
    rw [←Real.rpow_natCast,←Real.rpow_mul (abs_nonneg _),
      inv_mul_cancel₀ (by exact_mod_cast (reindexedSevenWeight_pos a 0).ne'),Real.rpow_one]
  have hJ:∀ j:Fin 37,originalJoin (σ,normalizedTail w y') j=y' j/(anchorRadius w y')^w j := by
    intro j
    refine Fin.cases ?_ (fun l=>?_) j
    · rw [originalJoin_zero,hr]
      calc
        σ = σ*|y' 0|/|y' 0| := (mul_div_cancel_right₀ _ hpos.ne').symm
        _ = y' 0/|y' 0| := congrArg (fun x:ℝ=>x/|y' 0|) h0.symm
    · rw [originalJoin_succ]
      rfl
  intro i
  unfold originalSignedDirection
  rw [sevenAnchorPermutation_apply]
  change originalJoin (σ,normalizedTail w y') ((Equiv.swap 0 a) i)=_
  rw [hJ]
  unfold w y' reindexedSevenWeight
  rw [sevenAnchorPermutation_apply,Equiv.swap_apply_self]

#print axioms originalSignedDirection_measurable
#print axioms originalSignedDirection_physical
end
end ChapterSixVolume
