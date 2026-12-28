module

public import StructureCompetition.PencilSelection.ScaledOdd

/-!
# Transport of the four pair guards to an arbitrary scale

PAIR-OBSTRUCTION.md §§2–4. Transport all four nonzero quantities,
including the mixed determinant, at the actual factors. The input
scale is required only to be nonzero.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {s : ℝ} {P : Prefix} {F G : ℝ[X]}

theorem WeakRecipe.scaled_chi (h : WeakRecipe P F G) (hs : s ≠ 0) :
    chi (dilate s 24 F) (dilate s 20 G) = s^5*chi F G := by
  have hh := h.scale hs
  rw [weak_chi hh.standard hh.square.1 hh.square.2,
    weak_chi h.standard h.square.1 h.square.2,scaled_residue]
  simp only [scaledPrefix]
  ring

theorem WeakRecipe.scaled_minor (h : WeakRecipe P F G) (hs : s ≠ 0) :
    mixedMinor (dilate s 24 F) (dilate s 20 G) = s^18*mixedMinor F G := by
  have hh : RatioScales s (ratioAt F G) (ratioAt (dilate s 24 F) (dilate s 20 G)) :=
    fun _ hi => h.ratio hs _ (by omega)
  have he : (dilate s 20 G).coeff 18 - (dilate s 24 F).coeff 22/2 =
      s^2*(G.coeff 18-F.coeff 22/2) := by
    rw [dilate_coeff hs (by decide : 18 ≤ 20),dilate_coeff hs (by decide : 22 ≤ 24)]
    norm_num
    ring
  have hf : (dilate s 20 G).coeff 17 - (dilate s 24 F).coeff 21/2 =
      s^3*(G.coeff 17-F.coeff 21/2) := by
    rw [dilate_coeff hs (by decide : 17 ≤ 20),dilate_coeff hs (by decide : 21 ≤ 24)]
    norm_num
    ring
  dsimp only [mixedMinor]
  rw [he,hf,dilate_odd s hs,hh.alpha hs,hh.beta hs,scaledOdd_div,scaledOdd_residue,scaledOdd_slope]
  exact hh.paired hs _ _ _ _

theorem WeakRecipe.guards (h : WeakRecipe P F G) (hs : s ≠ 0) (hg : PairGuards F G) :
    PairGuards (dilate s 24 F) (dilate s 20 G) := by
  constructor
  · rw [h.ratio hs 6 (by decide)];exact mul_ne_zero (pow_ne_zero _ hs) hg.first
  · rw [h.ratio hs 7 (by decide)];exact mul_ne_zero (pow_ne_zero _ hs) hg.second
  · rw [h.scaled_chi hs];exact mul_ne_zero (pow_ne_zero _ hs) hg.direct
  rw [h.scaled_minor hs];exact mul_ne_zero (pow_ne_zero _ hs) hg.mixed

end
end StructureCompetition.PencilSelection
