module

public import StructureCompetition.PencilSelection.TailParameter

/-!
# The prescribed quartic coefficient on the negative real tail

ONE-DIRECTION.md §1. Restore both factors and the old readout at
their distinct weights. The same choice of normalized parameters
solves all rows of the specified real target.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff

def chosenPrefix (Y : ℝ[X]) (d : ℝ) :=
  scaledPrefix (tailScale d) (seedPrefix (tailSeed Y d))

def chosenFirst (Y : ℝ[X]) (d : ℝ) :=
  dilate (tailScale d) 24 (seedF (tailSeed Y d))

def chosenSecond (Y : ℝ[X]) (d : ℝ) :=
  dilate (tailScale d) 20 (seedG (tailSeed Y d))

def chosenOld (Y : ℝ[X]) (d : ℝ) :=
  dilate (tailScale d) 44 (seedV 37 (tailSeed Y d))

structure TailData (Y : ℝ[X]) (d : ℝ) : Prop where
  negative : d < 0
  small : ‖scaledData (lowTarget Y) (tailScale d)⁻¹‖ ≤ targetRadius
  box : tailSeed Y d ∈ Metric.ball seedCenter jetRadius
  regular : (fderiv ℝ seedMap (tailSeed Y d)).IsInvertible
  quartic : (chosenPrefix Y d).d = d
  residue : (chosenPrefix Y d).h < 0
  recipe : WeakRecipe (chosenPrefix Y d) (chosenFirst Y d) (chosenSecond Y d)
  old : chosenOld Y d ∈ (chosenPrefix Y d).V
  value : Y = chosenFirst Y d * chosenSecond Y d + chosenOld Y d

variable {Y : ℝ[X]} {d : ℝ}

theorem restored_parameters (h : centered44 Y) (hd : d < 0)
    (hs : ‖scaledData (lowTarget Y) (tailScale d)⁻¹‖ ≤ targetRadius) :
    TailData Y d := by
  have ht := tailScale_pos hd
  have hh := monomial_solution (h.scale (tailScale d)⁻¹) (by rwa [scaledData_coeff h])
  rw [scaledData_coeff h] at hh
  obtain ⟨hx,he,_,hr,hw,hy⟩ := hh
  refine ⟨hd,hs,hx,he,?_,?_,hr.scale ht.ne',
    scaled_V ht.ne' _ (by decide : 12 ≤ 44) _ hw,?_⟩
  · change (Real.sqrt (2*(-d)))^2*(-1/2) = d
    rw [Real.sq_sqrt (by linarith)]
    ring
  · rw [chosenPrefix,scaled_residue]
    exact mul_neg_of_pos_of_neg (pow_pos ht _) (seed_residue (Metric.ball_subset_closedBall hx))
  have hz := congrArg (dilate (tailScale d) 44) hy
  have hu : dilate (tailScale d) 44 (Y.scaleRoots (tailScale d)⁻¹) = Y := by
    simpa only [inv_inv] using h.restore (inv_ne_zero ht.ne')
  rw [hu,seedY,dilate_add,show 44=24+20 from rfl,dilate_mul] at hz
  exact hz.symm

theorem bounded_tail (M : ℝ) :
    ∀ᶠ d in atBot, ∀ Y : ℝ[X], centered44 Y → ‖lowTarget Y‖ ≤ M → TailData Y d :=
  (tail_small M).mono fun _ ht _ h hy => restored_parameters h ht.1 (ht.2 _ hy)

theorem TailData.seed_analytic (h : TailData Y d) : ContDiffAt ℝ ω (tailSeed Y) d :=
  (scaledSeed_regular h.small).comp d
    ((tailScale_analytic h.negative).inv (tailScale_pos h.negative).ne')

end
end StructureCompetition.PencilSelection
