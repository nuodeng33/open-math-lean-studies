module

public import StructureCompetition.PencilSelection.ExceptionalSeeds

/-!
# Finitely many exceptional parameters at a general target

PENCIL-SELECTION.md §4. Restrict a single exceptional polynomial to
the weighted dilation of a fixed target. Its value at one suffices to
exhibit a nonzero univariate polynomial. No fiber dimension theorem is
needed.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open RealProjection MeasureTheory

def fiveExceptions (Y : ℝ[X]) : Set ℝ :=
  {d | TailData Y d ∧ fiveRows (chosenFirst Y d) ∈ closure fiveImage}

def restoreParameter (t : ℝ) := -(t⁻¹)^2/2

variable {Y : ℝ[X]} {d : ℝ} {g : SeedVector → ℝ}

theorem restore_tail (hd : d < 0) : restoreParameter (tailScale d)⁻¹ = d := by
  rw [restoreParameter,inv_inv,tailScale,Real.sq_sqrt (by linarith)]
  ring

theorem scaledData_poly (y : SeedVector) : PMap (scaledData y) :=
  polynomial_array fun i => (IsPoly.const (y i)).mul (IsPoly.real.pow _)

theorem TailData.seed_value (h : TailData Y d) :
    seedMap (tailSeed Y d) = scaledData (lowTarget Y) (tailScale d)⁻¹ :=
  (monomial_inverse h.small).2.1

theorem TailData.seed_five (h : TailData Y d)
    (hp : fiveRows (chosenFirst Y d) ∈ closure fiveImage) :
    fiveRows (seedF (tailSeed Y d)) ∈ closure fiveImage := by
  have hs := (tailScale_pos h.negative).ne'
  have ht := scaleFive_closed (inv_ne_zero hs) hp
  rwa [scaleFive_rows (inv_ne_zero hs),chosenFirst,dilate_back hs] at ht

theorem restricted_finite (hg : IsPoly g) (hy : g (lowTarget Y) ≠ 0)
    (ht : ∀ z ∈ Metric.ball seedCenter jetRadius,
      fiveRows (seedF z) ∈ closure fiveImage → g (seedMap z) = 0) :
    (fiveExceptions Y).Finite := by
  obtain ⟨p,hp⟩ := real_polynomial (hg.comp (scaledData_poly (lowTarget Y)))
  have hn : p ≠ 0 := by
    intro he
    have h₁ := hp 1
    rw [he,eval_zero,show scaledData (lowTarget Y) 1=lowTarget Y by
      ext i;simp [scaledData]] at h₁
    exact hy h₁
  apply ((finite_setOfPred_isRoot hn).image restoreParameter).subset
  rintro d ⟨h,hf⟩
  refine ⟨(tailScale d)⁻¹,?_,restore_tail h.negative⟩
  have he := ht _ h.box (h.seed_five hf)
  rw [h.seed_value,hp] at he
  exact he

theorem five_exceptions_finite :
    ∃ g : SeedVector → ℝ, IsPoly g ∧ (∀ᵐ y ∂volume, g y ≠ 0) ∧
      ∀ Y : ℝ[X], g (lowTarget Y) ≠ 0 → (fiveExceptions Y).Finite := by
  obtain ⟨g,hg,ha,ht⟩ := first_target_exception
  exact ⟨g,hg,ha,fun _ hy => restricted_finite hg hy ht⟩

theorem exclude_five_tail (hy : centered44 Y) (he : (fiveExceptions Y).Finite) :
    ∀ᶠ d in atBot, TailData Y d ∧ fiveRows (chosenFirst Y d) ∉ closure fiveImage := by
  obtain ⟨a,ha⟩ := he.bddBelow
  filter_upwards [eventually_lt_atBot a,one_direction_target hy] with d hd ht
  exact ⟨ht,fun hx => hd.not_ge (ha (show d ∈ fiveExceptions Y from ⟨ht,hx⟩))⟩

end
end StructureCompetition.PencilSelection
