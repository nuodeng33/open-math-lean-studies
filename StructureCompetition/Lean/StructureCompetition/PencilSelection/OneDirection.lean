module

public import StructureCompetition.PencilSelection.RestoredData

/-!
# One actual direction at every real centered degree-44 target

ONE-DIRECTION.md §1 and the weak data of PENCIL-SELECTION.md.
On an entire tail, uniformly for bounded targets, the very same
regular weak solution has one genuine product direction. The
components and all polynomial coefficients vary analytically.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff

def AnalyticRowsAt (f : ℝ → ℝ[X]) (d : ℝ) :=
  ∀ i : ℕ, ContDiffAt ℝ ω (fun t => (f t).coeff i) d

variable {Y : ℝ[X]} {d : ℝ}

theorem TailData.analytic_dilate (h : TailData Y d) {P : JetPoly} {f : SeedVector → ℝ[X]}
    (hf : PolyModels seedCenter P f) (n : ℕ) :
    AnalyticRowsAt (fun t => dilate (tailScale t) n (f (tailSeed Y t))) d := by
  intro i
  simp only [dilate_coeff_raw]
  have hs := tailScale_analytic h.negative
  have hc := (analytic_scalar_test (hf.row i).poly).contDiffAt.comp d h.seed_analytic
  exact (hs.pow n).mul (hc.mul ((hs.inv (tailScale_pos h.negative).ne').pow i))

theorem TailData.analytic (h : TailData Y d) :
    ContDiffAt ℝ ω (tailSeed Y) d ∧
    AnalyticRowsAt (fun t => (chosenPrefix Y t).L) d ∧
    AnalyticRowsAt (fun t => (chosenPrefix Y t).H) d ∧
    AnalyticRowsAt (fun t => (chosenPrefix Y t).T) d ∧
    AnalyticRowsAt (chosenFirst Y) d ∧ AnalyticRowsAt (chosenSecond Y) d ∧
    AnalyticRowsAt (chosenOld Y) d := by
  have hs : seedGood jetSeed := jetSeed_ok
  have he : ∀ᶠ t in 𝓝 d, tailScale t ≠ 0 :=
    (gt_mem_nhds h.negative : ∀ᶠ t in 𝓝 d, t < 0).mono (fun _ ht => (tailScale_pos ht).ne')
  refine ⟨h.seed_analytic,?_,?_,?_,h.analytic_dilate hs.first 24,
    h.analytic_dilate hs.second 20,h.analytic_dilate (hs.old 37) 44⟩
  · exact fun i => (h.analytic_dilate hs.quartic 4 i).congr_of_eventuallyEq
      (he.mono fun t ht => congrArg (fun p : ℝ[X] => p.coeff i)
        (scaled_quartic ht (seedPrefix (tailSeed Y t))).symm)
  · exact fun i => (h.analytic_dilate hs.octic 8 i).congr_of_eventuallyEq
      (he.mono fun t ht => congrArg (fun p : ℝ[X] => p.coeff i)
        (scaled_octic ht (seedPrefix (tailSeed Y t))).symm)
  exact fun i => (h.analytic_dilate hs.twelve 12 i).congr_of_eventuallyEq
    (he.mono fun t ht => congrArg (fun p : ℝ[X] => p.coeff i)
        (scaled_twelve ht (seedPrefix (tailSeed Y t))).symm)

theorem one_direction (M : ℝ) :
    ∀ᶠ d in atBot, ∀ Y : ℝ[X], centered44 Y → ‖lowTarget Y‖ ≤ M →
      let P := chosenPrefix Y d
      let F := chosenFirst Y d
      let G := chosenSecond Y d
      let w := chosenOld Y d
      TailData Y d ∧ P.d = d ∧ P.h ≠ 0 ∧ Program initial 4 P.V ∧
      StandardPair F G ∧ F ∈ P.V*P.V ∧ G ∈ P.V*P.V ∧ w ∈ P.V ∧
      Y = F*G+w ∧ (∃ s, mark P F G s) ∧
      AnalyticRowsAt (chosenFirst Y) d ∧ AnalyticRowsAt (chosenSecond Y) d ∧
      AnalyticRowsAt (chosenOld Y) d := by
  filter_upwards [bounded_tail M] with d hd
  intro Y hY hy
  have h := hd Y hY hy
  exact ⟨h,h.quartic,h.residue.ne,program_V _,h.recipe.standard,
    h.recipe.square.1,h.recipe.square.2,h.old,h.value,h.recipe.marked,h.analytic.2.2.2.2⟩

theorem one_direction_target (h : centered44 Y) :
    ∀ᶠ d in atBot, TailData Y d :=
  (bounded_tail ‖lowTarget Y‖).mono (fun _ hd => hd _ h le_rfl)

end
end StructureCompetition.PencilSelection
